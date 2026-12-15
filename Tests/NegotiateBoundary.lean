import Tests.Support
import Libp2p.Negotiate.Boundary
import Libp2p.Negotiate.Upgrade

/-!
# Negotiation boundary scenarios

These finite executions use the real multistream codec and step function.
They exercise application termination and callback ownership without transport IO.
The universal statements live in `Libp2p.Negotiate.Boundary`.
-/

set_option autoImplicit false

namespace Tests.NegotiateBoundary

open Libp2p.Negotiate
open Libp2p.Negotiate.Boundary

private def origin : Origin := ⟨1, 7⟩
private def successor : Origin := ⟨2, 7⟩
private def otherStream : Origin := ⟨1, 8⟩
private def first : Libp2p.Core.ProtocolId := ⟨"/boundary/1"⟩
private def second : Libp2p.Core.ProtocolId := ⟨"/boundary/2"⟩

/-- Start the actual initiator, then consume its header acknowledgement. -/
private def waiting (ids : List Libp2p.Core.ProtocolId) : IO Context := do
  let .ok (core, _) := initiatorStart ids
    | throw (IO.userError "boundary fixture has invalid proposals")
  let s := start origin core
  let (s', _) := transition s (.receive origin (.bytes (encodeMsg header)))
  pure s'

private def echo (p : Libp2p.Core.ProtocolId) (rest : List Nat := []) : Input :=
  .receive origin (.bytes (encodeText p.toString ++ rest))

private def selected (p : Libp2p.Core.ProtocolId) (rest : List Nat := []) : Effect :=
  .core origin (.select p rest)

/-- A positive path distinguishes agreement from handler installation. -/
private def success (r : Runner) : IO Unit := do
  let s ← waiting [first]
  let (agreed, effects) := transition s (echo first [42, 43])
  r.check "should select with exact leftover when the matching echo arrives"
    (effects == [selected first [42, 43]] && agreed.agreement == some (first, [42, 43]))
  r.check "should keep installation separate when negotiation agrees" (!agreed.installed)
  let (installed, effects) := transition agreed (.handoff origin)
  r.check "should install when the agreed origin is current"
    (effects == [.install origin first [42, 43]] && installed.installed)
  r.check "should suppress duplicate installation when a callback repeats"
    ((transition installed (.handoff origin)).2.isEmpty)
  r.check "should preserve past success when the application later terminates"
    (let closed := (transition installed .terminate).1
     closed.terminal && closed.installed && closed.agreement == installed.agreement)

/-- Application termination applies even with a matching frame buffered. -/
private def termination (r : Runner) : IO Unit := do
  let s ← waiting [first]
  let buffered := { s with core := { s.core with buffer := encodeText first.toString } }
  let closed := (transition buffered .terminate).1
  let (later, effects) := run closed
    [.receive origin (.bytes []), echo first, .handoff origin, .wireReset, .terminate]
  r.check "should bar all late effects when termination precedes agreement"
    (effects.isEmpty && later == closed && later.agreement.isNone)
  let agreed := (transition s (echo first)).1
  r.check "should bar installation when termination follows agreement"
    ((run agreed [.terminate, .handoff origin]).2.isEmpty)
  r.check "should ignore a callback when agreement is absent"
    ((transition s (.handoff origin)).2.isEmpty)
  r.check "should ignore further negotiation when agreement already exists"
    ((transition agreed (echo second)).2.isEmpty)

/-- The callback must still name the originating session and stream. -/
private def ownership (r : Runner) : IO Unit := do
  let s ← waiting [first]
  let agreed := (transition s (echo first)).1
  r.check "should reject installation when the session generation changes"
    (transition agreed (.handoff successor) == (agreed, []))
  r.check "should reject installation when the stream identity changes"
    (transition agreed (.handoff otherStream) == (agreed, []))
  r.check "should ignore input when it belongs to another origin"
    (transition s (.receive otherStream (.bytes (encodeText first.toString))) == (s, []))
  r.check "should bar an old callback when a terminated session reconnects"
    ((run agreed [.terminate, .handoff successor, .handoff origin]).2.isEmpty)

/-- Reset receipt alone leaves application termination undecided. -/
private def resetBoundary (r : Runner) : IO Unit := do
  let s ← waiting [first]
  let buffered := { s with core := { s.core with buffer := encodeText first.toString } }
  let (agreed, effects) := run buffered [.wireReset, .receive origin (.bytes [])]
  r.check "should allow buffered agreement when wire reset is not signalled to the application"
    (effects == [selected first] && !agreed.terminal)
  r.check "should bar buffered agreement when reset causes application termination"
    ((run buffered [.wireReset, .terminate, .receive origin (.bytes [])]).2.isEmpty)

/-- Refusal and incomplete data remain ordinary steps of the actual core. -/
private def replies (r : Runner) : IO Unit := do
  let s ← waiting [first, second]
  let na := Input.receive origin (.bytes (encodeMsg (Reply.toMsg .na)))
  let (retry, effects) := transition s na
  r.check "should advance the proposal when na leaves another candidate"
    (!retry.terminal && retry.agreement.isNone && retry.core.proposals == [second] &&
      effects == [.core origin (.write (encodeText second.toString))])
  r.check "should agree on the next proposal when its matching echo arrives"
    ((transition retry (echo second)).2 == [selected second])
  let exhausted := (transition retry na).1
  r.check "should terminate when na exhausts the proposal list"
    (exhausted.terminal && (transition exhausted (echo second)).2.isEmpty)
  let incomplete := (transition s (.receive origin (.bytes [20, 47]))).1
  r.check "should wait when a frame is incomplete"
    (!incomplete.terminal && incomplete.agreement.isNone && incomplete.core.buffer == [20, 47])
  r.check "should bar late completion when incomplete input ends locally"
    ((run incomplete [.terminate, echo first]).2.isEmpty)
  let (bad, effects) := transition s (.receive origin (.bytes [0]))
  r.check "should terminate when the actual decoder rejects a frame"
    (bad.terminal && effects == [.failed (.decode .malformed)])
  r.check "should reject selection when the response does not match the outstanding proposal"
    (let failed := (transition s (echo second)).1
     failed.terminal && failed.agreement.isNone)

/-- The responder uses its supported list and emits its real acknowledgement. -/
private def responder (r : Runner) : IO Unit := do
  let .ok (core, _) := responderStart [first]
    | throw (IO.userError "boundary responder fixture is invalid")
  let s := start origin core
  let (refused, effects) := transition s (echo second)
  r.check "should remain live when the responder refuses an unsupported protocol"
    (!refused.terminal && refused.agreement.isNone &&
      effects == [.core origin (.write (encodeMsg (Reply.toMsg .na)))])
  let (agreed, effects) := transition refused (echo first [9])
  r.check "should acknowledge and select when the responder supports a later proposal"
    (effects == [.core origin (.write (encodeText first.toString)), selected first [9]] &&
      agreed.agreement == some (first, [9]))
  r.check "should preserve responder ownership when the handler is installed"
    ((transition agreed (.handoff origin)).2 == [.install origin first [9]])

/-- Run the boundary scenarios through the shared failure-counting runner. -/
def runTests (r : Runner) : IO Unit := do
  r.section "negotiation termination boundary" "NyxFoundation/libp2p-fv #5/#7 (source ideas only)"
  success r
  termination r
  ownership r
  resetBoundary r
  replies r
  responder r

end Tests.NegotiateBoundary
