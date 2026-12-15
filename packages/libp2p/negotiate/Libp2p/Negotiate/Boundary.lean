import Libp2p.Negotiate.Step

/-!
# Application termination around the multistream core

This adapter calls the existing `Negotiate.step` with its existing bytes,
states, and actions. It adds an application lifetime and a separate handoff.
The IO host does not yet call this adapter. A caller must serialize each
transition with publication of its effects and supply authentic origin keys.

The safety questions come from NyxFoundation/libp2p-fv #5 and #7. This is
an independent Lean implementation; see `docs/negotiation-boundary.md` for
immutable source references, license inspection, and the correspondence limits.
-/

set_option autoImplicit false

namespace Libp2p.Negotiate.Boundary

/-- A local session incarnation and a stream allocation within that session.
These names must not be recycled while an old callback can still arrive. -/
structure Origin where
  session : Nat
  stream : Nat
  deriving Repr, DecidableEq, BEq

/-- State for one immutable origin. Agreement and installation record past
success; closing the application boundary does not erase those records. -/
structure Context where
  origin : Origin
  core : State
  terminal : Bool := false
  agreement : Option (Core.ProtocolId × List Nat) := none
  installed : Bool := false
  deriving Repr, DecidableEq, BEq

/-- Events at the local boundary. `terminate` means the application has
observed an end, such as EOF, a signalled reset, or an effective deadline.
`wireReset` only records receipt at the transport boundary. A transport may
retain fully received data and suppress the reset notification (RFC 9000 §3.2).
`handoff` takes the current authoritative origin at the instant of installation. -/
inductive Input where
  | receive (owner : Origin) (event : Event)
  | terminate
  | wireReset
  | handoff (current : Origin)
  deriving Repr, DecidableEq, BEq

/-- Core outputs retain their exact actions and stream ownership. Installation
is a local effect, carrying the selected protocol and its untouched leftover. -/
inductive Effect where
  | core (owner : Origin) (action : Action)
  | install (owner : Origin) (protocol : Core.ProtocolId) (leftover : List Nat)
  | failed (error : Error)
  deriving Repr, DecidableEq, BEq

/-- Attach a fresh application lifetime to an actual multistream state.
The caller normally obtains that state from the existing start functions. -/
def start (origin : Origin) (core : State) : Context := { origin, core }

/-- Extract the first selection from the actual action list. The adapter never
manufactures agreement from a byte pattern or from a caller's success flag. -/
def selectionOf : List Action → Option (Core.ProtocolId × List Nat)
  | [] => none
  | .select protocol leftover :: _ => some (protocol, leftover)
  | .write _ :: rest => selectionOf rest

/-- Feed the real core only while this origin has not reached agreement.
An error commits application termination before the failure is reported. -/
private def receive (s : Context) (owner : Origin) (event : Event) : Context × List Effect :=
  if owner ≠ s.origin then (s, [])
  else if s.agreement.isSome then (s, [])
  else
    match Negotiate.step s.core event with
    | .error e => ({ s with terminal := true }, [.failed e])
    | .ok (core, actions) =>
        ({ s with core, agreement := selectionOf actions }, actions.map (.core s.origin))

/-- Check origin and agreement in the same transition as installation.
`installed` prevents repeated callbacks from producing duplicate effects. -/
private def handoff (s : Context) (current : Origin) : Context × List Effect :=
  if current ≠ s.origin then (s, [])
  else if s.installed then (s, [])
  else
    match s.agreement with
    | none => (s, [])
    | some (protocol, leftover) =>
        ({ s with installed := true }, [.install s.origin protocol leftover])

/-- One atomic boundary operation. A terminal context is absorbing for every
input, including late core events and callbacks from any session or stream. -/
def transition (s : Context) (input : Input) : Context × List Effect :=
  if s.terminal then (s, [])
  else
    match input with
    | .terminate => ({ s with terminal := true }, [])
    | .wireReset => (s, [])
    | .receive owner event => receive s owner event
    | .handoff current => handoff s current

/-- Execute an arbitrary finite input sequence, preserving effect order.
The length and byte contents have no fixed bound in the theorems. -/
def run (s : Context) : List Input → Context × List Effect
  | [] => (s, [])
  | input :: rest =>
      let (next, effects) := transition s input
      let (last, later) := run next rest
      (last, effects ++ later)

/-! ## The boundary laws

The statements quantify over all core states, origin numbers, bytes, and finite
input lists. They describe `transition`; callers must preserve its atomicity.
-/

/-- Application termination blocks every later single-step effect. -/
theorem terminalTransition (s : Context) (input : Input) (h : s.terminal = true) :
    transition s input = (s, []) := by
  simp [transition, h]

/-- A terminal context and its entire effect-free suffix remain unchanged. -/
theorem terminalRun (s : Context) (inputs : List Input) (h : s.terminal = true) :
    run s inputs = (s, []) := by
  induction inputs with
  | nil => rfl
  | cons input rest ih => simp [run, terminalTransition s input h, ih]

/-- Observing local termination commits the absorbing terminal flag. -/
theorem terminateIsTerminal (s : Context) :
    (transition s .terminate).1.terminal = true := by
  simp only [transition]
  split <;> simp_all

/-- N-05.01 and the terminal part of N-05.02: after application termination,
no suffix emits a successful selection, handler installation, or any other effect.
The stronger conclusion also applies when agreement preceded termination. -/
theorem terminationBarsLateEffects (s : Context) (inputs : List Input) :
    run (transition s .terminate).1 inputs = ((transition s .terminate).1, []) := by
  exact terminalRun _ inputs (terminateIsTerminal s)

/-- Ending without agreement cannot acquire agreement through late events. -/
theorem endedWithoutAgreementStays (s : Context) (inputs : List Input)
    (ht : s.terminal = true) (ha : s.agreement = none) :
    (run s inputs).1.agreement = none ∧ (run s inputs).2 = [] := by
  simp [terminalRun s inputs ht, ha]

/-- Wire reset receipt alone has no application effect in this adapter.
Discard-and-notify is represented by a subsequent `terminate` input. -/
theorem wireResetIsObservation (s : Context) : transition s .wireReset = (s, []) := by
  simp only [transition]
  split <;> rfl

/-- Every transition retains the original session and stream key. -/
theorem originPreserved (s : Context) (input : Input) :
    (transition s input).1.origin = s.origin := by
  unfold transition
  split
  · rfl
  · cases input <;> simp only [receive, handoff]
    all_goals repeat' first | split | rfl

/-- Bytes or proposals belonging to another origin cannot affect this one. -/
theorem foreignInputIgnored (s : Context) (owner : Origin) (event : Event)
    (h : owner ≠ s.origin) : transition s (.receive owner event) = (s, []) := by
  simp [transition, receive, h]

/-- A callback cannot install on a different session incarnation or stream. -/
theorem staleHandoffIgnored (s : Context) (current : Origin) (h : current ≠ s.origin) :
    transition s (.handoff current) = (s, []) := by
  simp [transition, handoff, h]

/-- Every emitted installation was authorized in the pre-effect state.
The check and effect are one transition, which is the local atomicity contract. -/
theorem installationAuthorized (s : Context) (current owner : Origin)
    (protocol : Core.ProtocolId) (leftover : List Nat)
    (h : Effect.install owner protocol leftover ∈ (transition s (.handoff current)).2) :
    s.terminal = false ∧ current = s.origin ∧ owner = s.origin ∧
      s.agreement = some (protocol, leftover) ∧ s.installed = false := by
  simp only [transition, handoff] at h
  repeat' split at h <;> simp_all

/-- While live and unagreed, the adapter returns exactly the real core's actions.
The agreement field is extracted from those actions and preserves the leftover. -/
theorem coreStepCorrespondence (s : Context) (event : Event) (core : State)
    (actions : List Action) (ht : s.terminal = false) (ha : s.agreement = none)
    (h : Negotiate.step s.core event = .ok (core, actions)) :
    transition s (.receive s.origin event) =
      ({ s with core, agreement := selectionOf actions }, actions.map (.core s.origin)) := by
  simp [transition, receive, ht, ha, h]

/-- An agreement extracted by the adapter is an actual core selection action. -/
theorem selectionOfMem (actions : List Action) (protocol : Core.ProtocolId)
    (leftover : List Nat) (h : selectionOf actions = some (protocol, leftover)) :
    Action.select protocol leftover ∈ actions := by
  induction actions with
  | nil => simp [selectionOf] at h
  | cons action rest ih =>
    cases action with
    | write bytes => exact List.mem_cons_of_mem _ (ih h)
    | select p remaining => simp_all [selectionOf]

/-- Every emitted selection comes from the existing multistream step function. -/
theorem selectionUsesCore (s : Context) (input : Input) (owner : Origin)
    (protocol : Core.ProtocolId) (leftover : List Nat)
    (h : Effect.core owner (.select protocol leftover) ∈ (transition s input).2) :
    ∃ event core actions, input = .receive s.origin event ∧ owner = s.origin ∧
      Negotiate.step s.core event = .ok (core, actions) ∧
      Action.select protocol leftover ∈ actions := by
  cases input with
  | terminate =>
      simp only [transition] at h
      split at h <;> simp at h
  | wireReset => simp [wireResetIsObservation] at h
  | handoff current =>
      simp only [transition, handoff] at h
      split at h
      · simp at h
      · split at h
        · simp at h
        · split at h
          · simp at h
          · split at h <;> simp at h
  | receive source event =>
      simp only [transition, receive] at h
      split at h
      · simp at h
      · split at h
        · simp at h
        · split at h
          · simp at h
          · split at h
            · simp at h
            · rename_i core actions hstep
              simp only [List.mem_map] at h
              obtain ⟨action, hmem, heq⟩ := h
              cases heq
              exact ⟨event, core, actions, by simp_all⟩

/-- Core failure commits application termination, so later callbacks cannot use it. -/
theorem coreErrorTerminates (s : Context) (event : Event) (error : Error)
    (ht : s.terminal = false) (ha : s.agreement = none)
    (h : Negotiate.step s.core event = .error error) :
    transition s (.receive s.origin event) = ({ s with terminal := true }, [.failed error]) := by
  simp [transition, receive, ht, ha, h]

/-- Installing a handler leaves the recorded agreement unchanged. -/
private theorem handoffAgreement (s : Context) (current : Origin) :
    (handoff s current).1.agreement = s.agreement := by
  unfold handoff
  split
  · rfl
  · split
    · rfl
    · split <;> rfl

/-- An agreement either already existed or is accompanied by a real selection. -/
theorem agreementStep (s : Context) (input : Input) (protocol : Core.ProtocolId)
    (leftover : List Nat) (h : (transition s input).1.agreement = some (protocol, leftover)) :
    s.agreement = some (protocol, leftover) ∨
      Effect.core s.origin (.select protocol leftover) ∈ (transition s input).2 := by
  cases ht : s.terminal with
  | true => exact Or.inl (by simpa [transition, ht] using h)
  | false =>
    cases input with
    | terminate => exact Or.inl (by simpa [transition, ht] using h)
    | wireReset => exact Or.inl (by simpa [transition, ht] using h)
    | handoff current =>
        exact Or.inl (by simpa [transition, ht, handoffAgreement] using h)
    | receive owner event =>
      by_cases ho : owner = s.origin
      · subst owner
        cases ha : s.agreement with
        | some prior => exact Or.inl (by simpa [transition, receive, ht, ha] using h)
        | none =>
          cases hc : Negotiate.step s.core event with
          | error e => simp [transition, receive, ht, ha, hc] at h
          | ok result =>
            obtain ⟨core, actions⟩ := result
            have hs := coreStepCorrespondence s event core actions ht ha hc
            rw [hs] at h ⊢
            exact Or.inr (List.mem_map.mpr ⟨.select protocol leftover,
              selectionOfMem actions protocol leftover h, rfl⟩)
      · exact Or.inl (by simpa [foreignInputIgnored s owner event ho] using h)

/-- Agreement after any finite execution has a corresponding selection in its
history, unless the caller supplied an already-agreed initial context. -/
theorem agreementRun (s : Context) (inputs : List Input) (protocol : Core.ProtocolId)
    (leftover : List Nat) (h : (run s inputs).1.agreement = some (protocol, leftover)) :
    s.agreement = some (protocol, leftover) ∨
      Effect.core s.origin (.select protocol leftover) ∈ (run s inputs).2 := by
  induction inputs generalizing s with
  | nil => exact Or.inl h
  | cons input rest ih =>
    have next := ih (transition s input).1 (by simpa only [run] using h)
    rcases next with prior | later
    · rcases agreementStep s input protocol leftover prior with initial | selected
      · exact Or.inl initial
      · exact Or.inr (List.mem_append_left _ selected)
    · rw [originPreserved] at later
      exact Or.inr (List.mem_append_right _ later)

/-- An installation reached from `start` has an earlier actual core selection
for this same origin, protocol, and leftover. The initial context cannot forge it. -/
theorem installationHasPriorSelection (origin : Origin) (core : State) (inputs : List Input)
    (current owner : Origin) (protocol : Core.ProtocolId) (leftover : List Nat)
    (h : Effect.install owner protocol leftover ∈
      (transition (run (start origin core) inputs).1 (.handoff current)).2) :
    Effect.core origin (.select protocol leftover) ∈ (run (start origin core) inputs).2 := by
  have authorized := installationAuthorized _ current owner protocol leftover h
  have history := agreementRun (start origin core) inputs protocol leftover authorized.2.2.2.1
  simpa [start] using history

end Libp2p.Negotiate.Boundary
