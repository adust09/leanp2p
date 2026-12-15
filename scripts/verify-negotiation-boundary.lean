import Lean
import Libp2p.Negotiate.Boundary
import Tests.NegotiateBoundary

/-!
# Check boundary proof dependencies and run the finite scenarios

Run after `lake --wfail build Tests.NegotiateBoundary`. The command below checks
the transitive axiom dependencies of every public theorem in the boundary.
It permits Lean's standard logical axioms and rejects every other axiom,
including proof holes and compiler-backed proof shortcuts.
-/

set_option autoImplicit false

run_cmd do
  let env ← Lean.getEnv
  let mut checked : Nat := 0
  for (name, info) in env.constants.toList do
    if (`Libp2p.Negotiate.Boundary).isPrefixOf name && info.isTheorem then
      let axioms ← Lean.collectAxioms name
      for axiomName in axioms do
        unless [``propext, ``Quot.sound, ``Classical.choice].contains axiomName do
          throwError "unexpected axiom {axiomName} in {name}"
      if name.getPrefix == `Libp2p.Negotiate.Boundary then
        Lean.logInfo m!"{name}: {axioms.toList}"
      checked := checked + 1
  if checked = 0 then
    throwError "no boundary theorems found"
  Lean.logInfo m!"axiom audit: {checked} boundary theorems checked"

/-- The shared runner returns a nonzero status for any failed scenario. -/
def main : IO UInt32 := do
  let runner ← Tests.Runner.new
  Tests.NegotiateBoundary.runTests runner
  runner.summary
