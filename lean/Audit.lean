import FourierInference
import Lean.Util.CollectAxioms

/-! Reject any project declaration that relies on extra axioms, including admissions. -/

open Lean

run_cmd do
  let env ← getEnv
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  let mut checked : Nat := 0
  for (name, info) in env.constants do
    if !(`FourierInference).isPrefixOf name then continue
    for ax in ← collectAxioms name do
      unless allowed.contains ax do
        throwError "{name} depends on unexpected axiom {ax}"
    if info.isTheorem then checked := checked + 1
  if checked == 0 then throwError "No FourierInference theorems imported"
  logInfo m!"Checked axiom dependencies of the FourierInference namespace ({checked} theorem declarations)."
