import Lean

open Lean Elab Command

/-- Reject any theorem whose transitive axiom set leaves Lean's standard three axioms. -/
elab "#require_standard_axioms " decl:ident : command => do
  let name ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo decl
  let .thmInfo _ ← getConstInfo name
    | throwErrorAt decl "expected a theorem declaration, got '{name}'"
  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  let axioms := (← collectAxioms name).qsort Name.lt
  let forbidden := axioms.filter fun axiomName => !allowed.contains axiomName
  unless forbidden.isEmpty do
    throwErrorAt decl "'{name}' depends on forbidden axioms: {forbidden.toList}"
  logInfo m!"FOURCOLOR_AXIOM_AUDIT_OK {name} {axioms.toList}"
