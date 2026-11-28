import Lean
import Lean.Util.FoldConsts

open Lean

private def kind (ci : ConstantInfo) : String :=
  match ci with
  | .axiomInfo _ => "axiom"
  | .defnInfo _ => "definition"
  | .thmInfo _ => "theorem"
  | .opaqueInfo _ => "opaque"
  | .quotInfo _ => "quotient"
  | .inductInfo _ => "inductive"
  | .ctorInfo _ => "constructor"
  | .recInfo _ => "recursor"

private def references (ci : ConstantInfo) : Array Name :=
  let names := ci.getUsedConstantsAsSet
  let names := match ci with
    | .inductInfo val => names ++ NameSet.ofList val.all
    | .ctorInfo val => names.insert val.induct
    | .recInfo val => val.rules.foldl
        (fun acc (rule : RecursorRule) => (acc.insert rule.ctor) ++ rule.rhs.getUsedConstantsAsSet) names
    | _ => names
  (names.toArray.filter (· != ci.name)).qsort Name.lt

private def writeLine (out : IO.FS.Handle) (obj : List (String × Json)) : IO Unit :=
  out.putStrLn (Json.mkObj obj).compress

unsafe def main (args : List String) : IO Unit := do
  let output :: roots := args
    | throw (IO.userError "usage: DependencyGraph.lean OUTPUT ROOT...")
  if roots.isEmpty then throw (IO.userError "no dependency roots")
  initSearchPath (← findSysroot)
  -- withImportModules defaults to the most private olean parts, including proof bodies.
  withImportModules #[{ module := `FourColorAudit.EndpointAudit }] {} fun env => do
    IO.FS.withFile output .write fun out => do
      writeLine out [("event", toJson "header"), ("schema", toJson (1 : Nat)),
        ("importLevel", toJson "private"), ("roots", toJson roots)]
      let mut pending := roots.toArray.map String.toName
      let mut visited : NameSet := {}
      let mut edges := 0
      while let some name := pending.back? do
        pending := pending.pop
        if visited.contains name then continue
        visited := visited.insert name
        let some ci := env.find? name
          | throw (IO.userError s!"missing declaration {name}")
        let some moduleIdx := env.getModuleIdxFor? name
          | throw (IO.userError s!"missing module provenance for {name}")
        let moduleName := env.header.moduleNames[moduleIdx.toNat]!
        let refs := references ci
        pending := pending ++ refs
        edges := edges + refs.size
        writeLine out [("event", toJson "declaration"),
          ("name", toJson name.toString), ("module", toJson moduleName.toString),
          ("kind", toJson (kind ci)), ("references", toJson (refs.map Name.toString))]
      writeLine out [("event", toJson "end"), ("declarations", toJson visited.toArray.size),
        ("edges", toJson edges)]
