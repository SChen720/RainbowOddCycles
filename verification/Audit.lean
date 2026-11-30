module
import all PrescribedRainbowCycles.BoundedDefect
import all PrescribedRainbowCycles.ComponentwiseTriangles
import all PrescribedRainbowCycles.ExactThresholds
import all PrescribedRainbowCycles.FiniteSunflower
import all PrescribedRainbowCycles.GlobalTrianglePacking
import all PrescribedRainbowCycles.RainbowAverage
import all PrescribedRainbowCycles.RainbowCMNO
import all PrescribedRainbowCycles.RainbowMatching
import all PrescribedRainbowCycles.Basic
import all PrescribedRainbowCycles.RainbowPaths
import all PrescribedRainbowCycles.SeedPaths
import all PrescribedRainbowCycles.TrianglePacking
import all PrescribedRainbowCycles.TrianglePaths
import all PrescribedRainbowCycles.TriangleStability
import all PrescribedRainbowCycles.UnformalizedTargets
import all PrescribedRainbowCycles.UpperBounds
import all PrescribedRainbowCycles.ManuscriptRefinements
import all Solution
import Lean
open Lean Elab Command
set_option pp.universes true
set_option pp.fullNames false
set_option pp.proofs false
set_option pp.funBinderTypes true
set_option pp.piBinderTypes true
set_option pp.letVarTypes true

-- Audit-only metaprogram: observes the imported environment; declares no proof.
run_cmd do
  let env ← getEnv
  let modules : Array Name := #[`PrescribedRainbowCycles.Basic, `PrescribedRainbowCycles.UnformalizedTargets, `PrescribedRainbowCycles.FiniteSunflower,
    `PrescribedRainbowCycles.RainbowMatching, `PrescribedRainbowCycles.TriangleStability, `PrescribedRainbowCycles.TrianglePacking, `PrescribedRainbowCycles.GlobalTrianglePacking,
    `PrescribedRainbowCycles.RainbowPaths, `PrescribedRainbowCycles.RainbowAverage, `PrescribedRainbowCycles.RainbowCMNO, `PrescribedRainbowCycles.TrianglePaths, `PrescribedRainbowCycles.SeedPaths,
    `PrescribedRainbowCycles.BoundedDefect, `PrescribedRainbowCycles.UpperBounds, `PrescribedRainbowCycles.ComponentwiseTriangles, `PrescribedRainbowCycles.ExactThresholds, `PrescribedRainbowCycles.ManuscriptRefinements, `Solution]
  let mut records : Array Json := #[]
  for (name, ci) in env.constants.toList do
    let some idx := env.getModuleIdxFor? name | continue
    let modName := env.header.moduleNames[idx.toNat]!
    unless modules.contains modName do continue
    let kind := match ci with
      | .axiomInfo _ => "axiom"
      | .defnInfo _ => "definition"
      | .thmInfo _ => "theorem"
      | .opaqueInfo _ => "opaque"
      | .inductInfo _ => "inductive"
      | .ctorInfo _ => "constructor"
      | .recInfo _ => "recursor"
      | .quotInfo _ => "quotient"
    let type ← liftTermElabM do return (← Meta.ppExpr ci.type).pretty
    let expandedType ← liftTermElabM do return (← Meta.ppExpr (← Meta.whnf ci.type)).pretty
    let deps := ci.getUsedConstantsAsSet.toArray.qsort Name.lt
    let axioms ← collectAxioms name
    let safety := match ci with
      | .defnInfo d => match d.safety with
        | .safe => "safe"
        | .unsafe => "unsafe"
        | .partial => "partial"
      | _ => "not-definition"
    records := records.push <| Json.mkObj [
      ("name",toJson name.toString), ("module",toJson modName.toString),
      ("kind",toJson kind), ("safety",toJson safety), ("universes",toJson (ci.levelParams.map Name.toString)),
      ("type",toJson type), ("expanded_type",toJson expandedType), ("direct_dependencies",toJson (deps.map Name.toString)),
      ("axioms",toJson (axioms.map Name.toString)),
      ("has_value",toJson (ci.value? (allowOpaque := true)).isSome)]
  liftIO <| IO.FS.writeFile "verification/DECLARATIONS.json" (Json.pretty (toJson records))
  logInfo m!"Audited {records.size} project declarations, including generated declarations."

#print axioms PrescribedRainbowCycles.rainbowMatchingGoal

#print axioms PrescribedRainbowCycles.globalTrianglePackingGoal

#print axioms PrescribedRainbowCycles.boundedDefectBridgeGoal

#print axioms PrescribedRainbowCycles.componentwiseUpperBoundGoal

#print axioms PrescribedRainbowCycles.globalUpperBoundGoal

#print axioms PrescribedRainbowCycles.Extremal.f_exact

#print axioms PrescribedRainbowCycles.Extremal.g_exact

#print axioms PrescribedRainbowCycles.Extremal.exact_thresholds

#print axioms PrescribedRainbowCycles.Extremal.f_isLeast_integer

#print axioms PrescribedRainbowCycles.Extremal.g_isLeast_integer

#print axioms RainbowOddCyclesRegistry.f_exact
#check RainbowOddCyclesRegistry.f_exact

#print axioms RainbowOddCyclesRegistry.g_exact
#check RainbowOddCyclesRegistry.g_exact

#print axioms RainbowOddCyclesRegistry.exact_thresholds
#check RainbowOddCyclesRegistry.exact_thresholds

#print axioms RainbowOddCyclesRegistry.f_isLeast_integer
#check RainbowOddCyclesRegistry.f_isLeast_integer

#print axioms RainbowOddCyclesRegistry.g_isLeast_integer
#check RainbowOddCyclesRegistry.g_isLeast_integer

#print axioms RainbowOddCyclesRegistry.ceil_half_characterization
#check RainbowOddCyclesRegistry.ceil_half_characterization

#print axioms RainbowOddCyclesRegistry.floor_half_characterization
#check RainbowOddCyclesRegistry.floor_half_characterization

#print axioms RainbowOddCyclesRegistry.upper_hypotheses_nonvacuous
#check RainbowOddCyclesRegistry.upper_hypotheses_nonvacuous
