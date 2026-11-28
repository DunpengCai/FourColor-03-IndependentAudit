import FourColorStudy.GraphFinal
import FourColorStudy.AuditCommands

universe u

-- Expanded graph target, including the absence of a connectedness hypothesis.
example : ∀ {V : Type u} [Finite V] (G : SimpleGraph V),
    FourColorStudy.IsPlaneEmbeddable G →
    ∃ c : V → Fin 4, ∀ ⦃u v⦄, G.Adj u v → c u ≠ c v :=
  @FourColorStudy.fourColorGraph.{u}

set_option pp.all true in
#check @FourColorStudy.fourColorGraph
set_option pp.all true in
#check @FourColorStudy.PlaneRegionModel.colorable_of_mapFourColor
set_option pp.all true in
#check @FourColorStudy.ClosedSiteModel.toPlaneRegionModel

set_option pp.all true in
#print FourColorStudy.GraphFourColorStatement
#print FourColorStudy.IsPlaneEmbeddable
#print FourColorStudy.PlaneDrawing
#print FourColorStudy.ClosedSiteModel
#print FourColorStudy.PlaneRegionModel

#print axioms FourColorStudy.PlaneRegionModel.colorable_of_mapFourColor
#require_standard_axioms FourColorStudy.PlaneRegionModel.colorable_of_mapFourColor
#print axioms FourColorStudy.fourColorGraph
#require_standard_axioms FourColorStudy.fourColorGraph

