import FourColorStudy.GraphBridge
import FourColorStudy.AuditCommands

universe u

-- The bridge has exactly one global mathematical premise, the specified map theorem.
example : FourColorStudy.MapFourColorStatement →
    ∀ {V : Type u} [Finite V] (G : SimpleGraph V),
      FourColorStudy.IsPlaneEmbeddable G →
      ∃ c : V → Fin 4, ∀ ⦃u v⦄, G.Adj u v → c u ≠ c v :=
  @FourColorStudy.graphFourColorStatement_of_mapFourColor.{u}

set_option pp.all true in
#check @FourColorStudy.graphFourColorStatement_of_mapFourColor
set_option pp.all true in
#check @FourColorStudy.IsPlaneEmbeddable.nonempty_region_model
set_option pp.all true in
#check @FourColorStudy.PlaneDrawing.toClosedSiteModel
set_option pp.all true in
#check @FourColorStudy.ClosedSiteModel.toPlaneRegionModel
set_option pp.all true in
#check @FourColorStudy.PlaneRegionModel.colorable_of_mapFourColor

#print FourColorStudy.MapFourColorStatement
#print FourColorStudy.GraphFourColorStatement
#print FourColorStudy.IsPlaneEmbeddable
#print FourColorStudy.PlaneDrawing

#print axioms FourColorStudy.IsPlaneEmbeddable.nonempty_region_model
#require_standard_axioms FourColorStudy.IsPlaneEmbeddable.nonempty_region_model
#print axioms FourColorStudy.PlaneRegionModel.colorable_of_mapFourColor
#require_standard_axioms FourColorStudy.PlaneRegionModel.colorable_of_mapFourColor
#print axioms FourColorStudy.graphFourColorStatement_of_mapFourColor
#require_standard_axioms FourColorStudy.graphFourColorStatement_of_mapFourColor
