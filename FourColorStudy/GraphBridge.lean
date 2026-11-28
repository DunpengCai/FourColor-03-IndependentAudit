import FourColorStudy.GraphSites

namespace FourColorStudy

universe u

/-- A map four-coloring theorem yields four-colorability of every finite
simple graph admitting a plane drawing by non-intersecting arcs. -/
theorem graphFourColorStatement_of_mapFourColor (h4 : MapFourColorStatement) :
    GraphFourColorStatement.{u} := by
  intro V _ G hG
  obtain ⟨M⟩ := hG.nonempty_region_model
  exact (colorable_four_iff G).mp (M.colorable_of_mapFourColor h4)

end FourColorStudy
