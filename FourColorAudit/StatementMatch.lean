import FourColorAudit.Spec
import FourColorStudy.GraphBridge
import Mathlib.Data.Fintype.EquivFin

namespace FourColorAudit

universe u

variable {V : Type u} {G : SimpleGraph V}

private theorem sameEdge_swap_first {u v x y : V} :
    SameEdge v u x y ↔ SameEdge u v x y := by
  unfold SameEdge
  tauto

private theorem sameEdge_swap_second {u v x y : V} :
    SameEdge u v y x ↔ SameEdge u v x y := by
  unfold SameEdge
  tauto

private def selectedArc {n : ℕ} (D : Drawing G) (rank : V ↪ Fin n)
    {u v : V} (h : G.Adj u v) : Path (D.point u) (D.point v) :=
  if rank u < rank v then D.edge h else (D.edge h.symm).symm

private theorem selectedArc_reverse {n : ℕ} (D : Drawing G) (rank : V ↪ Fin n)
    {u v : V} (h : G.Adj u v) :
    selectedArc D rank h.symm = (selectedArc D rank h).symm := by
  have hne : rank u ≠ rank v := fun he => h.ne (rank.injective he)
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · simp [selectedArc, hlt, not_lt_of_gt hlt]
  · simp [selectedArc, hgt, not_lt_of_gt hgt]

private theorem selectedArc_injective {n : ℕ} (D : Drawing G) (rank : V ↪ Fin n)
    {u v : V} (h : G.Adj u v) : Function.Injective (selectedArc D rank h) := by
  by_cases huv : rank u < rank v
  · simpa [selectedArc, huv] using D.edge_injective h
  · rw [selectedArc, ite_eq_right huv]
    exact (D.edge_injective h.symm).comp unitInterval.symm_involutive.injective

/-- Each independent drawing can be normalized by choosing the increasing
orientation of each unordered edge under an injective vertex numbering. -/
def Drawing.toBaseline {n : ℕ} (D : Drawing G) (rank : V ↪ Fin n) :
    FourColorStudy.PlaneDrawing G where
  vertex := ⟨D.point, D.point_injective⟩
  arc h := selectedArc D rank h
  arc_injective h := selectedArc_injective D rank h
  reverse_arc h := selectedArc_reverse D rank h
  vertex_on_arc := by
    intro u v w h hw
    change D.point w ∈ Set.range (selectedArc D rank h) at hw
    by_contra hw'
    have hu : w ≠ u := fun he => hw' (Or.inl he)
    have hv : w ≠ v := fun he => hw' (Or.inr he)
    by_cases huv : rank u < rank v
    · exact D.avoids_vertex h hu hv (by simpa [selectedArc, huv] using hw)
    · exact D.avoids_vertex h.symm hv hu (by simpa [selectedArc, huv] using hw)
  intersection := by
    intro u v x y h k hne z hz
    change z ∈ Set.range (selectedArc D rank h) ∩ Set.range (selectedArc D rank k) at hz
    change z ∈ {D.point u, D.point v} ∩ {D.point x, D.point y}
    have witness : ∃ w, (w = u ∨ w = v) ∧ (w = x ∨ w = y) ∧ z = D.point w := by
      by_cases huv : rank u < rank v
      · by_cases hxy : rank x < rank y
        · exact D.intersection h k hne
            (by simpa [selectedArc, huv] using hz.1)
            (by simpa [selectedArc, hxy] using hz.2)
        · obtain ⟨w, hwuv, hwyx, hwz⟩ := D.intersection h k.symm
            (fun e => hne (sameEdge_swap_second.mp e))
            (by simpa [selectedArc, huv] using hz.1)
            (by simpa [selectedArc, hxy] using hz.2)
          exact ⟨w, hwuv, hwyx.symm, hwz⟩
      · by_cases hxy : rank x < rank y
        · obtain ⟨w, hwvu, hwxy, hwz⟩ := D.intersection h.symm k
            (fun e => hne (sameEdge_swap_first.mp e))
            (by simpa [selectedArc, huv] using hz.1)
            (by simpa [selectedArc, hxy] using hz.2)
          exact ⟨w, hwvu.symm, hwxy, hwz⟩
        · obtain ⟨w, hwvu, hwyx, hwz⟩ := D.intersection h.symm k.symm
            (fun e => hne (sameEdge_swap_first.mp (sameEdge_swap_second.mp e)))
            (by simpa [selectedArc, huv] using hz.1)
            (by simpa [selectedArc, hxy] using hz.2)
          exact ⟨w, hwvu.symm, hwyx.symm, hwz⟩
    obtain ⟨w, hwuv, hwxy, rfl⟩ := witness
    constructor
    · rcases hwuv with rfl | rfl <;> simp
    · rcases hwxy with rfl | rfl <;> simp

/-- Forgetting parameterization coherence produces an independent drawing. -/
def ofBaseline (D : FourColorStudy.PlaneDrawing G) : Drawing G where
  point := D.vertex
  point_injective := D.vertex.injective
  edge h := D.arc h
  edge_injective h := D.arc_injective h
  avoids_vertex h hu hv hz := (D.vertex_on_arc h hz).elim hu hv
  intersection := by
    intro u v x y h k hne z hz₁ hz₂
    obtain ⟨ha, hb⟩ := D.intersection h k hne ⟨hz₁, hz₂⟩
    have hza : z = D.vertex u ∨ z = D.vertex v := by
      simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using ha
    have hzb : z = D.vertex x ∨ z = D.vertex y := by
      simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using hb
    rcases hza with hzu | hzv
    · refine ⟨u, Or.inl rfl, ?_, hzu⟩
      rcases hzb with hzx | hzy
      · exact Or.inl (D.vertex.injective (hzu.symm.trans hzx))
      · exact Or.inr (D.vertex.injective (hzu.symm.trans hzy))
    · refine ⟨v, Or.inr rfl, ?_, hzv⟩
      rcases hzb with hzx | hzy
      · exact Or.inl (D.vertex.injective (hzv.symm.trans hzx))
      · exact Or.inr (D.vertex.injective (hzv.symm.trans hzy))

/-- Existence of either kind of drawing is equivalent for all finite vertices. -/
theorem planar_iff_baseline [Finite V] (G : SimpleGraph V) :
    IsPlanar G ↔ FourColorStudy.IsPlaneEmbeddable G := by
  constructor
  · rintro ⟨D⟩
    obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin V
    exact ⟨D.toBaseline e.toEmbedding⟩
  · rintro ⟨D⟩
    exact ⟨ofBaseline D⟩

/-- The library coloring predicate and the original pointwise specification
give equivalent global four-color statements under the verified geometry. -/
theorem fourColor_iff_baseline :
    FourColorStatement.{u} ↔ FourColorStudy.GraphFourColorStatement.{u} := by
  constructor
  · intro h V _ G hp
    exact (FourColorStudy.colorable_four_iff G).mp (h G ((planar_iff_baseline G).mpr hp))
  · intro h V _ G hp
    exact (FourColorStudy.colorable_four_iff G).mpr (h G ((planar_iff_baseline G).mp hp))

/-- The original bridge entails the independent statement without importing
the final map result or the reducibility certificate aggregation. -/
theorem fourColor_of_map (h : FourColorStudy.MapFourColorStatement) :
    FourColorStatement.{u} :=
  fourColor_iff_baseline.mpr (FourColorStudy.graphFourColorStatement_of_mapFourColor h)

end FourColorAudit
