import FourColorStudy.GraphVoronoi
import Mathlib.Tactic.NormNum

/-!
# Sites from a plane drawing

The site of a vertex consists of the vertex and the first closed half of every
incident arc directed away from it. The corresponding core omits the midpoints.
-/

namespace FourColorStudy

open Set unitInterval

universe u

namespace PlaneDrawing

noncomputable section

variable {V : Type u} {G : SimpleGraph V} (D : PlaneDrawing G)

private def half : I := ⟨1 / 2, by constructor <;> norm_num⟩

private theorem zero_lt_half : (0 : I) < half := by
  change (0 : ℝ) < 1 / 2
  norm_num

private theorem half_lt_one : half < (1 : I) := by
  change (1 : ℝ) / 2 < 1
  norm_num

private theorem symm_half : σ half = half := by
  apply Subtype.ext
  change 1 - (1 / 2 : ℝ) = 1 / 2
  norm_num

private def star (T : Set I) (v : V) : Set (ℝ × ℝ) :=
  {D.vertex v} ∪ ⋃ w : {w // G.Adj v w}, D.arc w.property '' T

private theorem mem_star {T : Set I} {v : V} {p : ℝ × ℝ} :
    p ∈ D.star T v ↔ p = D.vertex v ∨
      ∃ (w : V) (h : G.Adj v w) (t : I), t ∈ T ∧ D.arc h t = p := by
  simp only [star, mem_union, mem_singleton_iff, mem_iUnion, mem_image, Subtype.exists]

private theorem core_preconnected (v : V) : IsPreconnected (D.star (Iio half) v) := by
  apply isPreconnected_of_forall (D.vertex v)
  intro p hp
  rcases D.mem_star.mp hp with rfl | ⟨w, h, t, ht, heq⟩
  · refine ⟨{D.vertex v}, subset_union_left, rfl, rfl, isPreconnected_singleton⟩
  · refine ⟨D.arc h '' Iio half, ?_, ⟨0, zero_lt_half, (D.arc h).source⟩,
      ⟨t, ht, heq⟩, isPreconnected_Iio.image _ (D.arc h).continuous.continuousOn⟩
    intro q hq
    exact Or.inr (mem_iUnion.mpr ⟨⟨w, h⟩, hq⟩)

private theorem arc_eq_start_of_vertex {v w z : V} (h : G.Adj v w) {t : I}
    (ht : t ≤ half) (hz : D.arc h t = D.vertex z) : z = v := by
  rcases D.vertex_on_arc h ⟨t, hz⟩ with hzv | hzw
  · exact hzv
  · subst z
    have ht1 := D.arc_injective h (hz.trans (D.arc h).target.symm)
    exact False.elim ((ht.trans_lt half_lt_one).ne ht1)

private theorem vertex_not_in_other_site {v w : V} (hvw : v ≠ w) :
    D.vertex v ∉ D.star (Iic half) w := by
  intro hm
  rcases D.mem_star.mp hm with heq | ⟨z, h, t, ht, heq⟩
  · exact hvw (D.vertex.injective heq)
  · exact hvw (D.arc_eq_start_of_vertex h ht heq)

private theorem core_avoids_other_site {v w : V} (hvw : v ≠ w) :
    Disjoint (D.star (Iio half) v) (D.star (Iic half) w) := by
  apply disjoint_left.mpr
  intro p hp hq
  rcases D.mem_star.mp hp with rfl | ⟨a, h, t, ht, htp⟩
  · exact D.vertex_not_in_other_site hvw hq
  rcases D.mem_star.mp hq with heq | ⟨b, k, s, hs, hsp⟩
  · exact hvw ((D.arc_eq_start_of_vertex h (le_of_lt ht) (htp.trans heq)).symm)
  by_cases rev : v = b ∧ a = w
  · obtain ⟨rfl, rfl⟩ := rev
    rw [D.reverse_arc h] at hsp
    have hts : t = σ s := D.arc_injective h (htp.trans hsp.symm)
    have hslow : half ≤ σ s := by
      rw [← symm_half]
      exact unitInterval.symm_le_symm.mpr hs
    exact (not_lt_of_ge hslow) (hts ▸ ht)
  · have hd := D.intersection h k (fun hsame => hsame.elim (fun h' => hvw h'.1) rev)
      ⟨⟨t, htp⟩, ⟨s, hsp⟩⟩
    have eqv : p = D.vertex v := by
      rcases mem_insert_iff.mp hd.1 with heq | heq
      · exact heq
      · have h' := D.arc_eq_start_of_vertex h (le_of_lt ht)
          (htp.trans (mem_singleton_iff.mp heq))
        exact False.elim (h.ne h'.symm)
    have eqw : p = D.vertex w := by
      rcases mem_insert_iff.mp hd.2 with heq | heq
      · exact heq
      · have h' := D.arc_eq_start_of_vertex k hs (hsp.trans (mem_singleton_iff.mp heq))
        exact False.elim (k.ne h'.symm)
    exact hvw (D.vertex.injective (eqv.symm.trans eqw))

private theorem midpoint_mem_closure {v w : V} (h : G.Adj v w) :
    D.arc h half ∈ closure (D.star (Iio half) v) := by
  apply closure_mono (show D.arc h '' Iio half ⊆ D.star (Iio half) v from
    fun p hp => Or.inr (mem_iUnion.mpr ⟨⟨w, h⟩, hp⟩))
  apply image_closure_subset_closure_image (D.arc h).continuous
  refine ⟨half, ?_, rfl⟩
  rw [closure_Iio' (a := half) ⟨(0 : I), zero_lt_half⟩]
  exact mem_Iic.mpr (le_refl half)

private theorem midpoint_not_in_other_site {v w z : V} (h : G.Adj v w)
    (hzv : z ≠ v) (hzw : z ≠ w) : D.arc h half ∉ D.star (Iic half) z := by
  intro hm
  rcases D.mem_star.mp hm with heq | ⟨a, k, s, _, hsp⟩
  · exact hzv (D.arc_eq_start_of_vertex h le_rfl heq)
  · have hne : ¬ ((v = z ∧ w = a) ∨ (v = a ∧ w = z)) :=
      fun heq => heq.elim (fun h' => hzv h'.1.symm) (fun h' => hzw h'.2.symm)
    have hd := D.intersection h k hne ⟨⟨half, rfl⟩, ⟨s, hsp⟩⟩
    rcases mem_insert_iff.mp hd.1 with heq | heq
    · exact (ne_of_gt zero_lt_half)
        (D.arc_injective h (heq.trans (D.arc h).source.symm))
    · exact h.ne (D.arc_eq_start_of_vertex h le_rfl (mem_singleton_iff.mp heq)).symm

/-- Every plane drawing of a finite graph supplies closed sites with connected
private cores and the contact points required by the region construction. -/
def toClosedSiteModel [Finite V] : ClosedSiteModel G where
  vertex := D.vertex
  site := D.star (Iic half)
  core := D.star (Iio half)
  site_closed v := by
    have hcompact : IsCompact (Iic half) := by
      rw [← Icc_bot]
      exact isCompact_Icc
    exact isClosed_singleton.union (isClosed_iUnion_of_finite fun w =>
      (hcompact.image (D.arc w.property).continuous).isClosed)
  core_preconnected := D.core_preconnected
  vertex_mem_core _ := Or.inl rfl
  core_subset_site v := by
    intro p hp
    rcases D.mem_star.mp hp with heq | ⟨w, h, t, ht, heq⟩
    · exact D.mem_star.mpr (Or.inl heq)
    · exact D.mem_star.mpr (Or.inr ⟨w, h, t, mem_Iic.mpr (le_of_lt (mem_Iio.mp ht)), heq⟩)
  core_avoids_site := D.core_avoids_other_site
  edge_contact := by
    intro v w h
    refine ⟨D.arc h half, D.midpoint_mem_closure h, ?_,
      fun z hzv hzw => D.midpoint_not_in_other_site h hzv hzw⟩
    have hw := D.midpoint_mem_closure h.symm
    rw [D.reverse_arc h] at hw
    change D.arc h (σ half) ∈ closure (D.star (Iio half) w) at hw
    simpa only [symm_half] using hw

end

end PlaneDrawing

/-- The geometric construction used for the transfer to the map theorem. -/
theorem IsPlaneEmbeddable.nonempty_region_model {V : Type u} [Finite V] {G : SimpleGraph V}
    (h : IsPlaneEmbeddable G) : Nonempty (PlaneRegionModel G) := by
  obtain ⟨D⟩ := h
  exact ⟨D.toClosedSiteModel.toPlaneRegionModel⟩

end FourColorStudy
