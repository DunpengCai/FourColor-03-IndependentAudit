import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
import Mathlib.Topology.Path

/-!
# Topological graph target

This module specifies the vertex-colouring goal independently of the real-plane map proof.
It also proves the reduction from general graphs to their connected components.
-/

namespace FourColorStudy

universe u v

/-- A drawing by simple arcs in the real plane with its product topology. An arc is
specified for each orientation of an edge, with reverse parametrization in the opposite direction.
The image of an edge meets the vertex set only at its endpoints, and distinct edges can
meet only at common endpoints. -/
structure PlaneDrawing {V : Type u} (G : SimpleGraph V) where
  vertex : V ↪ (ℝ × ℝ)
  arc : ∀ {u v}, G.Adj u v → Path (vertex u) (vertex v)
  arc_injective : ∀ {u v} (h : G.Adj u v), Function.Injective (arc h)
  reverse_arc : ∀ {u v} (h : G.Adj u v), arc h.symm = (arc h).symm
  vertex_on_arc : ∀ {u v w} (h : G.Adj u v),
    vertex w ∈ Set.range (arc h) → w = u ∨ w = v
  intersection : ∀ {u v x y} (h : G.Adj u v) (k : G.Adj x y),
    ¬ ((u = x ∧ v = y) ∨ (u = y ∧ v = x)) →
      Set.range (arc h) ∩ Set.range (arc k) ⊆ {vertex u, vertex v} ∩ {vertex x, vertex y}

/-- Geometric planarity is existence of a plane drawing. -/
def IsPlaneEmbeddable {V : Type u} (G : SimpleGraph V) : Prop :=
  Nonempty (PlaneDrawing G)

/-- The finite graph version specified for this project. -/
def GraphFourColorStatement : Prop :=
  ∀ {V : Type u} [Finite V] (G : SimpleGraph V), IsPlaneEmbeddable G →
    ∃ c : V → Fin 4, ∀ ⦃u v⦄, G.Adj u v → c u ≠ c v

/-- Restrict a drawing along an injective adjacency-preserving map. -/
def PlaneDrawing.comap {V : Type u} {W : Type v} {G : SimpleGraph V} {H : SimpleGraph W}
    (D : PlaneDrawing H) (f : G →g H) (hf : Function.Injective f) : PlaneDrawing G where
  vertex := (⟨f, hf⟩ : V ↪ W).trans D.vertex
  arc h := D.arc (f.map_adj h)
  arc_injective h := D.arc_injective (f.map_adj h)
  reverse_arc h := D.reverse_arc (f.map_adj h)
  vertex_on_arc h hw := by
    rcases D.vertex_on_arc (f.map_adj h) hw with heq | heq
    · exact Or.inl (hf heq)
    · exact Or.inr (hf heq)
  intersection h k hne := by
    apply D.intersection (f.map_adj h) (f.map_adj k)
    rintro (⟨h₁, h₂⟩ | ⟨h₁, h₂⟩)
    · exact hne (Or.inl ⟨hf h₁, hf h₂⟩)
    · exact hne (Or.inr ⟨hf h₁, hf h₂⟩)

/-- The drawing of a graph supplies a drawing of any of its connected components. -/
theorem IsPlaneEmbeddable.connectedComponent {V : Type u} {G : SimpleGraph V}
    (h : IsPlaneEmbeddable G) (C : G.ConnectedComponent) :
    IsPlaneEmbeddable C.toSimpleGraph := by
  obtain ⟨D⟩ := h
  exact ⟨D.comap C.toSimpleGraph_hom Subtype.val_injective⟩

/-- The explicit adjacency condition and Mathlib's four-colourability agree. -/
theorem colorable_four_iff {V : Type u} (G : SimpleGraph V) :
    G.Colorable 4 ↔ ∃ c : V → Fin 4, ∀ ⦃u v⦄, G.Adj u v → c u ≠ c v := by
  constructor
  · rintro ⟨c⟩
    exact ⟨c, fun {_ _} h => c.valid h⟩
  · rintro ⟨c, hc⟩
    exact ⟨SimpleGraph.Coloring.mk c (fun h => hc h)⟩

/-- Any four-colour result covering connected finite graphs with the stated drawing
hypothesis extends to every finite graph with that hypothesis. -/
theorem graphFourColorStatement_of_connected
    (hconnected : ∀ {V : Type u} [Finite V] (G : SimpleGraph V),
      G.Connected → IsPlaneEmbeddable G → G.Colorable 4) :
    GraphFourColorStatement.{u} := by
  intro V _ G hG
  apply (colorable_four_iff G).mp
  apply SimpleGraph.colorable_iff_forall_connectedComponent.mpr
  intro C
  exact hconnected C.toSimpleGraph C.connected_toSimpleGraph (hG.connectedComponent C)

end FourColorStudy
