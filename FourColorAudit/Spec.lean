import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
import Mathlib.Topology.Path

/-!
# Independent geometric statement

A directed witness is chosen for each adjacency. The specification enforces the
intersection rule for distinct undirected edges, with no equality assumption on
the two parameterizations of one edge. StatementMatch constructs a coherent family.
-/

namespace FourColorAudit

universe u

abbrev Point := ℝ × ℝ

/-- The two endpoint pairs represent the same unordered edge. -/
def SameEdge {V : Type u} (u v x y : V) : Prop :=
  (u = x ∧ v = y) ∨ (u = y ∧ v = x)

/-- Plane drawing with independent choices of orientations for the edge paths. -/
structure Drawing {V : Type u} (G : SimpleGraph V) where
  point : V → Point
  point_injective : Function.Injective point
  edge : ∀ {u v}, G.Adj u v → Path (point u) (point v)
  edge_injective : ∀ {u v} (h : G.Adj u v), Function.Injective (edge h)
  avoids_vertex : ∀ {u v w} (h : G.Adj u v), w ≠ u → w ≠ v →
    point w ∉ Set.range (edge h)
  intersection : ∀ {u v x y} (h : G.Adj u v) (k : G.Adj x y),
    ¬ SameEdge u v x y → ∀ {z}, z ∈ Set.range (edge h) → z ∈ Set.range (edge k) →
      ∃ w, (w = u ∨ w = v) ∧ (w = x ∨ w = y) ∧ z = point w

/-- Existence of a drawing by simple continuous plane arcs. -/
def IsPlanar {V : Type u} (G : SimpleGraph V) : Prop := Nonempty (Drawing G)

/-- Four-colorability of every finite geometrically planar simple graph. -/
def FourColorStatement : Prop :=
  ∀ {V : Type u} [Finite V] (G : SimpleGraph V), IsPlanar G → G.Colorable 4

end FourColorAudit
