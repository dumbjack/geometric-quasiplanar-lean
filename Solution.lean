module

public import MathlibStatement
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Analysis.Convex.Segment
public import Mathlib.Analysis.InnerProductSpace.PiL2

@[expose] public section

/-!
# Geometric quasiplanar graph theorem
Theorem 1.2, Milojević et al., arXiv:2611.21416v4.
A finite simple graph has straight edges between injectively placed vertices
in the Euclidean plane. No edge contains a third vertex, and no family of
exactly k edges is pairwise crossing. The graph has at most 8kn edges.
No general-position condition (for instance, forbidding all collinear triples)
is imposed. Isolated vertices count toward n.
-/

namespace GeometricQuasiplanarRegistry

/-- Two unordered edges cross if their endpoints are disjoint and their
open straight segments intersect. -/
def edgesCross {V : Type*} (p : V → EuclideanSpace ℝ (Fin 2)) (e₁ e₂ : Sym2 V) : Prop :=
  ∃ a b c d : V, e₁ = s(a, b) ∧ e₂ = s(c, d) ∧
    a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧
    (openSegment ℝ (p a) (p b) ∩ openSegment ℝ (p c) (p d)).Nonempty

/-- The geometric quasiplanar graph theorem with explicit constant 8. -/
theorem theorem_1_2 {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ)
    (p : V → EuclideanSpace ℝ (Fin 2))
    (hinj : Function.Injective p)
    (hno_vertex_on_edge : ∀ u v w : V, G.Adj u v → w ≠ u → w ≠ v →
      p w ∉ segment ℝ (p u) (p v))
    (hno_k : ¬ ∃ s : Finset (Sym2 V), s ⊆ G.edgeFinset ∧
      s.card = k ∧ (s : Set (Sym2 V)).Pairwise (edgesCross p)) :
    G.edgeFinset.card ≤ 8 * k * Fintype.card V := by
  exact Round21Bridges.mathlib_theorem_1_2 G k p hinj hno_vertex_on_edge hno_k

end GeometricQuasiplanarRegistry

#print axioms GeometricQuasiplanarRegistry.theorem_1_2
