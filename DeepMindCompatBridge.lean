module

public import MathlibStatement
public import Mathlib.Data.Set.Card
public import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Basic

@[expose] public section

/-!
# External Definition Compatibility Bridge (Google DeepMind `formal-papers`)

This module mirrors the exact geometric graph definitions used in Google DeepMind's
`formal-papers` repository (commit `7308d778fb017668cbed66cd6ebb2cd693f6d181`,
`PaperLib/Combinatorics/PlanarIncidence/QuasiPlanarDischarging.lean`,
`QuasiPlanarArrangement.lean`, and `GeometricCrossingPillars.lean`, which import
`GeometricDrawing.lean`):

- `DMIsGeneralPositionDrawing`: injective vertex placement `ν : V → EuclideanSpace ℝ (Fin 2)`
  such that for every edge `G.Adj u v` and every `w ≠ u, v`,
  `ν w ∉ affineSpan ℝ ({ν u, ν v} : Set (EuclideanSpace ℝ (Fin 2)))`.
- `DMEdgesCross`: two distinct edges `e₁, e₂ ∈ G.edgeSet` whose open segments
  `openSegment ℝ (ν u₁) (ν v₁)` and `openSegment ℝ (ν u₂) (ν v₂)` intersect.

## Logical Direction & Scope Note

Because DeepMind's `IsGeneralPositionDrawing` forbids any third vertex on the *entire affine line*
spanned by an edge (general position), it is strictly stronger than our non-degeneracy assumption
(`ν w ∉ segment ℝ (ν u) (ν v)`). Accordingly, this bridge proves the implication:

  DeepMind general-position drawing + no `k` pairwise `DMEdgesCross` edges
    ⟹ `G.edgeSet.ncard ≤ 8 * k * Fintype.card V`

This serves as an external compatibility adapter without weakening `PSS.Final.theorem_1_2_simpleGraph`
or `Round21Bridges.mathlib_theorem_1_2`, which hold without any general-position assumption.
-/

namespace Round21Bridges.DeepMindCompat

open scoped Affine
open PSS.Final Round21Bridges

/-- Mirror of DeepMind's `SimpleGraph.IsGeneralPositionDrawing` from
`PaperLib.Combinatorics.PlanarIncidence.GeometricDrawing`. -/
structure DMIsGeneralPositionDrawing {V : Type*} (G : SimpleGraph V)
    (ν : V → EuclideanSpace ℝ (Fin 2)) : Prop where
  injective_vertex : Function.Injective ν
  notMem_affineSpan : ∀ {u v w : V}, G.Adj u v → w ≠ u → w ≠ v →
    ν w ∉ affineSpan ℝ ({ν u, ν v} : Set (EuclideanSpace ℝ (Fin 2)))

/-- Mirror of DeepMind's `SimpleGraph.EdgesCross` from
`PaperLib.Combinatorics.PlanarIncidence.GeometricDrawing`. -/
def DMEdgesCross {V : Type*} (G : SimpleGraph V)
    (ν : V → EuclideanSpace ℝ (Fin 2)) (e₁ e₂ : Sym2 V) : Prop :=
  e₁ ∈ G.edgeSet ∧ e₂ ∈ G.edgeSet ∧ e₁ ≠ e₂ ∧
    ∃ u₁ v₁ u₂ v₂ : V, e₁ = s(u₁, v₁) ∧ e₂ = s(u₂, v₂) ∧
      (openSegment ℝ (ν u₁) (ν v₁) ∩ openSegment ℝ (ν u₂) (ν v₂)).Nonempty

/-- DeepMind's general-position condition implies our non-degeneracy condition
(no non-endpoint vertex lies on the closed segment of an edge). -/
theorem dmGeneralPosition_implies_notMem_segment {V : Type*} {G : SimpleGraph V}
    {ν : V → EuclideanSpace ℝ (Fin 2)} (hD : DMIsGeneralPositionDrawing G ν)
    {u v w : V} (huv : G.Adj u v) (hwu : w ≠ u) (hwv : w ≠ v) :
    ν w ∉ segment ℝ (ν u) (ν v) := by
  intro hseg
  rcases hseg with ⟨a, b, _, _, hab, hcomb⟩
  have hmem : ν w ∈ affineSpan ℝ ({ν u, ν v} : Set (EuclideanSpace ℝ (Fin 2))) := by
    rw [mem_affineSpan_pair_iff_exists_lineMap_eq]
    refine ⟨b, ?_⟩
    rw [AffineMap.lineMap_apply_module, show (1 - b : ℝ) = a by linarith]
    exact hcomb
  exact hD.notMem_affineSpan huv hwu hwv hmem

/-- On distinct edges of `G`, DeepMind's `DMEdgesCross` is strictly equivalent to
`MathlibEdgesCross` (and hence to `PSS.Final.Sym2Cross`). -/
theorem dmEdgesCross_iff_mathlibEdgesCross {V : Type*} {G : SimpleGraph V}
    {ν : V → EuclideanSpace ℝ (Fin 2)} {e₁ e₂ : Sym2 V}
    (he₁ : e₁ ∈ G.edgeSet) (he₂ : e₂ ∈ G.edgeSet) (hne : e₁ ≠ e₂) :
    DMEdgesCross G ν e₁ e₂ ↔ MathlibEdgesCross ν e₁ e₂ := by
  constructor
  · rintro ⟨_, _, _, u₁, v₁, u₂, v₂, h1, h2, hint⟩
    exact ⟨u₁, v₁, u₂, v₂, h1, h2, hint⟩
  · rintro ⟨u₁, v₁, u₂, v₂, h1, h2, hint⟩
    exact ⟨he₁, he₂, hne, u₁, v₁, u₂, v₂, h1, h2, hint⟩

/-- **Arbitrary-`k` Theorem 1.2 stated directly in DeepMind's geometric graph interface**:
Any finite simple graph with a DeepMind general-position drawing and no `k` pairwise
`DMEdgesCross` edges satisfies `G.edgeSet.ncard ≤ 8 * k * Fintype.card V`. -/
theorem ncard_edgeSet_le_eight_mul_k_mul_card_of_no_k_dmEdgesCross
    {V : Type*} [Fintype V] (G : SimpleGraph V) (k : ℕ)
    (ν : V → EuclideanSpace ℝ (Fin 2))
    (hD : DMIsGeneralPositionDrawing G ν)
    (hno_k : ¬ ∃ s : Finset (Sym2 V), (∀ e ∈ s, e ∈ G.edgeSet) ∧
      s.card = k ∧ (s : Set (Sym2 V)).Pairwise (DMEdgesCross G ν)) :
    G.edgeSet.ncard ≤ 8 * k * Fintype.card V := by
  classical
  rw [← G.coe_edgeFinset, Set.ncard_coe_finset]
  apply mathlib_theorem_1_2 G k ν hD.injective_vertex
  · intro u v w huv hwu hwv
    exact dmGeneralPosition_implies_notMem_segment hD huv hwu hwv
  · rintro ⟨s, hs_sub, hs_card, hs_pw⟩
    apply hno_k
    refine ⟨s, fun e he => G.mem_edgeFinset.mp (hs_sub he), hs_card, ?_⟩
    intro e₁ he₁ e₂ he₂ hne
    have h1E : e₁ ∈ G.edgeSet := G.mem_edgeFinset.mp (hs_sub he₁)
    have h2E : e₂ ∈ G.edgeSet := G.mem_edgeFinset.mp (hs_sub he₂)
    have hprop := hs_pw he₁ he₂ hne
    have hcross : MathlibEdgesCross ν e₁ e₂ :=
      (mathlibEdgesCross_iff_proper G ν
        (fun u v w huv hwu hwv => dmGeneralPosition_implies_notMem_segment hD huv hwu hwv)
        h1E h2E hne).mpr hprop
    exact (dmEdgesCross_iff_mathlibEdgesCross h1E h2E hne).mpr hcross

/-- Direct `k = 3` specialization matching the exact hypothesis signature of DeepMind's
`SimpleGraph.ncard_edgeSet_le_ten_mul_card_of_no_three_edgesCross` (yielding `24 * |V|` from our
general `8 * k * |V|` theorem). -/
theorem ncard_edgeSet_le_twenty_four_mul_card_of_no_three_dmEdgesCross
    {V : Type*} [Fintype V] (G : SimpleGraph V)
    (ν : V → EuclideanSpace ℝ (Fin 2))
    (hD : DMIsGeneralPositionDrawing G ν)
    (hno3 : ¬ ∃ e₁ e₂ e₃ : Sym2 V,
      DMEdgesCross G ν e₁ e₂ ∧ DMEdgesCross G ν e₁ e₃ ∧ DMEdgesCross G ν e₂ e₃) :
    G.edgeSet.ncard ≤ 24 * Fintype.card V := by
  classical
  have h := ncard_edgeSet_le_eight_mul_k_mul_card_of_no_k_dmEdgesCross G 3 ν hD ?_
  · simpa [Nat.mul_assoc] using h
  · rintro ⟨s, _, hs_card, hs_pw⟩
    rw [Finset.card_eq_three] at hs_card
    rcases hs_card with ⟨e₁, e₂, e₃, h12, h13, h23, rfl⟩
    have hm1 : e₁ ∈ ({e₁, e₂, e₃} : Finset (Sym2 V)) := by simp
    have hm2 : e₂ ∈ ({e₁, e₂, e₃} : Finset (Sym2 V)) := by simp
    have hm3 : e₃ ∈ ({e₁, e₂, e₃} : Finset (Sym2 V)) := by simp
    exact hno3 ⟨e₁, e₂, e₃, hs_pw hm1 hm2 h12, hs_pw hm1 hm3 h13, hs_pw hm2 hm3 h23⟩

#print axioms ncard_edgeSet_le_eight_mul_k_mul_card_of_no_k_dmEdgesCross
#print axioms ncard_edgeSet_le_twenty_four_mul_card_of_no_three_dmEdgesCross

end Round21Bridges.DeepMindCompat
