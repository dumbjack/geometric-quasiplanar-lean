module

public import Theorem12SimpleGraph
public import Mathlib.Analysis.Convex.Segment
public import Mathlib.Analysis.InnerProductSpace.PiL2

@[expose] public section

/-!
# Mathlib-Native Statement Bridge for Theorem 1.2 (arXiv:2611.21416v3/v4)

This module restates Theorem 1.2 using standard Mathlib geometric primitives:
- `EuclideanSpace ℝ (Fin 2)` for the Euclidean plane `ℝ²`
- `segment ℝ` for closed straight-line segments
- `openSegment ℝ` for open straight-line segments (interior crossing)
- `SimpleGraph V` and `G.edgeFinset` / `G.edgeSet.ncard`

It proves exact equivalence with `PSS.Final.theorem_1_2_simpleGraph` without adding any
general-position assumption, and also proves that under `hno_vertex_on_edge`, open-segment
intersection of distinct edges automatically implies endpoint disjointness.
-/

namespace Round21Bridges

open PSS.Final PSS.RealGeom

/-- Project a point of `EuclideanSpace ℝ (Fin 2)` to `ℝ × ℝ`. -/
def toProd2 (x : EuclideanSpace ℝ (Fin 2)) : ℝ × ℝ := (x 0, x 1)

/-- Open-segment crossing on unordered edges using Mathlib's `openSegment ℝ`. -/
def MathlibEdgesCross {V : Type*} (p : V → EuclideanSpace ℝ (Fin 2)) (e₁ e₂ : Sym2 V) : Prop :=
  ∃ a b c d : V, e₁ = s(a, b) ∧ e₂ = s(c, d) ∧
    (openSegment ℝ (p a) (p b) ∩ openSegment ℝ (p c) (p d)).Nonempty

/-- Disjoint-endpoint open-segment crossing using Mathlib's `openSegment ℝ`. -/
def MathlibProperEdgesCross {V : Type*} (p : V → EuclideanSpace ℝ (Fin 2)) (e₁ e₂ : Sym2 V) : Prop :=
  ∃ a b c d : V, e₁ = s(a, b) ∧ e₂ = s(c, d) ∧
    a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧
    (openSegment ℝ (p a) (p b) ∩ openSegment ℝ (p c) (p d)).Nonempty

theorem mem_segment_iff_onClosedSegment (x y z : EuclideanSpace ℝ (Fin 2)) :
    z ∈ segment ℝ x y ↔
      OnClosedSegment (ofProd (toProd2 x)) (ofProd (toProd2 y)) (ofProd (toProd2 z)) := by
  rw [segment_eq_image]
  constructor
  · rintro ⟨t, ⟨ht0, ht1⟩, htz⟩
    refine ⟨t, ht0, ht1, ?_, ?_⟩
    · have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 0) htz
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at h0
      simp only [ofProd, toProd2]
      linarith
    · have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 1) htz
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at h1
      simp only [ofProd, toProd2]
      linarith
  · rintro ⟨t, ht0, ht1, hx, hy⟩
    refine ⟨t, ⟨ht0, ht1⟩, ?_⟩
    ext i
    fin_cases i
    · change (1 - t) * x 0 + t * y 0 = z 0
      simp only [ofProd, toProd2] at hx
      linarith
    · change (1 - t) * x 1 + t * y 1 = z 1
      simp only [ofProd, toProd2] at hy
      linarith

theorem openSegment_inter_iff_openSegmentCross (a b c d : EuclideanSpace ℝ (Fin 2)) :
    (openSegment ℝ a b ∩ openSegment ℝ c d).Nonempty ↔
      OpenSegmentCross (ofProd (toProd2 a)) (ofProd (toProd2 b))
        (ofProd (toProd2 c)) (ofProd (toProd2 d)) := by
  rw [openSegment_eq_image, openSegment_eq_image]
  constructor
  · rintro ⟨z, ⟨t, ⟨ht0, ht1⟩, htz⟩, ⟨s, ⟨hs0, hs1⟩, hsz⟩⟩
    refine ⟨t, s, ht0, ht1, hs0, hs1, ?_, ?_⟩
    · have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 0) (htz.trans hsz.symm)
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at h0
      simp only [ofProd, toProd2]
      linarith
    · have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 1) (htz.trans hsz.symm)
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at h1
      simp only [ofProd, toProd2]
      linarith
  · rintro ⟨t, s, ht0, ht1, hs0, hs1, hx, hy⟩
    refine ⟨(1 - t) • a + t • b, ⟨t, ⟨ht0, ht1⟩, rfl⟩, ⟨s, ⟨hs0, hs1⟩, ?_⟩⟩
    ext i
    fin_cases i
    · change (1 - s) * c 0 + s * d 0 = (1 - t) * a 0 + t * b 0
      simp only [ofProd, toProd2] at hx
      linarith
    · change (1 - s) * c 1 + s * d 1 = (1 - t) * a 1 + t * b 1
      simp only [ofProd, toProd2] at hy
      linarith

theorem mathlibEdgesCross_iff_sym2Cross {V : Type*} (p : V → EuclideanSpace ℝ (Fin 2))
    (e₁ e₂ : Sym2 V) :
    MathlibEdgesCross p e₁ e₂ ↔ Sym2Cross (fun v => toProd2 (p v)) e₁ e₂ := by
  constructor
  · rintro ⟨a, b, c, d, h1, h2, hcross⟩
    exact ⟨a, b, c, d, h1, h2, (openSegment_inter_iff_openSegmentCross _ _ _ _).mp hcross⟩
  · rintro ⟨a, b, c, d, h1, h2, hcross⟩
    exact ⟨a, b, c, d, h1, h2, (openSegment_inter_iff_openSegmentCross _ _ _ _).mpr hcross⟩

/-- If two distinct edges share an endpoint `u`, their open segments cannot intersect
without violating `hno_vertex_on_edge`. -/
private lemma not_openSegment_inter_shared_endpoint {V : Type*}
    (G : SimpleGraph V) (p : V → EuclideanSpace ℝ (Fin 2))
    (hno_vertex_on_edge : ∀ u v w : V, G.Adj u v → w ≠ u → w ≠ v →
      p w ∉ segment ℝ (p u) (p v))
    {u v w : V} (huv : G.Adj u v) (huw : G.Adj u w) (hvw : v ≠ w) :
    ¬ (openSegment ℝ (p u) (p v) ∩ openSegment ℝ (p u) (p w)).Nonempty := by
  rintro ⟨z, hz1, hz2⟩
  rw [openSegment_eq_image] at hz1 hz2
  rcases hz1 with ⟨t, ⟨ht0, ht1⟩, htz⟩
  rcases hz2 with ⟨s, ⟨hs0, hs1⟩, hsz⟩
  have heq : (1 - t) • p u + t • p v = (1 - s) • p u + s • p w := htz.trans hsz.symm
  have hvu : v ≠ u := huv.ne.symm
  have hwu : w ≠ u := huw.ne.symm
  rcases le_total t s with hts | hst
  · -- `p w ∈ segment ℝ (p u) (p v)` with parameter `t / s ∈ [0, 1]`
    have hmem : p w ∈ segment ℝ (p u) (p v) := by
      rw [segment_eq_image]
      refine ⟨t / s, ⟨div_nonneg ht0.le hs0.le, (div_le_one hs0).mpr hts⟩, ?_⟩
      ext i
      have hi := congrArg (fun x : EuclideanSpace ℝ (Fin 2) => x i) heq
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hi ⊢
      have hsne : s ≠ 0 := hs0.ne'
      field_simp [hsne]
      linarith
    exact hno_vertex_on_edge u v w huv hwu hvw.symm hmem
  · -- `p v ∈ segment ℝ (p u) (p w)` with parameter `s / t ∈ [0, 1]`
    have hmem : p v ∈ segment ℝ (p u) (p w) := by
      rw [segment_eq_image]
      refine ⟨s / t, ⟨div_nonneg hs0.le ht0.le, (div_le_one ht0).mpr hst⟩, ?_⟩
      ext i
      have hi := congrArg (fun x : EuclideanSpace ℝ (Fin 2) => x i) heq
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hi ⊢
      have htne : t ≠ 0 := ht0.ne'
      field_simp [htne]
      linarith
    exact hno_vertex_on_edge u w v huw hvu hvw hmem

/-- For distinct edges of `G`, open-segment intersection implies endpoint disjointness. -/
theorem mathlibEdgesCross_iff_proper {V : Type*}
    (G : SimpleGraph V) (p : V → EuclideanSpace ℝ (Fin 2))
    (hno_vertex_on_edge : ∀ u v w : V, G.Adj u v → w ≠ u → w ≠ v →
      p w ∉ segment ℝ (p u) (p v))
    {e₁ e₂ : Sym2 V} (he₁ : e₁ ∈ G.edgeSet) (he₂ : e₂ ∈ G.edgeSet) (hne : e₁ ≠ e₂) :
    MathlibEdgesCross p e₁ e₂ ↔ MathlibProperEdgesCross p e₁ e₂ := by
  constructor
  · rintro ⟨a, b, c, d, rfl, rfl, hcross⟩
    have hab : G.Adj a b := he₁
    have hcd : G.Adj c d := he₂
    have hac : a ≠ c := by
      rintro rfl
      have hbd : b ≠ d := fun h => hne (by rw [h])
      exact not_openSegment_inter_shared_endpoint G p hno_vertex_on_edge hab hcd hbd hcross
    have had : a ≠ d := by
      rintro rfl
      have hbc : b ≠ c := fun h => hne (by rw [h, Sym2.eq_swap])
      rw [openSegment_symm ℝ (p c) (p a)] at hcross
      exact not_openSegment_inter_shared_endpoint G p hno_vertex_on_edge hab hcd.symm hbc hcross
    have hbc : b ≠ c := by
      rintro rfl
      have had' : a ≠ d := fun h => hne (by rw [h, Sym2.eq_swap])
      rw [openSegment_symm ℝ (p a) (p b)] at hcross
      exact not_openSegment_inter_shared_endpoint G p hno_vertex_on_edge hab.symm hcd had' hcross
    have hbd : b ≠ d := by
      rintro rfl
      have hac' : a ≠ c := fun h => hne (by rw [h])
      rw [openSegment_symm ℝ (p a) (p b), openSegment_symm ℝ (p c) (p b)] at hcross
      exact not_openSegment_inter_shared_endpoint G p hno_vertex_on_edge hab.symm hcd.symm hac' hcross
    exact ⟨a, b, c, d, rfl, rfl, hac, had, hbc, hbd, hcross⟩
  · rintro ⟨a, b, c, d, h1, h2, _, _, _, _, hcross⟩
    exact ⟨a, b, c, d, h1, h2, hcross⟩

/-- **Theorem 1.2 (Mathlib-native geometric interface, no general-position assumption)**:
Every straight-line drawing of a finite simple graph `G` in `EuclideanSpace ℝ (Fin 2)` such
that no edge contains a non-endpoint vertex in its closed `segment ℝ`, and no `k` edges
mutually cross in their `openSegment ℝ` interiors (with disjoint endpoints), satisfies
`G.edgeFinset.card ≤ 8 * k * Fintype.card V`. -/
theorem mathlib_theorem_1_2 {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ)
    (p : V → EuclideanSpace ℝ (Fin 2))
    (_hinj : Function.Injective p)
    (hno_vertex_on_edge : ∀ u v w : V, G.Adj u v → w ≠ u → w ≠ v →
      p w ∉ segment ℝ (p u) (p v))
    (hno_k : ¬ ∃ s : Finset (Sym2 V), s ⊆ G.edgeFinset ∧
      s.card = k ∧ (s : Set (Sym2 V)).Pairwise (MathlibProperEdgesCross p)) :
    G.edgeFinset.card ≤ 8 * k * Fintype.card V := by
  apply theorem_1_2_simpleGraph G k (fun v => toProd2 (p v))
  · intro u v w huv hwu hwv hseg
    exact hno_vertex_on_edge u v w huv hwu hwv
      ((mem_segment_iff_onClosedSegment (p u) (p v) (p w)).mpr hseg)
  · intro s hs hp
    by_contra! h
    obtain ⟨t, hts, htc⟩ := Finset.exists_subset_card_eq h
    apply hno_k
    refine ⟨t, ?_, htc, ?_⟩
    · intro e he
      exact hs e (hts he)
    · intro a ha b hb hab
      have haE : a ∈ G.edgeSet := G.mem_edgeFinset.mp (hs a (hts ha))
      have hbE : b ∈ G.edgeSet := G.mem_edgeFinset.mp (hs b (hts hb))
      have hcross : MathlibEdgesCross p a b :=
        (mathlibEdgesCross_iff_sym2Cross p a b).mpr (hp (hts ha) (hts hb) hab)
      exact (mathlibEdgesCross_iff_proper G p hno_vertex_on_edge haE hbE hab).mp hcross

#print axioms mathlib_theorem_1_2

end Round21Bridges
