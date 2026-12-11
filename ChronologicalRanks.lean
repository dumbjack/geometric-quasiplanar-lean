module

public import AdjacentCrossings

@[expose] public section
namespace PSS.Arrangement
open PSS.Paper

def earlier {p : Nat} (A : PairedLines p) (e f : Nat × Nat) : Prop :=
  (crossingKey A e).num * (crossingKey A f).den <
    (crossingKey A f).num * (crossingKey A e).den

theorem valid_mem {p : Nat} {e : Nat × Nat} : validCrossingPair p e ↔ e ∈ crossingPairs p := by
  rcases e with ⟨i,j⟩
  rw [mem_crossingPairs]
  unfold validCrossingPair
  simp only
  omega

theorem earlier_or_eq_or_later {p : Nat} (A : PairedLines p)
    (hg : NoSimultaneousCrossings A) {e f : Nat × Nat}
    (he : validCrossingPair p e) (hf : validCrossingPair p f) :
    earlier A e f ∨ e = f ∨ earlier A f e := by
  by_cases heq : e = f
  · exact Or.inr (Or.inl heq)
  · have hn := hg e (valid_mem.mp he) f (valid_mem.mp hf) heq
    unfold earlier
    omega

theorem before_ascending {p : Nat} (A : PairedLines p)
    (hg : NoSimultaneousCrossings A) {e f : Nat × Nat}
    (he : validCrossingPair p e) (hf : validCrossingPair p f) :
    lineBeforeAt A e f.1 f.2 ↔ ¬ earlier A f e := by
  rcases earlier_or_eq_or_later A hg he hf with h | h | h
  · have hh := before_crossing_order A f hf (crossingKey A e) h
    have hn : ¬ earlier A f e := by unfold earlier at *; omega
    simp [hn,lineBeforeAt,hh]
  · subst f
    have hn : ¬ earlier A e e := by simp [earlier]
    simp [hn,crossing_before A e he]
  · have hh := after_crossing_order A f hf (crossingKey A e) h
    have hn : ¬ lineBeforeAt A e f.1 f.2 := by
      unfold lineBeforeAt
      omega
    simp [h,hn]

theorem after_ascending {p : Nat} (A : PairedLines p)
    (hg : NoSimultaneousCrossings A) {e f : Nat × Nat}
    (he : validCrossingPair p e) (hf : validCrossingPair p f) :
    lineAfterAt A e f.1 f.2 ↔ earlier A e f := by
  rcases earlier_or_eq_or_later A hg he hf with h | h | h
  · have hh := before_crossing_order A f hf (crossingKey A e) h
    simp [h,lineAfterAt,hh]
  · subst f
    have hs := A.slopes _ _ he.2.2 (by have := he.2.1; omega : e.2/2 < p)
    have hh := crossing_height_eq A e he
    have hn : ¬ lineAfterAt A e e.1 e.2 := by
      unfold lineAfterAt
      omega
    simp [hn,earlier]
  · have hh := after_crossing_order A f hf (crossingKey A e) h
    have hn : ¬ earlier A e f := by unfold earlier at *; omega
    have hn' : ¬ lineAfterAt A e f.1 f.2 := by unfold lineAfterAt; omega
    simp [hn,hn']

theorem before_reverse_iff {p : Nat} (A : PairedLines p) (e : Nat × Nat)
    {i j : Nat} (hi : i < 2*p) (hj : j < 2*p) (hne : i ≠ j) :
    lineBeforeAt A e j i ↔ ¬ lineBeforeAt A e i j := by
  constructor
  · intro h h'
    exact lineBeforeAt_irrefl A e i (lineBeforeAt_trans A e h' h)
  · intro h
    exact (lineBeforeAt_total A e hi hj hne).resolve_left h

theorem after_reverse_iff {p : Nat} (A : PairedLines p) (e : Nat × Nat)
    {i j : Nat} (hi : i < 2*p) (hj : j < 2*p) (hne : i ≠ j) :
    lineAfterAt A e j i ↔ ¬ lineAfterAt A e i j := by
  have hh : heightNumerator A i (crossingKey A e) ≠ heightNumerator A j (crossingKey A e) ∨
      A.slope (i/2) ≠ A.slope (j/2) := by
    by_cases h : heightNumerator A i (crossingKey A e) = heightNumerator A j (crossingKey A e)
    · exact Or.inr (slope_ne_of_height_eq A hi hj hne _ h)
    · exact Or.inl h
  unfold lineAfterAt
  rcases hh with h | h <;> omega

theorem parallel_order_constant {p : Nat} (A : PairedLines p) (e f : Nat × Nat)
    {i j : Nat} (hi : i < 2*p) (hj : j < 2*p)
    (hclass : i/2 = j/2) :
    lineAfterAt A e i j ↔ lineBeforeAt A f i j := by
  have hiff (x : FractionKey) :
      heightNumerator A j x < heightNumerator A i x ↔ A.intercept j < A.intercept i := by
    unfold heightNumerator
    rw [hclass]
    constructor
    · intro h
      by_cases hn : A.intercept j < A.intercept i
      · exact hn
      · have hm := Int.mul_le_mul_of_nonneg_right (Int.le_of_not_gt hn) (Int.le_of_lt x.den_pos)
        omega
    · intro h
      have hm := Int.mul_lt_mul_of_pos_right h x.den_pos
      omega
  unfold lineAfterAt lineBeforeAt
  rw [hiff,hiff,hclass]
  simp

theorem consecutive_order {p : Nat} (A : PairedLines p)
    (hg : NoSimultaneousCrossings A) {e f : Nat × Nat}
    (he : validCrossingPair p e) (hf : validCrossingPair p f)
    (hef : earlier A e f)
    (hn : ∀ a ∈ crossingPairs p, ¬ (earlier A e a ∧ earlier A a f))
    {i j : Nat} (hi : i < 2*p) (hj : j < 2*p) :
    lineAfterAt A e i j ↔ lineBeforeAt A f i j := by
  by_cases hclass : i/2 = j/2
  · exact parallel_order_constant A e f hi hj hclass
  · have hne : i ≠ j := by intro h; exact hclass (by rw [h])
    have step (a b : Nat) (ha : a < 2*p) (hb : b < 2*p)
        (hab : a < b) (hc : a/2 ≠ b/2) :
        lineAfterAt A e a b ↔ lineBeforeAt A f a b := by
      have hv : validCrossingPair p (a,b) := ⟨hab,hb,div2_lt_of_lt_of_ne hab hc⟩
      change lineAfterAt A e (a,b).1 (a,b).2 ↔ lineBeforeAt A f (a,b).1 (a,b).2
      rw [after_ascending A hg he hv,before_ascending A hg hf hv]
      have hh := hn (a,b) (valid_mem.mp hv)
      constructor
      · intro h h'
        exact hh ⟨h,h'⟩
      · intro h
        rcases earlier_or_eq_or_later A hg he hv with h' | h' | h'
        · exact h'
        · subst e; exact False.elim (h hef)
        · have ht := fractionLe_trans (crossingKey A (a,b)) (crossingKey A e) (crossingKey A f)
            (by simp [fractionLe]; unfold earlier at h'; omega)
            (by simp [fractionLe]; unfold earlier at hef; omega)
          -- Strict transitivity by multiplying by the positive common denominator.
          have h1 := Int.mul_lt_mul_of_pos_right h' (crossingKey A f).den_pos
          have h2 := Int.mul_lt_mul_of_pos_left hef (crossingKey A (a,b)).den_pos
          have h1' : ((crossingKey A (a,b)).num * (crossingKey A f).den) * (crossingKey A e).den <
              ((crossingKey A e).num * (crossingKey A (a,b)).den) * (crossingKey A f).den := by
            simpa [earlier,Int.mul_assoc,Int.mul_left_comm,Int.mul_comm] using h1
          have h2' : ((crossingKey A e).num * (crossingKey A (a,b)).den) * (crossingKey A f).den <
              ((crossingKey A f).num * (crossingKey A (a,b)).den) * (crossingKey A e).den := by
            simpa [earlier,Int.mul_assoc,Int.mul_left_comm,Int.mul_comm] using h2
          have hh' := Int.lt_of_mul_lt_mul_right (Int.lt_trans h1' h2') (Int.le_of_lt (crossingKey A e).den_pos)
          exact False.elim (h hh')
    by_cases hij : i < j
    · exact step i j hi hj hij hclass
    · rw [after_reverse_iff A e hj hi (Ne.symm hne),before_reverse_iff A f hj hi (Ne.symm hne)]
      rw [step j i hj hi (by omega) (Ne.symm hclass)]

theorem chronological_rank_consistency {p : Nat} (A : PairedLines p)
    (hg : NoSimultaneousCrossings A) {e f : Nat × Nat}
    (he : validCrossingPair p e) (hf : validCrossingPair p f)
    (hef : earlier A e f)
    (hn : ∀ a ∈ crossingPairs p, ¬ (earlier A e a ∧ earlier A a f))
    (i : Nat) (hi : i < 2*p) :
    rankAfter A e i = rankBefore A f i := by
  classical
  unfold rankAfter rankBefore
  apply countP_congr_of_mem
  intro j hj
  simp [consecutive_order A hg he hf hef hn (List.mem_range.mp hj) hi]

#print axioms earlier_or_eq_or_later
#print axioms before_ascending
#print axioms after_ascending
#print axioms before_reverse_iff
#print axioms after_reverse_iff
#print axioms parallel_order_constant
#print axioms consecutive_order
#print axioms chronological_rank_consistency

/-- Consecutive members of the canonical sorted list leave no omitted
crossing between them. This discharges the gap condition from the list
itself, not from a supplied sweep certificate. -/
theorem canonical_consecutive_gap {p : Nat} (A : PairedLines p)
    (hg : NoSimultaneousCrossings A) (pre post : List (Nat × Nat))
    (e f : Nat × Nat)
    (hs : chronologicalCrossings A = pre ++ e :: f :: post) :
    validCrossingPair p e ∧ validCrossingPair p f ∧ earlier A e f ∧
      (∀ a ∈ crossingPairs p, ¬ (earlier A e a ∧ earlier A a f)) := by
  have hstrict : List.Pairwise (earlier A) (pre ++ e :: f :: post) := by
    rw [← hs]
    exact chronologicalCrossings_strict A hg
  have hparts := List.pairwise_append.mp hstrict
  have htail := List.pairwise_cons.mp hparts.2.1
  have htail' := List.pairwise_cons.mp htail.2
  have he : e ∈ chronologicalCrossings A := by rw [hs]; simp
  have hf : f ∈ chronologicalCrossings A := by rw [hs]; simp
  refine ⟨valid_mem.mpr ((chronologicalCrossings_perm A).mem_iff.mp he),
    valid_mem.mpr ((chronologicalCrossings_perm A).mem_iff.mp hf),
    htail.1 f (by simp),?_⟩
  intro a ha hbetween
  have ham := (chronologicalCrossings_perm A).mem_iff.mpr ha
  rw [hs,List.mem_append] at ham
  rcases ham with hap | hat
  · have hae := hparts.2.2 a hap e (by simp)
    unfold earlier at *
    omega
  · simp only [List.mem_cons] at hat
    rcases hat with heq | heq | hap
    · subst a; exact (Int.lt_irrefl _) hbetween.1
    · subst a; exact (Int.lt_irrefl _) hbetween.2
    · have hfa := htail'.1 a hap
      unfold earlier at *
      omega

theorem canonical_consecutive_ranks {p : Nat} (A : PairedLines p)
    (hg : NoSimultaneousCrossings A) (pre post : List (Nat × Nat))
    (e f : Nat × Nat)
    (hs : chronologicalCrossings A = pre ++ e :: f :: post)
    (i : Nat) (hi : i < 2*p) :
    rankAfter A e i = rankBefore A f i := by
  obtain ⟨he,hf,hef,hn⟩ := canonical_consecutive_gap A hg pre post e f hs
  exact chronological_rank_consistency A hg he hf hef hn i hi

#print axioms canonical_consecutive_gap
#print axioms canonical_consecutive_ranks

end PSS.Arrangement
