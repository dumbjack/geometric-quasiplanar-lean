module

public import RealArrangementToTrace

@[expose] public section
namespace PSS.Arrangement
open PSS.Paper PSS.FrontierReach

theorem crossing_before {p : Nat} (A : PairedLines p) (e : Nat × Nat)
    (hv : validCrossingPair p e) : lineBeforeAt A e e.1 e.2 :=
  Or.inr ⟨crossing_height_eq A e hv,A.slopes _ _ hv.2.2 (by have := hv.2.1; omega)⟩

theorem crossing_after {p : Nat} (A : PairedLines p) (e : Nat × Nat)
    (hv : validCrossingPair p e) : lineAfterAt A e e.2 e.1 :=
  Or.inr ⟨(crossing_height_eq A e hv).symm,A.slopes _ _ hv.2.2 (by have := hv.2.1; omega)⟩

theorem outsider_before_iff {p : Nat} (A : PairedLines p)
    (hg : NoSimultaneousCrossings A) (e : Nat × Nat)
    (hv : validCrossingPair p e) (j : Nat) (hj : j < 2*p)
    (h1 : j ≠ e.1) (h2 : j ≠ e.2) :
    lineBeforeAt A e j e.1 ↔ lineBeforeAt A e j e.2 := by
  have hn := fun he => no_third_line_tie A hg e hv j hj h1 h2 he
  have he := crossing_height_eq A e hv
  unfold lineBeforeAt
  rw [← he]
  have hn' : heightNumerator A j (crossingKey A e) ≠ heightNumerator A e.1 (crossingKey A e) := hn
  simp [hn']

theorem rankBefore_crossing_adjacent {p : Nat} (A : PairedLines p)
    (hg : NoSimultaneousCrossings A) (e : Nat × Nat)
    (hv : validCrossingPair p e) :
    rankBefore A e e.2 = rankBefore A e e.1 + 1 := by
  classical
  have he := crossing_height_eq A e hv
  have hs := A.slopes _ _ hv.2.2 (by have := hv.2.1; omega : e.2/2 < p)
  unfold rankBefore
  apply countP_flip_one _ _ _ e.1 List.nodup_range (List.mem_range.mpr (by have := hv.1; have := hv.2.1; omega))
  · intro j hj h1
    by_cases h2 : j = e.2
    · subst j
      have hf : ¬ lineBeforeAt A e e.2 e.1 := by
        unfold lineBeforeAt
        rw [he]
        omega
      simp [hf,lineBeforeAt_irrefl]
    · have h := outsider_before_iff A hg e hv j (List.mem_range.mp hj) h1 h2
      simp [h]
  · simp [lineBeforeAt_irrefl]
  · exact decide_eq_true (crossing_before A e hv)

theorem rankAfter_first {p : Nat} (A : PairedLines p)
    (hg : NoSimultaneousCrossings A) (e : Nat × Nat)
    (hv : validCrossingPair p e) :
    rankAfter A e e.1 = rankBefore A e e.1 + 1 := by
  classical
  have he := crossing_height_eq A e hv
  have hs := A.slopes _ _ hv.2.2 (by have := hv.2.1; omega : e.2/2 < p)
  unfold rankAfter rankBefore
  apply countP_flip_one _ _ _ e.2 List.nodup_range (List.mem_range.mpr hv.2.1)
  · intro j hj h2
    by_cases h1 : j = e.1
    · subst j
      simp [lineBeforeAt,lineAfterAt]
    · have hn := fun he => no_third_line_tie A hg e hv j (List.mem_range.mp hj) h1 h2 he
      simp [lineBefore_iff_after_of_height_ne A e j e.1 hn]
  · apply decide_eq_false
    unfold lineBeforeAt
    rw [he]
    omega
  · exact decide_eq_true (crossing_after A e hv)

theorem rankAfter_second {p : Nat} (A : PairedLines p)
    (hg : NoSimultaneousCrossings A) (e : Nat × Nat)
    (hv : validCrossingPair p e) :
    rankAfter A e e.2 = rankBefore A e e.1 := by
  classical
  have he := crossing_height_eq A e hv
  have hs := A.slopes _ _ hv.2.2 (by have := hv.2.1; omega : e.2/2 < p)
  unfold rankAfter rankBefore
  apply countP_congr_of_mem
  intro j hj
  by_cases h1 : j = e.1
  · subst j
    have hf : ¬ lineAfterAt A e e.1 e.2 := by
      unfold lineAfterAt
      rw [he]
      omega
    simp [hf,lineBeforeAt_irrefl]
  · by_cases h2 : j = e.2
    · subst j
      have hf : ¬ lineBeforeAt A e e.2 e.1 := by
        unfold lineBeforeAt
        rw [he]
        omega
      simp [hf,lineAfterAt]
    · have hn := fun he => no_third_line_tie A hg e hv j (List.mem_range.mp hj) h1 h2 he
      have hn' : heightNumerator A j (crossingKey A e) ≠
          heightNumerator A e.2 (crossingKey A e) := by
        rw [← he]; exact hn
      have h := outsider_before_iff A hg e hv j (List.mem_range.mp hj) h1 h2
      simp [← lineBefore_iff_after_of_height_ne A e j e.2 hn',h]

theorem rankAfter_other {p : Nat} (A : PairedLines p)
    (hg : NoSimultaneousCrossings A) (e : Nat × Nat)
    (hv : validCrossingPair p e) (i : Nat) (hi : i < 2*p)
    (h1 : i ≠ e.1) (h2 : i ≠ e.2) :
    rankAfter A e i = rankBefore A e i := by
  classical
  unfold rankAfter rankBefore
  apply countP_congr_of_mem
  intro j hj
  by_cases hji : j = i
  · subst j; simp [lineBeforeAt,lineAfterAt]
  · have hpair : orderedLinePair j i ≠ e := by
      intro he
      by_cases hjlt : j < i
      · have h := congrArg Prod.snd he
        simp [orderedLinePair,hjlt] at h
        exact h2 h
      · have h := congrArg Prod.fst he
        simp [orderedLinePair,hjlt] at h
        exact h1 h
    have hn := height_ne_of_pair_ne A hg e hv (List.mem_range.mp hj) hi hji hpair
    simp [lineBefore_iff_after_of_height_ne A e j i hn]

theorem rankAfter_eq_swap {p : Nat} (A : PairedLines p)
    (hg : NoSimultaneousCrossings A) (e : Nat × Nat)
    (hv : validCrossingPair p e) (i : Nat) (hi : i < 2*p) :
    rankAfter A e i = swapPosition (rankBefore A e e.1) (rankBefore A e i) := by
  have hadj := rankBefore_crossing_adjacent A hg e hv
  by_cases h1 : i = e.1
  · subst i
    rw [rankAfter_first A hg e hv]
    simp [swapPosition]
  · by_cases h2 : i = e.2
    · subst i
      rw [rankAfter_second A hg e hv,hadj]
      simp [swapPosition]
    · have hn1 : rankBefore A e i ≠ rankBefore A e e.1 :=
        fun h => h1 (rankBefore_injective A e hi (by have := hv.1; have := hv.2.1; omega) h)
      have hn2 : rankBefore A e i ≠ rankBefore A e e.1+1 := by
        rw [← hadj]
        exact fun h => h2 (rankBefore_injective A e hi hv.2.1 h)
      rw [rankAfter_other A hg e hv i hi h1 h2]
      simp [swapPosition,hn1,hn2]

#print axioms crossing_before
#print axioms crossing_after
#print axioms outsider_before_iff
#print axioms rankBefore_crossing_adjacent
#print axioms rankAfter_first
#print axioms rankAfter_second
#print axioms rankAfter_other
#print axioms rankAfter_eq_swap
end PSS.Arrangement
