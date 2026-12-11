module

public import ChronologicalRanks

@[expose] public section
namespace PSS.Arrangement
open PSS.Paper

theorem same_pair_before_index {p : Nat} (A : PairedLines p) (e : Nat × Nat)
    {i j : Nat} (hi : i < 2*p) (hj : j < 2*p)
    (hc : i/2 = j/2) :
    lineBeforeAt A e i j ↔ i < j := by
  have hlt (a b : Nat) (ha : a < 2*p) (hb : b < 2*p)
      (hab : a/2 = b/2) (h : a < b) :
      heightNumerator A b (crossingKey A e) < heightNumerator A a (crossingKey A e) := by
    have h0 : a = 2*(a/2) := by omega
    have h1 : b = 2*(a/2)+1 := by omega
    have hg := A.grayBelow (a/2) (by omega)
    have ha' := congrArg A.intercept h0
    have hb' := congrArg A.intercept h1
    have hi' : A.intercept b < A.intercept a := by omega
    have hm := Int.mul_lt_mul_of_pos_right hi' (crossingKey A e).den_pos
    unfold heightNumerator
    rw [hab]
    omega
  by_cases h : i < j
  · exact ⟨fun _ => h,fun _ => Or.inl (hlt i j hi hj hc h)⟩
  · have hn : ¬ lineBeforeAt A e i j := by
      by_cases he : i = j
      · subst j; exact lineBeforeAt_irrefl A e i
      · have hh := hlt j i hj hi hc.symm (by omega)
        unfold lineBeforeAt
        omega
    simp [h,hn]

theorem same_pair_after_index {p : Nat} (A : PairedLines p) (e : Nat × Nat)
    {i j : Nat} (hi : i < 2*p) (hj : j < 2*p)
    (hc : i/2 = j/2) :
    lineAfterAt A e i j ↔ i < j :=
  (parallel_order_constant A e e hi hj hc).trans (same_pair_before_index A e hi hj hc)

theorem first_order {p : Nat} (A : PairedLines p) (hg : NoSimultaneousCrossings A)
    (e : Nat × Nat) (tail : List (Nat × Nat))
    (hs : chronologicalCrossings A = e :: tail)
    {i j : Nat} (hi : i < 2*p) (hj : j < 2*p) :
    lineBeforeAt A e i j ↔ i < j := by
  have hpair := chronologicalCrossings_strict A hg
  rw [hs] at hpair
  have he : validCrossingPair p e := valid_mem.mpr ((chronologicalCrossings_perm A).mem_iff.mp (by rw [hs]; simp))
  have hmin : ∀ f ∈ crossingPairs p, ¬ earlier A f e := by
    intro f hf hfe
    have hfm := (chronologicalCrossings_perm A).mem_iff.mpr hf
    rw [hs] at hfm
    rcases List.mem_cons.mp hfm with h | h
    · subst f; exact (Int.lt_irrefl _) hfe
    · have hh := (List.pairwise_cons.mp hpair).1 f h
      unfold earlier at *
      omega
  by_cases hc : i/2 = j/2
  · exact same_pair_before_index A e hi hj hc
  · have hne : i ≠ j := by intro h; exact hc (by rw [h])
    have asc (a b : Nat) (ha : a < 2*p) (hb : b < 2*p)
        (hab : a < b) (hc : a/2 ≠ b/2) : lineBeforeAt A e a b := by
      have hv : validCrossingPair p (a,b) := ⟨hab,hb,div2_lt_of_lt_of_ne hab hc⟩
      exact (before_ascending A hg he hv).mpr (hmin _ (valid_mem.mp hv))
    by_cases hij : i < j
    · simp [hij,asc i j hi hj hij hc]
    · have h := asc j i hj hi (by omega) (Ne.symm hc)
      rw [before_reverse_iff A e hj hi (Ne.symm hne)]
      simp [h,hij]

theorem last_order {p : Nat} (A : PairedLines p) (hg : NoSimultaneousCrossings A)
    (e : Nat × Nat) (pre : List (Nat × Nat))
    (hs : chronologicalCrossings A = pre ++ [e])
    {i j : Nat} (hi : i < 2*p) (hj : j < 2*p) :
    lineAfterAt A e i j ↔ rightRank p i < rightRank p j := by
  have hpair := chronologicalCrossings_strict A hg
  rw [hs] at hpair
  have he : validCrossingPair p e := valid_mem.mpr ((chronologicalCrossings_perm A).mem_iff.mp (by rw [hs]; simp))
  have hmax : ∀ f ∈ crossingPairs p, ¬ earlier A e f := by
    intro f hf hef
    have hfm := (chronologicalCrossings_perm A).mem_iff.mpr hf
    rw [hs,List.mem_append] at hfm
    rcases hfm with h | h
    · have hh := (List.pairwise_append.mp hpair).2.2 f h e (by simp)
      unfold earlier at *
      omega
    · simp at h
      subst f
      exact (Int.lt_irrefl _) hef
  rw [rightRank_order p i j hi hj]
  by_cases hc : i/2 = j/2
  · rw [same_pair_after_index A e hi hj hc]
    omega
  · have hne : i ≠ j := by intro h; exact hc (by rw [h])
    have asc (a b : Nat) (ha : a < 2*p) (hb : b < 2*p)
        (hab : a < b) (hc : a/2 ≠ b/2) : ¬ lineAfterAt A e a b := by
      have hv : validCrossingPair p (a,b) := ⟨hab,hb,div2_lt_of_lt_of_ne hab hc⟩
      intro hh
      exact hmax _ (valid_mem.mp hv) ((after_ascending A hg he hv).mp hh)
    by_cases hij : i < j
    · have h := asc i j hi hj hij hc
      simp [h,hc,show ¬ j/2 < i/2 by omega]
    · have h := asc j i hj hi (by omega) (Ne.symm hc)
      rw [after_reverse_iff A e hj hi (Ne.symm hne)]
      simp [h,hc,show j/2 < i/2 by omega]

theorem count_range_below (N i : Nat) :
    (List.range N).countP (fun j => decide (j < i)) = min N i := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [List.range_succ,List.countP_append,ih,List.countP_singleton]
    by_cases h : N < i
    · simp [h,Nat.min_eq_left (show N ≤ i by omega),Nat.min_eq_left (show N+1 ≤ i by omega)]
    · simp [h,Nat.min_eq_right (show i ≤ N by omega),Nat.min_eq_right (show i ≤ N+1 by omega)]

theorem first_rank {p : Nat} (A : PairedLines p) (hg : NoSimultaneousCrossings A)
    (e : Nat × Nat) (tail : List (Nat × Nat))
    (hs : chronologicalCrossings A = e :: tail)
    (i : Nat) (hi : i < 2*p) : rankBefore A e i = i := by
  classical
  unfold rankBefore
  have h := countP_congr_of_mem (List.range (2*p)) (fun j => decide (lineBeforeAt A e j i))
    (fun j => decide (j<i)) (by
      intro j hj
      simp [first_order A hg e tail hs (List.mem_range.mp hj) hi])
  rw [h,count_range_below,Nat.min_eq_right (by omega : i ≤ 2*p)]

#print axioms same_pair_before_index
#print axioms same_pair_after_index
#print axioms first_order
#print axioms last_order
#print axioms count_range_below
#print axioms first_rank

theorem last_rank {p : Nat} (A : PairedLines p) (hg : NoSimultaneousCrossings A)
    (e : Nat × Nat) (pre : List (Nat × Nat))
    (hs : chronologicalCrossings A = pre ++ [e])
    (i : Nat) (hi : i < 2*p) : rankAfter A e i = rightRank p i := by
  classical
  let L := (List.range (2*p)).filter (fun j => decide (lineAfterAt A e j i))
  let M := L.map (rightRank p)
  have hL : ∀ j ∈ L, j < 2*p ∧ lineAfterAt A e j i := by
    intro j hj
    simpa [L] using hj
  have hndL : L.Nodup := List.Pairwise.filter _ List.nodup_range
  have hndM : M.Nodup := by
    unfold M
    simp only [List.Nodup,List.pairwise_map]
    apply List.Pairwise.imp_of_mem _ hndL
    intro a b ha hb hab heq
    have ha' := (hL a ha).1
    have hb' := (hL b hb).1
    have hh := congrArg (rightRank p) heq
    exact hab (by simpa [rightRank_involution p a ha',rightRank_involution p b hb'] using hh)
  have hsub : ∀ j ∈ M, j ∈ List.range (rightRank p i) := by
    intro j hj
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hj
    exact List.mem_range.mpr ((last_order A hg e pre hs (hL a ha).1 hi).mp (hL a ha).2)
  have hback : ∀ j ∈ List.range (rightRank p i), j ∈ M := by
    intro j hj
    have hj' := List.mem_range.mp hj
    have hbound := rightRank_bound p i hi
    have hjb : j < 2*p := by omega
    have hrev := rightRank_bound p j hjb
    have hr := rightRank_involution p j hjb
    have ho : lineAfterAt A e (rightRank p j) i :=
      (last_order A hg e pre hs hrev hi).mpr (by rw [hr]; exact hj')
    have hm : rightRank p j ∈ L := by simp [L,hrev,ho]
    exact List.mem_map.mpr ⟨_,hm,hr⟩
  have hl := PSS.FrontierReach.nodup_subset_length M (List.range (rightRank p i)) hndM hsub
  have hr := PSS.FrontierReach.nodup_subset_length (List.range (rightRank p i)) M List.nodup_range hback
  have hlen : M.length = rightRank p i := by simp at hl hr; omega
  simpa [rankAfter,List.countP_eq_length_filter,M,L] using hlen

#print axioms last_rank

end PSS.Arrangement
