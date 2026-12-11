module

public import ZeroOneBridge

@[expose] public section
namespace PSS.SuffixCut

theorem descending_split (t : Nat) (xs : Bits)
    (hd : xs.Pairwise (fun a b => b ≤ a)) :
    ∃ hi lo, xs = hi ++ lo ∧ DescSplit t hi lo := by
  induction xs with
  | nil => exact ⟨[], [], rfl, by simp [DescSplit]⟩
  | cons a xs ih =>
    have h := List.pairwise_cons.mp hd
    by_cases ha : t ≤ a
    · obtain ⟨hi, lo, he, hh, hl⟩ := ih h.2
      refine ⟨a :: hi, lo, ?_, ?_, hl⟩
      · simp [he]
      · intro b hb
        rcases List.mem_cons.mp hb with rfl | hb
        · exact ha
        · exact hh b hb
    · refine ⟨[], a :: xs, rfl, by simp, ?_⟩
      intro b hb
      rcases List.mem_cons.mp hb with rfl | hb
      · omega
      · have := h.1 b hb
        omega

theorem binary_pop_le (xs : Bits) (hb : binary xs) : pop xs ≤ xs.length := by
  induction xs with
  | nil => decide
  | cons a xs ih =>
    have h := ih hb.2
    have ha := hb.1
    simp [pop]
    omega

theorem binary_append (xs ys : Bits) : binary (xs ++ ys) ↔ binary xs ∧ binary ys := by
  induction xs with
  | nil => simp [binary]
  | cons a xs ih => simp [binary, ih, and_assoc]

theorem pop_zero_members (xs : Bits) (hp : pop xs = 0) : ∀ a ∈ xs, a = 0 := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    change a + pop xs = 0 at hp
    intro b hb
    rcases List.mem_cons.mp hb with rfl | hb
    · omega
    · exact ih (by omega) b hb

theorem pop_full_members (xs : Bits) (hb : binary xs) (hp : pop xs = xs.length) :
    ∀ a ∈ xs, a = 1 := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    have hl := binary_pop_le xs hb.2
    have ha := hb.1
    change a + pop xs = xs.length + 1 at hp
    intro b hm
    rcases List.mem_cons.mp hm with rfl | hm
    · omega
    · exact ih hb.2 (by omega) b hm

theorem threshold_sorted_if_prefix_zero (h z : Nat) (gs : List Nat) (pre tail : Bits)
    (he : run (initial h z) gs = pre ++ tail) (hlen : pre.length = z)
    (hp : pop pre = 0) : (pre ++ tail).Pairwise (· ≤ ·) := by
  have hb := run_binary (initial h z) gs (initial_binary h z)
  rw [he, binary_append] at hb
  have hl := run_length (initial h z) gs
  rw [initial_length, he, List.length_append, hlen] at hl
  have ht := run_pop (initial h z) gs
  rw [initial_pop, he, pop_append, hp] at ht
  have hp' : pop tail = tail.length := by omega
  have h0 := pop_zero_members pre hp
  have h1 := pop_full_members tail hb.2 hp'
  rw [List.pairwise_append]
  refine ⟨?_, ?_, ?_⟩
  · rw [List.pairwise_iff_getElem]
    intro i j hi hj hij
    rw [h0 _ (List.getElem_mem hi), h0 _ (List.getElem_mem hj)]
    exact Nat.le_refl _
  · rw [List.pairwise_iff_getElem]
    intro i j hi hj hij
    rw [h1 _ (List.getElem_mem hi), h1 _ (List.getElem_mem hj)]
    exact Nat.le_refl _
  · intro a ha b hb'
    rw [h0 a ha, h1 b hb']
    decide

/-- Any inversion in a numeric output is preserved as a binary inversion
    at the threshold given by its first value. -/
theorem inversion_threshold (xs : Bits) (hs : ¬ xs.Pairwise (· ≤ ·)) :
    ∃ t, ¬ (thresholdWord t xs).Pairwise (· ≤ ·) := by
  classical
  by_cases hex : ∃ t, ¬ (thresholdWord t xs).Pairwise (· ≤ ·)
  · exact hex
  · exfalso
    apply hs
    rw [List.pairwise_iff_getElem]
    intro i j hi hj hij
    by_cases hle : xs[i] ≤ xs[j]
    · exact hle
    · have ht : (thresholdWord xs[i] xs).Pairwise (· ≤ ·) :=
        Classical.byContradiction (fun hn => hex ⟨xs[i], hn⟩)
      have hi' : i < (thresholdWord xs[i] xs).length := by simpa [thresholdWord] using hi
      have hj' : j < (thresholdWord xs[i] xs).length := by simpa [thresholdWord] using hj
      have hh := List.pairwise_iff_getElem.mp ht i j hi' hj' hij
      simp only [thresholdWord, List.getElem_map] at hh
      simp [threshold, hle] at hh

/-- A legal adjacent comparator network which fails to sort a descending
    numeric input admits a cut of size < h between the first h inputs and
    the last h outputs, for some 0 < h ≤ input length. -/
theorem descending_failure_separator (xs : Bits) (gs : List Nat)
    (hd : xs.Pairwise (fun a b => b ≤ a)) (hg : Legal xs.length gs)
    (hf : ¬ (run xs gs).Pairwise (· ≤ ·)) :
    ∃ h z C, h + z = xs.length ∧ C.length < h ∧
      (∀ x ∈ C, x.1 ≤ gs.length ∧ x.2 < xs.length) ∧
      (∀ i, z ≤ i → ¬ Reach h C gs i) := by
  obtain ⟨t, ht⟩ := inversion_threshold (run xs gs) hf
  obtain ⟨hi, lo, he, hs⟩ := descending_split t xs hd
  let h := hi.length
  let z := lo.length
  have hw : h + z = xs.length := by simp [h, z, he]
  let ys := run xs gs
  let pre := ys.take z
  let tail := ys.drop z
  have hy : ys = pre ++ tail := (List.take_append_drop z ys).symm
  have hp : pre.length = z := by
    dsimp [pre, ys]
    rw [List.length_take, run_length]
    omega
  have hmap := threshold_run t xs gs
  rw [he, threshold_split t hi lo hs] at hmap
  rw [← he] at hmap
  change thresholdWord t ys = run (initial h z) gs at hmap
  have hm : run (initial h z) gs = thresholdWord t pre ++ thresholdWord t tail := by
    rw [← hmap, hy]
    simp [thresholdWord]
  have hp' : 0 < pop (thresholdWord t pre) := by
    apply Nat.pos_of_ne_zero
    intro hz
    have sorted := threshold_sorted_if_prefix_zero h z gs _ _ hm (by simp [thresholdWord, hp]) hz
    apply ht
    change (thresholdWord t ys).Pairwise (· ≤ ·)
    rw [hmap, hm]
    exact sorted
  have hg' : Legal (h+z) gs := by rwa [hw]
  have he' : run (hi ++ lo) gs = pre ++ tail := by rw [← he]; exact hy
  obtain ⟨C,hc,hl,hr⟩ := separator_of_threshold_failure t hi lo gs hs hg' pre tail he' hp hp'
  refine ⟨h,z,C,hw,hc,?_,hr⟩
  simpa [h,z,hw] using hl

#print axioms descending_split
#print axioms binary_pop_le
#print axioms binary_append
#print axioms pop_zero_members
#print axioms pop_full_members
#print axioms threshold_sorted_if_prefix_zero
#print axioms inversion_threshold
#print axioms descending_failure_separator
end PSS.SuffixCut
