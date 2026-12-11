module

public import FiniteCut

@[expose] public section

namespace PSS.SuffixCut

/-- A threshold maps natural numbers into the existing binary representation. -/
def threshold (t a : Nat) : Nat := if t ≤ a then 1 else 0

def thresholdWord (t : Nat) (xs : Bits) : Bits := xs.map (threshold t)

theorem threshold_min (t a b : Nat) :
    threshold t (min a b) = min (threshold t a) (threshold t b) := by
  by_cases ha : t ≤ a <;> by_cases hb : t ≤ b <;> simp [threshold, ha, hb] <;> omega

theorem threshold_max (t a b : Nat) :
    threshold t (max a b) = max (threshold t a) (threshold t b) := by
  by_cases ha : t ≤ a <;> by_cases hb : t ≤ b <;> simp [threshold, ha, hb] <;> omega

theorem threshold_gate (t g : Nat) (xs : Bits) :
    thresholdWord t (gate g xs) = gate g (thresholdWord t xs) := by
  induction g generalizing xs with
  | zero => cases xs with
    | nil => rfl
    | cons a xs => cases xs with
      | nil => rfl
      | cons b xs => simp [thresholdWord, gate, threshold_min, threshold_max]
  | succ g ih => cases xs with
    | nil => rfl
    | cons a xs =>
      change threshold t a :: thresholdWord t (gate g xs) = threshold t a :: gate g (thresholdWord t xs)
      rw [ih]

theorem threshold_run (t : Nat) (xs : Bits) (gs : List Nat) :
    thresholdWord t (run xs gs) = run (thresholdWord t xs) gs := by
  induction gs with
  | nil => rfl
  | cons g gs ih => rw [run, run, threshold_gate, ih]

/-- The first h positions are the input's largest values, relative to t. -/
def DescSplit (t : Nat) (hi lo : Bits) : Prop :=
  (∀ a ∈ hi, t ≤ a) ∧ (∀ a ∈ lo, a < t)

theorem threshold_high (t : Nat) (xs : Bits) (hh : ∀ a ∈ xs, t ≤ a) :
    thresholdWord t xs = List.replicate xs.length 1 := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    have ha := hh a (by simp)
    have ht : ∀ b ∈ xs, t ≤ b := fun b hb => hh b (by simp [hb])
    simp [thresholdWord, threshold, ha, List.replicate_succ]
    exact ih ht

theorem threshold_low (t : Nat) (xs : Bits) (hh : ∀ a ∈ xs, a < t) :
    thresholdWord t xs = List.replicate xs.length 0 := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    have ha : ¬ t ≤ a := by have := hh a (by simp); omega
    have ht : ∀ b ∈ xs, b < t := fun b hb => hh b (by simp [hb])
    simp [thresholdWord, threshold, ha, List.replicate_succ]
    exact ih ht

theorem initial_replicate (h z : Nat) :
    initial h z = List.replicate h 1 ++ List.replicate z 0 := by
  induction h with
  | zero => rfl
  | succ h ih => simp [initial, ih, List.replicate_succ]

theorem threshold_split (t : Nat) (hi lo : Bits) (hs : DescSplit t hi lo) :
    thresholdWord t (hi ++ lo) = initial hi.length lo.length := by
  unfold thresholdWord
  rw [List.map_append]
  change thresholdWord t hi ++ thresholdWord t lo = _
  rw [threshold_high t hi hs.1, threshold_low t lo hs.2, initial_replicate]

/-- A descent in the final numeric output yields a threshold and a precise
suffix witnessing loss of at least one high value. -/
theorem run_pop (xs : Bits) (gs : List Nat) : pop (run xs gs) = pop xs := by
  induction gs with
  | nil => rfl
  | cons g gs ih => simp [run, gate_pop, ih]

theorem pop_append (xs ys : Bits) : pop (xs ++ ys) = pop xs + pop ys := by
  induction xs with
  | nil => simp [pop]
  | cons a xs ih => simp [pop, ih, Nat.add_assoc]

theorem suf_append_shift (xs ys : Bits) (j : Nat) :
    suf (xs ++ ys) (xs.length + j) = suf ys j := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    change suf (a :: (xs ++ ys)) ((xs.length + 1) + j) = suf ys j
    have he : xs.length + 1 + j = (xs.length + j) + 1 := by omega
    rw [he]
    exact ih

/-- Unlike an arbitrary deficient suffix, this suffix has exactly h slots:
    if any 1 remains in the first z positions, the last h positions are deficient. -/
theorem binary_prefix_suffix (h z : Nat) (gs : List Nat) (pre tail : Bits)
    (he : run (initial h z) gs = pre ++ tail) (hlen : pre.length = z)
    (hp : 0 < pop pre) : suf (run (initial h z) gs) z < h := by
  have ht := run_pop (initial h z) gs
  rw [initial_pop, he, pop_append] at ht
  rw [he, ← hlen]
  have hh := suf_append_shift pre tail 0
  simp [suf] at hh
  rw [hh]
  omega

/-- Fixed boundary separator for a threshold whose output has a high value
    in the low block of positions. -/
theorem separator_of_threshold_failure (t : Nat) (hi lo : Bits) (gs : List Nat)
    (hs : DescSplit t hi lo) (hg : Legal (hi.length + lo.length) gs)
    (pre tail : Bits) (he : run (hi ++ lo) gs = pre ++ tail)
    (hlen : pre.length = lo.length) (hp : 0 < pop (thresholdWord t pre)) :
    ∃ C : Cut, C.length < hi.length ∧
      (∀ x ∈ C, x.1 ≤ gs.length ∧ x.2 < hi.length + lo.length) ∧
      (∀ i, lo.length ≤ i → ¬ Reach hi.length C gs i) := by
  apply finite_separator hi.length lo.length gs lo.length hg
  have hr := threshold_run t (hi ++ lo) gs
  rw [threshold_split t hi lo hs, he] at hr
  have hmap : thresholdWord t (pre ++ tail) = thresholdWord t pre ++ thresholdWord t tail := by
    simp [thresholdWord]
  rw [hmap] at hr
  exact binary_prefix_suffix hi.length lo.length gs _ _ hr.symm (by simp [thresholdWord, hlen]) hp

#print axioms threshold_min
#print axioms threshold_max
#print axioms threshold_gate
#print axioms threshold_run
#print axioms threshold_high
#print axioms threshold_low
#print axioms initial_replicate
#print axioms threshold_split
#print axioms run_pop
#print axioms pop_append
#print axioms suf_append_shift
#print axioms binary_prefix_suffix
#print axioms separator_of_threshold_failure
end PSS.SuffixCut
