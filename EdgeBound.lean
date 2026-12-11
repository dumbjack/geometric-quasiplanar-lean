module

public import SortingCount

@[expose] public section
namespace PSS.Paper
open PSS.SuffixCut PSS.FrontierReach PSS.Dual

theorem pairCount_add_upper (a b : Nat) :
    pairCount (a+b) ≤ pairCount a + b*(a+b) := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [Nat.add_succ,pairCount]
    simp only [Nat.succ_mul,Nat.mul_succ]
    omega

theorem pairCount_gap (n k : Nat) :
    pairCount (4*n) ≤ pairCount (4*n-2*k) + 8*k*n := by
  let a := 4*n-2*k
  let b := min (4*n) (2*k)
  have hab : a+b=4*n := by dsimp [a,b]; omega
  have hb : b ≤ 2*k := Nat.min_le_right _ _
  have h := pairCount_add_upper a b
  rw [hab] at h
  have hmul := Nat.mul_le_mul_right (4*n) hb
  have he : 2*k*(4*n) = 8*k*n := by
    rw [Nat.mul_comm (4) n,← Nat.mul_assoc, Nat.mul_comm (2*k) n]
    ac_rfl
  rw [he] at hmul
  exact Nat.le_trans h (Nat.add_le_add_left hmul (pairCount a))

/-- The numerical conclusion no longer assumes a separate sorting-count lemma. -/
theorem eight_kn_of_sorted (n k e : Nat) (gs : List Nat)
    (hs : (run (descending (4*n-2*k)) gs).Pairwise (· ≤ ·))
    (hbudget : e + gs.length ≤ pairCount (4*n)) : e ≤ 8*k*n := by
  have hlo := sorting_gate_lower_bound (4*n-2*k) gs hs
  have hhi := pairCount_gap n k
  omega

/-- If the gate count is too small, the actual descending permutation fails. -/
theorem descending_failure_of_many_edges (n k e : Nat) (gs : List Nat)
    (hbudget : e + gs.length ≤ pairCount (4*n)) (he : 8*k*n < e) :
    ¬ (run (descending (4*n-2*k)) gs).Pairwise (· ≤ ·) := by
  intro hs
  exact Nat.not_lt_of_ge (eight_kn_of_sorted n k e gs hs hbudget) he

/-- The cut itself is now obtained from the actual edge excess, not a supplied
failure or a supplied separator. -/
theorem separator_of_many_edges (n k e : Nat) (events : List GateStatus)
    (hg : Legal (4*n-2*k) (activeGates events))
    (hbudget : e + (activeGates events).length ≤ pairCount (4*n))
    (he : 8*k*n < e) :
    ∃ h C, 0 < h ∧ h ≤ 4*n-2*k ∧ C.length < h ∧
      cutCount (networkEvents ((expandFullProcess events C).map some)) < h ∧
      (∀ i, 4*n-2*k-h ≤ i →
        ¬ ReachProcess h (networkEvents ((expandFullProcess events C).map some)) i) := by
  apply lemma44_separator_from_failure n k (descending (4*n-2*k)) events
  · exact descending_length _
  · exact descending_order _
  · simpa [descending_length] using hg
  · exact descending_failure_of_many_edges n k e _ hbudget he

#print axioms pairCount_add_upper
#print axioms pairCount_gap
#print axioms eight_kn_of_sorted
#print axioms descending_failure_of_many_edges
#print axioms separator_of_many_edges
end PSS.Paper
