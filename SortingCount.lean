module

public import Lemma47

@[expose] public section
namespace PSS.SuffixCut

def smaller (a : Nat) (xs : Bits) : Nat := (xs.filter (fun b => b < a)).length

def inversions : Bits → Nat
  | [] => 0
  | a::xs => smaller a xs + inversions xs

theorem smaller_cons (a b : Nat) (xs : Bits) :
    smaller a (b::xs) = (if b < a then 1 else 0) + smaller a xs := by
  by_cases h : b < a <;> simp [smaller,h] <;> omega

theorem smaller_gate (a g : Nat) (xs : Bits) :
    smaller a (gate g xs) = smaller a xs := by
  induction g generalizing xs with
  | zero =>
    cases xs with
    | nil => rfl
    | cons b xs =>
      cases xs with
      | nil => rfl
      | cons c xs =>
        by_cases h : b ≤ c
        · simp [gate,Nat.min_eq_left h,Nat.max_eq_right h]
        · have hc : c ≤ b := by omega
          simp only [gate,Nat.min_eq_right hc,Nat.max_eq_left hc,smaller_cons]
          omega
  | succ g ih =>
    cases xs with
    | nil => rfl
    | cons b xs => simp [gate,smaller_cons,ih]

theorem inversions_gate (g : Nat) (xs : Bits) :
    inversions xs ≤ inversions (gate g xs) + 1 := by
  induction g generalizing xs with
  | zero =>
    cases xs with
    | nil => simp [gate,inversions]
    | cons b xs =>
      cases xs with
      | nil => simp [gate,inversions]
      | cons c xs =>
        by_cases h : b ≤ c
        · simp [gate,Nat.min_eq_left h,Nat.max_eq_right h]
        · have hc : c ≤ b := by omega
          simp only [gate,Nat.min_eq_right hc,Nat.max_eq_left hc,inversions,smaller_cons]
          have hcb : c < b := by omega
          simp [hcb,show ¬ b < c by omega]
          omega
  | succ g ih =>
    cases xs with
    | nil => simp [gate,inversions]
    | cons b xs =>
      simp only [gate,inversions,smaller_gate]
      have := ih xs
      omega

theorem inversions_run (xs : Bits) (gs : List Nat) :
    inversions xs ≤ inversions (run xs gs) + gs.length := by
  induction gs with
  | nil => simp [run]
  | cons g gs ih =>
    have h := inversions_gate g (run xs gs)
    simp only [run,List.length_cons]
    omega

theorem smaller_zero_of_sorted (a : Nat) (xs : Bits) (h : ∀ b ∈ xs, a ≤ b) :
    smaller a xs = 0 := by
  induction xs with
  | nil => rfl
  | cons b xs ih =>
    have hb := h b (by simp)
    rw [smaller_cons,if_neg (by omega),Nat.zero_add]
    exact ih (fun c hc => h c (List.mem_cons_of_mem b hc))

theorem inversions_sorted (xs : Bits) (hs : xs.Pairwise (· ≤ ·)) : inversions xs = 0 := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    have h := List.pairwise_cons.mp hs
    simp [inversions,smaller_zero_of_sorted a xs h.1,ih h.2]

def descending : Nat → Bits
  | 0 => []
  | w+1 => w :: descending w

theorem descending_length (w : Nat) : (descending w).length = w := by
  induction w with
  | zero => rfl
  | succ w ih => simp [descending,ih]

theorem descending_mem_lt (w a : Nat) (ha : a ∈ descending w) : a < w := by
  induction w with
  | zero => simp [descending] at ha
  | succ w ih =>
    rcases List.mem_cons.mp ha with h | h
    · omega
    · have := ih h
      omega

theorem descending_order (w : Nat) : (descending w).Pairwise (fun a b => b ≤ a) := by
  induction w with
  | zero => simp [descending]
  | succ w ih =>
    apply List.pairwise_cons.mpr
    exact ⟨fun a ha => Nat.le_of_lt (descending_mem_lt w a ha),ih⟩

theorem smaller_full (a : Nat) (xs : Bits) (h : ∀ b ∈ xs, b < a) :
    smaller a xs = xs.length := by
  induction xs with
  | nil => rfl
  | cons b xs ih =>
    rw [smaller_cons,if_pos (h b (by simp)),ih (fun c hc => h c (List.mem_cons_of_mem b hc))]
    simp [Nat.add_comm]

def pairCount : Nat → Nat
  | 0 => 0
  | w+1 => w + pairCount w

theorem inversions_descending (w : Nat) : inversions (descending w) = pairCount w := by
  induction w with
  | zero => rfl
  | succ w ih =>
    simp only [descending,inversions,pairCount,ih]
    rw [smaller_full w _ (descending_mem_lt w),descending_length]

theorem sorting_gate_lower_bound (w : Nat) (gs : List Nat)
    (hs : (run (descending w) gs).Pairwise (· ≤ ·)) :
    pairCount w ≤ gs.length := by
  have h := inversions_run (descending w) gs
  rwa [inversions_descending,inversions_sorted _ hs,Nat.zero_add] at h

theorem pairCount_double (w : Nat) : 2*pairCount w = w*(w-1) := by
  induction w with
  | zero => rfl
  | succ w ih =>
    cases w with
    | zero => rfl
    | succ w =>
      simp only [pairCount] at *
      simp only [Nat.add_mul,Nat.mul_add,Nat.succ_sub_one] at *
      omega

#print axioms smaller_cons
#print axioms smaller_gate
#print axioms inversions_gate
#print axioms inversions_run
#print axioms smaller_zero_of_sorted
#print axioms inversions_sorted
#print axioms descending_length
#print axioms descending_mem_lt
#print axioms descending_order
#print axioms smaller_full
#print axioms inversions_descending
#print axioms sorting_gate_lower_bound
#print axioms pairCount_double
end PSS.SuffixCut
