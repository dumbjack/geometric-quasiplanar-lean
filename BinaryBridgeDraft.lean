module

public import SuffixCutDraft

@[expose] public section

/-! Round 03: bridge from the arithmetic suffix recurrence to actual binary
compare-exchange on finite lists. Core Lean only; compiled with Lean 4.19.0 in Round 04. -/
namespace PSS.SuffixCut

abbrev Bits := List Nat

def binary : Bits → Prop
  | [] => True
  | a :: as => a ≤ 1 ∧ binary as

def pop : Bits → Nat
  | [] => 0
  | a :: as => a + pop as

def suf : Bits → Nat → Nat
  | xs, 0 => pop xs
  | [], _+1 => 0
  | _::xs, j+1 => suf xs j

def gate : Nat → Bits → Bits
  | 0, a::b::xs => min a b :: max a b :: xs
  | g+1, a::xs => a :: gate g xs
  | _, xs => xs

 theorem gate_length (g : Nat) (xs : Bits) : (gate g xs).length = xs.length := by
  induction g generalizing xs with
  | zero => cases xs with
    | nil => rfl
    | cons a xs => cases xs <;> rfl
  | succ g ih => cases xs with
    | nil => rfl
    | cons a xs => simp [gate, ih]

 theorem gate_binary (g : Nat) (xs : Bits) (hb : binary xs) : binary (gate g xs) := by
  induction g generalizing xs with
  | zero => cases xs with
    | nil => exact hb
    | cons a xs => cases xs with
      | nil => exact hb
      | cons b xs =>
        change a ≤ 1 ∧ b ≤ 1 ∧ binary xs at hb
        change min a b ≤ 1 ∧ max a b ≤ 1 ∧ binary xs
        exact ⟨by omega, by omega, hb.2.2⟩
  | succ g ih => cases xs with
    | nil => exact hb
    | cons a xs => exact ⟨hb.1, ih xs hb.2⟩

 theorem gate_pop (g : Nat) (xs : Bits) : pop (gate g xs) = pop xs := by
  induction g generalizing xs with
  | zero => cases xs with
    | nil => rfl
    | cons a xs => cases xs with
      | nil => rfl
      | cons b xs =>
        change min a b + (max a b + pop xs) = a + (b + pop xs)
        omega
  | succ g ih => cases xs with
    | nil => rfl
    | cons a xs => simp [gate, pop, ih]

/-- Actual finite-list suffix count follows the abstract recursion at each legal gate. -/
 theorem gate_suffix (g j : Nat) (xs : Bits) (hb : binary xs)
    (hg : g+1 < xs.length) :
    suf (gate g xs) j = if j = g+1 then
      min (suf xs g) (suf xs (g+2)+1) else suf xs j := by
  induction g generalizing j xs with
  | zero =>
    cases xs with
    | nil => simp at hg
    | cons a xs =>
      cases xs with
      | nil => simp at hg
      | cons b xs =>
        change a ≤ 1 ∧ b ≤ 1 ∧ binary xs at hb
        cases j with
        | zero => simp [suf, gate_pop]
        | succ j =>
          cases j with
          | zero =>
            simp [gate, suf, pop]
            have h := binary_local a b (pop xs) hb.1 hb.2.1
            omega
          | succ j => simp [gate, suf]
  | succ g ih =>
    cases xs with
    | nil => simp at hg
    | cons a xs =>
      have hg' : g+1 < xs.length := by simp at hg; omega
      cases j with
      | zero => simp [suf, gate_pop]
      | succ j =>
        have he := ih j xs hb.2 hg'
        simpa [gate, suf, Nat.succ_eq_add_one, Nat.add_assoc] using he

 def initial : Nat → Nat → Bits
  | 0, z => List.replicate z 0
  | h+1, z => 1 :: initial h z

 theorem initial_length (h z : Nat) : (initial h z).length = h+z := by
  induction h with
  | zero => simp [initial]
  | succ h ih => simp [initial, ih] <;> omega

 theorem zeros_binary (z : Nat) : binary (List.replicate z 0) := by
  induction z with
  | zero => trivial
  | succ z ih => simp [List.replicate_succ, binary, ih]

 theorem initial_binary (h z : Nat) : binary (initial h z) := by
  induction h with
  | zero => exact zeros_binary z
  | succ h ih => exact ⟨by decide, ih⟩

 theorem zeros_pop (z : Nat) : pop (List.replicate z 0) = 0 := by
  induction z with
  | zero => rfl
  | succ z ih => simp [List.replicate_succ, pop, ih]

 theorem zeros_suf (z j : Nat) : suf (List.replicate z 0) j = 0 := by
  induction z generalizing j with
  | zero => cases j <;> rfl
  | succ z ih => cases j with
    | zero => simpa [suf] using zeros_pop (z+1)
    | succ j => simpa [List.replicate_succ, suf] using ih j

 theorem initial_pop (h z : Nat) : pop (initial h z) = h := by
  induction h with
  | zero => exact zeros_pop z
  | succ h ih => simp [initial, pop, ih] <;> omega

 theorem initial_suf (h z j : Nat) : suf (initial h z) j = h-j := by
  induction h generalizing j with
  | zero => simpa [initial] using zeros_suf z j
  | succ h ih => cases j with
    | zero => simpa [suf] using initial_pop (h+1) z
    | succ j => simpa [initial, suf] using ih j

/-- Reverse chronological ordering, matching Reach and suffixCount. -/
 def run (xs : Bits) : List Nat → Bits
  | [] => xs
  | g::gs => gate g (run xs gs)

 theorem run_length (xs : Bits) (gs : List Nat) : (run xs gs).length = xs.length := by
  induction gs with
  | nil => rfl
  | cons g gs ih => simp [run, gate_length, ih]

 theorem run_binary (xs : Bits) (gs : List Nat) (hb : binary xs) : binary (run xs gs) := by
  induction gs with
  | nil => exact hb
  | cons g gs ih => exact gate_binary g _ ih

/-- Complete semantic bridge for legal adjacent gates. -/
 theorem suffixCount_correct (h z : Nat) (gs : List Nat) (j : Nat)
    (hv : ∀ g ∈ gs, g+1 < h+z) :
    suf (run (initial h z) gs) j = suffixCount h gs j := by
  induction gs generalizing j with
  | nil => exact initial_suf h z j
  | cons g gs ih =>
    have htail : ∀ p ∈ gs, p+1 < h+z := by
      intro p hp; exact hv p (List.mem_cons_of_mem g hp)
    have hg : g+1 < (run (initial h z) gs).length := by
      rw [run_length, initial_length]
      exact hv g (by simp)
    have hb := run_binary (initial h z) gs (initial_binary h z)
    change suf (gate g (run (initial h z) gs)) j = suffixCount h (g::gs) j
    rw [gate_suffix g j _ hb hg]
    simp only [suffixCount, ih _ htail]

/-- A genuine binary output with too few ones in its suffix yields a cut. -/
 theorem separator_of_binary_failure (h z : Nat) (gs : List Nat) (j : Nat)
    (hv : ∀ g ∈ gs, g+1 < h+z)
    (hf : suf (run (initial h z) gs) j < h) :
    ∃ C : Cut, C.length < h ∧ ∀ i, j ≤ i → ¬ Reach h C gs i := by
  apply separator_of_failure h j gs
  rw [← suffixCount_correct h z gs j hv]
  exact hf

#print axioms suffixCount_correct
#print axioms separator_of_binary_failure
end PSS.SuffixCut
