module

public import Lean

@[expose] public section

/-!
PSS geometric quasiplanar graph, Round 02, 2026-12-11.
Round 04: compiled successfully with Lean 4.19.0; this is a partial result.
Gates are listed in reverse chronological order, with zero-based wire indices.
Only functional gates occur here. Blocked gates are identity layers and can be
inserted when translating back to the full time-expanded network.
The cut theorem below is for the specific adjacent-comparator network, not a
formalization of general Menger or the full geometric theorem.
-/
namespace PSS.SuffixCut

abbrev Cut := List (Nat × Nat)

def Allowed (g p i : Nat) : Prop :=
  p = i ∨ (p = g ∧ i = g+1) ∨ (p = g+1 ∧ i = g)

def Reach (h : Nat) (C : Cut) : List Nat → Nat → Prop
  | [], i => i < h ∧ (0,i) ∉ C
  | g::gs, i => (gs.length+1,i) ∉ C ∧
      ∃ p, Reach h C gs p ∧ Allowed g p i

/-- Suffix population of binary compare-exchange, represented recursively. -/
def suffixCount (h : Nat) : List Nat → Nat → Nat
  | [], j => h-j
  | g::gs, j => if j = g+1 then
      min (suffixCount h gs g) (suffixCount h gs (g+2)+1)
    else suffixCount h gs j

/-- More cuts can only remove reachable wires. -/
theorem reach_weaken (h : Nat) (C D : Cut)
    (hsub : ∀ x, x ∈ C → x ∈ D) (gs : List Nat) (i : Nat)
    (hr : Reach h D gs i) : Reach h C gs i := by
  induction gs generalizing i with
  | nil =>
    change i < h ∧ (0,i) ∉ D at hr
    change i < h ∧ (0,i) ∉ C
    exact ⟨hr.1, fun hm => hr.2 (hsub _ hm)⟩
  | cons g gs ih =>
    change (gs.length+1,i) ∉ D ∧ ∃ p, Reach h D gs p ∧ Allowed g p i at hr
    change (gs.length+1,i) ∉ C ∧ ∃ p, Reach h C gs p ∧ Allowed g p i
    obtain ⟨hn,p,hp,ha⟩ := hr
    exact ⟨fun hm => hn (hsub _ hm), p, ih p hp, ha⟩

/-- Constructive cut: cut at most the suffix population, no Menger import.
The exact relation of suffixCount to actual binary comparator output is a
separate bridge lemma, now proved in BinaryBridgeDraft.lean. -/
theorem suffix_cut (h : Nat) (gs : List Nat) (j : Nat) :
    ∃ C : Cut, C.length ≤ suffixCount h gs j ∧
      ∀ i, j ≤ i → ¬ Reach h C gs i := by
  induction gs generalizing j with
  | nil =>
    let C : Cut := (List.range (h-j)).map (fun d => (0,j+d))
    refine ⟨C, ?_, ?_⟩
    · simp [C, suffixCount]
    · intro i hji hr
      change i < h ∧ (0,i) ∉ C at hr
      apply hr.2
      change (0,i) ∈ (List.range (h-j)).map (fun d => (0,j+d))
      apply List.mem_map.mpr
      refine ⟨i-j, List.mem_range.mpr (by omega), ?_⟩
      have he : j+(i-j) = i := by omega
      simp [he]
  | cons g gs ih =>
    by_cases hj : j = g+1
    · subst j
      by_cases hc : suffixCount h gs g ≤ suffixCount h gs (g+2)+1
      · obtain ⟨C,hlen,hcut⟩ := ih g
        refine ⟨C, ?_, ?_⟩
        · simpa [suffixCount, Nat.min_eq_left hc] using hlen
        · intro i hi hr
          change (gs.length+1,i) ∉ C ∧ ∃ p, Reach h C gs p ∧ Allowed g p i at hr
          obtain ⟨_,p,hp,ha⟩ := hr
          apply hcut p _ hp
          unfold Allowed at ha
          rcases ha with he | ⟨he1,he2⟩ | ⟨he1,he2⟩ <;> omega
      · obtain ⟨C,hlen,hcut⟩ := ih (g+2)
        let D : Cut := (gs.length+1,g+1)::C
        refine ⟨D, ?_, ?_⟩
        · have hc' : suffixCount h gs (g+2)+1 ≤ suffixCount h gs g := by omega
          simpa [D, suffixCount, Nat.min_eq_right hc', Nat.succ_eq_add_one] using Nat.succ_le_succ hlen
        · intro i hi hr
          change (gs.length+1,i) ∉ D ∧ ∃ p, Reach h D gs p ∧ Allowed g p i at hr
          obtain ⟨hn,p,hp,ha⟩ := hr
          have hne : i ≠ g+1 := by
            intro he
            subst i
            exact hn (by simp [D])
          have hp' : Reach h C gs p := reach_weaken h C D (by
            intro x hx
            simp [D, hx]) gs p hp
          apply hcut p _ hp'
          unfold Allowed at ha
          rcases ha with he | ⟨he1,he2⟩ | ⟨he1,he2⟩ <;> omega
    · obtain ⟨C,hlen,hcut⟩ := ih j
      refine ⟨C, ?_, ?_⟩
      · simpa [suffixCount, hj] using hlen
      · intro i hi hr
        change (gs.length+1,i) ∉ C ∧ ∃ p, Reach h C gs p ∧ Allowed g p i at hr
        obtain ⟨_,p,hp,ha⟩ := hr
        apply hcut p _ hp
        unfold Allowed at ha
        rcases ha with he | ⟨he1,he2⟩ | ⟨he1,he2⟩ <;> omega

/-- Local identity linking the suffix recursion to a binary gate. -/
theorem binary_local (a b r : Nat) (ha : a ≤ 1) (hb : b ≤ 1) :
    min (r+a+b) (r+1) = r + max a b := by
  have ha' : a = 0 ∨ a = 1 := by omega
  have hb' : b = 0 ∨ b = 1 := by omega
  rcases ha' with rfl | rfl <;> rcases hb' with rfl | rfl <;> omega

/-- The needed separator, if binary sorting fails and the suffix count is < h. -/
theorem separator_of_failure (h j : Nat) (gs : List Nat)
    (hf : suffixCount h gs j < h) :
    ∃ C : Cut, C.length < h ∧ ∀ i, j ≤ i → ¬ Reach h C gs i := by
  obtain ⟨C,hc,hs⟩ := suffix_cut h gs j
  exact ⟨C, by omega, hs⟩

#print axioms reach_weaken
#print axioms suffix_cut
#print axioms binary_local
#print axioms separator_of_failure
end PSS.SuffixCut
