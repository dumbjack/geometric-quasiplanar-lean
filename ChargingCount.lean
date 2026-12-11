module

public import MarkBudget

@[expose] public section
namespace PSS.FrontierReach
open PSS.SuffixCut

/-- A finite injection from a duplicate-free list into another list bounds
its cardinality. Erasure proves this without a finite-set library. -/
theorem nodup_subset_length {α : Type} [BEq α] [LawfulBEq α]
    (A B : List α) (hn : A.Nodup) (hs : ∀ a ∈ A, a ∈ B) :
    A.length ≤ B.length := by
  induction A generalizing B with
  | nil => simp
  | cons a as ih =>
    have ha := hs a (by simp)
    have hn' := List.nodup_cons.mp hn
    have hsub : ∀ b ∈ as, b ∈ B.erase a := by
      intro b hb
      have hne : b ≠ a := by
        intro he
        subst b
        exact hn'.1 hb
      exact (List.mem_erase_of_ne hne).mpr (hs b (by simp [hb]))
    have h := ih (B.erase a) hn'.2 hsub
    rw [List.length_erase_of_mem ha] at h
    have := List.length_pos_of_mem ha
    simp only [List.length_cons]
    omega

/-- The counting half of a charging proof: distinct charged objects, with
charges injective on that list, consume at most the available jump tokens.
This does not construct the paper's geometric charging map. -/
theorem charge_length_le_jump {α : Type} (objects : List α)
    (charge : α → Nat × Nat) (hn : objects.Nodup)
    (hinj : ∀ a ∈ objects, ∀ b ∈ objects, charge a = charge b → a = b)
    (hvalid : ∀ a ∈ objects, charge a ∈ jumpTokens h es) :
    objects.length ≤ cumulativeJump h es := by
  have hm : (objects.map charge).Nodup := by
    induction objects with
    | nil => simp
    | cons a as ih =>
      have hn' := List.nodup_cons.mp hn
      simp only [List.map_cons, List.nodup_cons]
      refine ⟨?_, ?_⟩
      · intro ha
        obtain ⟨b,hb,he⟩ := List.mem_map.mp ha
        have hba := hinj b (by simp [hb]) a (by simp) he
        subst b
        exact hn'.1 hb
      · exact ih hn'.2
          (by intro b hb c hc he; exact hinj b (by simp [hb]) c (by simp [hc]) he)
          (by intro b hb; exact hvalid b (by simp [hb]))
  have hs : ∀ b ∈ objects.map charge, b ∈ jumpTokens h es := by
    intro b hb
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hb
    exact hvalid a ha
  have hb := nodup_subset_length _ _ hm hs
  rw [List.length_map, jumpTokens_length] at hb
  exact hb

theorem charge_length_le_budget {α : Type} (objects : List α)
    (charge : α → Nat × Nat) (hn : objects.Nodup)
    (hinj : ∀ a ∈ objects, ∀ b ∈ objects, charge a = charge b → a = b)
    (hvalid : ∀ a ∈ objects, charge a ∈ jumpTokens h es)
    (hc : cutCount es < h) : objects.length ≤ h - 1 := by
  have ha := charge_length_le_jump objects charge hn hinj hvalid
  have hb := cumulativeJump_le_count h es
  omega

#print axioms nodup_subset_length
#print axioms charge_length_le_jump
#print axioms charge_length_le_budget

end PSS.FrontierReach
