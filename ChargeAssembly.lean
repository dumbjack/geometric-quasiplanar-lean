module

public import ChargeExistence

@[expose] public section
namespace PSS.Charging
open PSS.FrontierReach

theorem charge_list_bound (M : Model) (objects : List Line) (marks : List Mark)
    (hn : objects.Nodup)
    (he : ∀ a ∈ objects, ∃ p, Charge M a p)
    (hp : ∀ p : Mark, M.P p.1 p.2 → p ∈ marks) :
    objects.length ≤ marks.length := by
  classical
  let charge : Line → Mark := fun a =>
    if ha : ∃ p, Charge M a p then Classical.choose ha else (black 0,0)
  have hc : ∀ a ∈ objects, Charge M a (charge a) := by
    intro a ha
    change Charge M a (if ha : ∃ p, Charge M a p then Classical.choose ha else (black 0,0))
    rw [dif_pos (he a ha)]
    exact Classical.choose_spec (he a ha)
  have hm : (objects.map charge).Nodup := by
    induction objects with
    | nil => simp
    | cons a as ih =>
      have h := List.nodup_cons.mp hn
      simp only [List.map_cons,List.nodup_cons]
      refine ⟨?_,?_⟩
      · intro hb
        obtain ⟨b,hb,hba⟩ := List.mem_map.mp hb
        have heq := charge_injective M (hc b (by simp [hb])) (hba ▸ hc a (by simp))
        subst b
        exact h.1 hb
      · exact ih h.2
          (fun b hb => he b (by simp [hb]))
          (fun b hb => hc b (by simp [hb]))
  have hs : ∀ p ∈ objects.map charge, p ∈ marks := by
    intro p h
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp h
    exact hp _ (charge_valid M (hc a ha))
  have h := nodup_subset_length _ _ hm hs
  simpa using h

noncomputable def goodList (M : Model) (I : List Nat) : List Nat := by
  classical
  exact I.filter (fun u => decide (Good M u))

noncomputable def rejectedList (M : Model) (I : List Nat) : List Nat := by
  classical
  exact I.filter (fun u => decide (¬Good M u))

theorem mem_goodList (M : Model) (I : List Nat) (u : Nat) :
    u ∈ goodList M I ↔ u ∈ I ∧ Good M u := by
  classical
  simp [goodList]

theorem mem_rejectedList (M : Model) (I : List Nat) (u : Nat) :
    u ∈ rejectedList M I ↔ u ∈ I ∧ ¬Good M u := by
  classical
  simp [rejectedList]

theorem good_rejected_length (M : Model) (I : List Nat) :
    (goodList M I).length + (rejectedList M I).length = I.length := by
  classical
  induction I with
  | nil => simp [goodList,rejectedList]
  | cons u us ih =>
    by_cases h : Good M u <;>
      simp [goodList,rejectedList,h] at * <;> omega

theorem rejected_nodup (M : Model) (I : List Nat) (hn : I.Nodup) :
    (rejectedList M I).Nodup := by
  classical
  induction I with
  | nil => simp [rejectedList]
  | cons u us ih =>
    have h := List.nodup_cons.mp hn
    by_cases hg : Good M u
    · simpa [rejectedList,hg] using ih h.2
    · simp [rejectedList,hg,List.nodup_cons]
      refine ⟨?_,?_⟩
      · exact fun hx => h.1 hx
      · simpa [rejectedList] using ih h.2

theorem good_nodup (M : Model) (I : List Nat) (hn : I.Nodup) :
    (goodList M I).Nodup := by
  classical
  induction I with
  | nil => simp [goodList]
  | cons u us ih =>
    have h := List.nodup_cons.mp hn
    by_cases hg : Good M u
    · simp [goodList,hg,List.nodup_cons]
      refine ⟨?_,?_⟩
      · exact fun hx => h.1 hx
      · simpa [goodList] using ih h.2
    · simpa [goodList,hg] using ih h.2

theorem charged_objects_bound (M : Model) (F : EndpointFacts M)
    (I : List Nat) (marks : List Mark) (hn : I.Nodup)
    (hi : ∀ u ∈ I, M.initial u)
    (hp : ∀ p : Mark, M.P p.1 p.2 → p ∈ marks) :
    I.length + (rejectedList M I).length ≤ marks.length := by
  let objects := I.map grey ++ (rejectedList M I).map black
  have hnd : objects.Nodup := by
    simp only [objects,List.Nodup,List.pairwise_append,List.pairwise_map]
    refine ⟨?_,?_,?_⟩
    · exact List.Pairwise.imp (R := fun a b : Nat => a ≠ b)
        (S := fun a b : Nat => grey a ≠ grey b)
        (fun hne he => hne (congrArg Prod.snd he)) hn
    · exact List.Pairwise.imp (R := fun a b : Nat => a ≠ b)
        (S := fun a b : Nat => black a ≠ black b)
        (fun hne he => hne (congrArg Prod.snd he)) (rejected_nodup M I hn)
    · intro a ha b hb he
      obtain ⟨u,_,rfl⟩ := List.mem_map.mp ha
      obtain ⟨v,_,rfl⟩ := List.mem_map.mp hb
      have hh := congrArg Prod.fst he
      simp [grey,black] at hh
  have hex : ∀ a ∈ objects, ∃ p, Charge M a p := by
    intro a ha
    rcases List.mem_append.mp ha with ha | ha
    · obtain ⟨u,hu,rfl⟩ := List.mem_map.mp ha
      exact grey_charge M F u (hi u hu)
    · obtain ⟨u,hu,rfl⟩ := List.mem_map.mp ha
      have h := (mem_rejectedList M I u).mp hu
      exact rejected_charge M F u (hi u h.1) h.2
  have h := charge_list_bound M objects marks hnd hex hp
  simpa [objects] using h

/-- Lemma 4.6 counting conclusion in the abstract marked-line model. -/
theorem good_at_least_k (M : Model) (F : EndpointFacts M)
    (I : List Nat) (marks : List Mark) (k h : Nat)
    (hn : I.Nodup) (hi : ∀ u ∈ I, M.initial u)
    (hp : ∀ p : Mark, M.P p.1 p.2 → p ∈ marks)
    (hsize : I.length = (k+h)/2) (hh : 0 < h)
    (hbudget : marks.length ≤ h-1) :
    k ≤ (goodList M I).length := by
  have h1 := charged_objects_bound M F I marks hn hi hp
  have h2 := good_rejected_length M I
  omega

#print axioms charge_list_bound
#print axioms mem_goodList
#print axioms mem_rejectedList
#print axioms good_rejected_length
#print axioms rejected_nodup
#print axioms good_nodup
#print axioms charged_objects_bound
#print axioms good_at_least_k
end PSS.Charging
