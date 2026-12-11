module

public import FrontierReachBridge
public import FrontierBudgetDraft

@[expose] public section

namespace PSS.FrontierReach

open PSS.SuffixCut
open PSS.FrontierBudget

/-- One-based maximum index of a finite set of zero-based wire indices. -/
def frontier : List Nat → Nat
  | [] => 0
  | i :: is => max (i + 1) (frontier is)

theorem le_frontier_of_mem (R : List Nat) (i : Nat) (hi : i ∈ R) :
    i + 1 ≤ frontier R := by
  induction R with
  | nil => simp at hi
  | cons a as ih =>
      simp only [frontier]
      rcases List.mem_cons.mp hi with h | h
      · subst a
        exact Nat.le_max_left _ _
      · exact Nat.le_trans (ih h) (Nat.le_max_right _ _)

theorem frontier_le_of_forall (R : List Nat) (B : Nat)
    (h : ∀ i ∈ R, i + 1 ≤ B) : frontier R ≤ B := by
  induction R with
  | nil => simp [frontier]
  | cons a as ih =>
      simp only [frontier]
      apply (Nat.max_le).2
      constructor
      · exact h a (by simp)
      · apply ih
        intro i hi
        exact h i (by simp [hi])

theorem frontier_append_single (R : List Nat) (x : Nat) :
    frontier (R ++ [x]) = max (frontier R) (x + 1) := by
  induction R with
  | nil => simp [frontier]
  | cons a as ih =>
      simp [frontier, ih, Nat.max_assoc]

def gateUpdate (g : Nat) (R : List Nat) : List Nat :=
  if g ∈ R then
    if g + 1 ∈ R then R else R ++ [g + 1]
  else if g + 1 ∈ R then R ++ [g] else R

def cutUpdate (i : Nat) (R : List Nat) : List Nat :=
  R.filter (fun x => decide (x ≠ i))

theorem mem_gateUpdate (g : Nat) (R : List Nat) (i : Nat) :
    i ∈ gateUpdate g R ↔
      i ∈ R ∨ (i = g + 1 ∧ g ∈ R) ∨ (i = g ∧ g + 1 ∈ R) := by
  by_cases hg : g ∈ R
  · by_cases hg1 : g + 1 ∈ R
    · simp [gateUpdate, hg, hg1]
      intro hi
      rcases hi with hi | hi
      · subst i
        exact hg1
      · subst i
        exact hg
    · simp [gateUpdate, hg, hg1, List.mem_append]
  · by_cases hg1 : g + 1 ∈ R
    · simp [gateUpdate, hg, hg1, List.mem_append]
    · simp [gateUpdate, hg, hg1]

theorem nodup_append_single (R : List Nat) (x : Nat)
    (hR : R.Nodup) (hx : x ∉ R) : (R ++ [x]).Nodup := by
  induction R with
  | nil => simp
  | cons a as ih =>
      have hnd := List.nodup_cons.mp hR
      have hxa : x ∉ as := by
        intro hmem
        exact hx (by simp [hmem])
      have htail := ih hnd.2 hxa
      apply List.nodup_cons.mpr
      constructor
      · intro ha
        have hmem : a ∈ as ++ [x] := ha
        rcases List.mem_append.mp hmem with ha' | ha'
        · exact hnd.1 ha'
        · simp at ha'
          subst a
          exact hx (by simp)
      · exact htail

theorem nodup_gateUpdate (g : Nat) (R : List Nat) (hR : R.Nodup) :
    (gateUpdate g R).Nodup := by
  by_cases hg : g ∈ R <;> by_cases hg1 : g + 1 ∈ R
  · simpa [gateUpdate, hg, hg1] using hR
  · simpa [gateUpdate, hg, hg1] using nodup_append_single R (g + 1) hR hg1
  · simpa [gateUpdate, hg, hg1] using nodup_append_single R g hR hg
  · simpa [gateUpdate, hg, hg1] using hR

theorem nodup_cutUpdate (i : Nat) (R : List Nat) (hR : R.Nodup) :
    (cutUpdate i R).Nodup := by
  induction R with
  | nil => simp [cutUpdate]
  | cons a as ih =>
      have hnd := List.nodup_cons.mp hR
      by_cases ha : a = i
      · subst a
        have heq : cutUpdate i (i :: as) = cutUpdate i as := by
          simp [cutUpdate]
        rw [heq]
        exact ih hnd.2
      · have heq : cutUpdate i (a :: as) = a :: cutUpdate i as := by
          simp [cutUpdate, ha]
        rw [heq]
        apply List.nodup_cons.mpr
        constructor
        · intro hm
          exact hnd.1 (List.mem_filter.mp hm).1
        · exact ih hnd.2

theorem cutUpdate_eq_self_of_not_mem (i : Nat) (R : List Nat)
    (h : i ∉ R) : cutUpdate i R = R := by
  induction R with
  | nil => rfl
  | cons a as ih =>
      have ha : a ≠ i := by
        intro he
        subst a
        exact h (by simp)
      have ht : i ∉ as := by
        intro hm
        exact h (by simp [hm])
      have heq : cutUpdate i (a :: as) = a :: cutUpdate i as := by
        simp [cutUpdate, ha]
      rw [heq, ih ht]

theorem length_cutUpdate_add_one (i : Nat) (R : List Nat)
    (hR : R.Nodup) (hi : i ∈ R) :
    (cutUpdate i R).length + 1 = R.length := by
  induction R with
  | nil => simp at hi
  | cons a as ih =>
      have hnd := List.nodup_cons.mp hR
      by_cases ha : a = i
      · subst a
        have hnot : i ∉ as := hnd.1
        have heq : cutUpdate i (i :: as) = cutUpdate i as := by
          simp [cutUpdate]
        rw [heq, cutUpdate_eq_self_of_not_mem i as hnot]
        simp
      · have hi' : i ∈ as := by
          rcases List.mem_cons.mp hi with h | h
          · exact (ha h.symm).elim
          · exact h
        have htail := ih hnd.2 hi'
        have heq : cutUpdate i (a :: as) = a :: cutUpdate i as := by
          simp [cutUpdate, ha]
        rw [heq]
        simp only [List.length_cons]
        omega



structure Snapshot where
  wires : List Nat
  nodup : wires.Nodup
  cuts : Nat
  drops : Nat

def budgetOf (s : Snapshot) : FrontierBudget.State :=
  ⟨frontier s.wires, s.wires.length, s.cuts, s.drops⟩

/-- The finite reachable-wire set changes locally at each full-network event. -/
inductive SnapshotStep : Snapshot → ProcessEvent → Snapshot → Prop
  | functional {s t : Snapshot} {g : Nat}
      (hw : t.wires = gateUpdate g s.wires)
      (hc : t.cuts = s.cuts)
      (hd : t.drops = s.drops) :
      SnapshotStep s (.functional g) t
  | blocked {s t : Snapshot} {g : Nat}
      (hw : t.wires = s.wires)
      (hc : t.cuts = s.cuts)
      (hd : t.drops = s.drops) :
      SnapshotStep s (.blocked g) t
  | cutRemoved {s t : Snapshot} {i : Nat}
      (hi : i ∈ s.wires)
      (hw : t.wires = cutUpdate i s.wires)
      (hc : t.cuts = s.cuts + 1)
      (hd : t.drops = s.drops + (frontier s.wires - frontier t.wires)) :
      SnapshotStep s (.cut i) t
  | cutNoop {s t : Snapshot} {i : Nat}
      (hi : i ∉ s.wires)
      (hw : t.wires = s.wires)
      (hc : t.cuts = s.cuts)
      (hd : t.drops = s.drops) :
      SnapshotStep s (.cut i) t

theorem frontier_cutUpdate_le (i : Nat) (R : List Nat) :
    frontier (cutUpdate i R) ≤ frontier R := by
  apply frontier_le_of_forall
  intro x hx
  apply le_frontier_of_mem R x
  exact (List.mem_filter.mp hx).1

theorem SnapshotStep.toBudgetStep {s t : Snapshot} {e : ProcessEvent}
    (hst : SnapshotStep s e t) :
    FrontierBudget.Step (budgetOf s) (budgetOf t) := by
  cases hst with
  | functional hw hc hd =>
      rename_i g
      unfold FrontierBudget.Step
      by_cases hg : g ∈ s.wires
      · by_cases hg1 : g + 1 ∈ s.wires
        · simp [budgetOf, hw, hc, hd, gateUpdate, hg, hg1]

        · simp [budgetOf, hw, hc, hd, gateUpdate, hg, hg1,
            frontier_append_single, List.length_append]
          constructor
          · exact Nat.le_max_left _ _
          · have hgm := le_frontier_of_mem s.wires g hg
            have hnew : g + 2 ≤ frontier s.wires + 1 := by omega
            exact (Nat.max_le).2 ⟨Nat.le_succ _, hnew⟩
      · by_cases hg1 : g + 1 ∈ s.wires
        · simp [budgetOf, hw, hc, hd, gateUpdate, hg, hg1,
            frontier_append_single, List.length_append]
          constructor
          · exact Nat.le_max_left _ _
          · have hgm := le_frontier_of_mem s.wires (g + 1) hg1
            have hnew : g + 1 ≤ frontier s.wires + 1 := by omega
            exact (Nat.max_le).2 ⟨Nat.le_succ _, hnew⟩
        · simp [budgetOf, hw, hc, hd, gateUpdate, hg, hg1]

  | blocked hw hc hd =>
      unfold FrontierBudget.Step
      simp [budgetOf, hw, hc, hd]

  | cutRemoved hi hw hc hd =>
      rename_i i
      unfold FrontierBudget.Step
      right
      left
      constructor
      · simpa [budgetOf, hw] using
          length_cutUpdate_add_one i s.wires s.nodup hi
      constructor
      · simpa [budgetOf, hw] using frontier_cutUpdate_le i s.wires
      constructor
      · simp [budgetOf, hc]
      · simp [budgetOf, hw, hd]
  | cutNoop hi hw hc hd =>
      unfold FrontierBudget.Step
      simp [budgetOf, hw, hc, hd]



end PSS.FrontierReach
