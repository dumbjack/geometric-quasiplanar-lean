module

public import Lean

@[expose] public section

/-! PSS Round 04, verified arithmetic kernel of Lemma 4.4.
The mapping from a finite reachable wire set to these abstract state transitions
is still a separate proof obligation. Compiled with Lean 4.19.0. -/
namespace PSS.FrontierBudget

structure State where
  m : Nat -- largest reachable wire (one-based)
  r : Nat -- number of reachable wires
  c : Nat -- effective cuts so far
  d : Nat -- cumulative downward jumps in the index m

/-- A step either adds one reachable wire, deletes one, or does nothing.
The successor bound on an increase of the maximum follows from adjacency. -/
def Step (s t : State) : Prop :=
  (t.r = s.r+1 ∧ s.m ≤ t.m ∧ t.m ≤ s.m+1 ∧ t.c = s.c ∧ t.d = s.d) ∨
  (t.r+1 = s.r ∧ t.m ≤ s.m ∧ t.c = s.c+1 ∧ t.d = s.d+(s.m-t.m)) ∨
  t = s

/-- Potential m-r absorbs large upward jumps of the frontier. -/
theorem budget_step (s t : State) (hs : s.d+s.m ≤ s.c+s.r)
    (hst : Step s t) : t.d+t.m ≤ t.c+t.r := by
  unfold Step at hst
  rcases hst with ⟨h1,h2,h3,h4,h5⟩ | ⟨h1,h2,h3,h4⟩ | h
  · omega
  · omega
  · subst t
    exact hs

inductive Run : State → State → Prop
  | refl (s : State) : Run s s
  | next {s t u : State} : Run s t → Step t u → Run s u

theorem run_budget {s t : State} (hr : Run s t)
    (hs : s.d+s.m ≤ s.c+s.r) : t.d+t.m ≤ t.c+t.r := by
  induction hr with
  | refl => exact hs
  | next _ hstep ih => exact budget_step _ _ ih hstep

theorem step_drop (s t : State) (hst : Step s t) :
    s.d ≤ t.d ∧ s.m + s.d ≤ t.m + t.d := by
  unfold Step at hst
  rcases hst with ⟨h1,h2,h3,h4,h5⟩ | ⟨h1,h2,h3,h4⟩ | h
  · omega
  · omega
  · subst t
    omega

/-- Net index decrease cannot exceed the total decrease budget. -/
theorem run_drop {s t : State} (hr : Run s t) :
    s.m + s.d ≤ t.m + t.d := by
  induction hr with
  | refl => omega
  | next _ hstep ih => exact Nat.le_trans ih (step_drop _ _ hstep).2

/-- Lemma 4.4(i) at the abstract-state level. -/
theorem drops_le_cuts {s : State} (h : Nat)
    (hr : Run ⟨h,h,0,0⟩ s) (hcard : s.r ≤ s.m) : s.d ≤ s.c := by
  have hb := run_budget hr (by simp)
  omega

/-- Lemma 4.4(ii) for an intermediate state s and final state t. -/
theorem never_bottom {s t : State} (h w : Nat)
    (hr : Run s t) (hdrop : t.d ≤ t.c) (hcuts : t.c < h)
    (hfinal : t.m ≤ w-h) (hh : h ≤ w) : s.m < w := by
  have hd := run_drop hr
  omega

#print axioms budget_step
#print axioms drops_le_cuts
#print axioms never_bottom
end PSS.FrontierBudget
