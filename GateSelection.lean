module

public import FirstExitSides

@[expose] public section
namespace PSS.Trace
open PSS.Charging

structure Gate where
  u : Nat
  v : Nat
  t : Nat
  deriving DecidableEq

/-- The exact order property needed by the dual intersection criterion. -/
def MutualSides (A : Trace) (a b : Gate) : Prop :=
  Above A (black b.u) a.t ∧ ¬ Above A (black b.v) a.t ∧
  ¬ Above A (black a.u) b.t ∧ Above A (black a.v) b.t

theorem ordered_mutual_sides (A : Trace) (R : RoleSeparated A) (G : Partners A)
    (a b : Gate) (hia : A.initial a.u) (hib : A.initial b.u)
    (hga : Good (model A R) a.u) (hgb : Good (model A R) b.u)
    (hfa : FirstBlocked A a.u a.v a.t) (hfb : FirstBlocked A b.u b.v b.t)
    (hne : a.u ≠ b.u) :
    (a.t < b.t ∧ MutualSides A a b) ∨ (b.t < a.t ∧ MutualSides A b a) := by
  have ht := first_times_distinct A hfa.1 hfb.1 hne
  rcases Nat.lt_or_gt_of_ne ht with h | h
  · exact Or.inl ⟨h,four_sides A R G hia hib hga hgb hfa hfb hne h⟩
  · exact Or.inr ⟨h,four_sides A R G hib hia hgb hga hfb hfa (Ne.symm hne) h⟩

noncomputable def chooseGate (A : Trace) (u : Nat) : Gate := by
  classical
  exact if h : ∃ v t, FirstBlocked A u v t then
    ⟨u,Classical.choose h,Classical.choose (Classical.choose_spec h)⟩
  else ⟨u,0,0⟩

theorem chooseGate_u (A : Trace) (u : Nat) : (chooseGate A u).u = u := by
  classical
  unfold chooseGate
  split <;> rfl

theorem chooseGate_first (A : Trace) (R : RoleSeparated A) {u}
    (hi : A.initial u) (hg : Good (model A R) u) :
    FirstBlocked A (chooseGate A u).u (chooseGate A u).v (chooseGate A u).t := by
  classical
  unfold chooseGate
  rw [dif_pos (first_blocked_exists A R hi hg)]
  exact Classical.choose_spec (Classical.choose_spec (first_blocked_exists A R hi hg))

theorem pairwise_gates (A : Trace) (R : RoleSeparated A) (G : Partners A)
    (I : List Nat) (hn : I.Nodup) (hi : ∀ u ∈ I, A.initial u) :
    ∃ gates : List Gate, gates.length = (goodList (model A R) I).length ∧
      gates.Nodup ∧ (∀ a ∈ gates, FirstBlocked A a.u a.v a.t) ∧
      gates.Pairwise (fun a b => (a.t < b.t ∧ MutualSides A a b) ∨
        (b.t < a.t ∧ MutualSides A b a)) := by
  let L := goodList (model A R) I
  let gates := L.map (chooseGate A)
  have hL := good_nodup (model A R) I hn
  have hgood : ∀ u ∈ L, A.initial u ∧ Good (model A R) u := by
    intro u hu
    have hh := (mem_goodList (model A R) I u).mp hu
    exact ⟨hi u hh.1,hh.2⟩
  refine ⟨gates,by simp [gates,L],?_,?_,?_⟩
  · simp only [gates,List.Nodup,List.pairwise_map]
    apply List.Pairwise.imp (R := fun a b : Nat => a ≠ b) _ hL
    intro a b hab he
    apply hab
    simpa [chooseGate_u] using congrArg Gate.u he
  · intro a ha
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp ha
    exact chooseGate_first A R (hgood u hu).1 (hgood u hu).2
  · simp only [gates,List.pairwise_map]
    apply List.Pairwise.imp_of_mem (R := fun a b : Nat => a ≠ b) _ hL
    intro u v hu hv huv
    have h1 := hgood u hu
    have h2 := hgood v hv
    apply ordered_mutual_sides A R G
    · simpa [chooseGate_u] using h1.1
    · simpa [chooseGate_u] using h2.1
    · simpa [chooseGate_u] using h1.2
    · simpa [chooseGate_u] using h2.2
    · exact chooseGate_first A R h1.1 h1.2
    · exact chooseGate_first A R h2.1 h2.2
    · simpa [chooseGate_u] using huv

#print axioms ordered_mutual_sides
#print axioms chooseGate_u
#print axioms chooseGate_first
#print axioms pairwise_gates
end PSS.Trace
