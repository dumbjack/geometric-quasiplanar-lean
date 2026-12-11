module

public import GlobalReach

@[expose] public section

namespace PSS.FrontierReach
open PSS.SuffixCut

/-- Full separator and frontier estimate in one theorem, without an additional
separation hypothesis supplied by the caller. -/
theorem descending_failure_frontier (xs : Bits) (events : List GateStatus)
    (hd : xs.Pairwise (fun a b => b ≤ a))
    (hg : Legal xs.length (activeGates events))
    (hf : ¬ (run xs (activeGates events)).Pairwise (· ≤ ·)) :
    ∃ h z C, 0 < h ∧ h + z = xs.length ∧ C.length < h ∧
      (∀ x ∈ C, x.1 ≤ (activeGates events).length ∧ x.2 < xs.length) ∧
      cumulativeJump h (expandFullProcess events C) ≤ h-1 ∧
      frontier (snapshot h (expandFullProcess events C)).wires ≤ z ∧
      (∀ later earlier, expandFullProcess events C = later ++ earlier →
        0 < (snapshot h earlier).wires.length ∧
        frontier (snapshot h earlier).wires < xs.length) := by
  obtain ⟨h,z,C,hw,hc,hl,hr,_⟩ :=
    full_descending_failure_never_bottom xs events hd hg hf
  have hcount := cutCount_expand_le events C
  have hb := frontier_lemma h xs.length (expandFullProcess events C)
    (by omega) (by omega) (by intro i hi; exact hr i (by omega))
  refine ⟨h,z,C,by omega,hw,hc,hl,hb.1,?_,hb.2.2⟩
  have := hb.2.1
  omega

/-- Each downward jump creates distinct tokens labelled by the event time and
the crossed frontier level offset. The event list is reverse chronological. -/
def jumpTokens (h : Nat) : List ProcessEvent → List (Nat × Nat)
  | [] => []
  | e :: es =>
    ((List.range (frontier (snapshot h es).wires -
      frontier (snapshot h (e::es)).wires)).map (fun i => (es.length, i))) ++
      jumpTokens h es

theorem jumpTokens_length (h : Nat) (es : List ProcessEvent) :
    (jumpTokens h es).length = cumulativeJump h es := by
  induction es with
  | nil => rfl
  | cons e es ih => simp [jumpTokens, cumulativeJump, ih, Nat.add_comm]

theorem jumpTokens_time_lt (h : Nat) (es : List ProcessEvent) :
    ∀ a ∈ jumpTokens h es, a.1 < es.length := by
  induction es with
  | nil => simp [jumpTokens]
  | cons e es ih =>
    intro a ha
    simp only [jumpTokens, List.mem_append, List.mem_map, List.mem_range] at ha
    rcases ha with ⟨i,hi,he⟩ | ha
    · subst a
      simp
    · have := ih a ha
      simp only [List.length_cons]
      omega

theorem jumpTokens_nodup (h : Nat) (es : List ProcessEvent) :
    (jumpTokens h es).Nodup := by
  induction es with
  | nil => simp [jumpTokens]
  | cons e es ih =>
    simp only [jumpTokens, List.Nodup, List.pairwise_append]
    refine ⟨?_, ih, ?_⟩
    · rw [List.pairwise_map]
      exact List.Pairwise.imp (R := fun a b : Nat => a ≠ b)
        (S := fun a b : Nat => (es.length, a) ≠ (es.length, b))
        (fun hne he => hne (congrArg Prod.snd he)) List.nodup_range
    · intro a ha b hb he
      obtain ⟨i,hi,rfl⟩ := List.mem_map.mp ha
      subst b
      have := jumpTokens_time_lt h es _ hb
      simp at this

theorem jumpTokens_le_cuts (h : Nat) (es : List ProcessEvent) :
    (jumpTokens h es).length ≤ cutCount es := by
  rw [jumpTokens_length]
  exact cumulativeJump_le_count h es

#print axioms descending_failure_frontier
#print axioms jumpTokens_length
#print axioms jumpTokens_time_lt
#print axioms jumpTokens_nodup
#print axioms jumpTokens_le_cuts

end PSS.FrontierReach
