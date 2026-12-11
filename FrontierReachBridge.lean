module

public import FullNetworkBridge

@[expose] public section

namespace PSS.SuffixCut

/-- A single chronological event in the full network process. -/
inductive ProcessEvent where
  | functional (g : Nat)
  | blocked (g : Nat)
  | cut (i : Nat)
  deriving DecidableEq, Repr

/-- Reachability after a sequence of full-network events, in reverse
chronological list order. -/
def ReachProcess (h : Nat) : List ProcessEvent → Nat → Prop
  | [], i => i < h
  | e :: es, i =>
      match e with
      | .functional g => ∃ p, ReachProcess h es p ∧ Allowed g p i
      | .blocked _ => ReachProcess h es i
      | .cut j => i ≠ j ∧ ReachProcess h es i

theorem reachProcess_functional_iff (h g : Nat)
    (events : List ProcessEvent) (i : Nat) :
    ReachProcess h (.functional g :: events) i ↔
      ReachProcess h events i ∨
        (i = g + 1 ∧ ReachProcess h events g) ∨
        (i = g ∧ ReachProcess h events (g + 1)) := by
  constructor
  · rintro ⟨p, hp, ha⟩
    unfold Allowed at ha
    rcases ha with hpi | ⟨hpg, hgi⟩ | ⟨hpg, hgi⟩
    · subst i
      exact Or.inl hp
    · subst p
      subst i
      exact Or.inr (Or.inl ⟨rfl, hp⟩)
    · subst p
      subst i
      exact Or.inr (Or.inr ⟨rfl, hp⟩)
  · intro hi
    rcases hi with hp | hp | hp
    · exact ⟨i, hp, Or.inl rfl⟩
    · rcases hp with ⟨he, hp⟩
      rw [he]
      exact ⟨g, hp, Or.inr (Or.inl ⟨rfl, rfl⟩)⟩
    · rcases hp with ⟨he, hp⟩
      rw [he]
      exact ⟨g + 1, hp, Or.inr (Or.inr ⟨rfl, rfl⟩)⟩

theorem reachProcess_blocked_iff (h g : Nat)
    (events : List ProcessEvent) (i : Nat) :
    ReachProcess h (.blocked g :: events) i ↔ ReachProcess h events i := by
  rfl

theorem reachProcess_cut_iff (h j : Nat)
    (events : List ProcessEvent) (i : Nat) :
    ReachProcess h (.cut j :: events) i ↔ i ≠ j ∧ ReachProcess h events i := by
  rfl

/-- Convert a full gate list and active-layer cut into explicit process events.
Cuts at an active time are inserted immediately after that active gate;
blocked gates remain explicit identity events. -/
def expandFullProcess : List GateStatus → Cut → List ProcessEvent
  | [], C => (cutWiresAt 0 C).map ProcessEvent.cut
  | .functional g :: es, C =>
      (cutWiresAt ((activeGates es).length + 1) C).map ProcessEvent.cut ++
        ProcessEvent.functional g :: expandFullProcess es C
  | .blocked g :: es, C =>
      ProcessEvent.blocked g :: expandFullProcess es C

theorem reachProcess_cutList (h : Nat) (cuts : List Nat)
    (events : List ProcessEvent) (i : Nat) :
    ReachProcess h (cuts.map ProcessEvent.cut ++ events) i ↔
      i ∉ cuts ∧ ReachProcess h events i := by
  induction cuts with
  | nil => simp [ReachProcess]
  | cons c cs ih =>
      simp [ReachProcess, ih, List.mem_cons, and_assoc]

theorem reachProcess_expandFull_iff (h : Nat) (C : Cut)
    (events : List GateStatus) (i : Nat) :
    ReachProcess h (expandFullProcess events C) i ↔
      Reach h C (activeGates events) i := by
  induction events generalizing i with
  | nil =>
      have hc := reachProcess_cutList h (cutWiresAt 0 C) [] i
      simpa [expandFullProcess, activeGates, Reach, ReachProcess, mem_cutWiresAt, and_comm] using hc
  | cons e es ih =>
      cases e with
      | functional g =>
          change ReachProcess h
              ((cutWiresAt ((activeGates es).length + 1) C).map ProcessEvent.cut ++
                ProcessEvent.functional g :: expandFullProcess es C) i ↔
            (((activeGates es).length + 1, i) ∉ C ∧
              ∃ p, Reach h C (activeGates es) p ∧ Allowed g p i)
          rw [reachProcess_cutList]
          simp only [ReachProcess, ih]
          rw [mem_cutWiresAt]
      | blocked g =>
          change ReachProcess h
              (ProcessEvent.blocked g :: expandFullProcess es C) i ↔
            Reach h C (activeGates es) i
          simp only [ReachProcess, ih]

end PSS.SuffixCut
