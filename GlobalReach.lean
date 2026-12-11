module

public import ReachSnapshot

@[expose] public section
namespace PSS.FrontierReach
open PSS.SuffixCut PSS.FrontierBudget

def initialSnapshot (h : Nat) : Snapshot :=
  ⟨List.range h, List.nodup_range, 0, 0⟩

def advance (s : Snapshot) : ProcessEvent → Snapshot
  | .functional g => ⟨gateUpdate g s.wires, nodup_gateUpdate g s.wires s.nodup, s.cuts, s.drops⟩
  | .blocked _ => s
  | .cut i => if i ∈ s.wires then
      ⟨cutUpdate i s.wires, nodup_cutUpdate i s.wires s.nodup,
        s.cuts + 1, s.drops + (frontier s.wires - frontier (cutUpdate i s.wires))⟩
    else s

theorem advance_step (s : Snapshot) (e : ProcessEvent) :
    SnapshotStep s e (advance s e) := by
  cases e with
  | functional g => exact .functional rfl rfl rfl
  | blocked g => exact .blocked rfl rfl rfl
  | cut i =>
      by_cases hi : i ∈ s.wires
      · simpa [advance, hi] using
          (SnapshotStep.cutRemoved (s := s)
            (t := ⟨cutUpdate i s.wires, nodup_cutUpdate i s.wires s.nodup,
              s.cuts + 1, s.drops + (frontier s.wires - frontier (cutUpdate i s.wires))⟩)
            hi rfl rfl rfl)
      · simpa [advance, hi] using (SnapshotStep.cutNoop (s := s) (t := s) hi rfl rfl rfl)

def snapshot (h : Nat) : List ProcessEvent → Snapshot
  | [] => initialSnapshot h
  | e :: es => advance (snapshot h es) e

theorem mem_cutUpdate (i x : Nat) (R : List Nat) :
    x ∈ cutUpdate i R ↔ x ≠ i ∧ x ∈ R := by
  simp [cutUpdate, and_comm]

theorem mem_snapshot_iff (h : Nat) (es : List ProcessEvent) (i : Nat) :
    i ∈ (snapshot h es).wires ↔ ReachProcess h es i := by
  induction es generalizing i with
  | nil => simp [snapshot, initialSnapshot, ReachProcess]
  | cons e es ih =>
    cases e with
    | functional g =>
      simp only [snapshot, advance, mem_gateUpdate, ih, reachProcess_functional_iff]
    | blocked g => simp only [snapshot, advance, reachProcess_blocked_iff, ih]
    | cut j =>
      by_cases hj : j ∈ (snapshot h es).wires
      · simp [snapshot, advance, hj, mem_cutUpdate, ih, reachProcess_cut_iff]
      · simp only [snapshot, advance, hj, dite_false, reachProcess_cut_iff]
        constructor
        · intro hm
          refine ⟨?_, (ih i).mp hm⟩
          intro he
          subst i
          exact hj hm
        · intro hm
          exact (ih i).mpr hm.2

theorem snapshot_run (h : Nat) (es : List ProcessEvent) :
    Run (budgetOf (initialSnapshot h)) (budgetOf (snapshot h es)) := by
  induction es with
  | nil => exact Run.refl _
  | cons e es ih =>
    exact Run.next ih (advance_step (snapshot h es) e).toBudgetStep

theorem snapshot_run_append (h : Nat) (later earlier : List ProcessEvent) :
    Run (budgetOf (snapshot h earlier)) (budgetOf (snapshot h (later ++ earlier))) := by
  induction later with
  | nil => exact Run.refl _
  | cons e es ih =>
    exact Run.next ih (advance_step (snapshot h (es ++ earlier)) e).toBudgetStep


theorem card_le_bound (R : List Nat) (B : Nat) (hn : R.Nodup)
    (hb : ∀ i ∈ R, i < B) : R.length ≤ B := by
  induction B generalizing R with
  | zero =>
    cases R with
    | nil => simp
    | cons a as => have := hb a (by simp); omega
  | succ B ih =>
    by_cases hm : B ∈ R
    · have hh := length_cutUpdate_add_one B R hn hm
      have hsmall : ∀ i ∈ cutUpdate B R, i < B := by
        intro i hi
        have hi' := (mem_cutUpdate B i R).mp hi
        have := hb i hi'.2
        omega
      have := ih (cutUpdate B R) (nodup_cutUpdate B R hn) hsmall
      omega
    · have hsmall : ∀ i ∈ R, i < B := by
        intro i hi
        have := hb i hi
        have hne : i ≠ B := fun he => hm (he ▸ hi)
        omega
      have := ih R hn hsmall
      omega

theorem card_le_frontier (R : List Nat) (hn : R.Nodup) :
    R.length ≤ frontier R := by
  apply card_le_bound R (frontier R) hn
  intro i hi
  have := le_frontier_of_mem R i hi
  omega

theorem frontier_range (h : Nat) : frontier (List.range h) = h := by
  induction h with
  | zero => rfl
  | succ h ih => simp [List.range_succ, frontier_append_single, ih]

theorem budget_initial (h : Nat) : budgetOf (initialSnapshot h) = ⟨h,h,0,0⟩ := by
  simp [budgetOf, initialSnapshot, frontier_range]

theorem snapshot_drops_le_cuts (h : Nat) (es : List ProcessEvent) :
    (snapshot h es).drops ≤ (snapshot h es).cuts := by
  have hr := snapshot_run h es
  rw [budget_initial] at hr
  exact drops_le_cuts h hr (card_le_frontier _ (snapshot h es).nodup)

def cutCount : List ProcessEvent → Nat
  | [] => 0
  | .cut _ :: es => cutCount es + 1
  | _ :: es => cutCount es

theorem snapshot_cuts_le_count (h : Nat) (es : List ProcessEvent) :
    (snapshot h es).cuts ≤ cutCount es := by
  induction es with
  | nil => simp [snapshot, initialSnapshot, cutCount]
  | cons e es ih =>
    cases e with
    | functional g => simpa [snapshot, advance, cutCount] using ih
    | blocked g => simpa [snapshot, advance, cutCount] using ih
    | cut i =>
      by_cases hi : i ∈ (snapshot h es).wires
      · simp [snapshot, advance, hi, cutCount]; omega
      · simp [snapshot, advance, hi, cutCount]; omega

theorem snapshot_frontier_bound (h : Nat) (es : List ProcessEvent) (B : Nat)
    (hn : ∀ i, B ≤ i → ¬ ReachProcess h es i) :
    frontier (snapshot h es).wires ≤ B := by
  apply frontier_le_of_forall
  intro i hi
  have hr := (mem_snapshot_iff h es i).mp hi
  by_cases hf : i + 1 ≤ B
  · exact hf
  · exact False.elim (hn i (by omega) hr)

theorem snapshot_never_bottom (h w : Nat) (later earlier : List ProcessEvent)
    (hc : cutCount (later ++ earlier) < h) (hh : h ≤ w)
    (hn : ∀ i, w-h ≤ i → ¬ ReachProcess h (later ++ earlier) i) :
    frontier (snapshot h earlier).wires < w := by
  apply never_bottom (s := budgetOf (snapshot h earlier))
    (t := budgetOf (snapshot h (later ++ earlier))) h w
  · exact snapshot_run_append h later earlier
  · exact snapshot_drops_le_cuts h (later ++ earlier)
  · have := snapshot_cuts_le_count h (later ++ earlier); exact Nat.lt_of_le_of_lt this hc
  · exact snapshot_frontier_bound h (later ++ earlier) (w-h) hn
  · exact hh


theorem cutCount_cutList (cuts : List Nat) (events : List ProcessEvent) :
    cutCount (cuts.map ProcessEvent.cut ++ events) = cuts.length + cutCount events := by
  induction cuts with
  | nil => simp [cutCount]
  | cons c cs ih => simp [cutCount, ih]; omega

def timeCount (C : Cut) (n : Nat) : Nat :=
  (C.filter (fun x => decide (x.1 ≤ n))).length

theorem timeCount_zero (C : Cut) : timeCount C 0 = (cutWiresAt 0 C).length := by
  simp [timeCount, cutWiresAt]

theorem timeCount_succ (C : Cut) (n : Nat) :
    timeCount C (n+1) = timeCount C n + (cutWiresAt (n+1) C).length := by
  induction C with
  | nil => rfl
  | cons x xs ih =>
    by_cases h : x.1 ≤ n
    · have h' : x.1 ≤ n+1 := by omega
      have hne : x.1 ≠ n+1 := by omega
      simp [timeCount, cutWiresAt, h, h', hne] at ih ⊢
      omega
    · by_cases he : x.1 = n+1
      · have h' : x.1 ≤ n+1 := by omega
        simp [timeCount, cutWiresAt, h, h', he] at ih ⊢
        omega
      · have h' : ¬ x.1 ≤ n+1 := by omega
        simp [timeCount, cutWiresAt, h, h', he] at ih ⊢
        omega

theorem cutCount_expand (events : List GateStatus) (C : Cut) :
    cutCount (expandFullProcess events C) = timeCount C (activeGates events).length := by
  induction events with
  | nil =>
    simp only [expandFullProcess, activeGates, List.length_nil]
    have he := cutCount_cutList (cutWiresAt 0 C) []
    simpa [timeCount_zero, cutCount] using he
  | cons e es ih =>
    cases e with
    | blocked g => simpa [expandFullProcess, activeGates, cutCount] using ih
    | functional g =>
      simp only [expandFullProcess, activeGates, List.length_cons, cutCount_cutList, cutCount, ih]
      rw [timeCount_succ]
      omega

theorem cutCount_expand_le (events : List GateStatus) (C : Cut) :
    cutCount (expandFullProcess events C) ≤ C.length := by
  rw [cutCount_expand]
  exact List.length_filter_le _ _

theorem full_descending_failure_never_bottom (xs : Bits) (events : List GateStatus)
    (hd : xs.Pairwise (fun a b => b ≤ a))
    (hg : Legal xs.length (activeGates events))
    (hf : ¬ (run xs (activeGates events)).Pairwise (· ≤ ·)) :
    ∃ h z C, h + z = xs.length ∧ C.length < h ∧
      (∀ x ∈ C, x.1 ≤ (activeGates events).length ∧ x.2 < xs.length) ∧
      (∀ i, z ≤ i → ¬ ReachProcess h (expandFullProcess events C) i) ∧
      (∀ later earlier, expandFullProcess events C = later ++ earlier →
        ¬ ReachProcess h earlier (xs.length - 1)) := by
  obtain ⟨h,z,C,hw,hc,hl,hr⟩ :=
    descending_failure_separator xs (activeGates events) hd hg hf
  have hreach : ∀ i, z ≤ i → ¬ ReachProcess h (expandFullProcess events C) i := by
    intro i hi hp
    exact hr i hi ((reachProcess_expandFull_iff h C events i).mp hp)
  refine ⟨h,z,C,hw,hc,hl,hreach,?_⟩
  intro later earlier he hp
  have hcount := cutCount_expand_le events C
  rw [he] at hcount hreach
  have hfront := snapshot_never_bottom h xs.length later earlier (by omega)
    (by omega) (by intro i hi; exact hreach i (by omega))
  have hm := le_frontier_of_mem _ _ ((mem_snapshot_iff h earlier _).mpr hp)
  omega


theorem run_population {s t : State} (hr : Run s t) :
    s.r + s.c ≤ t.r + t.c := by
  induction hr with
  | refl => omega
  | next _ hstep ih =>
    unfold Step at hstep
    rcases hstep with ⟨a,b,c,d,e⟩ | ⟨a,b,c,d⟩ | he
    · omega
    · omega
    · subst_vars
      exact ih

theorem snapshot_nonempty (h : Nat) (es : List ProcessEvent)
    (hc : cutCount es < h) : 0 < (snapshot h es).wires.length := by
  have hr := snapshot_run h es
  rw [budget_initial] at hr
  have hp := run_population hr
  have hcuts := snapshot_cuts_le_count h es
  change h + 0 ≤ (snapshot h es).wires.length + (snapshot h es).cuts at hp
  omega

def cumulativeJump (h : Nat) : List ProcessEvent → Nat
  | [] => 0
  | e :: es => cumulativeJump h es +
      (frontier (snapshot h es).wires - frontier (snapshot h (e :: es)).wires)

theorem snapshot_drops_eq_jump (h : Nat) (es : List ProcessEvent) :
    (snapshot h es).drops = cumulativeJump h es := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    have hs := (advance_step (snapshot h es) e).toBudgetStep
    change Step (budgetOf (snapshot h es)) (budgetOf (snapshot h (e :: es))) at hs
    unfold Step at hs
    rcases hs with ⟨a,b,c,d,f⟩ | ⟨a,b,c,d⟩ | he
    · change frontier (snapshot h es).wires ≤ frontier (snapshot h (e::es)).wires at b
      change (snapshot h (e::es)).drops = (snapshot h es).drops at f
      simp only [cumulativeJump, f, ih, Nat.sub_eq_zero_of_le b, Nat.add_zero]
    · change (snapshot h (e::es)).drops = (snapshot h es).drops +
        (frontier (snapshot h es).wires - frontier (snapshot h (e::es)).wires) at d
      simp only [cumulativeJump, d, ih]
    · have hm := congrArg State.m he
      have hd := congrArg State.d he
      change frontier (snapshot h (e::es)).wires = frontier (snapshot h es).wires at hm
      change (snapshot h (e::es)).drops = (snapshot h es).drops at hd
      simp only [cumulativeJump, hm, hd, ih, Nat.sub_self, Nat.add_zero]

theorem cumulativeJump_le_count (h : Nat) (es : List ProcessEvent) :
    cumulativeJump h es ≤ cutCount es := by
  rw [← snapshot_drops_eq_jump]
  exact Nat.le_trans (snapshot_drops_le_cuts h es) (snapshot_cuts_le_count h es)

theorem cutCount_append (a b : List ProcessEvent) :
    cutCount (a ++ b) = cutCount a + cutCount b := by
  induction a with
  | nil => simp [cutCount]
  | cons e es ih =>
    cases e <;> simp [cutCount, ih] <;> omega

/-- Both conclusions of the frontier lemma in the explicit finite event model,
with nonemptiness at every time. No geometric realization is asserted. -/
theorem frontier_lemma (h w : Nat) (events : List ProcessEvent)
    (hh : h ≤ w) (hc : cutCount events < h)
    (hn : ∀ i, w-h ≤ i → ¬ ReachProcess h events i) :
    cumulativeJump h events ≤ h-1 ∧
    frontier (snapshot h events).wires ≤ w-h ∧
    ∀ later earlier, events = later ++ earlier →
      0 < (snapshot h earlier).wires.length ∧
      frontier (snapshot h earlier).wires < w := by
  refine ⟨by have := cumulativeJump_le_count h events; omega,
    snapshot_frontier_bound h events (w-h) hn, ?_⟩
  intro later earlier he
  rw [he] at hc hn
  have hc' : cutCount earlier < h := by
    rw [cutCount_append] at hc
    omega
  exact ⟨snapshot_nonempty h earlier hc',
    snapshot_never_bottom h w later earlier hc hh hn⟩

end PSS.FrontierReach
