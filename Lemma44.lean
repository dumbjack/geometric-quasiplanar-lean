module

public import LinePosition

@[expose] public section
namespace PSS.Paper
open PSS.SuffixCut PSS.FrontierReach

/-- The full arrangement has events outside the middle network. Such
events are represented by none, and do not change network reachability. -/
def networkEvents : List (Option ProcessEvent) → List ProcessEvent
  | [] => []
  | none :: es => networkEvents es
  | some e :: es => e :: networkEvents es

theorem networkEvents_append (a b : List (Option ProcessEvent)) :
    networkEvents (a ++ b) = networkEvents a ++ networkEvents b := by
  induction a with
  | nil => rfl
  | cons e es ih => cases e <;> simp [networkEvents, ih]

/-- Time t is measured from the left, whereas the underlying event
lists are stored in reverse chronological order. -/
def stripEvents (es : List (Option ProcessEvent)) (t : Nat) :=
  networkEvents (es.drop (es.length - t))

def m (h : Nat) (es : List (Option ProcessEvent)) (t : Nat) :=
  frontier (snapshot h (stripEvents es t)).wires

def jumpSum (h : Nat) : List (Option ProcessEvent) → Nat
  | [] => 0
  | e :: es => jumpSum h es +
    (frontier (snapshot h (networkEvents es)).wires -
      frontier (snapshot h (networkEvents (e::es))).wires)

theorem jumpSum_eq (h : Nat) (es : List (Option ProcessEvent)) :
    jumpSum h es = cumulativeJump h (networkEvents es) := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    cases e with
    | none => simp [jumpSum, networkEvents, ih]
    | some e => simp [jumpSum, networkEvents, ih, cumulativeJump]

theorem m_zero (h : Nat) (es : List (Option ProcessEvent)) :
    m h es 0 = h := by
  simp [m, stripEvents, networkEvents, snapshot, initialSnapshot, frontier_range]

theorem m_end (h : Nat) (es : List (Option ProcessEvent)) :
    m h es es.length = frontier (snapshot h (networkEvents es)).wires := by
  simp [m, stripEvents]

theorem stripEvents_split (es : List (Option ProcessEvent)) (t : Nat) :
    networkEvents es = networkEvents (es.take (es.length-t)) ++ stripEvents es t := by
  rw [stripEvents, ← networkEvents_append, List.take_append_drop]

/-- The rank m is the actual attained maximum reachable one-based wire. -/
theorem m_is_max (h : Nat) (es : List (Option ProcessEvent)) (t : Nat)
    (hn : 0 < m h es t) :
    (∃ i, ReachProcess h (stripEvents es t) i ∧ i+1 = m h es t) ∧
    ∀ i, ReachProcess h (stripEvents es t) i → i+1 ≤ m h es t := by
  obtain ⟨i,hi,he⟩ := frontier_attained _ hn
  exact ⟨⟨i,(mem_snapshot_iff _ _ _).mp hi,he⟩,
    fun i hr => le_frontier_of_mem _ _ ((mem_snapshot_iff _ _ _).mpr hr)⟩

/-- The sum over all chronological steps of positive decreases, including
artificial time steps outside M. This list recursion is precisely the
sum of (m_previous - m_next)_+ at each event. -/
theorem lemma44 (n k h : Nat) (es : List (Option ProcessEvent))
    (hh : h ≤ 4*n-2*k) (hc : cutCount (networkEvents es) < h)
    (hn : ∀ i, 4*n-2*k-h ≤ i → ¬ ReachProcess h (networkEvents es) i) :
    jumpSum h es ≤ h-1 ∧
    m h es es.length ≤ 4*n-2*k-h ∧
    ∀ t, t ≤ es.length →
      0 < m h es t ∧ m h es t < 4*n-2*k ∧
      (∃ i, ReachProcess h (stripEvents es t) i ∧ i+1 = m h es t) ∧
      (∀ i, ReachProcess h (stripEvents es t) i → i+1 ≤ m h es t) ∧
      ¬ ReachProcess h (stripEvents es t) (4*n-2*k-1) := by
  obtain ⟨hj,he,ha⟩ := frontier_lemma h (4*n-2*k) (networkEvents es) hh hc hn
  refine ⟨by simpa [jumpSum_eq] using hj,by simpa [m_end] using he,?_⟩
  intro t ht
  obtain ⟨hnon,hlt⟩ := ha _ _ (stripEvents_split es t)
  have hpos : 0 < m h es t := by
    have hb := card_le_frontier _ (snapshot h (stripEvents es t)).nodup
    change 0 < frontier (snapshot h (stripEvents es t)).wires
    omega
  obtain ⟨hat,hmax⟩ := m_is_max h es t hpos
  refine ⟨hpos,hlt,hat,hmax,?_⟩
  intro hr
  have hb := hmax (4*n-2*k-1) hr
  change 4*n-2*k-1+1 ≤ frontier (snapshot h (stripEvents es t)).wires at hb
  change frontier (snapshot h (stripEvents es t)).wires < 4*n-2*k at hlt
  omega

#print axioms networkEvents_append
#print axioms jumpSum_eq
#print axioms m_zero
#print axioms m_end
#print axioms stripEvents_split
#print axioms m_is_max
#print axioms lemma44

theorem m_cons_earlier (h : Nat) (e : Option ProcessEvent)
    (es : List (Option ProcessEvent)) (t : Nat) (ht : t ≤ es.length) :
    m h (e::es) t = m h es t := by
  unfold m stripEvents
  rw [List.length_cons, show es.length + 1 - t = (es.length - t)+1 by omega,
    List.drop_succ_cons]

theorem sum_append_nat (a b : List Nat) : (a++b).sum = a.sum + b.sum := by
  induction a with
  | nil => simp
  | cons x xs ih => simp [ih, Nat.add_assoc]

/-- The paper's sum indexed by t=1,...,T, with positive part represented
by truncated natural subtraction. -/
theorem jumpSum_indexed (h : Nat) (es : List (Option ProcessEvent)) :
    jumpSum h es =
      ((List.range es.length).map (fun t => m h es t - m h es (t+1))).sum := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    rw [List.length_cons, List.range_succ, List.map_append, sum_append_nat]
    have he : (List.range es.length).map
        (fun t => m h (e::es) t - m h (e::es) (t+1)) =
        (List.range es.length).map (fun t => m h es t - m h es (t+1)) := by
      apply List.map_congr_left
      intro t ht
      have ht' := List.mem_range.mp ht
      rw [m_cons_earlier h e es t (by omega),m_cons_earlier h e es (t+1) (by omega)]
    rw [he, ← ih]
    simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.add_zero]
    rw [m_cons_earlier h e es es.length (by omega), m_end,
      ← List.length_cons (a := e), m_end]
    rfl

theorem lemma44_indexed (n k h : Nat) (es : List (Option ProcessEvent))
    (hh : h ≤ 4*n-2*k) (hc : cutCount (networkEvents es) < h)
    (hn : ∀ i, 4*n-2*k-h ≤ i → ¬ ReachProcess h (networkEvents es) i) :
    ((List.range es.length).map (fun t => m h es t - m h es (t+1))).sum ≤ h-1 := by
  rw [← jumpSum_indexed]
  exact (lemma44 n k h es hh hc hn).1

#print axioms m_cons_earlier
#print axioms sum_append_nat
#print axioms jumpSum_indexed
#print axioms lemma44_indexed


theorem networkEvents_some (es : List ProcessEvent) :
    networkEvents (es.map some) = es := by
  induction es with
  | nil => rfl
  | cons e es ih => simp [networkEvents, ih]

/-- Discharge the separator assumptions by the earlier certified finite
cut construction, when the descending input fails to sort. -/
theorem lemma44_separator_from_failure (n k : Nat) (xs : Bits)
    (events : List GateStatus)
    (hw : xs.length = 4*n-2*k)
    (hd : xs.Pairwise (fun a b => b ≤ a))
    (hg : Legal xs.length (activeGates events))
    (hf : ¬ (run xs (activeGates events)).Pairwise (· ≤ ·)) :
    ∃ h C, 0 < h ∧ h ≤ 4*n-2*k ∧ C.length < h ∧
      cutCount (networkEvents ((expandFullProcess events C).map some)) < h ∧
      (∀ i, 4*n-2*k-h ≤ i →
        ¬ ReachProcess h (networkEvents ((expandFullProcess events C).map some)) i) := by
  obtain ⟨h,z,C,hw',hc,hl,hr,_⟩ :=
    full_descending_failure_never_bottom xs events hd hg hf
  refine ⟨h,C,by omega,by omega,hc,?_,?_⟩
  · rw [networkEvents_some]
    have := cutCount_expand_le events C
    omega
  · rw [networkEvents_some]
    intro i hi
    exact hr i (by omega)

#print axioms networkEvents_some
#print axioms lemma44_separator_from_failure

end PSS.Paper
