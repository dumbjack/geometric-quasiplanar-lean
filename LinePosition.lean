module

public import ChargingCount

@[expose] public section
namespace PSS.FrontierReach
open PSS.SuffixCut

/-- Positions of a physical line after an adjacent transposition. -/
def swapPosition (g i : Nat) : Nat :=
  if i = g then g+1 else if i = g+1 then g else i

theorem swapPosition_involutive (g i : Nat) :
    swapPosition g (swapPosition g i) = i := by
  by_cases h : i = g
  · subst i
    simp [swapPosition]
  · by_cases h' : i = g+1
    · subst i
      simp [swapPosition]
    · simp [swapPosition, h, h']

/-- Every nonzero frontier has a reachable wire immediately above it. -/
theorem frontier_attained (R : List Nat) (hp : 0 < frontier R) :
    ∃ i ∈ R, i+1 = frontier R := by
  induction R with
  | nil => simp [frontier] at hp
  | cons a as ih =>
    by_cases h : frontier as ≤ a+1
    · exact ⟨a, by simp, by simp [frontier, Nat.max_eq_left h]⟩
    · have he : a+1 ≤ frontier as := by omega
      obtain ⟨i,hi,heq⟩ := ih (by omega)
      exact ⟨i, by simp [hi], by simpa [frontier, Nat.max_eq_right he] using heq⟩

theorem frontier_gate_ge (g : Nat) (R : List Nat) :
    frontier R ≤ frontier (gateUpdate g R) := by
  apply frontier_le_of_forall
  intro i hi
  exact le_frontier_of_mem _ _ ((mem_gateUpdate g R i).mpr (Or.inl hi))

/-- At a functional comparator, a physical line above the frontier cannot
cross to the below-frontier side, even though its rank may change. -/
theorem functional_preserves_above (g i : Nat) (R : List Nat)
    (hi : i < frontier R) :
    swapPosition g i < frontier (gateUpdate g R) := by
  have hm := frontier_gate_ge g R
  by_cases h : i = g
  · subst i
    simp [swapPosition]
    by_cases h' : g+1 < frontier R
    · omega
    · have hf : frontier R = g+1 := by omega
      obtain ⟨j,hj,hje⟩ := frontier_attained R (by omega)
      have he : j = g := by omega
      subst j
      have hh : g+1 ∈ gateUpdate g R :=
        (mem_gateUpdate g R (g+1)).mpr (Or.inr (Or.inl ⟨rfl,hj⟩))
      have := le_frontier_of_mem _ _ hh
      omega
  · by_cases h' : i = g+1
    · subst i
      simp [swapPosition] at *
      omega
    · simp [swapPosition, h, h']
      omega

/-- A physical line crosses from above to below at an identity/blocked
comparator iff it was on the upper swapped wire and the frontier lies
exactly between the two wires. -/
theorem blocked_above_to_below_iff (g i m : Nat) :
    (i < m ∧ m ≤ swapPosition g i) ↔ i = g ∧ m = g+1 := by
  by_cases h : i = g
  · subst i
    simp [swapPosition]
    omega
  · by_cases h' : i = g+1
    · subst i
      simp [swapPosition] at *
      omega
    · simp [swapPosition, h, h']

/-- Rank stays fixed at a cut; every line leaving the upper side lies in
the exact band swept out by the upward jump. -/
theorem cut_band_iff (i : Nat) (R S : List Nat) :
    (i < frontier R ∧ frontier S ≤ i) ↔
      ∃ j < frontier R - frontier S, i = frontier S + j := by
  constructor
  · intro h
    exact ⟨i-frontier S,by omega,by omega⟩
  · rintro ⟨j,hj,rfl⟩
    omega


/-- The line-position semantics of the full process (including identity
gates in the reachability model, which still swap physical line positions). -/
def movePosition (e : ProcessEvent) (i : Nat) : Nat :=
  match e with
  | .functional g => swapPosition g i
  | .blocked g => swapPosition g i
  | .cut _ => i

def linePosition (i : Nat) : List ProcessEvent → Nat
  | [] => i
  | e :: es => movePosition e (linePosition i es)

theorem movePosition_injective (e : ProcessEvent) {i j : Nat}
    (he : movePosition e i = movePosition e j) : i = j := by
  cases e with
  | functional g =>
    have hh := congrArg (swapPosition g) he
    simpa [movePosition, swapPosition_involutive] using hh
  | blocked g =>
    have hh := congrArg (swapPosition g) he
    simpa [movePosition, swapPosition_involutive] using hh
  | cut k => exact he

theorem linePosition_injective (es : List ProcessEvent) {i j : Nat}
    (he : linePosition i es = linePosition j es) : i = j := by
  induction es with
  | nil => exact he
  | cons e es ih =>
    exact ih (movePosition_injective e he)

/-- A physical line exiting the above-frontier region at a cut can be
charged to a concrete token, not just an abstract upper bound. -/
theorem cut_exit_token (h k i : Nat) (es : List ProcessEvent)
    (ha : linePosition i es < frontier (snapshot h es).wires)
    (hb : frontier (snapshot h (.cut k :: es)).wires ≤ linePosition i (.cut k :: es)) :
    (es.length, linePosition i es - frontier (snapshot h (.cut k :: es)).wires) ∈
      jumpTokens h (.cut k :: es) := by
  change frontier (snapshot h (.cut k :: es)).wires ≤ linePosition i es at hb
  apply List.mem_append_left
  apply List.mem_map.mpr
  refine ⟨linePosition i es - frontier (snapshot h (.cut k :: es)).wires, ?_, rfl⟩
  apply List.mem_range.mpr
  omega

/-- Distinct exiting lines at one cut receive different tokens. -/
theorem cut_exit_token_injective (h k i j : Nat) (es : List ProcessEvent)
    (hi : frontier (snapshot h (.cut k :: es)).wires ≤ linePosition i es)
    (hj : frontier (snapshot h (.cut k :: es)).wires ≤ linePosition j es)
    (he : linePosition i es - frontier (snapshot h (.cut k :: es)).wires =
          linePosition j es - frontier (snapshot h (.cut k :: es)).wires) :
    i = j := by
  apply linePosition_injective es
  omega

/-- Exact discrete exit dichotomy. At a functional comparison an exit
is impossible; at a blocked comparison it identifies the boundary pair;
at a cut it is certified by a jump token. -/
theorem exit_dichotomy (h i : Nat) (e : ProcessEvent) (es : List ProcessEvent)
    (ha : linePosition i es < frontier (snapshot h es).wires)
    (hb : frontier (snapshot h (e :: es)).wires ≤ linePosition i (e :: es)) :
    (∃ g, e = .blocked g ∧ linePosition i es = g ∧
      frontier (snapshot h es).wires = g+1) ∨
    (∃ k, e = .cut k ∧
      (es.length, linePosition i es - frontier (snapshot h (e :: es)).wires) ∈
        jumpTokens h (e :: es)) := by
  cases e with
  | functional g =>
    have hp := functional_preserves_above g (linePosition i es) (snapshot h es).wires ha
    change frontier (gateUpdate g (snapshot h es).wires) ≤ swapPosition g (linePosition i es) at hb
    omega
  | blocked g =>
    change frontier (snapshot h es).wires ≤ swapPosition g (linePosition i es) at hb
    have hp := (blocked_above_to_below_iff g (linePosition i es) _).mp ⟨ha,hb⟩
    exact Or.inl ⟨g,rfl,hp⟩
  | cut k => exact Or.inr ⟨k,rfl,cut_exit_token h k i es ha hb⟩


theorem jumpTokens_mem_extend (h : Nat) (later earlier : List ProcessEvent)
    (token : Nat × Nat) (hm : token ∈ jumpTokens h earlier) :
    token ∈ jumpTokens h (later ++ earlier) := by
  induction later with
  | nil => exact hm
  | cons e es ih =>
    exact List.mem_append_right _ ih

/-- If a physical line starts above the frontier and ends below it,
there exists a chronological boundary event at which it exits. -/
theorem exists_exit (h i : Nat) (events : List ProcessEvent)
    (ha : i < h)
    (hb : frontier (snapshot h events).wires ≤ linePosition i events) :
    ∃ later e earlier, events = later ++ e :: earlier ∧
      linePosition i earlier < frontier (snapshot h earlier).wires ∧
      frontier (snapshot h (e :: earlier)).wires ≤ linePosition i (e :: earlier) := by
  induction events with
  | nil =>
    simp [snapshot, initialSnapshot, frontier_range, linePosition] at hb
    omega
  | cons e es ih =>
    by_cases ht : linePosition i es < frontier (snapshot h es).wires
    · exact ⟨[],e,es,rfl,ht,hb⟩
    · obtain ⟨later,e',earlier,he,h1,h2⟩ := ih (by omega)
      exact ⟨e::later,e',earlier,by simp [he],h1,h2⟩

/-- Any line starting above and ending below either crosses a blocked
boundary or has a token in the global mark pool. -/
theorem global_exit_dichotomy (h i : Nat) (events : List ProcessEvent)
    (ha : i < h)
    (hb : frontier (snapshot h events).wires ≤ linePosition i events) :
    (∃ later g earlier, events = later ++ ProcessEvent.blocked g :: earlier ∧
      linePosition i earlier = g ∧ frontier (snapshot h earlier).wires = g+1) ∨
    (∃ later k earlier, events = later ++ ProcessEvent.cut k :: earlier ∧
      (earlier.length,
        linePosition i earlier - frontier (snapshot h (.cut k :: earlier)).wires)
        ∈ jumpTokens h events) := by
  obtain ⟨later,e,earlier,he,h1,h2⟩ := exists_exit h i events ha hb
  rcases exit_dichotomy h i e earlier h1 h2 with ⟨g,hg,hpos,hf⟩ | ⟨k,hk,hm⟩
  · subst e
    exact Or.inl ⟨later,g,earlier,he,hpos,hf⟩
  · subst e
    refine Or.inr ⟨later,k,earlier,he,?_⟩
    rw [he]
    exact jumpTokens_mem_extend h later _ _ hm

#print axioms swapPosition_involutive
#print axioms frontier_attained
#print axioms frontier_gate_ge
#print axioms functional_preserves_above
#print axioms blocked_above_to_below_iff
#print axioms cut_band_iff

#print axioms movePosition_injective
#print axioms linePosition_injective
#print axioms cut_exit_token
#print axioms cut_exit_token_injective
#print axioms exit_dichotomy

#print axioms jumpTokens_mem_extend
#print axioms exists_exit
#print axioms global_exit_dichotomy

end PSS.FrontierReach
