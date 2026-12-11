module

public import DescendingFailure

@[expose] public section

namespace PSS.SuffixCut

/-- A gate in the full sorting network. A blocked gate is retained as a layer,
but paths are not allowed to switch wires there. -/
inductive GateStatus where
  | functional (g : Nat)
  | blocked (g : Nat)
  deriving DecidableEq, Repr

/-- The number of functional gates in a full network prefix. -/
def activeGates : List GateStatus → List Nat
  | [] => []
  | .functional g :: es => g :: activeGates es
  | .blocked _ :: es => activeGates es

/-- One physical layer of the time-expanded network. `cuts` records the
wire-segments removed at the output of this layer. -/
structure NetLayer where
  gate : Option GateStatus
  cuts : List Nat
  deriving Repr

/-- The actual path relation in the full network. Functional gates permit
straight and crossed paths; blocked gates are identity layers; cuts delete
the specified output wire-segments. -/
def ReachNet (h : Nat) : List NetLayer → Nat → Prop
  | [], i => i < h
  | layer :: layers, i =>
      i ∉ layer.cuts ∧
        match layer.gate with
        | none => ReachNet h layers i
        | some (.functional g) =>
            ∃ p, ReachNet h layers p ∧ Allowed g p i
        | some (.blocked _) => ReachNet h layers i

/-- The wires cut at active-layer time `t`. -/
def cutWiresAt (t : Nat) (C : Cut) : List Nat :=
  (C.filter (fun x => decide (x.1 = t))).map Prod.snd

theorem mem_cutWiresAt (t : Nat) (C : Cut) (i : Nat) :
    i ∈ cutWiresAt t C ↔ (t, i) ∈ C := by
  simp [cutWiresAt]

/-- Expand the compressed active-gate network into the full network.
Blocked gates are inserted as identity layers. Each cut is placed immediately
after its corresponding active layer; cuts at time zero are placed at input. -/
def expandFull : List GateStatus → Cut → List NetLayer
  | [], C =>
      [{ gate := none, cuts := cutWiresAt 0 C }]
  | .functional g :: es, C =>
      { gate := some (.functional g),
        cuts := cutWiresAt ((activeGates es).length + 1) C } ::
        expandFull es C
  | .blocked g :: es, C =>
      { gate := some (.blocked g), cuts := [] } :: expandFull es C

/-- Exact semantic bridge: the full network with blocked identity layers and
cuts inserted at the corresponding active times has exactly the same
reachable output wires as the compressed active network. -/
theorem reachNet_expandFull_iff (h : Nat) (C : Cut)
    (events : List GateStatus) (i : Nat) :
    ReachNet h (expandFull events C) i ↔
      Reach h C (activeGates events) i := by
  induction events generalizing i with
  | nil =>
      change (i ∉ cutWiresAt 0 C ∧ i < h) ↔
        (i < h ∧ (0, i) ∉ C)
      rw [mem_cutWiresAt]
      simp [and_comm]
  | cons e es ih =>
      cases e with
      | functional g =>
          change (i ∉ cutWiresAt ((activeGates es).length + 1) C ∧
            (∃ p, ReachNet h (expandFull es C) p ∧ Allowed g p i)) ↔
            (((activeGates es).length + 1, i) ∉ C ∧
              ∃ p, Reach h C (activeGates es) p ∧ Allowed g p i)
          rw [mem_cutWiresAt]
          simp only [ih]
      | blocked g =>
          change (i ∉ ([] : List Nat) ∧
            ReachNet h (expandFull es C) i) ↔
            Reach h C (activeGates es) i
          simp [ih]

/-- Lift a cut obtained from the active comparator network to the full
time-expanded network, retaining every blocked gate as an identity layer. -/
theorem full_separator_of_binary_failure (h z : Nat)
    (events : List GateStatus) (j : Nat)
    (hv : ∀ g ∈ activeGates events, g + 1 < h + z)
    (hf : suf (run (initial h z) (activeGates events)) j < h) :
    ∃ C : Cut, C.length < h ∧
      ∀ i, j ≤ i → ¬ ReachNet h (expandFull events C) i := by
  obtain ⟨C, hlen, hcut⟩ :=
    separator_of_binary_failure h z (activeGates events) j hv hf
  refine ⟨C, hlen, ?_⟩
  intro i hji hr
  have hr' : Reach h C (activeGates events) i :=
    (reachNet_expandFull_iff h C events i).mp hr
  exact hcut i hji hr'

#print axioms mem_cutWiresAt
#print axioms reachNet_expandFull_iff
#print axioms full_separator_of_binary_failure

end PSS.SuffixCut
