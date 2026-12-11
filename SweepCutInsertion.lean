module

public import SweepConstruction

@[expose] public section
namespace PSS.Paper
open PSS.SuffixCut PSS.FrontierReach PSS.Trace PSS.Charging PSS.Dual

def rawGates : List SweepStep → List GateStatus
  | [] => []
  | .outer _ :: es => rawGates es
  | .functional g :: es => .functional g :: rawGates es
  | .blocked g :: es => .blocked g :: rawGates es
  | .cut _ :: es => rawGates es

def insertCuts (C : Cut) : List SweepStep → List SweepStep
  | [] => (cutWiresAt 0 C).map SweepStep.cut
  | .outer g :: es => .outer g :: insertCuts C es
  | .functional g :: es =>
    (cutWiresAt ((activeGates (rawGates es)).length+1) C).map SweepStep.cut ++
      .functional g :: insertCuts C es
  | .blocked g :: es => .blocked g :: insertCuts C es
  | .cut _ :: es => insertCuts C es

theorem network_cutPrefix (cs : List Nat) (es : List SweepStep) :
    networkEvents (((cs.map SweepStep.cut) ++ es).map project) =
      cs.map ProcessEvent.cut ++ networkEvents (es.map project) := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    change ProcessEvent.cut c :: networkEvents ((cs.map SweepStep.cut ++ es).map project) = _
    rw [ih]
    rfl

theorem inserted_network (C : Cut) (es : List SweepStep) :
    networkEvents ((insertCuts C es).map project) = expandFullProcess (rawGates es) C := by
  induction es with
  | nil => simpa [insertCuts,rawGates,expandFullProcess,networkEvents] using
      network_cutPrefix (cutWiresAt 0 C) []
  | cons e es ih =>
    cases e with
    | outer g => exact ih
    | blocked g =>
      change ProcessEvent.blocked g :: networkEvents ((insertCuts C es).map project) = _
      rw [ih]
      rfl
    | cut i => exact ih
    | functional g =>
      change networkEvents (( (cutWiresAt ((activeGates (rawGates es)).length+1) C).map SweepStep.cut ++
          .functional g :: insertCuts C es).map project) = _
      rw [network_cutPrefix]
      change _ ++ ProcessEvent.functional g :: networkEvents ((insertCuts C es).map project) = _
      rw [ih]
      rfl

theorem cutPrefix_position (k : Nat) (l : Line) (cs : List Nat) (es : List SweepStep) :
    position k l (cs.map SweepStep.cut ++ es) = position k l es := by
  induction cs with
  | nil => rfl
  | cons c cs ih => exact ih

theorem inserted_position (C : Cut) (k : Nat) (l : Line) (es : List SweepStep) :
    position k l (insertCuts C es) = position k l es := by
  induction es with
  | nil => simpa [insertCuts] using cutPrefix_position k l (cutWiresAt 0 C) []
  | cons e es ih =>
    cases e <;> simp [insertCuts,position,move,ih,cutPrefix_position]

theorem cutPrefix_valid (n k : Nat) (source : Nat → Prop) (cs : List Nat) (es : List SweepStep)
    (hv : validSweep n k source es) :
    validSweep n k source (cs.map SweepStep.cut ++ es) := by
  induction cs with
  | nil => exact hv
  | cons c cs ih => exact ⟨trivial,ih⟩

theorem inserted_valid (C : Cut) (n k : Nat) (source : Nat → Prop) (es : List SweepStep)
    (hv : validSweep n k source es) : validSweep n k source (insertCuts C es) := by
  induction es with
  | nil => simpa only [insertCuts,List.append_nil] using cutPrefix_valid n k source (cutWiresAt 0 C) [] trivial
  | cons e es ih =>
    have ht := ih hv.2
    cases e with
    | outer g => exact ⟨hv.1,ht⟩
    | functional g => exact cutPrefix_valid n k source _ _ ⟨hv.1,ht⟩
    | blocked g =>
      refine ⟨?_,ht⟩
      simpa [validStep,inserted_position] using hv.1
    | cut i => exact ht

theorem rawGates_legal (n k : Nat) (source : Nat → Prop) (es : List SweepStep)
    (hv : validSweep n k source es) : Legal (4*n-2*k) (activeGates (rawGates es)) := by
  induction es with
  | nil => intro g hg; simp [rawGates,activeGates] at hg
  | cons e es ih =>
    have ht := ih hv.2
    cases e with
    | outer g => exact ht
    | blocked g => exact ht
    | cut i => exact ht
    | functional g =>
      intro j hj
      change j ∈ g::activeGates (rawGates es) at hj
      rcases List.mem_cons.mp hj with rfl | hj
      · exact hv.1
      · exact ht j hj

/-- The entire cut-augmented Arrangement is built by the formal proof.
The only remaining combinatorial sweep data are the uncut crossing order
and its endpoint order / local crossing validity. -/
def insertedArrangement (C : Cut) (n k : Nat) (source : Nat → Prop) (es : List SweepStep)
    (hv : validSweep n k source es)
    (hr : ∀ l : Line, l.2 < 2*n → position k l es = rightRank (2*n) (lineIndex l)) :
    Arrangement n k ((insertCuts C es).map project) :=
  arrangementOfSweep n k source _ (inserted_valid C n k source es hv)
    (by intro l hl; rw [inserted_position]; exact hr l hl)

theorem arrangement_of_many_edges (n k e : Nat) (source : Nat → Prop)
    (es : List SweepStep) (hv : validSweep n k source es)
    (hr : ∀ l : Line, l.2 < 2*n → position k l es = rightRank (2*n) (lineIndex l))
    (hbudget : e+(activeGates (rawGates es)).length ≤ pairCount (4*n))
    (he : 8*k*n < e) :
    ∃ (h : Nat) (C : Cut),
      0 < h ∧ h ≤ 4*n-2*k ∧
      cutCount (networkEvents ((insertCuts C es).map project)) < h ∧
      (∀ i, 4*n-2*k-h ≤ i →
        ¬ ReachProcess h (networkEvents ((insertCuts C es).map project)) i) := by
  obtain ⟨h,C,hpos,hh,_,hc,hn⟩ :=
    separator_of_many_edges n k e (rawGates es) (rawGates_legal n k source es hv) hbudget he
  refine ⟨h,C,hpos,hh,?_,?_⟩
  · rw [inserted_network]
    rwa [networkEvents_some] at hc
  · rw [inserted_network]
    rwa [networkEvents_some] at hn

#print axioms network_cutPrefix
#print axioms inserted_network
#print axioms cutPrefix_position
#print axioms inserted_position
#print axioms cutPrefix_valid
#print axioms inserted_valid
#print axioms rawGates_legal
#print axioms arrangement_of_many_edges
end PSS.Paper
