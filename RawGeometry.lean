module

public import FinalSweepBound

@[expose] public section
namespace PSS.Paper
open PSS.SuffixCut PSS.FrontierReach PSS.Trace PSS.Charging PSS.Dual

def localHeight (point : Nat → Point) (scale : Int) (offset : Nat → Int)
    (u v : Nat) (l : Line) : Int :=
  scale * evalAt (point u) (point v) (point l.2) -
    (if l.1 then offset l.2*((point v).x-(point u).x) else 0)

/-- Only geometric facts about a raw black-black crossing. No frontier,
reachability, cut, or charging hypotheses appear here. -/
def localGeometry (n k : Nat) (point : Nat → Point) (edge : Nat → Nat → Prop)
    (scale : Int) (offset : Nat → Int) (g : Nat) (es : List SweepStep) : Prop :=
  ∀ u v, u < 2*n → v < 2*n →
    position k (black u) es = k+g → position k (black v) es = k+g+1 →
    (point u).x < (point v).x ∧
    (∀ w < 2*n, 0 < offset w*((point v).x-(point u).x) ∧
       offset w*((point v).x-(point u).x) < scale) ∧
    (∀ w < 2*n, w ≠ u → w ≠ v →
       evalAt (point u) (point v) (point w) ≠ evalAt (point u) (point v) (point u)) ∧
    edge u v ∧
    (∀ a b : Line, a.2 < 2*n → b.2 < 2*n →
      localHeight point scale offset u v a < localHeight point scale offset u v b →
      position k b es < position k a es)

def geometricStep (n k : Nat) (point : Nat → Point) (edge : Nat → Nat → Prop)
    (scale : Int) (offset : Nat → Int) (e : SweepStep) (es : List SweepStep) : Prop :=
  match e with
  | .blocked g => localGeometry n k point edge scale offset g es
  | _ => True

def geometricSweep (n k : Nat) (point : Nat → Point) (edge : Nat → Nat → Prop)
    (scale : Int) (offset : Nat → Int) : List SweepStep → Prop
  | [] => True
  | e::es => geometricStep n k point edge scale offset e es ∧
      geometricSweep n k point edge scale offset es

theorem geometricSweep_drop (n k : Nat) (point : Nat → Point) (edge : Nat → Nat → Prop)
    (scale : Int) (offset : Nat → Int) (es : List SweepStep)
    (hv : geometricSweep n k point edge scale offset es) (i : Nat) :
    geometricSweep n k point edge scale offset (es.drop i) := by
  induction i generalizing es with
  | zero => exact hv
  | succ i ih =>
    cases es with
    | nil => trivial
    | cons e es => exact ih es hv.2

theorem geometric_cutPrefix (n k : Nat) (point : Nat → Point) (edge : Nat → Nat → Prop)
    (scale : Int) (offset : Nat → Int) (cs : List Nat) (es : List SweepStep)
    (hv : geometricSweep n k point edge scale offset es) :
    geometricSweep n k point edge scale offset (cs.map SweepStep.cut ++ es) := by
  induction cs with
  | nil => exact hv
  | cons c cs ih => exact ⟨trivial,ih⟩

theorem geometric_inserted (C : Cut) (n k : Nat) (point : Nat → Point) (edge : Nat → Nat → Prop)
    (scale : Int) (offset : Nat → Int) (es : List SweepStep)
    (hv : geometricSweep n k point edge scale offset es) :
    geometricSweep n k point edge scale offset (insertCuts C es) := by
  induction es with
  | nil => simpa only [insertCuts,List.append_nil] using
      geometric_cutPrefix n k point edge scale offset (cutWiresAt 0 C) [] trivial
  | cons e es ih =>
    have ht := ih hv.2
    cases e with
    | outer g => exact ⟨trivial,ht⟩
    | functional g => exact geometric_cutPrefix n k point edge scale offset _ _ ⟨trivial,ht⟩
    | blocked g =>
      refine ⟨?_,ht⟩
      simpa [geometricStep,localGeometry,inserted_position] using hv.1
    | cut i => exact ht

theorem blocked_positions (n k h : Nat) (es : List (Option ProcessEvent)) (A : Arrangement n k es)
    (hh : h ≤ 4*n-2*k) (hc : cutCount (networkEvents es) < h)
    (hn : ∀ i, 4*n-2*k-h ≤ i → ¬ ReachProcess h (networkEvents es) i)
    {u v t : Nat} (hb : B (toTrace n k h es A hh hc hn) u v t) :
    ∃ g, t < es.length ∧ atEvent es t = some (.blocked g) ∧
      A.rank (black u) t = k+g ∧ A.rank (black v) t = k+g+1 := by
  rcases hb with ⟨ht,⟨g,_,he⟩,⟨ha,hb⟩,⟨hd,hf⟩⟩
  change t < es.length at ht
  change atEvent es t = some (.blocked g) at he
  change A.rank (black u) t < k+m h es t at ha
  change ¬ A.rank (black u) (t+1) < k+m h es (t+1) at hb
  change ¬ A.rank (black v) t < k+m h es t at hd
  change A.rank (black v) (t+1) < k+m h es (t+1) at hf
  rw [m_blocked h es t g ht he,A.blocked t g ht he (black u)] at hb
  rw [m_blocked h es t g ht he,A.blocked t g ht he (black v)] at hf
  obtain ⟨hu,hfront⟩ := (blocked_above_to_below_iff (k+g) (A.rank (black u) t) _).mp
    ⟨ha,Nat.le_of_not_gt hb⟩
  have hv := blocked_entry (k+g) (A.rank (black v) t) _ hfront.symm (Nat.le_of_not_gt hd) hf
  exact ⟨g,ht,he,hu,hv⟩

theorem local_geometry_at (n k : Nat) (point : Nat → Point) (edge : Nat → Nat → Prop)
    (scale : Int) (offset : Nat → Int) (es : List SweepStep)
    (hg : geometricSweep n k point edge scale offset es)
    (t g : Nat) (ht : t < es.length) (he : atEvent (es.map project) t = some (.blocked g)) :
    localGeometry n k point edge scale offset g (es.drop (es.length-t)) := by
  obtain ⟨e,hd,hp,_⟩ := physical_step k es t ht
  have hv := geometricSweep_drop n k point edge scale offset es hg (es.length-(t+1))
  rw [hd] at hv
  rw [he] at hp
  cases e <;> simp [project] at hp
  case blocked => subst g; exact hv.1

variable (n k h : Nat) (source : Nat → Prop) (es : List SweepStep)
variable (hv : validSweep n k source es)
variable (hr : ∀ l : Line, l.2 < 2*n → position k l es = rightRank (2*n) (lineIndex l))
variable (point : Nat → Point) (edge : Nat → Nat → Prop)
variable (scale : Int) (offset : Nat → Int)
variable (hg : geometricSweep n k point edge scale offset es)
variable (hh : h ≤ 4*n-2*k)
variable (hc : cutCount (networkEvents (es.map project)) < h)
variable (hn : ∀ i, 4*n-2*k-h ≤ i → ¬ ReachProcess h (networkEvents (es.map project)) i)
local notation "A" => arrangementOfSweep n k source es hv hr
local notation "T" => toTrace n k h (es.map project) A hh hc hn

include hg in
theorem geometry_from_raw_blocked {u v t : Nat} (hb : B T u v t) :
    (point u).x < (point v).x ∧
    (∀ w < 2*n, 0 < offset w*((point v).x-(point u).x) ∧
       offset w*((point v).x-(point u).x) < scale) ∧
    (∀ w < 2*n, w ≠ u → w ≠ v →
       evalAt (point u) (point v) (point w) ≠ evalAt (point u) (point v) (point u)) ∧
    edge u v ∧
    (∀ a b : Line, a.2 < 2*n → b.2 < 2*n →
      localHeight point scale offset u v a < localHeight point scale offset u v b →
      (A).rank b t < (A).rank a t) := by
  obtain ⟨g,ht,he,hu,hv'⟩ := blocked_positions n k h _ A hh hc hn hb
  have hroles := trace_blocked_roles n k h _ A hh hc hn hb
  rw [List.length_map] at ht
  exact local_geometry_at n k point edge scale offset es hg t g ht he
    u v hroles.1 hroles.2.1 hu hv'

/-- Build GateGeometry from the same uncut geometry facts, transported to
the expanded sweep. No post-cut realization oracle is necessary. -/
def geometryOfSweep (hs : 0 < scale) : GateGeometry n k h _ A hh hc hn where
  point := point
  edge := edge
  scale := scale
  offset := offset
  scale_pos := hs
  forward := fun hb => (geometry_from_raw_blocked n k h source es hv hr point edge scale offset hg hh hc hn hb).1
  small := fun hb => (geometry_from_raw_blocked n k h source es hv hr point edge scale offset hg hh hc hn hb).2.1
  noncollinear := fun hb => (geometry_from_raw_blocked n k h source es hv hr point edge scale offset hg hh hc hn hb).2.2.1
  gateEdge := fun hb => (geometry_from_raw_blocked n k h source es hv hr point edge scale offset hg hh hc hn hb).2.2.2.1
  rankOrder := fun hb => (geometry_from_raw_blocked n k h source es hv hr point edge scale offset hg hh hc hn hb).2.2.2.2

#print axioms geometricSweep_drop
#print axioms geometric_cutPrefix
#print axioms geometric_inserted
#print axioms blocked_positions
#print axioms local_geometry_at
#print axioms geometry_from_raw_blocked
#print axioms geometryOfSweep
end PSS.Paper
