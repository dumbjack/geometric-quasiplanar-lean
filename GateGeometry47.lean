module

public import Lemma46
public import DistinctEdges

@[expose] public section

namespace PSS.Paper
open PSS.Trace PSS.Charging PSS.Dual PSS.SuffixCut PSS.FrontierReach

/-- Positive small offsets relative to a vertical scaling of integer coordinates.
The numerator of a nonzero black-line height difference is an integer. -/
theorem small_offset_side (M d delta a b : Int)
    (hM : 0 < M) (hd : 0 < delta*d) (hs : delta*d < M) (hne : a ≠ b) :
    (M*a > M*b ↔ M*a-delta*d > M*b) ∧
    (M*a < M*b ↔ M*a-delta*d < M*b) := by
  have gap : ∀ x y : Int, x < y → M*x+M ≤ M*y := by
    intro x y h
    have hm := Int.mul_le_mul_of_nonneg_left (show x+1 ≤ y by omega) (Int.le_of_lt hM)
    simpa [Int.mul_add] using hm
  rcases Int.lt_or_gt_of_ne hne with h | h
  · have hg := gap a b h
    omega
  · have hg := gap b a h
    omega

/-- At a blocked gate, ranks are ordered by heights at its intersection.
Only indices belonging to the finite arrangement are required. -/
structure GateGeometry (n k h : Nat) (es : List (Option ProcessEvent))
    (A : Arrangement n k es)
    (hh : h ≤ 4*n-2*k) (hc : cutCount (networkEvents es) < h)
    (hn : ∀ i, 4*n-2*k-h ≤ i → ¬ ReachProcess h (networkEvents es) i) where
  point : Nat → Point
  edge : Nat → Nat → Prop
  scale : Int
  offset : Nat → Int
  scale_pos : 0 < scale
  forward : ∀ {u v t}, B (toTrace n k h es A hh hc hn) u v t → (point u).x < (point v).x
  small : ∀ {u v t}, B (toTrace n k h es A hh hc hn) u v t → ∀ w < 2*n,
      0 < offset w * ((point v).x-(point u).x) ∧
      offset w * ((point v).x-(point u).x) < scale
  noncollinear : ∀ {u v t}, B (toTrace n k h es A hh hc hn) u v t →
      ∀ w < 2*n, w ≠ u → w ≠ v →
      evalAt (point u) (point v) (point w) ≠ evalAt (point u) (point v) (point u)
  gateEdge : ∀ {u v t}, B (toTrace n k h es A hh hc hn) u v t → edge u v
  rankOrder : ∀ {u v t}, B (toTrace n k h es A hh hc hn) u v t →
    ∀ a b : Line, a.2 < 2*n → b.2 < 2*n →
      scale * evalAt (point u) (point v) (point a.2) -
        (if a.1 then offset a.2*((point v).x-(point u).x) else 0) <
      scale * evalAt (point u) (point v) (point b.2) -
        (if b.1 then offset b.2*((point v).x-(point u).x) else 0) →
      A.rank b t < A.rank a t

variable {n k h : Nat} {es : List (Option ProcessEvent)} {A : Arrangement n k es}
variable {hh : h ≤ 4*n-2*k} {hc : cutCount (networkEvents es) < h}
variable {hn : ∀ i, 4*n-2*k-h ≤ i → ¬ ReachProcess h (networkEvents es) i}
local notation "T" => toTrace n k h es A hh hc hn
local notation "R" => trace_role_separated n k h es A hh hc hn
variable (D : GateGeometry n k h es A hh hc hn)

theorem gate_ranks {u v t : Nat} (hb : B T u v t) :
    A.rank (black u) t + 1 = (T).front t ∧
    A.rank (black v) t = (T).front t ∧
    (T).front (t+1) = (T).front t ∧
    (∀ w, A.rank (grey w) (t+1) = A.rank (grey w) t) := by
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
  change A.rank (black u) t+1=k+m h es t ∧ A.rank (black v) t=k+m h es t ∧
    k+m h es (t+1)=k+m h es t ∧ _
  refine ⟨by omega,by omega,by rw [m_blocked h es t g ht he],?_⟩
  intro w
  have h0 : A.rank (grey w) t ≠ k+g := by
    intro heq
    have eq := A.injective t (heq.trans hu.symm)
    have := congrArg Prod.fst eq
    simp [grey,black] at this
  have h1 : A.rank (grey w) t ≠ k+g+1 := by
    intro heq
    have eq := A.injective t (heq.trans hv.symm)
    have := congrArg Prod.fst eq
    simp [grey,black] at this
  rw [A.blocked t g ht he (grey w)]
  simp [swapPosition,h0,h1]

def gateHeight (D : GateGeometry n k h es A hh hc hn) (u v : Nat) (l : Line) : Int :=
  D.scale * evalAt (D.point u) (D.point v) (D.point l.2) -
    (if l.1 then D.offset l.2*((D.point v).x-(D.point u).x) else 0)

theorem black_height (u v w : Nat) :
    gateHeight D u v (black w) = D.scale * evalAt (D.point u) (D.point v) (D.point w) := by
  simp [gateHeight,black]

theorem grey_height (u v w : Nat) :
    gateHeight D u v (grey w) =
      D.scale * evalAt (D.point u) (D.point v) (D.point w) -
        D.offset w*((D.point v).x-(D.point u).x) := by
  simp [gateHeight,grey]

theorem above_of_height {u v t : Nat} (hb : B T u v t)
    {l : Line} (hl : l.2 < 2*n)
    (hgt : gateHeight D u v (black u) < gateHeight D u v l) :
    Above T l t := by
  have hrs := gate_ranks hb
  have hu := (trace_blocked_roles n k h es A hh hc hn hb).1
  have hr := D.rankOrder hb (black u) l hu hl hgt
  change A.rank l t < (T).front t
  omega

theorem below_of_height {u v t : Nat} (hb : B T u v t)
    {l : Line} (hl : l.2 < 2*n)
    (hlt : gateHeight D u v l < gateHeight D u v (black u)) :
    ¬ Above T l t := by
  have hrs := gate_ranks hb
  have hu := (trace_blocked_roles n k h es A hh hc hn hb).1
  have hr := D.rankOrder hb l (black u) hl hu hlt
  change ¬ A.rank l t < (T).front t
  omega

theorem black_sides {u v t w : Nat} (hb : B T u v t)
    (hw : w < 2*n) (hwu : w ≠ u) (hwv : w ≠ v) :
    (Above T (black w) t ↔ evalAt (D.point u) (D.point v) (D.point u) <
      evalAt (D.point u) (D.point v) (D.point w)) ∧
    (¬ Above T (black w) t ↔ evalAt (D.point u) (D.point v) (D.point w) <
      evalAt (D.point u) (D.point v) (D.point u)) := by
  have hn := D.noncollinear hb w hw hwu hwv
  have ha : evalAt (D.point u) (D.point v) (D.point u) <
      evalAt (D.point u) (D.point v) (D.point w) → Above T (black w) t := by
    intro h
    apply above_of_height D hb hw
    simp only [black_height]
    exact Int.mul_lt_mul_of_pos_left h D.scale_pos
  have hb' : evalAt (D.point u) (D.point v) (D.point w) <
      evalAt (D.point u) (D.point v) (D.point u) → ¬ Above T (black w) t := by
    intro h
    apply below_of_height D hb hw
    simp only [black_height]
    exact Int.mul_lt_mul_of_pos_left h D.scale_pos
  refine ⟨⟨?_,ha⟩,⟨?_,hb'⟩⟩
  · intro h
    rcases Int.lt_or_gt_of_ne hn with h' | h'
    · exact False.elim (hb' h' h)
    · exact h'
  · intro h
    rcases Int.lt_or_gt_of_ne hn with h' | h'
    · exact h'
    · exact False.elim (h (ha h'))

include D in
theorem partner_own {u v t : Nat} (hb : B T u v t) :
    ¬ Above T (grey u) (t+1) ∧ ¬ Above T (grey v) t := by
  have hr := gate_ranks hb
  have hroles := trace_blocked_roles n k h es A hh hc hn hb
  have hu : ¬ Above T (grey u) t := by
    apply below_of_height D hb hroles.1
    rw [grey_height,black_height]
    have := (D.small hb u hroles.1).1
    omega
  have hv : ¬ Above T (grey v) t := by
    apply below_of_height D hb hroles.2.1
    rw [grey_height,black_height,← eval_endpoints (D.point u) (D.point v)]
    have := (D.small hb v hroles.2.1).1
    omega
  refine ⟨?_,hv⟩
  change ¬ A.rank (grey u) t < (T).front t at hu
  change ¬ A.rank (grey u) (t+1) < (T).front (t+1)
  rw [hr.2.2.1,hr.2.2.2 u]
  exact hu

include D in
theorem partner_other {u v t w : Nat} (hb : B T u v t)
    (hw : w < 2*n) (hwu : w ≠ u) (hwv : w ≠ v) :
    Above T (black w) t ↔ Above T (grey w) t := by
  have hs := D.small hb w hw
  have hn := D.noncollinear hb w hw hwu hwv
  have hg := small_offset_side D.scale _ (D.offset w) _ _ D.scale_pos hs.1 hs.2 hn
  have hblack := black_sides D hb hw hwu hwv
  have hmul : ∀ a b : Int, a < b → D.scale*a < D.scale*b :=
    fun a b h => Int.mul_lt_mul_of_pos_left h D.scale_pos
  constructor
  · intro ha
    apply above_of_height D hb hw
    rw [black_height,grey_height]
    exact hg.1.mp (hmul _ _ (hblack.1.mp ha))
  · intro ha
    apply Classical.byContradiction
    intro hn'
    have hb' := hblack.2.mp hn'
    have hc' := hg.2.mp (hmul _ _ hb')
    have hbelow : ¬ Above T (grey w) t := by
      apply below_of_height D hb hw
      rw [black_height,grey_height]
      exact hc'
    exact hbelow ha

#print axioms small_offset_side
#print axioms gate_ranks
#print axioms black_height
#print axioms grey_height
#print axioms above_of_height
#print axioms below_of_height
#print axioms black_sides
#print axioms partner_own
#print axioms partner_other
end PSS.Paper
