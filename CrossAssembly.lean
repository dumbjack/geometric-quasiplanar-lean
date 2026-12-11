module

public import DualOrientation

@[expose] public section
namespace PSS.Trace
open PSS.Charging PSS.FrontierReach PSS.SuffixCut PSS.Dual

/-- A realization relates the strip immediately before a blocked event
to strict inequalities at the actual dual intersection. A nonendpoint
line cannot pass through that intersection. These are construction
obligations, not extra axioms. -/
structure DualRealization (A : Trace) where
  point : Nat → Point
  edge : Nat → Nat → Prop
  gateEdge : ∀ {u v t}, B A u v t → edge u v
  aboveAt : ∀ {u v t w}, B A u v t → w ≠ u → w ≠ v →
    Above A (black w) t → evalAt (point u) (point v) (point u) <
      evalAt (point u) (point v) (point w)
  belowAt : ∀ {u v t w}, B A u v t → w ≠ u → w ≠ v →
    ¬ Above A (black w) t → evalAt (point u) (point v) (point w) <
      evalAt (point u) (point v) (point u)

def CrossGate (D : DualRealization A) (a b : Gate) : Prop :=
  ProperCross (D.point a.u) (D.point a.v) (D.point b.u) (D.point b.v) ∧
  RationalIntersection (D.point a.u) (D.point a.v) (D.point b.u) (D.point b.v)

theorem rational_symm {a b c d : Point} (h : RationalIntersection a b c d) :
    RationalIntersection c d a b := by
  obtain ⟨D,U,V,hD,hU,hUD,hV,hVD,hx,hy⟩ := h
  exact ⟨D,V,U,hD,hV,hVD,hU,hUD,hx.symm,hy.symm⟩

/-- Strict side inequalities imply proper intersection at rational
interior parameters. Endpoint inequality is derived from rank injectivity. -/
theorem mutualSides_cross (A : Trace) (D : DualRealization A)
    (a b : Gate) (ha : B A a.u a.v a.t) (hb : B A b.u b.v b.t)
    (hs : MutualSides A a b) : CrossGate D a b := by
  have h1 : b.u ≠ a.u := by
    intro h
    have hh := hs.2.2.1
    rw [← h] at hh
    exact hh hb.2.2.1.1
  have h2 : b.u ≠ a.v := by
    intro h
    have hh := hs.1
    rw [h] at hh
    exact ha.2.2.2.1 hh
  have h3 : b.v ≠ a.u := by
    intro h
    have hh := hs.2.1
    rw [h] at hh
    exact hh ha.2.2.1.1
  have h4 : b.v ≠ a.v := by
    intro h
    have hh := hs.2.2.2
    rw [← h] at hh
    exact hb.2.2.2.1 hh
  have hc := cross_of_mutual_dual_sides _ _ _ _
    (D.aboveAt ha h1 h2 hs.1)
    (D.belowAt ha h3 h4 hs.2.1)
    (D.belowAt hb (Ne.symm h1) (Ne.symm h3) hs.2.2.1)
    (D.aboveAt hb (Ne.symm h2) (Ne.symm h4) hs.2.2.2)
  exact ⟨hc,properCross_rational _ _ _ _ hc⟩

theorem pairwise_cross_gates (A : Trace) (R : RoleSeparated A) (G : Partners A)
    (D : DualRealization A) (I : List Nat) (hn : I.Nodup)
    (hi : ∀ u ∈ I, A.initial u) :
    ∃ gates : List Gate, gates.length = (goodList (model A R) I).length ∧
      gates.Nodup ∧ (∀ a ∈ gates, D.edge a.u a.v) ∧
      gates.Pairwise (CrossGate D) := by
  obtain ⟨gates,hl,hnd,hfirst,hpair⟩ := pairwise_gates A R G I hn hi
  refine ⟨gates,hl,hnd,fun a ha => D.gateEdge (hfirst a ha).1,?_⟩
  apply List.Pairwise.imp_of_mem _ hpair
  intro a b ha hb hh
  rcases hh with ⟨_,hs⟩ | ⟨_,hs⟩
  · exact mutualSides_cross A D a b (hfirst a ha).1 (hfirst b hb).1 hs
  · have hh := mutualSides_cross A D b a (hfirst b hb).1 (hfirst a ha).1 hs
    exact ⟨properCross_symm hh.1,rational_symm hh.2⟩

theorem network_failure_cross_witness (A : Trace) (R : RoleSeparated A)
    (G : Partners A) (D : DualRealization A)
    (I : List Nat) (k h : Nat) (es : List ProcessEvent)
    (hn : I.Nodup) (hi : ∀ u ∈ I, A.initial u)
    (ht : ∀ p : Mark, P A p.1 p.2 → token A p ∈ jumpTokens h es)
    (hsize : I.length = (k+h)/2) (hh : 0 < h) (hc : cutCount es < h) :
    ∃ gates : List Gate, k ≤ gates.length ∧ gates.Nodup ∧
      (∀ a ∈ gates, D.edge a.u a.v) ∧ gates.Pairwise (CrossGate D) := by
  have hk := good_at_least_k_trace A R I k h es hn hi ht hsize hh hc
  obtain ⟨gates,hl,hnd,he,hcross⟩ := pairwise_cross_gates A R G D I hn hi
  exact ⟨gates,by omega,hnd,he,hcross⟩

/-- Conditional contradiction to quasiplanarity. The caller must still
construct the trace and realization from a geometric graph. -/
theorem no_failure_certificate (A : Trace) (R : RoleSeparated A)
    (G : Partners A) (D : DualRealization A)
    (I : List Nat) (k h : Nat) (es : List ProcessEvent)
    (hn : I.Nodup) (hi : ∀ u ∈ I, A.initial u)
    (ht : ∀ p : Mark, P A p.1 p.2 → token A p ∈ jumpTokens h es)
    (hsize : I.length = (k+h)/2) (hh : 0 < h)
    (hq : ∀ gates : List Gate, gates.Nodup → (∀ a ∈ gates, D.edge a.u a.v) →
        gates.Pairwise (CrossGate D) → gates.length < k) :
    h ≤ cutCount es := by
  apply Nat.le_of_not_gt
  intro hc
  obtain ⟨gates,hk,hnd,he,hcross⟩ := network_failure_cross_witness A R G D I k h es hn hi ht hsize hh hc
  have := hq gates hnd he hcross
  omega

#print axioms rational_symm
#print axioms mutualSides_cross
#print axioms pairwise_cross_gates
#print axioms network_failure_cross_witness
#print axioms no_failure_certificate
end PSS.Trace
