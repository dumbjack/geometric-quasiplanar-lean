module

public import GateGeometry47

@[expose] public section

namespace PSS.Paper
open PSS.Trace PSS.Charging PSS.Dual PSS.SuffixCut PSS.FrontierReach
variable {n k h : Nat} {es : List (Option ProcessEvent)} {A : Arrangement n k es}
variable {hh : h ≤ 4*n-2*k} {hc : cutCount (networkEvents es) < h}
variable {hn : ∀ i, 4*n-2*k-h ≤ i → ¬ ReachProcess h (networkEvents es) i}
local notation "T" => toTrace n k h es A hh hc hn
local notation "RS" => trace_role_separated n k h es A hh hc hn
variable (D : GateGeometry n k h es A hh hc hn)

include D in
theorem four_sides_finite {u v x y t s : Nat}
    (hiu : (T).initial u) (hix : (T).initial x)
    (hgu : Good (model T RS) u) (hgx : Good (model T RS) x)
    (hfu : FirstBlocked T u v t) (hfx : FirstBlocked T x y s)
    (hne : u ≠ x) (ht : t < s) :
    MutualSides T ⟨u,v,t⟩ ⟨x,y,s⟩ := by
  have hb := hfu.1
  have hc' := hfx.1
  have hroles := opposite_roles_distinct T RS hb hc'
  have hrecv := receivers_distinct T RS hgu hb hc' ht
  have hsT : s ≤ (T).T := by have := hc'.1; omega
  have hy := (trace_blocked_roles n k h es A hh hc hn hc').2.1
  have hu := (trace_blocked_roles n k h es A hh hc hn hb).1
  change Above T (black x) t ∧ ¬ Above T (black y) t ∧ ¬ Above T (black u) s ∧ Above T (black v) s
  refine ⟨first_above T RS hix hgx hfx (by omega),?_,?_,receiver_stays_above T RS hgu hb ht hsT⟩
  · intro hy'
    have hp := (partner_other D hb hy (Ne.symm hroles.2) (Ne.symm hrecv)).mp hy'
    have hnm := (hgx.2.2 y s hc').2.2.2.2
    exact grey_no_mark_backward T y t s hnm (by omega) hsT (partner_own D hc').2 hp
  · intro hu'
    have hp := (partner_other D hc' hu hne hroles.2).mp hu'
    exact grey_once_stays_below T RS hiu hgu (partner_own D hb).1 (by omega) hsT hp

def geomCross (D : GateGeometry n k h es A hh hc hn) (a b : Gate) : Prop :=
  ProperCross (D.point a.u) (D.point a.v) (D.point b.u) (D.point b.v) ∧
  RationalIntersection (D.point a.u) (D.point a.v) (D.point b.u) (D.point b.v)

theorem geomCross_symm {a b : Gate} (h : geomCross D a b) :
    geomCross D b a := ⟨properCross_symm h.1,rational_symm h.2⟩

theorem mutual_finite_cross (a b : Gate)
    (ha : B T a.u a.v a.t) (hb : B T b.u b.v b.t)
    (hs : MutualSides T a b) : geomCross D a b := by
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
  have hra := trace_blocked_roles n k h es A hh hc hn ha
  have hrb := trace_blocked_roles n k h es A hh hc hn hb
  have hh' := cross_of_mutual_dual_sides _ _ _ _
    ((black_sides D ha hrb.1 h1 h2).1.mp hs.1)
    ((black_sides D ha hrb.2.1 h3 h4).2.mp hs.2.1)
    ((black_sides D hb hra.1 (Ne.symm h1) (Ne.symm h3)).2.mp hs.2.2.1)
    ((black_sides D hb hra.2.1 (Ne.symm h2) (Ne.symm h4)).1.mp hs.2.2.2)
  exact ⟨hh',properCross_rational _ _ _ _ hh'⟩

/-- Lemma 4.7 for a finite list of good black lines. Unlike the old
interface, there is no Partners or DualRealization assumption. -/
theorem lemma47_finite (L : List Nat) (hnd : L.Nodup)
    (hgood : ∀ u ∈ L, (T).initial u ∧ Good (model T RS) u) :
    ∃ gates : List Gate, gates.length = L.length ∧ gates.Nodup ∧
      (∀ a ∈ gates, FirstBlocked T a.u a.v a.t ∧ D.edge a.u a.v) ∧
      gates.Pairwise (geomCross D) := by
  let gates := L.map (chooseGate T)
  have hfirst : ∀ u ∈ L, FirstBlocked T (chooseGate T u).u (chooseGate T u).v (chooseGate T u).t := by
    intro u hu
    exact chooseGate_first T RS (hgood u hu).1 (hgood u hu).2
  refine ⟨gates,by simp [gates],?_,?_,?_⟩
  · simp only [gates,List.Nodup,List.pairwise_map]
    apply List.Pairwise.imp (R := fun a b : Nat => a ≠ b) _ hnd
    intro a b hab he
    apply hab
    simpa [chooseGate_u] using congrArg Gate.u he
  · intro a ha
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp ha
    exact ⟨hfirst u hu,D.gateEdge (hfirst u hu).1⟩
  · simp only [gates,List.pairwise_map]
    apply List.Pairwise.imp_of_mem (R := fun a b : Nat => a ≠ b) _ hnd
    intro u v hu hv huv
    let a := chooseGate T u
    let b := chooseGate T v
    have ha := hfirst u hu
    have hb := hfirst v hv
    have hne : a.u ≠ b.u := by simpa [a,b,chooseGate_u] using huv
    have hia : (T).initial a.u := by simpa [a,chooseGate_u] using (hgood u hu).1
    have hib : (T).initial b.u := by simpa [b,chooseGate_u] using (hgood v hv).1
    have hga : Good (model T RS) a.u := by simpa [a,chooseGate_u] using (hgood u hu).2
    have hgb : Good (model T RS) b.u := by simpa [b,chooseGate_u] using (hgood v hv).2
    have ht := first_times_distinct T ha.1 hb.1 hne
    rcases Nat.lt_or_gt_of_ne ht with ht' | ht'
    · exact mutual_finite_cross D a b ha.1 hb.1
        (four_sides_finite D hia hib hga hgb ha hb hne ht')
    · exact geomCross_symm D (mutual_finite_cross D b a hb.1 ha.1
        (four_sides_finite D hib hia hgb hga hb ha (Ne.symm hne) ht'))

theorem lemma46_47_combined :
    ∃ gates : List Gate, k ≤ gates.length ∧ gates.Nodup ∧
      (∀ a ∈ gates, FirstBlocked T a.u a.v a.t ∧ D.edge a.u a.v) ∧
      gates.Pairwise (geomCross D) := by
  obtain ⟨hl,hnd,hg⟩ := lemma46 n k h es A hh hc hn
  obtain ⟨gates,hlen,hnod,hfirst,hpair⟩ := lemma47_finite D _ hnd hg
  exact ⟨gates,by omega,hnod,hfirst,hpair⟩

theorem geomCross_distinct {a b : Gate} (h : geomCross D a b) :
    a.u ≠ b.u ∧ a.u ≠ b.v ∧ a.v ≠ b.u ∧ a.v ≠ b.v := by
  refine ⟨?_,?_,?_,?_⟩
  · intro he
    exact opp_ne_zero_left h.1.1 (by rw [← he]; exact orient_self_left _ _)
  · intro he
    exact opp_ne_zero_right h.1.1 (by rw [← he]; exact orient_self_left _ _)
  · intro he
    exact opp_ne_zero_left h.1.1 (by rw [← he]; exact orient_self_right _ _)
  · intro he
    exact opp_ne_zero_right h.1.1 (by rw [← he]; exact orient_self_right _ _)

theorem lemma47_edges :
    ∃ edges : List (Nat × Nat), k ≤ edges.length ∧ edges.Nodup ∧
      (∀ e ∈ edges, D.edge e.1 e.2) ∧
      edges.Pairwise (fun a b => ProperCross (D.point a.1) (D.point a.2)
        (D.point b.1) (D.point b.2) ∧ RationalIntersection (D.point a.1) (D.point a.2)
        (D.point b.1) (D.point b.2)) := by
  obtain ⟨gates,hk,_,he,hp⟩ := lemma46_47_combined D
  refine ⟨gates.map gateEdgePair,by simpa using hk,?_,?_,?_⟩
  · simp only [List.Nodup,List.pairwise_map]
    apply List.Pairwise.imp _ hp
    intro a b hab hEq
    exact (geomCross_distinct D hab).1 (congrArg Prod.fst hEq)
  · intro e hm
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hm
    exact (he a ha).2
  · rw [List.pairwise_map]
    exact List.Pairwise.imp (fun h => h) hp

#print axioms four_sides_finite
#print axioms geomCross_symm
#print axioms mutual_finite_cross
#print axioms lemma47_finite
#print axioms lemma46_47_combined
#print axioms geomCross_distinct
#print axioms lemma47_edges
end PSS.Paper
