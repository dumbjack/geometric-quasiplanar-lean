module

public import CrossAssembly

@[expose] public section
namespace PSS.Trace
open PSS.Dual

theorem orient_self_left (a b : Point) : orient a b a = 0 := by
  simp [orient,det,sub]

theorem orient_self_right (a b : Point) : orient a b b = 0 := by
  simp [orient,det,sub,Int.mul_comm]

theorem opp_ne_zero_left {a b : Int} (h : Opp a b) : a ≠ 0 := by
  rcases h with h | h <;> omega

theorem opp_ne_zero_right {a b : Int} (h : Opp a b) : b ≠ 0 := by
  rcases h with h | h <;> omega

theorem cross_no_shared_vertex (D : DualRealization A) {a b : Gate}
    (h : CrossGate D a b) :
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

def gateEdgePair (a : Gate) : Nat × Nat := (a.u,a.v)

theorem edge_pairs_nodup (D : DualRealization A) (gates : List Gate)
    (hp : gates.Pairwise (CrossGate D)) : (gates.map gateEdgePair).Nodup := by
  simp only [List.Nodup,List.pairwise_map]
  apply List.Pairwise.imp _ hp
  intro a b hab he
  exact (cross_no_shared_vertex D hab).1 (congrArg Prod.fst he)

theorem edge_witness_distinct (D : DualRealization A) (gates : List Gate)
    (hp : gates.Pairwise (CrossGate D)) (he : ∀ a ∈ gates, D.edge a.u a.v) :
    ∃ edges : List (Nat × Nat), edges.length = gates.length ∧ edges.Nodup ∧
      (∀ a ∈ edges, D.edge a.1 a.2) ∧
      edges.Pairwise (fun a b => ProperCross (D.point a.1) (D.point a.2)
        (D.point b.1) (D.point b.2) ∧ RationalIntersection (D.point a.1) (D.point a.2)
        (D.point b.1) (D.point b.2)) := by
  refine ⟨gates.map gateEdgePair,by simp,edge_pairs_nodup D gates hp,?_,?_⟩
  · intro e hm
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hm
    exact he a ha
  · rw [List.pairwise_map]
    exact List.Pairwise.imp (fun h => h) hp

#print axioms orient_self_left
#print axioms orient_self_right
#print axioms opp_ne_zero_left
#print axioms opp_ne_zero_right
#print axioms cross_no_shared_vertex
#print axioms edge_pairs_nodup
#print axioms edge_witness_distinct
end PSS.Trace
