module

public import SweepCutInsertion

@[expose] public section
namespace PSS.Paper
open PSS.SuffixCut PSS.FrontierReach PSS.Trace PSS.Charging PSS.Dual

/-- The finite universe of unordered pairs of distinct line indices,
written in increasing order. -/
def allPairs : Nat → List (Nat × Nat)
  | 0 => []
  | w+1 => ((List.range w).map (fun i => (i,w))) ++ allPairs w

theorem allPairs_length (w : Nat) : (allPairs w).length = pairCount w := by
  induction w with
  | zero => rfl
  | succ w ih => simp [allPairs,pairCount,ih]

theorem mem_allPairs (w i j : Nat) :
    (i,j) ∈ allPairs w ↔ i < j ∧ j < w := by
  induction w with
  | zero => simp [allPairs]
  | succ w ih =>
    simp only [allPairs,List.mem_append,List.mem_map,List.mem_range,ih]
    constructor
    · intro h
      rcases h with ⟨a,ha,he⟩ | h
      · have hi := congrArg Prod.fst he
        have hj := congrArg Prod.snd he
        simp at hi hj
        omega
      · omega
    · intro h
      by_cases hj : j=w
      · exact Or.inl ⟨i,by omega,by simp [hj]⟩
      · exact Or.inr ⟨h.1,by omega⟩

theorem count_crossing_pairs (w : Nat) (used unused : List (Nat × Nat))
    (hnd : (used++unused).Nodup)
    (hvalid : ∀ a ∈ used++unused, a.1 < a.2 ∧ a.2 < w) :
    used.length + unused.length ≤ pairCount w := by
  have h := nodup_subset_length (used++unused) (allPairs w) hnd
    (fun a ha => (mem_allPairs w a.1 a.2).mpr (hvalid a ha))
  simpa [allPairs_length] using h

/-- A raw geometric realization still has to be provided. The theorem does
not ask for the separator, augmented Arrangement, sorting failure or
any of the charging/selection conclusions. -/
theorem many_edges_crossing_of_sweep
    (n k e : Nat) (source : Nat → Prop) (es : List SweepStep)
    (hv : validSweep n k source es)
    (hr : ∀ l : Line, l.2 < 2*n → position k l es = rightRank (2*n) (lineIndex l))
    (point : Nat → Point) (edge : Nat → Nat → Prop)
    (hbudget : e+(activeGates (rawGates es)).length ≤ pairCount (4*n))
    (realize : ∀ (h : Nat) (C : Cut)
      (hh : h ≤ 4*n-2*k)
      (hc : cutCount (networkEvents ((insertCuts C es).map project)) < h)
      (hn : ∀ i, 4*n-2*k-h ≤ i → ¬ ReachProcess h (networkEvents ((insertCuts C es).map project)) i),
      ∃ D : GateGeometry n k h _ (insertedArrangement C n k source es hv hr) hh hc hn,
        D.point = point ∧ D.edge = edge)
    (he : 8*k*n < e) :
    ∃ edges : List (Nat × Nat), k ≤ edges.length ∧ edges.Nodup ∧
      (∀ a ∈ edges, edge a.1 a.2) ∧
      edges.Pairwise (fun a b => ProperCross (point a.1) (point a.2) (point b.1) (point b.2)) := by
  obtain ⟨h,C,_,hh,hc,hn⟩ := arrangement_of_many_edges n k e source es hv hr hbudget he
  obtain ⟨D,hp,hed⟩ := realize h C hh hc hn
  obtain ⟨edges,hk,hnd,hem,hcross⟩ := lemma47_edges D
  refine ⟨edges,hk,hnd,?_,?_⟩
  · rw [← hed]; exact hem
  · rw [← hp]
    exact List.Pairwise.imp (fun hab => hab.1) hcross

/-- Conditional final bound for a certified raw sweep. This is NOT the
unconditional geometric graph theorem: realization and crossing accounting
still need to be proved from the original graph. -/
theorem eight_kn_of_certified_sweep
    (n k e : Nat) (source : Nat → Prop) (es : List SweepStep)
    (hv : validSweep n k source es)
    (hr : ∀ l : Line, l.2 < 2*n → position k l es = rightRank (2*n) (lineIndex l))
    (point : Nat → Point) (edge : Nat → Nat → Prop)
    (used unused : List (Nat × Nat))
    (hlen1 : used.length = e) (hlen2 : unused.length = (activeGates (rawGates es)).length)
    (hnd : (used++unused).Nodup)
    (hvalid : ∀ a ∈ used++unused, a.1 < a.2 ∧ a.2 < 4*n)
    (realize : ∀ (h : Nat) (C : Cut)
      (hh : h ≤ 4*n-2*k)
      (hc : cutCount (networkEvents ((insertCuts C es).map project)) < h)
      (hn : ∀ i, 4*n-2*k-h ≤ i → ¬ ReachProcess h (networkEvents ((insertCuts C es).map project)) i),
      ∃ D : GateGeometry n k h _ (insertedArrangement C n k source es hv hr) hh hc hn,
        D.point = point ∧ D.edge = edge)
    (hfree : ∀ edges : List (Nat × Nat), edges.Nodup →
      (∀ a ∈ edges, edge a.1 a.2) →
      edges.Pairwise (fun a b => ProperCross (point a.1) (point a.2) (point b.1) (point b.2)) →
      edges.length < k) : e ≤ 8*k*n := by
  have hbudget := count_crossing_pairs (4*n) used unused hnd hvalid
  rw [hlen1,hlen2] at hbudget
  apply Nat.le_of_not_gt
  intro he
  obtain ⟨edges,hk,hno,he',hc⟩ :=
    many_edges_crossing_of_sweep n k e source es hv hr point edge hbudget realize he
  have := hfree edges hno he' hc
  omega

#print axioms allPairs_length
#print axioms mem_allPairs
#print axioms count_crossing_pairs
#print axioms many_edges_crossing_of_sweep
#print axioms eight_kn_of_certified_sweep
end PSS.Paper
