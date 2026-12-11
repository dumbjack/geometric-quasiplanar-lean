module

public import DualSweepGeometry

@[expose] public section
namespace PSS.Arrangement
open PSS.Paper PSS.FrontierReach PSS.Charging PSS.SuffixCut PSS.Dual

def isFunctionalStep : SweepStep → Bool
  | .functional _ => true
  | _ => false

theorem active_count_eq (es : List SweepStep) :
    (activeGates (rawGates es)).length = es.countP isFunctionalStep := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    cases e <;> simp [activeGates,rawGates,isFunctionalStep,List.countP_cons,ih]

theorem functional_not_blocked (n k : Nat) (G : GraphArrangement (2*n))
    (e : Nat × Nat) (hf : isFunctionalStep (sweepEvent n k G e) = true) :
    isBlockedCrossing G e = false := by
  unfold sweepEvent at hf
  dsimp only at hf
  split at hf
  · simp [isFunctionalStep] at hf
  · split at hf
    · simp [isFunctionalStep] at hf
    · rename_i hb
      cases he : isBlockedCrossing G e <;> simp_all

noncomputable def usedPairs (n : Nat) (G : GraphArrangement (2*n)) : List (Nat × Nat) :=
  (chronologicalCrossings G.lines).filter (isBlockedCrossing G)

noncomputable def unusedPairs (n k : Nat) (G : GraphArrangement (2*n)) : List (Nat × Nat) :=
  (chronologicalCrossings G.lines).filter (fun e => isFunctionalStep (sweepEvent n k G e))

theorem used_unused_nodup (n k : Nat) (G : GraphArrangement (2*n)) :
    (usedPairs n G ++ unusedPairs n k G).Nodup := by
  have hn := chronologicalCrossings_nodup G.lines
  simp only [List.Nodup,List.pairwise_append]
  refine ⟨List.Pairwise.filter _ hn,List.Pairwise.filter _ hn,?_⟩
  intro a ha b hb he
  subst b
  have ha' := (List.mem_filter.mp ha).2
  have hb' := (List.mem_filter.mp hb).2
  have hfalse := functional_not_blocked n k G a hb'
  rw [hfalse] at ha'
  contradiction

theorem used_unused_valid (n k : Nat) (G : GraphArrangement (2*n)) :
    ∀ a ∈ usedPairs n G ++ unusedPairs n k G, a.1 < a.2 ∧ a.2 < 4*n := by
  intro a ha
  have hm : a ∈ chronologicalCrossings G.lines := by
    rcases List.mem_append.mp ha with h | h
    · exact (List.mem_filter.mp h).1
    · exact (List.mem_filter.mp h).1
  have hv := valid_mem.mpr ((chronologicalCrossings_perm G.lines).mem_iff.mp hm)
  exact ⟨hv.1,by have := hv.2.1; omega⟩

theorem countP_map_comp {α β : Type} (xs : List α) (f : α → β) (q : β → Bool) :
    (xs.map f).countP q = xs.countP (fun x => q (f x)) := by
  induction xs with
  | nil => rfl
  | cons a xs ih => simp [List.countP_cons,ih]

theorem unusedPairs_length (n k : Nat) (G : GraphArrangement (2*n)) :
    (unusedPairs n k G).length = (activeGates (rawGates (canonicalSweep n k G))).length := by
  rw [active_count_eq]
  unfold canonicalSweep sweepOfPairs unusedPairs
  rw [(List.reverse_perm _).countP_eq isFunctionalStep,countP_map_comp,List.countP_eq_length_filter]

/-- The graph edge list uses each increasing pair of vertices exactly once. -/
def vertexEdges (n : Nat) (edge : Nat → Nat → Bool) : List (Nat × Nat) :=
  (allPairs (2*n)).filter (fun e => edge e.1 e.2)

def blackPair (a : Nat × Nat) : Nat × Nat := (2*a.1,2*a.2)

theorem vertexEdges_nodup (n : Nat) (edge : Nat → Nat → Bool) :
    (vertexEdges n edge).Nodup :=
  List.Pairwise.filter _ (allPairs_nodup _)

theorem mem_vertexEdges (n : Nat) (edge : Nat → Nat → Bool) (a : Nat × Nat) :
    a ∈ vertexEdges n edge ↔ a.1 < a.2 ∧ a.2 < 2*n ∧ edge a.1 a.2 = true := by
  rcases a with ⟨u,v⟩
  simp only [vertexEdges,List.mem_filter,mem_allPairs]
  constructor
  · rintro ⟨⟨h1,h2⟩,h3⟩
    exact ⟨h2,h1,h3⟩
  · rintro ⟨h1,h2,h3⟩
    exact ⟨⟨h2,h1⟩,h3⟩

theorem blackPair_injective {a b : Nat × Nat} (he : blackPair a = blackPair b) : a = b := by
  have h1 := congrArg Prod.fst he
  have h2 := congrArg Prod.snd he
  simp [blackPair] at h1 h2
  exact Prod.ext (by omega) (by omega)

theorem vertexEdges_black_nodup (n : Nat) (edge : Nat → Nat → Bool) :
    ((vertexEdges n edge).map blackPair).Nodup := by
  simp only [List.Nodup,List.pairwise_map]
  exact List.Pairwise.imp (fun hne he => hne (blackPair_injective he)) (vertexEdges_nodup n edge)

theorem usedPairs_membership (n : Nat) (G : GraphArrangement (2*n)) (e : Nat × Nat) :
    e ∈ usedPairs n G ↔ e ∈ (vertexEdges n G.edge).map blackPair := by
  constructor
  · intro h
    obtain ⟨hm,hb⟩ := List.mem_filter.mp h
    have hv := valid_mem.mpr ((chronologicalCrossings_perm G.lines).mem_iff.mp hm)
    obtain ⟨h1,h2,_,hbound,hord,he⟩ := blocked_endpoints n G e hv hb
    refine List.mem_map.mpr ⟨(e.1/2,e.2/2), (mem_vertexEdges n G.edge _).mpr ⟨hord,hbound,he⟩,?_⟩
    apply Prod.ext <;> simp [blackPair] <;> omega
  · intro h
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp h
    obtain ⟨h1,h2,h3⟩ := (mem_vertexEdges n G.edge a).mp ha
    have hv : validCrossingPair (2*n) (blackPair a) := by
      unfold validCrossingPair blackPair
      simp only
      omega
    refine List.mem_filter.mpr ⟨(chronologicalCrossings_perm G.lines).mem_iff.mpr (valid_mem.mp hv),?_⟩
    simp [isBlockedCrossing,blackPair,h3]

theorem usedPairs_length (n : Nat) (G : GraphArrangement (2*n)) :
    (usedPairs n G).length = (vertexEdges n G.edge).length := by
  have hn : (usedPairs n G).Nodup := List.Pairwise.filter _ (chronologicalCrossings_nodup G.lines)
  have h1 := nodup_subset_length (usedPairs n G) ((vertexEdges n G.edge).map blackPair) hn
    (fun e he => (usedPairs_membership n G e).mp he)
  have h2 := nodup_subset_length ((vertexEdges n G.edge).map blackPair) (usedPairs n G)
    (vertexEdges_black_nodup n G.edge) (fun e he => (usedPairs_membership n G e).mpr he)
  simp at h1 h2
  omega

/-- Integer, split, general-position graph bound. The sweep, all marks,
separator, crossing accounting and final edge count are constructed. -/
theorem eight_kn_split_integer (n k : Nat) (point : Nat → Point) (scale : Int) (offset : Nat → Int)
    (hx ho) (edge : Nat → Nat → Bool) (he : ∀ u v, edge u v = edge v u)
    (hg : NoSimultaneousCrossings (dualPairs n point scale offset hx ho))
    (hs : 0 < scale)
    (hsmall : ∀ u v w, u < v → v < 2*n → w < 2*n →
      0 < offset w*((point v).x-(point u).x) ∧ offset w*((point v).x-(point u).x) < scale)
    (source : Nat → Prop)
    (hroles : ∀ u v, u < v → v < 2*n → edge u v = true → source u ∧ ¬ source v)
    (hfree : ∀ edges : List (Nat × Nat), edges.Nodup →
      (∀ a ∈ edges, edge a.1 a.2 = true) →
      edges.Pairwise (fun a b => ProperCross (point a.1) (point a.2) (point b.1) (point b.2)) →
      edges.length < k) : (vertexEdges n edge).length ≤ 8*k*n := by
  let G := dualGraph n point scale offset hx ho edge he hg
  exact eight_kn_of_raw_geometry n k _ source (canonicalSweep n k G)
    (canonicalSweep_valid n k G source hroles) (canonicalSweep_final n k G)
    point (fun u v => edge u v = true) scale offset hs
    (dual_graph_geometricSweep n k point scale offset hx ho edge he hg hs hsmall)
    (usedPairs n G) (unusedPairs n k G) (usedPairs_length n G)
    (unusedPairs_length n k G) (used_unused_nodup n k G) (used_unused_valid n k G) hfree

#print axioms active_count_eq
#print axioms functional_not_blocked
#print axioms used_unused_nodup
#print axioms used_unused_valid
#print axioms countP_map_comp
#print axioms unusedPairs_length
#print axioms vertexEdges_nodup
#print axioms mem_vertexEdges
#print axioms blackPair_injective
#print axioms vertexEdges_black_nodup
#print axioms usedPairs_membership
#print axioms usedPairs_length
#print axioms eight_kn_split_integer
end PSS.Arrangement
