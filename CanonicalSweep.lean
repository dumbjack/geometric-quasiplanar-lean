module

public import EndpointRanks
public import RawGeometryBound

@[expose] public section
namespace PSS.Arrangement
open PSS.Paper PSS.FrontierReach PSS.Charging

/-- Apply the actual adjacent geometric swaps in chronological order. -/
noncomputable def runCrossings {p : Nat} (A : PairedLines p) :
    List (Nat × Nat) → Nat → Nat
  | [], i => i
  | e::es, i => runCrossings A es (swapPosition (rankBefore A e e.1) i)

theorem runCrossings_append {p : Nat} (A : PairedLines p)
    (xs ys : List (Nat × Nat)) (i : Nat) :
    runCrossings A (xs++ys) i = runCrossings A ys (runCrossings A xs i) := by
  induction xs generalizing i with
  | nil => rfl
  | cons e es ih => exact ih _

/-- For any prefix of the actual sorted crossing list, the next event's
pre-crossing rank is obtained by applying precisely that prefix of swaps. -/
theorem prefix_rank {p : Nat} (A : PairedLines p) (hg : NoSimultaneousCrossings A)
    (pre post : List (Nat × Nat)) (e : Nat × Nat)
    (hs : chronologicalCrossings A = pre ++ e :: post)
    (i : Nat) (hi : i < 2*p) :
    runCrossings A pre i = rankBefore A e i := by
  have aux (rev : List (Nat × Nat)) : ∀ (post : List (Nat × Nat)) (e : Nat × Nat),
      chronologicalCrossings A = rev.reverse ++ e :: post →
      runCrossings A rev.reverse i = rankBefore A e i := by
    induction rev with
    | nil =>
      intro post e hs
      exact (first_rank A hg e post hs i hi).symm
    | cons a rev ih =>
      intro post e hs
      rw [List.reverse_cons] at hs ⊢
      have hs' : chronologicalCrossings A = rev.reverse ++ a :: e :: post := by
        simpa [List.append_assoc] using hs
      have hpre := ih (e :: post) a hs'
      have hvalid := (canonical_consecutive_gap A hg rev.reverse post a e hs').1
      rw [runCrossings_append,hpre]
      change swapPosition (rankBefore A a a.1) (rankBefore A a i) = rankBefore A e i
      rw [← rankAfter_eq_swap A hg a hvalid i hi]
      exact canonical_consecutive_ranks A hg rev.reverse post a e hs' i hi
  simpa using aux pre.reverse post e (by simpa using hs)

theorem nonempty_snoc {α : Type} (xs : List α) (h : xs ≠ []) :
    ∃ pre a, xs = pre ++ [a] := by
  induction xs with
  | nil => contradiction
  | cons x xs ih =>
    cases xs with
    | nil => exact ⟨[],x,rfl⟩
    | cons y ys =>
      obtain ⟨pre,a,ha⟩ := ih (by simp)
      exact ⟨x::pre,a,by simp [ha]⟩

theorem total_rank {p : Nat} (A : PairedLines p) (hg : NoSimultaneousCrossings A)
    (i : Nat) (hi : i < 2*p) :
    runCrossings A (chronologicalCrossings A) i = rightRank p i := by
  cases hs : chronologicalCrossings A with
  | nil =>
    have hp : p ≤ 1 := by
      by_cases hh : 1 < p
      · have hmem : (0,2) ∈ crossingPairs p := (mem_crossingPairs p 0 2).mpr (by omega)
        have hm := (chronologicalCrossings_perm A).mem_iff.mpr hmem
        rw [hs] at hm
        simp at hm
      · omega
    simp [runCrossings,rightRank]
    omega
  | cons e es =>
    obtain ⟨pre,a,heq⟩ := nonempty_snoc (e::es) (by simp)
    have hs' : chronologicalCrossings A = pre ++ [a] := hs.trans heq
    have hvalid := valid_mem.mpr ((chronologicalCrossings_perm A).mem_iff.mp (show a ∈ chronologicalCrossings A by rw [hs']; simp))
    rw [heq,runCrossings_append,prefix_rank A hg pre [] a hs' i hi]
    change swapPosition (rankBefore A a a.1) (rankBefore A a i) = rightRank p i
    rw [← rankAfter_eq_swap A hg a hvalid i hi]
    exact last_rank A hg a pre hs' i hi

#print axioms runCrossings_append
#print axioms prefix_rank
#print axioms total_rank
#print axioms nonempty_snoc
end PSS.Arrangement
