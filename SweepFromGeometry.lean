module

public import CanonicalSweep

@[expose] public section
namespace PSS.Arrangement
open PSS.Paper PSS.FrontierReach PSS.Charging

noncomputable def sweepEvent (n k : Nat) (G : GraphArrangement (2*n))
    (e : Nat × Nat) : SweepStep :=
  let g := rankBefore G.lines e e.1
  if g < k ∨ 4*n-k-1 ≤ g then .outer g
  else if isBlockedCrossing G e then .blocked (g-k) else .functional (g-k)

noncomputable def sweepOfPairs (n k : Nat) (G : GraphArrangement (2*n))
    (xs : List (Nat × Nat)) : List SweepStep :=
  (xs.map (sweepEvent n k G)).reverse

noncomputable def canonicalSweep (n k : Nat) (G : GraphArrangement (2*n)) : List SweepStep :=
  sweepOfPairs n k G (chronologicalCrossings G.lines)

theorem sweepEvent_move (n k : Nat) (G : GraphArrangement (2*n))
    (e : Nat × Nat) (i : Nat) :
    move k (sweepEvent n k G e) i = swapPosition (rankBefore G.lines e e.1) i := by
  unfold sweepEvent
  dsimp only
  split
  · rfl
  · rename_i h
    have hk : k ≤ rankBefore G.lines e e.1 := by omega
    have he : k + (rankBefore G.lines e e.1-k) = rankBefore G.lines e e.1 := by omega
    split <;> simp [move,he]

theorem position_sweepOfPairs (n k : Nat) (G : GraphArrangement (2*n))
    (xs : List (Nat × Nat)) (l : Line) :
    position k l (sweepOfPairs n k G xs) = runCrossings G.lines xs (lineIndex l) := by
  -- The reverse stored sequence is evaluated from its tail.
  have aux (ys : List (Nat × Nat)) : ∀ (pre : List (Nat × Nat)),
      position k l (sweepOfPairs n k G (pre++ys)) =
        runCrossings G.lines ys (position k l (sweepOfPairs n k G pre)) := by
    induction ys with
    | nil => intro pre; simp [runCrossings]
    | cons e ys ih =>
      intro pre
      have h := ih (pre++[e])
      rw [List.append_assoc] at h
      change position k l (sweepOfPairs n k G (pre++e::ys)) =
        runCrossings G.lines ys (position k l (sweepOfPairs n k G (pre++[e]))) at h
      have hsnoc : sweepOfPairs n k G (pre++[e]) =
          sweepEvent n k G e :: sweepOfPairs n k G pre := by
        simp [sweepOfPairs,List.reverse_append]
      rw [h,hsnoc]
      simp [position,sweepEvent_move,runCrossings]
  simpa [sweepOfPairs,position] using aux xs []

theorem canonicalSweep_final (n k : Nat) (G : GraphArrangement (2*n))
    (l : Line) (hl : l.2 < 2*n) :
    position k l (canonicalSweep n k G) = rightRank (2*n) (lineIndex l) := by
  unfold canonicalSweep
  rw [position_sweepOfPairs]
  exact total_rank G.lines G.generalPosition _ (by unfold lineIndex; split <;> omega)

theorem prefix_position (n k : Nat) (G : GraphArrangement (2*n))
    (pre post : List (Nat × Nat)) (e : Nat × Nat)
    (hs : chronologicalCrossings G.lines = pre ++ e :: post)
    (l : Line) (hl : l.2 < 2*n) :
    position k l (sweepOfPairs n k G pre) = rankBefore G.lines e (lineIndex l) := by
  rw [position_sweepOfPairs]
  exact prefix_rank G.lines G.generalPosition pre post e hs _ (by unfold lineIndex; split <;> omega)

theorem blocked_endpoints (n : Nat) (G : GraphArrangement (2*n)) (e : Nat × Nat)
    (hv : validCrossingPair (2*n) e) (hb : isBlockedCrossing G e = true) :
    e.1 % 2 = 0 ∧ e.2 % 2 = 0 ∧ e.1/2 < 2*n ∧ e.2/2 < 2*n ∧
      e.1/2 < e.2/2 ∧ G.edge (e.1/2) (e.2/2) = true := by
  simp only [isBlockedCrossing,Bool.and_eq_true,decide_eq_true_eq] at hb
  exact ⟨hb.1.1,hb.1.2,by have := hv.1; have := hv.2.1; omega,
    by have := hv.2.1; omega,hv.2.2,hb.2⟩

theorem canonicalStep_valid (n k : Nat) (G : GraphArrangement (2*n))
    (source : Nat → Prop)
    (hroles : ∀ u v, u < v → v < 2*n → G.edge u v = true → source u ∧ ¬ source v)
    (pre post : List (Nat × Nat)) (e : Nat × Nat)
    (hs : chronologicalCrossings G.lines = pre ++ e :: post) :
    validStep n k source (sweepEvent n k G e) (sweepOfPairs n k G pre) := by
  have hv : validCrossingPair (2*n) e :=
    valid_mem.mpr ((chronologicalCrossings_perm G.lines).mem_iff.mp (by rw [hs]; simp))
  unfold sweepEvent
  dsimp only
  split
  · rename_i h
    exact h
  · rename_i h
    have hk : k ≤ rankBefore G.lines e e.1 := by omega
    have hu : rankBefore G.lines e e.1 + 1 < 4*n-k := by omega
    have hmid : rankBefore G.lines e e.1-k+1 < 4*n-2*k := by omega
    split
    · rename_i hb
      have hEnds := blocked_endpoints n G e hv hb
      obtain ⟨hpar1,hpar2,hb1,hb2,hord,hedge⟩ := hEnds
      have hr := hroles _ _ hord hb2 hedge
      have hidx1 : lineIndex (black (e.1/2)) = e.1 := by simp [lineIndex,black]; omega
      have hidx2 : lineIndex (black (e.2/2)) = e.2 := by simp [lineIndex,black]; omega
      have hpos1 := prefix_position n k G pre post e hs (black (e.1/2)) hb1
      have hpos2 := prefix_position n k G pre post e hs (black (e.2/2)) hb2
      rw [hidx1] at hpos1
      rw [hidx2,rankBefore_crossing_adjacent G.lines G.generalPosition e hv] at hpos2
      exact ⟨hmid, e.1/2,e.2/2,hb1,hb2,hr.1,hr.2,by omega,by omega⟩
    · exact hmid

theorem canonicalSweep_valid (n k : Nat) (G : GraphArrangement (2*n))
    (source : Nat → Prop)
    (hroles : ∀ u v, u < v → v < 2*n → G.edge u v = true → source u ∧ ¬ source v) :
    validSweep n k source (canonicalSweep n k G) := by
  have aux (rev : List (Nat × Nat)) : ∀ post,
      chronologicalCrossings G.lines = rev.reverse ++ post →
      validSweep n k source (sweepOfPairs n k G rev.reverse) := by
    induction rev with
    | nil => intro post hs; trivial
    | cons e rev ih =>
      intro post hs
      rw [List.reverse_cons] at hs ⊢
      have hs' : chronologicalCrossings G.lines = rev.reverse ++ e :: post := by
        simpa [List.append_assoc] using hs
      have hstep := canonicalStep_valid n k G source hroles rev.reverse post e hs'
      have hv := ih (e::post) hs'
      have hsnoc : sweepOfPairs n k G (rev.reverse++[e]) =
          sweepEvent n k G e :: sweepOfPairs n k G rev.reverse := by
        simp [sweepOfPairs,List.reverse_append]
      rw [hsnoc]
      exact ⟨hstep,hv⟩
  have h := aux (chronologicalCrossings G.lines).reverse [] (by simp)
  simpa [canonicalSweep] using h

/-- A canonical actual geometric sweep supplies the previously assumed
finite Arrangement, under the left/right split endpoint property. -/
noncomputable def arrangementFromGeometry (n k : Nat) (G : GraphArrangement (2*n))
    (source : Nat → Prop)
    (hroles : ∀ u v, u < v → v < 2*n → G.edge u v = true → source u ∧ ¬ source v) :
    Arrangement n k ((canonicalSweep n k G).map project) :=
  arrangementOfSweep n k source _ (canonicalSweep_valid n k G source hroles)
    (canonicalSweep_final n k G)

#print axioms sweepEvent_move
#print axioms position_sweepOfPairs
#print axioms canonicalSweep_final
#print axioms prefix_position
#print axioms blocked_endpoints
#print axioms canonicalStep_valid
#print axioms canonicalSweep_valid
#print axioms arrangementFromGeometry
end PSS.Arrangement
