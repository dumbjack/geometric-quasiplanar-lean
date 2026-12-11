module

public import SweepFromGeometry

@[expose] public section
namespace PSS.Arrangement
open PSS.Paper PSS.FrontierReach PSS.Charging PSS.Dual

/-- The actual dual lines of integer points, with a small downward
displacement for each grey partner. -/
def dualPairs (n : Nat) (point : Nat → Point) (scale : Int) (offset : Nat → Int)
    (hx : ∀ i j, i < j → j < 2*n → (point i).x < (point j).x)
    (ho : ∀ i < 2*n, 0 < offset i) : PairedLines (2*n) where
  slope := fun i => (point i).x
  intercept := fun i => -scale*(point (i/2)).y - (if i%2=1 then offset (i/2) else 0)
  slopes := hx
  grayBelow := by
    intro i hi
    have hp := ho i hi
    have h0 : (2*i)/2=i := by omega
    have h1 : (2*i+1)/2=i := by omega
    have h2 : (2*i)%2=0 := by omega
    have h3 : (2*i+1)%2=1 := by omega
    simp [h0,h1,h2,h3]
    omega

theorem dual_slope {n : Nat} (point : Nat → Point) (scale : Int) (offset : Nat → Int)
    (hx ho) (i : Nat) : (dualPairs n point scale offset hx ho).slope i = (point i).x := rfl

theorem dual_intercept {n : Nat} (point : Nat → Point) (scale : Int) (offset : Nat → Int)
    (hx ho) (l : Line) :
    (dualPairs n point scale offset hx ho).intercept (lineIndex l) =
      -scale*(point l.2).y - (if l.1 then offset l.2 else 0) := by
  rcases l with ⟨c,i⟩
  cases c <;> simp [dualPairs,lineIndex]
  all_goals
    have h0 : (2*i)/2=i := by omega
    have h1 : (2*i+1)/2=i := by omega
    have h2 : (2*i)%2=0 := by omega
    have h3 : (2*i+1)%2=1 := by omega
    simp [h0,h1,h2,h3]

theorem lineIndex_div (l : Line) : lineIndex l / 2 = l.2 := by
  rcases l with ⟨c,i⟩
  cases c <;> simp [lineIndex] <;> omega

theorem black_crossing_valid (n u v : Nat) (huv : u < v) (hv : v < 2*n) :
    validCrossingPair (2*n) (lineIndex (black u),lineIndex (black v)) := by
  unfold validCrossingPair
  simp [lineIndex,black]
  omega

theorem dual_crossing_key {n : Nat} (point : Nat → Point) (scale : Int) (offset : Nat → Int)
    (hx ho) (u v : Nat) (huv : u < v) (hv : v < 2*n) :
    let A := dualPairs n point scale offset hx ho
    let e := (lineIndex (black u),lineIndex (black v))
    (crossingKey A e).num = scale*((point v).y-(point u).y) ∧
      (crossingKey A e).den = (point v).x-(point u).x := by
  dsimp only
  rw [crossingKey_fields _ _ (black_crossing_valid n u v huv hv) |>.1,
    crossingKey_fields _ _ (black_crossing_valid n u v huv hv) |>.2]
  change (dualPairs n point scale offset hx ho).intercept (lineIndex (black u)) -
    (dualPairs n point scale offset hx ho).intercept (lineIndex (black v)) = _ ∧
    (dualPairs n point scale offset hx ho).slope (lineIndex (black v)/2) -
    (dualPairs n point scale offset hx ho).slope (lineIndex (black u)/2) = _
  rw [dual_intercept,dual_intercept,lineIndex_div,lineIndex_div,dual_slope,dual_slope]
  simp [black,Int.mul_sub,Int.neg_mul]
  omega

theorem dual_height_at {n : Nat} (point : Nat → Point) (scale : Int) (offset : Nat → Int)
    (hx ho) (u v : Nat) (huv : u < v) (hv : v < 2*n) (l : Line) :
    heightNumerator (dualPairs n point scale offset hx ho) (lineIndex l)
      (crossingKey (dualPairs n point scale offset hx ho) (lineIndex (black u),lineIndex (black v))) =
      localHeight point scale offset u v l := by
  have h := dual_crossing_key point scale offset hx ho u v huv hv
  unfold heightNumerator localHeight evalAt
  rw [h.1,h.2,lineIndex_div,dual_slope,dual_intercept]
  rcases l with ⟨c,j⟩
  cases c <;> simp [Int.mul_sub,Int.sub_mul,Int.neg_mul,Int.mul_neg,Int.mul_assoc,Int.mul_left_comm,Int.mul_comm] <;> omega

#print axioms dual_intercept
#print axioms lineIndex_div
#print axioms black_crossing_valid
#print axioms dual_crossing_key
#print axioms dual_height_at

def dualGraph (n : Nat) (point : Nat → Point) (scale : Int) (offset : Nat → Int)
    (hx ho) (edge : Nat → Nat → Bool) (he : ∀ u v, edge u v = edge v u)
    (hg : NoSimultaneousCrossings (dualPairs n point scale offset hx ho)) :
    GraphArrangement (2*n) :=
  ⟨dualPairs n point scale offset hx ho,edge,he,hg⟩

theorem dual_graph_geometricStep (n k : Nat) (point : Nat → Point) (scale : Int) (offset : Nat → Int)
    (hx ho) (edge : Nat → Nat → Bool) (he : ∀ u v, edge u v = edge v u)
    (hg : NoSimultaneousCrossings (dualPairs n point scale offset hx ho))
    (hs : 0 < scale)
    (hsmall : ∀ u v w, u < v → v < 2*n → w < 2*n →
      0 < offset w*((point v).x-(point u).x) ∧ offset w*((point v).x-(point u).x) < scale)
    (pre post : List (Nat × Nat)) (e : Nat × Nat)
    (hlist : chronologicalCrossings (dualPairs n point scale offset hx ho) = pre ++ e :: post) :
    let G := dualGraph n point scale offset hx ho edge he hg
    geometricStep n k point (fun u v => edge u v = true) scale offset
      (sweepEvent n k G e) (sweepOfPairs n k G pre) := by
  dsimp only
  let G := dualGraph n point scale offset hx ho edge he hg
  change geometricStep n k point _ scale offset (sweepEvent n k G e) (sweepOfPairs n k G pre)
  have hv : validCrossingPair (2*n) e :=
    valid_mem.mpr ((chronologicalCrossings_perm G.lines).mem_iff.mp (by rw [show chronologicalCrossings G.lines = _ from hlist]; simp))
  unfold sweepEvent
  dsimp only
  split
  · trivial
  · rename_i houter
    split
    · rename_i hb
      obtain ⟨hpar1,hpar2,hb1,hb2,hord,hedge⟩ := blocked_endpoints n G e hv hb
      have hidx1 : lineIndex (black (e.1/2)) = e.1 := by simp [lineIndex,black]; omega
      have hidx2 : lineIndex (black (e.2/2)) = e.2 := by simp [lineIndex,black]; omega
      have hpos1 := prefix_position n k G pre post e hlist (black (e.1/2)) hb1
      have hpos2 := prefix_position n k G pre post e hlist (black (e.2/2)) hb2
      rw [hidx1] at hpos1
      rw [hidx2,rankBefore_crossing_adjacent G.lines hg e hv] at hpos2
      have hk : k ≤ rankBefore G.lines e e.1 := by omega
      change localGeometry n k point _ scale offset _ _
      intro u v hu hv' hpu hpv
      have heq1 : black u = black (e.1/2) := position_injective k (sweepOfPairs n k G pre) (by omega)
      have heq2 : black v = black (e.2/2) := position_injective k (sweepOfPairs n k G pre) (by omega)
      have h1 : u = e.1/2 := congrArg Prod.snd heq1
      have h2 : v = e.2/2 := congrArg Prod.snd heq2
      have huv : u < v := by omega
      have hevent : e = (lineIndex (black u),lineIndex (black v)) := by
        apply Prod.ext <;> simp [h1,h2,hidx1,hidx2]
      have hheight (l : Line) :
          heightNumerator G.lines (lineIndex l) (crossingKey G.lines e) =
            localHeight point scale offset u v l := by
        rw [hevent]
        exact dual_height_at point scale offset hx ho u v huv hv' l
      refine ⟨hx u v huv hv',fun w hw => hsmall u v w huv hv' hw,?_,?_,?_⟩
      · intro w hw hwu hwv hbad
        have hidxw : lineIndex (black w) < 2*(2*n) := by simp [lineIndex,black]; omega
        have hn1 : lineIndex (black w) ≠ e.1 := by rw [← hidx1]; intro h; exact hwu ((congrArg Prod.snd (lineIndex_injective h)).trans h1.symm)
        have hn2 : lineIndex (black w) ≠ e.2 := by rw [← hidx2]; intro h; exact hwv ((congrArg Prod.snd (lineIndex_injective h)).trans h2.symm)
        apply no_third_line_tie G.lines hg e hv _ hidxw hn1 hn2
        rw [hheight,← hidx1,← h1,hheight]
        simp [localHeight,black,hbad]
      · rw [h1,h2]
        exact hedge
      · intro a b ha hbb hlt
        have hap := prefix_position n k G pre post e hlist a ha
        have hbp := prefix_position n k G pre post e hlist b hbb
        rw [hap,hbp]
        apply rankBefore_lt_of_before G.lines e (by unfold lineIndex; split <;> omega)
        exact Or.inl (by rw [hheight,hheight]; exact hlt)
    · trivial

theorem dual_graph_geometricSweep (n k : Nat) (point : Nat → Point) (scale : Int) (offset : Nat → Int)
    (hx ho) (edge : Nat → Nat → Bool) (he : ∀ u v, edge u v = edge v u)
    (hg : NoSimultaneousCrossings (dualPairs n point scale offset hx ho))
    (hs : 0 < scale)
    (hsmall : ∀ u v w, u < v → v < 2*n → w < 2*n →
      0 < offset w*((point v).x-(point u).x) ∧ offset w*((point v).x-(point u).x) < scale) :
    geometricSweep n k point (fun u v => edge u v = true) scale offset
      (canonicalSweep n k (dualGraph n point scale offset hx ho edge he hg)) := by
  let G := dualGraph n point scale offset hx ho edge he hg
  have aux (rev : List (Nat × Nat)) : ∀ post,
      chronologicalCrossings G.lines = rev.reverse ++ post →
      geometricSweep n k point (fun u v => edge u v = true) scale offset
        (sweepOfPairs n k G rev.reverse) := by
    induction rev with
    | nil => intro post hh; trivial
    | cons e rev ih =>
      intro post hh
      rw [List.reverse_cons] at hh ⊢
      have hh' : chronologicalCrossings G.lines = rev.reverse ++ e :: post := by
        simpa [List.append_assoc] using hh
      have hstep := dual_graph_geometricStep n k point scale offset hx ho edge he hg hs hsmall rev.reverse post e hh'
      have htail := ih (e::post) hh'
      have hsnoc : sweepOfPairs n k G (rev.reverse++[e]) =
          sweepEvent n k G e :: sweepOfPairs n k G rev.reverse := by
        simp [sweepOfPairs,List.reverse_append]
      rw [hsnoc]
      exact ⟨hstep,htail⟩
  have hh := aux (chronologicalCrossings G.lines).reverse [] (by simp)
  simpa [canonicalSweep,G] using hh

#print axioms dual_graph_geometricStep
#print axioms dual_graph_geometricSweep

#print axioms dual_slope
#print axioms dualPairs
#print axioms dualGraph
end PSS.Arrangement
