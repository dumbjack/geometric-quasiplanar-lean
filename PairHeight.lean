module

public import Lemma45

@[expose] public section
namespace PSS.Paper
open PSS.SuffixCut PSS.FrontierReach

structure PairedLines (p : Nat) where
  slope : Nat → Int
  intercept : Nat → Int
  slopes : ∀ i j, i < j → j < p → slope i < slope j
  grayBelow : ∀ i, i < p → intercept (2*i+1) < intercept (2*i)

def height {p : Nat} (A : PairedLines p) (i : Nat) (x : Int) : Int :=
  A.slope (i/2)*x + A.intercept i

theorem finite_abs_bound (f : Nat → Int) (N : Nat) :
    ∃ B : Int, 0 ≤ B ∧ ∀ i, i < N → -B ≤ f i ∧ f i ≤ B := by
  induction N with
  | zero => exact ⟨0,by omega,by omega⟩
  | succ N ih =>
    obtain ⟨B,hB,hf⟩ := ih
    let C := max B (max (f N) (-f N))
    have hc : B ≤ C := Int.le_max_left _ _
    have hf1 : f N ≤ C := Int.le_trans (Int.le_max_left _ _) (Int.le_max_right _ _)
    have hf2 : -f N ≤ C := Int.le_trans (Int.le_max_right _ _) (Int.le_max_right _ _)
    refine ⟨C,by omega,?_⟩
    intro i hi
    by_cases he : i = N
    · subst i; omega
    · obtain ⟨h1,h2⟩ := hf i (by omega)
      omega

/-- The affine height gap is strict at both ends when the slopes differ
and the sample coordinate dominates the intercept bound. -/
theorem distant_pair_order (a b c d B X : Int)
    (hab : a < b) (hc : -B ≤ c ∧ c ≤ B) (hd : -B ≤ d ∧ d ≤ B)
    (hX : 0 ≤ X) (hlarge : 2*B < X) :
    b*(-X)+d < a*(-X)+c ∧ a*X+c < b*X+d := by
  have hm := Int.mul_le_mul_of_nonneg_right (show 1 ≤ b-a by omega) hX
  rw [Int.one_mul, Int.sub_mul] at hm
  simp only [Int.mul_neg]
  omega

theorem same_pair_order {p : Nat} (A : PairedLines p) (i j : Nat)
    (hi : i < 2*p) (hj : j < 2*p)
    (he : i/2 = j/2) (hij : i%2 < j%2) (x : Int) :
    height A j x < height A i x := by
  have h0 : i = 2*(i/2) := by omega
  have h1 : j = 2*(i/2)+1 := by omega
  have hg := A.grayBelow (i/2) (by omega)
  have h : A.intercept j < A.intercept i := by
    rw [h1]
    have hh := congrArg A.intercept h0
    omega
  unfold height
  rw [← he]
  omega

theorem endpoints_strict_order {p : Nat} (A : PairedLines p) :
    ∃ X : Int, 0 < X ∧
      (∀ i j, i < 2*p → j < 2*p → i < j →
        height A j (-X) < height A i (-X)) ∧
      (∀ i j, i < 2*p → j < 2*p → rightRank p i < rightRank p j →
        height A j X < height A i X) := by
  obtain ⟨B,hB,hf⟩ := finite_abs_bound A.intercept (2*p)
  let X := 2*B+1
  have hx : 0 < X := by dsimp [X]; omega
  refine ⟨X,hx,?_,?_⟩
  · intro i j hi hj hij
    by_cases he : i/2 = j/2
    · exact same_pair_order A i j hi hj he (by omega) (-X)
    · have hs := A.slopes (i/2) (j/2) (by omega) (by omega)
      exact (distant_pair_order _ _ _ _ B X hs (hf i hi) (hf j hj)
        (by omega) (by dsimp [X]; omega)).1
  · intro i j hi hj hij
    rcases (rightRank_order p i j hi hj).mp hij with h | ⟨h,h'⟩
    · have hs := A.slopes (j/2) (i/2) h (by omega)
      exact (distant_pair_order _ _ _ _ B X hs (hf j hj) (hf i hi)
        (by omega) (by dsimp [X]; omega)).2
    · exact same_pair_order A i j hi hj h h' X

/-- Geometric version for integer affine coefficients. The two chosen
outer strips have ranks determined by actual heights; the frontier lies
on an actual line, with all selected lines weakly above it at the left
and strictly below it at the right. -/
theorem lemma45_integer_geometry (n k h : Nat) (es : List (Option ProcessEvent))
    (A : PairedLines (2*n))
    (hh : h ≤ 4*n-2*k) (hc : cutCount (networkEvents es) < h)
    (hn : ∀ i, 4*n-2*k-h ≤ i → ¬ ReachProcess h (networkEvents es) i) :
    ∃ (X : Int) (f0 fT : Nat), 0 < X ∧ f0 < 4*n ∧ fT < 4*n ∧
      f0 = k + m h es 0 - 1 ∧
      rightRank (2*n) fT = k + m h es es.length - 1 ∧
      ∀ i, i < 4*n → selected k h i →
        height A f0 (-X) ≤ height A i (-X) ∧
        height A i X < height A fT X := by
  obtain ⟨X,hX,hleft,hright⟩ := endpoints_strict_order A
  obtain ⟨_,he,ht⟩ := lemma44 n k h es hh hc hn
  have h0 := ht 0 (by omega)
  have hT := ht es.length (by omega)
  obtain ⟨f0,hf0,hf0r,_⟩ := frontier_line_exists (2*n) k (m h es 0)
    (leftStrip (2*n)) h0.1 (by have := h0.2.1; omega)
  obtain ⟨fT,hfT,hfTr,_⟩ := frontier_line_exists (2*n) k (m h es es.length)
    (rightStrip (2*n)) hT.1 (by have := hT.2.1; omega)
  change f0 = k + m h es 0 - 1 at hf0r
  change rightRank (2*n) fT = k + m h es es.length - 1 at hfTr
  refine ⟨X,f0,fT,hX,by omega,by omega,hf0r,hfTr,?_⟩
  intro i hi hs
  obtain ⟨ha,hb⟩ := lemma45 n k h es hh hc hn i hi hs
  change i < k + m h es 0 at ha
  change k + m h es es.length ≤ rightRank (2*n) i at hb
  constructor
  · by_cases h : i = f0
    · subst i; exact Int.le_refl _
    · exact Int.le_of_lt (hleft i f0 (by omega) hf0 (by omega))
  · exact hright fT i hfT (by omega) (by omega)

#print axioms finite_abs_bound
#print axioms distant_pair_order
#print axioms same_pair_order
#print axioms endpoints_strict_order
#print axioms lemma45_integer_geometry

theorem endpoints_outer_rays {p : Nat} (A : PairedLines p) :
    ∃ X : Int, 0 < X ∧
      (∀ i j, i < 2*p → j < 2*p → i < j →
        ∀ x, x ≤ -X → height A j x < height A i x) ∧
      (∀ i j, i < 2*p → j < 2*p → rightRank p i < rightRank p j →
        ∀ x, X ≤ x → height A j x < height A i x) := by
  obtain ⟨B,hB,hf⟩ := finite_abs_bound A.intercept (2*p)
  let X := 2*B+1
  have hx : 0 < X := by dsimp [X]; omega
  refine ⟨X,hx,?_,?_⟩
  · intro i j hi hj hij x hxx
    by_cases he : i/2 = j/2
    · exact same_pair_order A i j hi hj he (by omega) x
    · have hs := A.slopes (i/2) (j/2) (by omega) (by omega)
      have hg := (distant_pair_order _ _ _ _ B (-x) hs (hf i hi) (hf j hj)
        (by omega) (by dsimp [X] at hxx; omega)).1
      simpa [height] using hg
  · intro i j hi hj hij x hxx
    rcases (rightRank_order p i j hi hj).mp hij with h | ⟨h,h'⟩
    · have hs := A.slopes (j/2) (i/2) h (by omega)
      exact (distant_pair_order _ _ _ _ B x hs (hf j hj) (hf i hi)
        (by omega) (by dsimp [X] at hxx; omega)).2
    · exact same_pair_order A i j hi hj h h' x

theorem lemma45_integer_rays (n k h : Nat) (es : List (Option ProcessEvent))
    (A : PairedLines (2*n))
    (hh : h ≤ 4*n-2*k) (hc : cutCount (networkEvents es) < h)
    (hn : ∀ i, 4*n-2*k-h ≤ i → ¬ ReachProcess h (networkEvents es) i) :
    ∃ (X : Int) (f0 fT : Nat), 0 < X ∧ f0 < 4*n ∧ fT < 4*n ∧
      f0 = k + m h es 0 - 1 ∧
      rightRank (2*n) fT = k + m h es es.length - 1 ∧
      ∀ i, i < 4*n → selected k h i →
        (∀ x, x ≤ -X → height A f0 x ≤ height A i x) ∧
        (∀ x, X ≤ x → height A i x < height A fT x) := by
  obtain ⟨X,hX,hleft,hright⟩ := endpoints_outer_rays A
  obtain ⟨_,he,ht⟩ := lemma44 n k h es hh hc hn
  have h0 := ht 0 (by omega)
  have hT := ht es.length (by omega)
  obtain ⟨f0,hf0,hf0r,_⟩ := frontier_line_exists (2*n) k (m h es 0)
    (leftStrip (2*n)) h0.1 (by have := h0.2.1; omega)
  obtain ⟨fT,hfT,hfTr,_⟩ := frontier_line_exists (2*n) k (m h es es.length)
    (rightStrip (2*n)) hT.1 (by have := hT.2.1; omega)
  change f0 = k + m h es 0 - 1 at hf0r
  change rightRank (2*n) fT = k + m h es es.length - 1 at hfTr
  refine ⟨X,f0,fT,hX,by omega,by omega,hf0r,hfTr,?_⟩
  intro i hi hs
  obtain ⟨ha,hb⟩ := lemma45 n k h es hh hc hn i hi hs
  change i < k + m h es 0 at ha
  change k + m h es es.length ≤ rightRank (2*n) i at hb
  constructor
  · intro x hx
    by_cases h : i = f0
    · subst i; exact Int.le_refl _
    · exact Int.le_of_lt (hleft i f0 (by omega) hf0 (by omega) x hx)
  · intro x hx
    exact hright fT i hfT (by omega) (by omega) x hx

#print axioms endpoints_outer_rays
#print axioms lemma45_integer_rays

end PSS.Paper
