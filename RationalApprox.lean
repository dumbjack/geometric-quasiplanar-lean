module

public import RealGeometry
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Data.Rat.Cast.Order

@[expose] public section

namespace PSS.RealGeom

structure QPoint where
  x : ℚ
  y : ℚ
  deriving DecidableEq

def qsub (a b : QPoint) : QPoint := ⟨a.x - b.x, a.y - b.y⟩
def qdet (a b : QPoint) : ℚ := a.x * b.y - a.y * b.x
def qorient (a b c : QPoint) : ℚ := qdet (qsub b a) (qsub c a)

def QOpp (a b : ℚ) : Prop := (a < 0 ∧ 0 < b) ∨ (0 < a ∧ b < 0)

def QProperCross (a b c d : QPoint) : Prop :=
  QOpp (qorient a b c) (qorient a b d) ∧ QOpp (qorient c d a) (qorient c d b)

def QPoint.toRPoint (p : QPoint) : RPoint := ⟨(p.x : ℝ), (p.y : ℝ)⟩

theorem rorient_toRPoint (a b c : QPoint) :
    rorient a.toRPoint b.toRPoint c.toRPoint = (qorient a b c : ℝ) := by
  simp only [QPoint.toRPoint, rorient, rdet, rsub, qorient, qdet, qsub]
  push_cast
  rfl

theorem exists_pos_lower_nat (m : Nat) (f : Nat → ℝ) (hf : ∀ i < m, 0 < f i) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ i < m, δ ≤ f i := by
  induction m with
  | zero => exact ⟨1, by norm_num, fun i hi => by omega⟩
  | succ m ih =>
    obtain ⟨δ, hδ, hle⟩ := ih (fun i hi => hf i (by omega))
    refine ⟨min δ (f m), lt_min hδ (hf m (by omega)), ?_⟩
    intro i hi
    by_cases h : i < m
    · exact le_trans (min_le_left _ _) (hle i h)
    · have heq : i = m := by omega
      subst heq
      exact min_le_right _ _

theorem exists_coord_bound (n : Nat) (p : Nat → RPoint) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ i < n, |(p i).x| ≤ M ∧ |(p i).y| ≤ M := by
  induction n with
  | zero => exact ⟨0, le_rfl, fun i hi => by omega⟩
  | succ n ih =>
    obtain ⟨M, hM, hle⟩ := ih
    let M' := max M (max |(p n).x| |(p n).y|)
    refine ⟨M', le_trans hM (le_max_left _ _), ?_⟩
    intro i hi
    by_cases h : i < n
    · obtain ⟨hx, hy⟩ := hle i h
      exact ⟨le_trans hx (le_max_left _ _), le_trans hy (le_max_left _ _)⟩
    · have heq : i = n := by omega
      subst heq
      exact ⟨le_trans (le_max_left _ _) (le_max_right _ _),
             le_trans (le_max_right _ _) (le_max_right _ _)⟩

theorem exists_xgap_lower (n : Nat) (p : Nat → RPoint)
    (hx : ∀ i j, i < j → j < n → (p i).x < (p j).x) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ i j, i < j → j < n → δ ≤ (p j).x - (p i).x := by
  have h1 : ∀ i < n, ∃ δ : ℝ, 0 < δ ∧ ∀ j < n, i < j → δ ≤ (p j).x - (p i).x := by
    intro i _
    obtain ⟨δ, hδ, hle⟩ := exists_pos_lower_nat n
      (fun j => if i < j then (p j).x - (p i).x else 1)
      (fun j hj => by
        split_ifs with hij
        · linarith [hx i j hij hj]
        · norm_num)
    refine ⟨δ, hδ, fun j hj hij => ?_⟩
    have := hle j hj
    simpa [hij] using this
  choose d hd hdl using h1
  obtain ⟨δ, hδ, hle⟩ := exists_pos_lower_nat n
    (fun i => if h : i < n then d i h else 1)
    (fun i hi => by simp [hi, hd i hi])
  refine ⟨δ, hδ, fun i j hij hj => ?_⟩
  have hi : i < n := Nat.lt_trans hij hj
  have hdi : δ ≤ d i hi := by simpa [hi] using hle i hi
  exact le_trans hdi (hdl i hi j hj hij)

theorem exists_orient_lower (n : Nat) (p : Nat → RPoint)
    (hgen : ∀ i j l, i < n → j < n → l < n → i ≠ j → i ≠ l → j ≠ l →
      rorient (p i) (p j) (p l) ≠ 0) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ i j l, i < n → j < n → l < n → i ≠ j → i ≠ l → j ≠ l →
      δ ≤ |rorient (p i) (p j) (p l)| := by
  have h1 : ∀ i < n, ∀ j < n, ∃ δ : ℝ, 0 < δ ∧
      ∀ l < n, i ≠ j → i ≠ l → j ≠ l → δ ≤ |rorient (p i) (p j) (p l)| := by
    intro i hi j hj
    obtain ⟨δ, hδ, hle⟩ := exists_pos_lower_nat n
      (fun l => if i ≠ j ∧ i ≠ l ∧ j ≠ l then |rorient (p i) (p j) (p l)| else 1)
      (fun l hl => by
        split_ifs with hne
        · exact abs_pos.mpr (hgen i j l hi hj hl hne.1 hne.2.1 hne.2.2)
        · norm_num)
    refine ⟨δ, hδ, fun l hl h1 h2 h3 => ?_⟩
    have := hle l hl
    simpa [h1, h2, h3] using this
  choose d2 hd2 hdl2 using h1
  have h2 : ∀ i < n, ∃ δ : ℝ, 0 < δ ∧
      ∀ j < n, ∀ l < n, i ≠ j → i ≠ l → j ≠ l → δ ≤ |rorient (p i) (p j) (p l)| := by
    intro i hi
    obtain ⟨δ, hδ, hle⟩ := exists_pos_lower_nat n
      (fun j => if hj : j < n then d2 i hi j hj else 1)
      (fun j hj => by simp [hj, hd2 i hi j hj])
    refine ⟨δ, hδ, fun j hj l hl hne1 hne2 hne3 => ?_⟩
    have hdj : δ ≤ d2 i hi j hj := by simpa [hj] using hle j hj
    exact le_trans hdj (hdl2 i hi j hj l hl hne1 hne2 hne3)
  choose d1 hd1 hdl1 using h2
  obtain ⟨δ, hδ, hle⟩ := exists_pos_lower_nat n
    (fun i => if hi : i < n then d1 i hi else 1)
    (fun i hi => by simp [hi, hd1 i hi])
  refine ⟨δ, hδ, fun i j l hi hj hl hne1 hne2 hne3 => ?_⟩
  have hdi : δ ≤ d1 i hi := by simpa [hi] using hle i hi
  exact le_trans hdi (hdl1 i hi j hj l hl hne1 hne2 hne3)

theorem prod_approx_bound {u v u' v' M ε : ℝ} (hM : 0 ≤ M) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    (hu : |u| ≤ 2 * M) (hv : |v| ≤ 2 * M)
    (hdu : |u' - u| ≤ 2 * ε) (hdv : |v' - v| ≤ 2 * ε) :
    |u' * v' - u * v| ≤ (8 * M + 4) * ε := by
  have hu' : |u'| ≤ 2 * M + 2 := by
    have htri : |u'| ≤ |u' - u| + |u| := by
      have := abs_add_le (u' - u) u
      simpa using this
    linarith
  have hid : u' * v' - u * v = u' * (v' - v) + (u' - u) * v := by ring
  rw [hid]
  have h1 : |u' * (v' - v)| ≤ (2 * M + 2) * (2 * ε) := by
    rw [abs_mul]
    exact mul_le_mul hu' hdv (abs_nonneg _) (by linarith)
  have h2 : |(u' - u) * v| ≤ (2 * ε) * (2 * M) := by
    rw [abs_mul]
    exact mul_le_mul hdu hv (abs_nonneg _) (by linarith)
  have htri := abs_add_le (u' * (v' - v)) ((u' - u) * v)
  linarith

theorem rorient_approx_bound (a b c a' b' c' : RPoint) (M ε : ℝ)
    (hM : 0 ≤ M) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    (hax : |a.x| ≤ M) (hay : |a.y| ≤ M)
    (hbx : |b.x| ≤ M) (hby : |b.y| ≤ M)
    (hcx : |c.x| ≤ M) (hcy : |c.y| ≤ M)
    (hdax : |a'.x - a.x| ≤ ε) (hday : |a'.y - a.y| ≤ ε)
    (hdbx : |b'.x - b.x| ≤ ε) (hdby : |b'.y - b.y| ≤ ε)
    (hdcx : |c'.x - c.x| ≤ ε) (hdcy : |c'.y - c.y| ≤ ε) :
    |rorient a' b' c' - rorient a b c| ≤ (16 * M + 8) * ε := by
  have hdiff2 : ∀ {x y x' y' B : ℝ}, |x' - x| ≤ B → |y' - y| ≤ B → |(x' - y') - (x - y)| ≤ 2 * B := by
    intro x y x' y' B hx hy
    have hid : (x' - y') - (x - y) = (x' - x) + -(y' - y) := by ring
    rw [hid]
    have htri := abs_add_le (x' - x) (-(y' - y))
    rw [abs_neg] at htri
    linarith
  have hsum2 : ∀ {x y B : ℝ}, |x| ≤ B → |y| ≤ B → |x - y| ≤ 2 * B := by
    intro x y B hx hy
    have htri := abs_sub x y
    linarith
  have hp1 := prod_approx_bound hM hε0 hε1
    (hsum2 hbx hax) (hsum2 hcy hay) (hdiff2 hdbx hdax) (hdiff2 hdcy hday)
  have hp2 := prod_approx_bound hM hε0 hε1
    (hsum2 hby hay) (hsum2 hcx hax) (hdiff2 hdby hday) (hdiff2 hdcx hdax)
  have hid : rorient a' b' c' - rorient a b c =
      ((b'.x - a'.x) * (c'.y - a'.y) - (b.x - a.x) * (c.y - a.y)) -
      ((b'.y - a'.y) * (c'.x - a'.x) - (b.y - a.y) * (c.x - a.x)) := by
    simp only [rorient, rdet, rsub]; ring
  rw [hid]
  have htri := abs_sub
    ((b'.x - a'.x) * (c'.y - a'.y) - (b.x - a.x) * (c.y - a.y))
    ((b'.y - a'.y) * (c'.x - a'.x) - (b.y - a.y) * (c.x - a.x))
  linarith

theorem exists_rat_near (r ε : ℝ) (hε : 0 < ε) : ∃ q : ℚ, |(q : ℝ) - r| < ε := by
  obtain ⟨q, h1, h2⟩ := exists_rat_btwn (show r - ε < r + ε by linarith)
  exact ⟨q, abs_lt.mpr ⟨by linarith, by linarith⟩⟩

theorem rational_approximation (n : Nat) (p : Nat → RPoint)
    (hx : ∀ i j, i < j → j < n → (p i).x < (p j).x)
    (hgen : ∀ i j l, i < n → j < n → l < n → i ≠ j → i ≠ l → j ≠ l →
      rorient (p i) (p j) (p l) ≠ 0) :
    ∃ q : Nat → QPoint,
      (∀ i j, i < j → j < n → (q i).x < (q j).x) ∧
      (∀ i j l, i < n → j < n → l < n → i ≠ j → i ≠ l → j ≠ l →
        (0 < qorient (q i) (q j) (q l) ↔ 0 < rorient (p i) (p j) (p l)) ∧
        (qorient (q i) (q j) (q l) < 0 ↔ rorient (p i) (p j) (p l) < 0) ∧
        qorient (q i) (q j) (q l) ≠ 0) := by
  obtain ⟨M, hM, hcoord⟩ := exists_coord_bound n p
  obtain ⟨δx, hδx, hxgap⟩ := exists_xgap_lower n p hx
  obtain ⟨δo, hδo, hogap⟩ := exists_orient_lower n p hgen
  let δ := min δx δo
  have hδ : 0 < δ := lt_min hδx hδo
  let ε := min 1 (min (δ / 3) (δ / (16 * M + 9)))
  have hden : 0 < 16 * M + 9 := by linarith
  have hε : 0 < ε := lt_min (by norm_num) (lt_min (by linarith) (div_pos hδ hden))
  have hε1 : ε ≤ 1 := min_le_left _ _
  have hεx : ε ≤ δ / 3 := le_trans (min_le_right _ _) (min_le_left _ _)
  have hεo : ε ≤ δ / (16 * M + 9) := le_trans (min_le_right _ _) (min_le_right _ _)
  have happrox : ∀ i : Nat, ∃ qi : QPoint,
      |(qi.x : ℝ) - (p i).x| < ε ∧ |(qi.y : ℝ) - (p i).y| < ε := by
    intro i
    obtain ⟨qx, hqx⟩ := exists_rat_near (p i).x ε hε
    obtain ⟨qy, hqy⟩ := exists_rat_near (p i).y ε hε
    exact ⟨⟨qx, qy⟩, hqx, hqy⟩
  choose q hq using happrox
  refine ⟨q, ?_, ?_⟩
  · intro i j hij hj
    have hgap : δ ≤ (p j).x - (p i).x := le_trans (min_le_left _ _) (hxgap i j hij hj)
    have hqi := abs_lt.mp (hq i).1
    have hqj := abs_lt.mp (hq j).1
    have hlt : ((q i).x : ℝ) < ((q j).x : ℝ) := by linarith
    exact Rat.cast_lt.mp hlt
  · intro i j l hi hj hl hne1 hne2 hne3
    have hgap : δ ≤ |rorient (p i) (p j) (p l)| :=
      le_trans (min_le_right _ _) (hogap i j l hi hj hl hne1 hne2 hne3)
    have hbd := rorient_approx_bound (p i) (p j) (p l)
      (q i).toRPoint (q j).toRPoint (q l).toRPoint M ε hM (le_of_lt hε) hε1
      (hcoord i hi).1 (hcoord i hi).2
      (hcoord j hj).1 (hcoord j hj).2
      (hcoord l hl).1 (hcoord l hl).2
      (le_of_lt (hq i).1) (le_of_lt (hq i).2)
      (le_of_lt (hq j).1) (le_of_lt (hq j).2)
      (le_of_lt (hq l).1) (le_of_lt (hq l).2)
    rw [rorient_toRPoint] at hbd
    have hmul : (16 * M + 9) * ε ≤ δ := by
      have h := mul_le_mul_of_nonneg_left hεo (le_of_lt hden)
      rwa [mul_div_cancel₀ _ (ne_of_gt hden)] at h
    have hstrict : |(qorient (q i) (q j) (q l) : ℝ) - rorient (p i) (p j) (p l)| <
        |rorient (p i) (p j) (p l)| := by
      nlinarith
    have hdiff := abs_lt.mp hstrict
    have hpos_iff : 0 < qorient (q i) (q j) (q l) ↔ 0 < rorient (p i) (p j) (p l) := by
      rw [← Rat.cast_lt (K := ℝ), Rat.cast_zero]
      constructor
      · intro hqpos
        by_contra hle
        have hle' : rorient (p i) (p j) (p l) ≤ 0 := le_of_not_gt hle
        rw [abs_of_nonpos hle'] at hdiff
        linarith
      · intro hrpos
        rw [abs_of_pos hrpos] at hdiff
        linarith
    have hneg_iff : qorient (q i) (q j) (q l) < 0 ↔ rorient (p i) (p j) (p l) < 0 := by
      rw [← Rat.cast_lt (K := ℝ), Rat.cast_zero]
      constructor
      · intro hqneg
        by_contra hge
        have hge' : 0 ≤ rorient (p i) (p j) (p l) := le_of_not_gt hge
        rw [abs_of_nonneg hge'] at hdiff
        linarith
      · intro hrneg
        rw [abs_of_neg hrneg] at hdiff
        linarith
    refine ⟨hpos_iff, hneg_iff, ?_⟩
    intro hzero
    rcases lt_or_gt_of_ne (hgen i j l hi hj hl hne1 hne2 hne3) with hlt | hgt
    · have := hneg_iff.mpr hlt; rw [hzero] at this; exact lt_irrefl _ this
    · have := hpos_iff.mpr hgt; rw [hzero] at this; exact lt_irrefl _ this

#print axioms rational_approximation
end PSS.RealGeom
