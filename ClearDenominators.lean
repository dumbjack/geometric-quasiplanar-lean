module

public import RationalApprox
public import DualOrientation

@[expose] public section

namespace PSS.RealGeom
open PSS.Dual

/-- Positive common denominator for all x and y coordinates of `q 0, ..., q (n - 1)`. -/
def commonDen (q : Nat → QPoint) : Nat → Nat
  | 0 => 1
  | k + 1 => commonDen q k * (q k).x.den * (q k).y.den

theorem commonDen_pos (q : Nat → QPoint) (n : Nat) : 0 < commonDen q n := by
  induction n with
  | zero => simp [commonDen]
  | succ k ih =>
    unfold commonDen
    exact Nat.mul_pos (Nat.mul_pos ih (q k).x.den_pos) (q k).y.den_pos

theorem dvd_commonDen_x (q : Nat → QPoint) (n : Nat) {i : Nat} (hi : i < n) :
    (q i).x.den ∣ commonDen q n := by
  induction n with
  | zero => omega
  | succ k ih =>
    unfold commonDen
    by_cases h : i < k
    · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (ih h) _) _
    · have heq : i = k := by omega
      subst heq
      exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _

theorem dvd_commonDen_y (q : Nat → QPoint) (n : Nat) {i : Nat} (hi : i < n) :
    (q i).y.den ∣ commonDen q n := by
  induction n with
  | zero => omega
  | succ k ih =>
    unfold commonDen
    by_cases h : i < k
    · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (ih h) _) _
    · have heq : i = k := by omega
      subst heq
      exact dvd_mul_left _ _

def scaleRat (M : Nat) (r : ℚ) : Int :=
  r.num * ((M / r.den : Nat) : Int)

theorem scaleRat_cast {M : Nat} {r : ℚ} (hdvd : r.den ∣ M) :
    (scaleRat M r : ℚ) = (M : ℚ) * r := by
  have hden_ne : (r.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt r.den_pos)
  have hM : (M : ℚ) = (r.den : ℚ) * ((M / r.den : Nat) : ℚ) := by
    exact_mod_cast (Nat.mul_div_cancel' hdvd).symm
  have hr : (r.den : ℚ) * r = (r.num : ℚ) := by
    calc
      (r.den : ℚ) * r = (r.den : ℚ) * ((r.num : ℚ) / (r.den : ℚ)) := by
        rw [Rat.num_div_den r]
      _ = (r.num : ℚ) := mul_div_cancel₀ _ hden_ne
  calc
    (scaleRat M r : ℚ) = (r.num : ℚ) * ((M / r.den : Nat) : ℚ) := by
      unfold scaleRat; push_cast; rfl
    _ = ((r.den : ℚ) * r) * ((M / r.den : Nat) : ℚ) := by rw [hr]
    _ = ((r.den : ℚ) * ((M / r.den : Nat) : ℚ)) * r := by ring
    _ = (M : ℚ) * r := by rw [← hM]

def clearPoint (M : Nat) (p : QPoint) : Point :=
  ⟨scaleRat M p.x, scaleRat M p.y⟩

theorem clearPoint_x_lt_iff {M : Nat} (hM : 0 < M) {a b : QPoint}
    (ha : a.x.den ∣ M) (hb : b.x.den ∣ M) :
    (clearPoint M a).x < (clearPoint M b).x ↔ a.x < b.x := by
  have hMq : (0 : ℚ) < (M : ℚ) := Nat.cast_pos.mpr hM
  rw [← Int.cast_lt (R := ℚ)]
  simp only [clearPoint, scaleRat_cast ha, scaleRat_cast hb]
  exact mul_lt_mul_iff_right₀ hMq

theorem clearPoint_orient_cast {M : Nat} {a b c : QPoint}
    (hax : a.x.den ∣ M) (hay : a.y.den ∣ M)
    (hbx : b.x.den ∣ M) (hby : b.y.den ∣ M)
    (hcx : c.x.den ∣ M) (hcy : c.y.den ∣ M) :
    (orient (clearPoint M a) (clearPoint M b) (clearPoint M c) : ℚ) =
      (M : ℚ) ^ 2 * qorient a b c := by
  simp only [orient, det, sub, clearPoint, qorient, qdet, qsub]
  push_cast
  rw [scaleRat_cast hax, scaleRat_cast hay, scaleRat_cast hbx, scaleRat_cast hby,
      scaleRat_cast hcx, scaleRat_cast hcy]
  ring

theorem clearPoint_orient_sign {M : Nat} (hM : 0 < M) {a b c : QPoint}
    (hax : a.x.den ∣ M) (hay : a.y.den ∣ M)
    (hbx : b.x.den ∣ M) (hby : b.y.den ∣ M)
    (hcx : c.x.den ∣ M) (hcy : c.y.den ∣ M) :
    (0 < orient (clearPoint M a) (clearPoint M b) (clearPoint M c) ↔ 0 < qorient a b c) ∧
    (orient (clearPoint M a) (clearPoint M b) (clearPoint M c) < 0 ↔ qorient a b c < 0) ∧
    (orient (clearPoint M a) (clearPoint M b) (clearPoint M c) ≠ 0 ↔ qorient a b c ≠ 0) := by
  have hM2 : (0 : ℚ) < (M : ℚ) ^ 2 := sq_pos_of_pos (Nat.cast_pos.mpr hM)
  have hcast := clearPoint_orient_cast hax hay hbx hby hcx hcy
  refine ⟨?_, ?_, ?_⟩
  · rw [← Int.cast_lt (R := ℚ), Int.cast_zero, hcast]
    exact mul_pos_iff_of_pos_left hM2
  · rw [← Int.cast_lt (R := ℚ), Int.cast_zero, hcast]
    exact ⟨fun h => by nlinarith, fun h => by nlinarith⟩
  · rw [← Int.cast_ne_zero (α := ℚ), hcast]
    exact mul_ne_zero_iff_left (ne_of_gt hM2)

theorem clear_denominators (n : Nat) (q : Nat → QPoint) :
    ∃ z : Nat → Point,
      (∀ i j, i < n → j < n → ((z i).x < (z j).x ↔ (q i).x < (q j).x)) ∧
      (∀ i j l, i < n → j < n → l < n →
        (0 < orient (z i) (z j) (z l) ↔ 0 < qorient (q i) (q j) (q l)) ∧
        (orient (z i) (z j) (z l) < 0 ↔ qorient (q i) (q j) (q l) < 0) ∧
        (orient (z i) (z j) (z l) ≠ 0 ↔ qorient (q i) (q j) (q l) ≠ 0)) := by
  let M := commonDen q n
  have hM : 0 < M := commonDen_pos q n
  refine ⟨fun i => clearPoint M (q i), ?_, ?_⟩
  · intro i j hi hj
    exact clearPoint_x_lt_iff hM (dvd_commonDen_x q n hi) (dvd_commonDen_x q n hj)
  · intro i j l hi hj hl
    exact clearPoint_orient_sign hM
      (dvd_commonDen_x q n hi) (dvd_commonDen_y q n hi)
      (dvd_commonDen_x q n hj) (dvd_commonDen_y q n hj)
      (dvd_commonDen_x q n hl) (dvd_commonDen_y q n hl)

#print axioms clear_denominators
end PSS.RealGeom
