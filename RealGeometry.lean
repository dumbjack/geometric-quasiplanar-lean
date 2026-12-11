module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

namespace PSS.RealGeom

structure RPoint where
  x : ℝ
  y : ℝ

def rsub (a b : RPoint) : RPoint := ⟨a.x - b.x, a.y - b.y⟩
def rdet (a b : RPoint) : ℝ := a.x * b.y - a.y * b.x
def rorient (a b c : RPoint) : ℝ := rdet (rsub b a) (rsub c a)

def ROpp (a b : ℝ) : Prop := (a < 0 ∧ 0 < b) ∨ (0 < a ∧ b < 0)

def RProperCross (a b c d : RPoint) : Prop :=
  ROpp (rorient a b c) (rorient a b d) ∧ ROpp (rorient c d a) (rorient c d b)

/-- Strict open-segment intersection in `ℝ²`. -/
def OpenSegmentCross (a b c d : RPoint) : Prop :=
  ∃ t s : ℝ, 0 < t ∧ t < 1 ∧ 0 < s ∧ s < 1 ∧
    a.x + t * (b.x - a.x) = c.x + s * (d.x - c.x) ∧
    a.y + t * (b.y - a.y) = c.y + s * (d.y - c.y)

theorem rorient_swap (a b c : RPoint) : rorient b a c = - rorient a b c := by
  simp only [rorient, rdet, rsub]
  ring

theorem rorient_self_left (a b : RPoint) : rorient a b a = 0 := by
  simp only [rorient, rdet, rsub]
  ring

theorem rorient_self_right (a b : RPoint) : rorient a b b = 0 := by
  simp only [rorient, rdet, rsub]
  ring

theorem ropp_ne_zero_left {a b : ℝ} (h : ROpp a b) : a ≠ 0 := by
  rcases h with ⟨ha, _⟩ | ⟨ha, _⟩ <;> linarith

theorem ropp_ne_zero_right {a b : ℝ} (h : ROpp a b) : b ≠ 0 := by
  rcases h with ⟨_, hb⟩ | ⟨_, hb⟩ <;> linarith

theorem ropp_neg_iff (a b : ℝ) : ROpp (-a) (-b) ↔ ROpp a b := by
  unfold ROpp
  constructor <;> (rintro (⟨h1, h2⟩ | ⟨h1, h2⟩) <;> [right; left] <;> constructor <;> linarith)

theorem ropp_comm (a b : ℝ) : ROpp a b ↔ ROpp b a := by
  unfold ROpp
  constructor <;> (rintro (⟨h1, h2⟩ | ⟨h1, h2⟩) <;> [right; left] <;> exact ⟨h2, h1⟩)

theorem rproperCross_symm {a b c d : RPoint} (h : RProperCross a b c d) :
    RProperCross c d a b := ⟨h.2, h.1⟩

theorem rproperCross_reverse_first (a b c d : RPoint) :
    RProperCross b a c d ↔ RProperCross a b c d := by
  unfold RProperCross
  rw [rorient_swap a b c, rorient_swap a b d, ropp_neg_iff, ropp_comm (rorient c d b)] 

theorem rproperCross_reverse_second (a b c d : RPoint) :
    RProperCross a b d c ↔ RProperCross a b c d := by
  unfold RProperCross
  rw [rorient_swap c d a, rorient_swap c d b, ropp_neg_iff, ropp_comm (rorient a b d)]

theorem rproperCross_no_shared {a b c d : RPoint} (h : RProperCross a b c d) :
    a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro he; subst he; exact ropp_ne_zero_left h.1 (rorient_self_left a b)
  · intro he; subst he; exact ropp_ne_zero_right h.1 (rorient_self_left a b)
  · intro he; subst he; exact ropp_ne_zero_left h.1 (rorient_self_right a b)
  · intro he; subst he; exact ropp_ne_zero_right h.1 (rorient_self_right a b)

theorem rdet_x_identity (r s q : RPoint) :
    rdet q s * r.x - rdet q r * s.x = rdet r s * q.x := by
  simp only [rdet]; ring

theorem rdet_y_identity (r s q : RPoint) :
    rdet q s * r.y - rdet q r * s.y = rdet r s * q.y := by
  simp only [rdet]; ring

theorem rorientation_identities (a b c d : RPoint) :
    let r := rsub b a
    let s := rsub d c
    let q := rsub c a
    rorient a b c = - rdet q r ∧
    rorient a b d = rdet r s - rdet q r ∧
    rorient c d a = rdet q s ∧
    rorient c d b = rdet q s - rdet r s := by
  simp only [rorient, rdet, rsub]
  refine ⟨by ring, by ring, by ring, by ring⟩

theorem rproperCross_imp_openSegmentCross {a b c d : RPoint}
    (h : RProperCross a b c d) : OpenSegmentCross a b c d := by
  let r := rsub b a
  let s := rsub d c
  let q := rsub c a
  let D := rdet r s
  let U := rdet q s
  let V := rdet q r
  have hi := rorientation_identities a b c d
  change rorient a b c = -V ∧ rorient a b d = D - V ∧
    rorient c d a = U ∧ rorient c d b = U - D at hi
  have hx := rdet_x_identity r s q
  have hy := rdet_y_identity r s q
  change U * (b.x - a.x) - V * (d.x - c.x) = D * (c.x - a.x) at hx
  change U * (b.y - a.y) - V * (d.y - c.y) = D * (c.y - a.y) at hy
  have hDne : D ≠ 0 := by
    rcases h.1 with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases h.2 with ⟨h3, h4⟩ | ⟨h3, h4⟩ <;> linarith
  refine ⟨U / D, V / D, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rcases h.1 with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases h.2 with ⟨h3, h4⟩ | ⟨h3, h4⟩
    · linarith
    · exact div_pos (by linarith) (by linarith)
    · exact div_pos_of_neg_of_neg (by linarith) (by linarith)
    · linarith
  · rcases h.1 with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases h.2 with ⟨h3, h4⟩ | ⟨h3, h4⟩
    · linarith
    · exact (div_lt_one (by linarith : 0 < D)).mpr (by linarith)
    · rw [div_lt_one_of_neg (by linarith : D < 0)]; linarith
    · linarith
  · rcases h.1 with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases h.2 with ⟨h3, h4⟩ | ⟨h3, h4⟩
    · linarith
    · exact div_pos (by linarith) (by linarith)
    · exact div_pos_of_neg_of_neg (by linarith) (by linarith)
    · linarith
  · rcases h.1 with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases h.2 with ⟨h3, h4⟩ | ⟨h3, h4⟩
    · linarith
    · exact (div_lt_one (by linarith : 0 < D)).mpr (by linarith)
    · rw [div_lt_one_of_neg (by linarith : D < 0)]; linarith
    · linarith
  · have hmul : D * (a.x + U / D * (b.x - a.x)) = D * (c.x + V / D * (d.x - c.x)) := by
      have hU : D * (U / D) = U := mul_div_cancel₀ U hDne
      have hV : D * (V / D) = V := mul_div_cancel₀ V hDne
      calc
        D * (a.x + U / D * (b.x - a.x))
            = D * a.x + (D * (U / D)) * (b.x - a.x) := by ring
        _ = D * a.x + U * (b.x - a.x) := by rw [hU]
        _ = D * c.x + V * (d.x - c.x) := by linarith
        _ = D * c.x + (D * (V / D)) * (d.x - c.x) := by rw [hV]
        _ = D * (c.x + V / D * (d.x - c.x)) := by ring
    exact mul_left_cancel₀ hDne hmul
  · have hmul : D * (a.y + U / D * (b.y - a.y)) = D * (c.y + V / D * (d.y - c.y)) := by
      have hU : D * (U / D) = U := mul_div_cancel₀ U hDne
      have hV : D * (V / D) = V := mul_div_cancel₀ V hDne
      calc
        D * (a.y + U / D * (b.y - a.y))
            = D * a.y + (D * (U / D)) * (b.y - a.y) := by ring
        _ = D * a.y + U * (b.y - a.y) := by rw [hU]
        _ = D * c.y + V * (d.y - c.y) := by linarith
        _ = D * c.y + (D * (V / D)) * (d.y - c.y) := by rw [hV]
        _ = D * (c.y + V / D * (d.y - c.y)) := by ring
    exact mul_left_cancel₀ hDne hmul

theorem rorient_affine_third (a b c d : RPoint) (s : ℝ) :
    rorient a b ⟨c.x + s * (d.x - c.x), c.y + s * (d.y - c.y)⟩ =
      (1 - s) * rorient a b c + s * rorient a b d := by
  simp only [rorient, rdet, rsub]
  ring

theorem rorient_on_line (a b : RPoint) (t : ℝ) :
    rorient a b ⟨a.x + t * (b.x - a.x), a.y + t * (b.y - a.y)⟩ = 0 := by
  simp only [rorient, rdet, rsub]
  ring

theorem ropp_of_convex_zero {x y s : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    (hx : x ≠ 0) (hy : y ≠ 0) (hsum : (1 - s) * x + s * y = 0) : ROpp x y := by
  have h1s : 0 < 1 - s := by linarith
  rcases lt_or_gt_of_ne hx with hxlt | hxgt
  · left
    refine ⟨hxlt, ?_⟩
    rcases lt_or_gt_of_ne hy with hylt | hygt
    · nlinarith
    · exact hygt
  · right
    refine ⟨hxgt, ?_⟩
    rcases lt_or_gt_of_ne hy with hylt | hygt
    · exact hylt
    · nlinarith

theorem openSegmentCross_imp_rproperCross {a b c d : RPoint}
    (h : OpenSegmentCross a b c d)
    (h1 : rorient a b c ≠ 0) (h2 : rorient a b d ≠ 0)
    (h3 : rorient c d a ≠ 0) (h4 : rorient c d b ≠ 0) :
    RProperCross a b c d := by
  rcases h with ⟨t, s, ht0, ht1, hs0, hs1, hx, hy⟩
  have hp : (⟨a.x + t * (b.x - a.x), a.y + t * (b.y - a.y)⟩ : RPoint) =
      ⟨c.x + s * (d.x - c.x), c.y + s * (d.y - c.y)⟩ := by
    rw [hx, hy]
  have hsum1 : (1 - s) * rorient a b c + s * rorient a b d = 0 := by
    rw [← rorient_affine_third a b c d s, ← hp, rorient_on_line]
  have hsum2 : (1 - t) * rorient c d a + t * rorient c d b = 0 := by
    rw [← rorient_affine_third c d a b t, hp, rorient_on_line]
  exact ⟨ropp_of_convex_zero hs0 hs1 h1 h2 hsum1, ropp_of_convex_zero ht0 ht1 h3 h4 hsum2⟩

theorem rproperCross_iff_openSegmentCross {a b c d : RPoint}
    (h1 : rorient a b c ≠ 0) (h2 : rorient a b d ≠ 0)
    (h3 : rorient c d a ≠ 0) (h4 : rorient c d b ≠ 0) :
    RProperCross a b c d ↔ OpenSegmentCross a b c d :=
  ⟨rproperCross_imp_openSegmentCross, fun h => openSegmentCross_imp_rproperCross h h1 h2 h3 h4⟩

/-- Area-preserving horizontal shear `(x, y) ↦ (x + lam * y, y)`. -/
def shear (lam : ℝ) (p : RPoint) : RPoint := ⟨p.x + lam * p.y, p.y⟩

theorem rorient_shear (lam : ℝ) (a b c : RPoint) :
    rorient (shear lam a) (shear lam b) (shear lam c) = rorient a b c := by
  simp only [shear, rorient, rdet, rsub]
  ring

theorem rproperCross_shear (lam : ℝ) (a b c d : RPoint) :
    RProperCross (shear lam a) (shear lam b) (shear lam c) (shear lam d) ↔
      RProperCross a b c d := by
  simp only [RProperCross, rorient_shear]

#print axioms rproperCross_imp_openSegmentCross
#print axioms openSegmentCross_imp_rproperCross
#print axioms rproperCross_iff_openSegmentCross
#print axioms rorient_shear
end PSS.RealGeom
