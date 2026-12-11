module

public import RealGeometry
public import Mathlib.Topology.Order.Compact
public import Mathlib.Topology.Algebra.Ring.Real

@[expose] public section

namespace PSS.RealGeom

/-- Point `c` lies on the closed straight-line segment `[a, b]`. -/
def OnClosedSegment (a b c : RPoint) : Prop :=
  ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧
    c.x = a.x + t * (b.x - a.x) ∧ c.y = a.y + t * (b.y - a.y)

/-- Two closed straight-line segments `[a, b]` and `[c, d]` are disjoint. -/
def ClosedSegmentDisjoint (a b c d : RPoint) : Prop :=
  ∀ t s : ℝ, 0 ≤ t → t ≤ 1 → 0 ≤ s → s ≤ 1 →
    a.x + t * (b.x - a.x) ≠ c.x + s * (d.x - c.x) ∨
    a.y + t * (b.y - a.y) ≠ c.y + s * (d.y - c.y)

/-- L1 distance between two parameterized points on segments `[a, b]` and `[c, d]`. -/
def segL1 (a b c d : RPoint) (t s : ℝ) : ℝ :=
  |(a.x + t * (b.x - a.x)) - (c.x + s * (d.x - c.x))| +
  |(a.y + t * (b.y - a.y)) - (c.y + s * (d.y - c.y))|

/-- If two edges have no shared endpoints, neither edge passes through an endpoint of the other,
and their open segments do not intersect, then their closed segments are disjoint. -/
theorem closedSegmentDisjoint_of_not_openSegmentCross {a b c d : RPoint}
    (ha_cd : ¬ OnClosedSegment c d a) (hb_cd : ¬ OnClosedSegment c d b)
    (hc_ab : ¬ OnClosedSegment a b c) (hd_ab : ¬ OnClosedSegment a b d)
    (hno : ¬ OpenSegmentCross a b c d) :
    ClosedSegmentDisjoint a b c d := by
  intro t s ht0 ht1 hs0 hs1
  by_contra h
  push Not at h
  rcases h with ⟨hx, hy⟩
  by_cases ht0' : t = 0
  · subst ht0'
    apply ha_cd
    exact ⟨s, hs0, hs1, by linarith, by linarith⟩
  · by_cases ht1' : t = 1
    · subst ht1'
      apply hb_cd
      exact ⟨s, hs0, hs1, by linarith, by linarith⟩
    · by_cases hs0' : s = 0
      · subst hs0'
        apply hc_ab
        exact ⟨t, ht0, ht1, by linarith, by linarith⟩
      · by_cases hs1' : s = 1
        · subst hs1'
          apply hd_ab
          exact ⟨t, ht0, ht1, by linarith, by linarith⟩
        · exact hno ⟨t, s, lt_of_le_of_ne ht0 (Ne.symm ht0'), lt_of_le_of_ne ht1 ht1',
                     lt_of_le_of_ne hs0 (Ne.symm hs0'), lt_of_le_of_ne hs1 hs1', hx, hy⟩

private theorem exists_segL1_min (a b c d : RPoint) :
    ∃ p0 ∈ Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1,
      ∀ p ∈ Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1,
        segL1 a b c d p0.1 p0.2 ≤ segL1 a b c d p.1 p.2 := by
  have hcomp : IsCompact (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) :=
    isCompact_Icc.prod isCompact_Icc
  have hne : (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1).Nonempty :=
    ⟨(0, 0), ⟨le_rfl, zero_le_one⟩, ⟨le_rfl, zero_le_one⟩⟩
  have hcont : Continuous (fun p : ℝ × ℝ => segL1 a b c d p.1 p.2) := by
    unfold segL1
    have h1 : Continuous (fun p : ℝ × ℝ => (a.x + p.1 * (b.x - a.x)) - (c.x + p.2 * (d.x - c.x))) :=
      (continuous_const.add (continuous_fst.mul continuous_const)).sub
        (continuous_const.add (continuous_snd.mul continuous_const))
    have h2 : Continuous (fun p : ℝ × ℝ => (a.y + p.1 * (b.y - a.y)) - (c.y + p.2 * (d.y - c.y))) :=
      (continuous_const.add (continuous_fst.mul continuous_const)).sub
        (continuous_const.add (continuous_snd.mul continuous_const))
    exact (continuous_abs.comp h1).add (continuous_abs.comp h2)
  exact hcomp.exists_isMinOn hne hcont.continuousOn

/-- Disjoint closed segments in `ℝ²` have a strictly positive L1 separation. -/
theorem exists_closedSegment_sep_pos {a b c d : RPoint}
    (hdisj : ClosedSegmentDisjoint a b c d) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ t s : ℝ, 0 ≤ t → t ≤ 1 → 0 ≤ s → s ≤ 1 →
      δ ≤ segL1 a b c d t s := by
  obtain ⟨p0, hp0S, hmin⟩ := exists_segL1_min a b c d
  have hpos : 0 < segL1 a b c d p0.1 p0.2 := by
    unfold segL1
    have ha1 : 0 ≤ |(a.x + p0.1 * (b.x - a.x)) - (c.x + p0.2 * (d.x - c.x))| := abs_nonneg _
    have ha2 : 0 ≤ |(a.y + p0.1 * (b.y - a.y)) - (c.y + p0.2 * (d.y - c.y))| := abs_nonneg _
    rcases hdisj p0.1 p0.2 hp0S.1.1 hp0S.1.2 hp0S.2.1 hp0S.2.2 with hneX | hneY
    · have h1 : 0 < |(a.x + p0.1 * (b.x - a.x)) - (c.x + p0.2 * (d.x - c.x))| :=
        abs_pos.mpr (sub_ne_zero.mpr hneX)
      exact add_pos_of_pos_of_nonneg h1 ha2
    · have h2 : 0 < |(a.y + p0.1 * (b.y - a.y)) - (c.y + p0.2 * (d.y - c.y))| :=
        abs_pos.mpr (sub_ne_zero.mpr hneY)
      exact add_pos_of_nonneg_of_pos ha1 h2
  refine ⟨segL1 a b c d p0.1 p0.2, hpos, fun t s ht0 ht1 hs0 hs1 => ?_⟩
  exact hmin (t, s) ⟨⟨ht0, ht1⟩, ⟨hs0, hs1⟩⟩

theorem convex_comb_err {a b a' b' t ε : ℝ} (ht0 : 0 < t) (ht1 : t < 1)
    (ha : |a' - a| < ε) (hb : |b' - b| < ε) :
    |(a' + t * (b' - a')) - (a + t * (b - a))| < ε := by
  have hid : (a' + t * (b' - a')) - (a + t * (b - a)) = (1 - t) * (a' - a) + t * (b' - b) := by ring
  rw [hid, abs_lt]
  have ha' := abs_lt.mp ha
  have hb' := abs_lt.mp hb
  constructor <;> nlinarith

/-- Small coordinate perturbation preserves disjointness of closed segments. -/
theorem closedSegment_perturb_disjoint {a b c d a' b' c' d' : RPoint} {δ ε : ℝ}
    (hsep : ∀ t s : ℝ, 0 ≤ t → t ≤ 1 → 0 ≤ s → s ≤ 1 → δ ≤ segL1 a b c d t s)
    (hεδ : 4 * ε ≤ δ)
    (ha : |a'.x - a.x| < ε ∧ |a'.y - a.y| < ε)
    (hb : |b'.x - b.x| < ε ∧ |b'.y - b.y| < ε)
    (hc : |c'.x - c.x| < ε ∧ |c'.y - c.y| < ε)
    (hd : |d'.x - d.x| < ε ∧ |d'.y - d.y| < ε) :
    ¬ OpenSegmentCross a' b' c' d' := by
  rintro ⟨t, s, ht0, ht1, hs0, hs1, hx', hy'⟩
  have hdx_ab := abs_lt.mp (convex_comb_err ht0 ht1 ha.1 hb.1)
  have hdy_ab := abs_lt.mp (convex_comb_err ht0 ht1 ha.2 hb.2)
  have hdx_cd := abs_lt.mp (convex_comb_err hs0 hs1 hc.1 hd.1)
  have hdy_cd := abs_lt.mp (convex_comb_err hs0 hs1 hc.2 hd.2)
  have hX : |(a.x + t * (b.x - a.x)) - (c.x + s * (d.x - c.x))| < 2 * ε := by
    rw [abs_lt]; constructor <;> linarith
  have hY : |(a.y + t * (b.y - a.y)) - (c.y + s * (d.y - c.y))| < 2 * ε := by
    rw [abs_lt]; constructor <;> linarith
  have hge := hsep t s (le_of_lt ht0) (le_of_lt ht1) (le_of_lt hs0) (le_of_lt hs1)
  unfold segL1 at hge
  linarith

/-- Positive lower bound on L1 separation over a finite list of disjoint edge pairs. -/
theorem exists_list_sep_pos (p : Nat → RPoint) (pairs : List ((Nat × Nat) × (Nat × Nat)))
    (hdisj : ∀ pr ∈ pairs, ClosedSegmentDisjoint (p pr.1.1) (p pr.1.2) (p pr.2.1) (p pr.2.2)) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ pr ∈ pairs, ∀ t s : ℝ, 0 ≤ t → t ≤ 1 → 0 ≤ s → s ≤ 1 →
      δ ≤ segL1 (p pr.1.1) (p pr.1.2) (p pr.2.1) (p pr.2.2) t s := by
  induction pairs with
  | nil => exact ⟨1, by norm_num, fun _ h => by cases h⟩
  | cons pr rest ih =>
    obtain ⟨δ1, hδ1, h1⟩ := exists_closedSegment_sep_pos (hdisj pr (by simp))
    obtain ⟨δ2, hδ2, h2⟩ := ih (fun x hx => hdisj x (by simp [hx]))
    refine ⟨min δ1 δ2, lt_min hδ1 hδ2, fun x hx t s ht0 ht1 hs0 hs1 => ?_⟩
    rcases List.mem_cons.mp hx with rfl | hmem
    · exact le_trans (min_le_left _ _) (h1 t s ht0 ht1 hs0 hs1)
    · exact le_trans (min_le_right _ _) (h2 x hmem t s ht0 ht1 hs0 hs1)

end PSS.RealGeom
