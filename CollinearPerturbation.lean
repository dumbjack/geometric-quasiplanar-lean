module

public import SegmentSeparation
public import Theorem12

@[expose] public section

namespace PSS.RealGeom
open PSS.Split PSS.Arrangement

/-- Every nonempty open real interval contains a point avoiding any finite list of reals. -/
theorem exists_mem_Ioo_not_mem_list (a b : ℝ) (hab : a < b) (L : List ℝ) :
    ∃ x : ℝ, a < x ∧ x < b ∧ x ∉ L := by
  induction L generalizing a b with
  | nil => exact ⟨(a + b) / 2, by linarith, by linarith, by simp⟩
  | cons r rs ih =>
    by_cases h1 : a < r ∧ r < b
    · obtain ⟨x, hax, hxr, hxrs⟩ := ih a r h1.1
      refine ⟨x, hax, lt_trans hxr h1.2, ?_⟩
      simp only [List.mem_cons, not_or]
      exact ⟨ne_of_lt hxr, hxrs⟩
    · obtain ⟨x, hax, hxb, hxrs⟩ := ih a b hab
      refine ⟨x, hax, hxb, ?_⟩
      simp only [List.mem_cons, not_or]
      refine ⟨?_, hxrs⟩
      intro heq; subst heq; exact h1 ⟨hax, hxb⟩

theorem rorient_cycle (a b c : RPoint) : rorient b c a = rorient a b c := by
  simp only [rorient, rdet, rsub]; ring

theorem rorient_swap23 (a b c : RPoint) : rorient a c b = - rorient a b c := by
  simp only [rorient, rdet, rsub]; ring

/-- Any `n` points in `ℝ²` can be perturbed by `< ε` in each coordinate into general position
(all points distinct, no three distinct points collinear). -/
theorem exists_general_position_perturbation (n : Nat) (p : Nat → RPoint)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ q : Nat → RPoint,
      (∀ i < n, |(q i).x - (p i).x| < ε ∧ |(q i).y - (p i).y| < ε) ∧
      (∀ i j, i < n → j < n → i ≠ j → q i ≠ q j) ∧
      (∀ i j l, i < n → j < n → l < n → i ≠ j → i ≠ l → j ≠ l →
        rorient (q i) (q j) (q l) ≠ 0) := by
  induction n with
  | zero =>
    exact ⟨p, fun i hi => by omega, fun i j hi => by omega, fun i j l hi => by omega⟩
  | succ m ih =>
    obtain ⟨q, hnear, hinj, hgen⟩ := ih
    let badX : List ℝ := (List.range m).map (fun i => (q i).x)
    obtain ⟨x, hx1, hx2, hxnot⟩ :=
      exists_mem_Ioo_not_mem_list ((p m).x - ε) ((p m).x + ε) (by linarith) badX
    have hxne : ∀ i < m, x ≠ (q i).x := by
      intro i hi heq
      apply hxnot
      exact List.mem_map.mpr ⟨i, List.mem_range.mpr hi, heq.symm⟩
    let lineY (e : Nat × Nat) : ℝ :=
      (q e.1).y + ((q e.2).y - (q e.1).y) * (x - (q e.1).x) / ((q e.2).x - (q e.1).x)
    let badY : List ℝ := (allPairs m).map lineY
    obtain ⟨y, hy1, hy2, hynot⟩ :=
      exists_mem_Ioo_not_mem_list ((p m).y - ε) ((p m).y + ε) (by linarith) badY
    let q' : Nat → RPoint := fun k => if k = m then ⟨x, y⟩ else q k
    have hnear' : ∀ i < m + 1, |(q' i).x - (p i).x| < ε ∧ |(q' i).y - (p i).y| < ε := by
      intro i hi
      by_cases hm : i = m
      · subst i
        simp only [q', ite_true]
        exact ⟨abs_lt.mpr ⟨by linarith, by linarith⟩, abs_lt.mpr ⟨by linarith, by linarith⟩⟩
      · simp only [q', hm, ite_false]
        exact hnear i (by omega)
    have hinj' : ∀ i j, i < m + 1 → j < m + 1 → i ≠ j → q' i ≠ q' j := by
      intro i j hi hj hij
      by_cases him : i = m
      · subst i
        have hjm : j ≠ m := Ne.symm hij
        simp only [q', ite_true, hjm, ite_false]
        intro heq
        exact hxne j (by omega) (congrArg RPoint.x heq)
      · by_cases hjm : j = m
        · subst j
          simp only [q', him, ite_false, ite_true]
          intro heq
          exact hxne i (by omega) (congrArg RPoint.x heq).symm
        · simp only [q', him, hjm, ite_false]
          exact hinj i j (by omega) (by omega) hij
    have hnew_orient : ∀ i j, i < j → j < m → rorient (q i) (q j) ⟨x, y⟩ ≠ 0 := by
      intro i j hij hj hzero
      have hi : i < m := Nat.lt_trans hij hj
      by_cases hxe : (q j).x = (q i).x
      · have hye : (q j).y ≠ (q i).y := by
          intro hy_eq
          exact hinj i j hi hj (by omega) (by cases hqi : q i; cases hqj : q j; simp_all)
        have hval : rorient (q i) (q j) ⟨x, y⟩ = -(((q j).y - (q i).y) * (x - (q i).x)) := by
          simp only [rorient, rdet, rsub, hxe]; ring
        rw [hval] at hzero
        have hmul : ((q j).y - (q i).y) * (x - (q i).x) = 0 := by linarith
        rcases mul_eq_zero.mp hmul with h1 | h2
        · exact hye (sub_eq_zero.mp h1)
        · exact hxne i hi (sub_eq_zero.mp h2)
      · have hdx : (q j).x - (q i).x ≠ 0 := sub_ne_zero.mpr hxe
        have hy_eq : y = lineY (i, j) := by
          simp only [lineY]
          simp only [rorient, rdet, rsub] at hzero
          have hmul : (y - (q i).y) * ((q j).x - (q i).x) =
              ((q j).y - (q i).y) * (x - (q i).x) := by linarith
          have hdiv := eq_div_of_mul_eq hdx hmul
          linarith
        apply hynot
        exact List.mem_map.mpr ⟨(i, j), (mem_allPairs m i j).mpr ⟨hj, hij⟩, hy_eq.symm⟩
    have hnew_orient_any : ∀ i j, i < m → j < m → i ≠ j → rorient (q i) (q j) ⟨x, y⟩ ≠ 0 := by
      intro i j hi hj hij
      rcases lt_or_gt_of_ne hij with hlt | hgt
      · exact hnew_orient i j hlt hj
      · rw [rorient_swap]; exact neg_ne_zero.mpr (hnew_orient j i hgt hi)
    have hgen' : ∀ i j l, i < m + 1 → j < m + 1 → l < m + 1 → i ≠ j → i ≠ l → j ≠ l →
        rorient (q' i) (q' j) (q' l) ≠ 0 := by
      intro i j l hi hj hl h1 h2 h3
      by_cases hlm : l = m
      · subst l
        simp only [q', h2, h3, ite_false, ite_true]
        exact hnew_orient_any i j (by omega) (by omega) h1
      · by_cases hjm : j = m
        · subst j
          simp only [q', h1, hlm, ite_false, ite_true]
          rw [rorient_swap23]
          exact neg_ne_zero.mpr (hnew_orient_any i l (by omega) (by omega) h2)
        · by_cases him : i = m
          · subst i
            simp only [q', hjm, hlm, ite_false, ite_true]
            rw [← rorient_cycle]
            exact hnew_orient_any j l (by omega) (by omega) h3
          · simp only [q', him, hjm, hlm, ite_false]
            exact hgen i j l (by omega) (by omega) (by omega) h1 h2 h3
    exact ⟨q', hnear', hinj', hgen'⟩

end PSS.RealGeom

namespace PSS.Final
open PSS.RealGeom PSS.Split PSS.Arrangement

/-- Theorem 1.2 (full real-coordinate geometric graph version WITHOUT requiring general position):
Any straight-line geometric graph on `n` vertices in `ℝ²` such that no edge passes through a
non-endpoint vertex, and no `k` edges have pairwise intersecting open segments,
has at most `8 * k * n` edges. -/
theorem eight_kn_real_general (n k : Nat) (point : Nat → RPoint) (edge : Nat → Nat → Bool)
    (hsym : ∀ u v, edge u v = edge v u)
    (hno_pass : ∀ a ∈ origEdges n edge, ∀ w < n, w ≠ a.1 → w ≠ a.2 →
      ¬ OnClosedSegment (point a.1) (point a.2) (point w))
    (hfree : ∀ es : List (Nat × Nat), es.Nodup → (∀ a ∈ es, a ∈ origEdges n edge) →
      es.Pairwise (fun a b => OpenSegmentCross (point a.1) (point a.2) (point b.1) (point b.2)) →
      es.length < k) :
    (origEdges n edge).length ≤ 8 * k * n := by
  classical
  let E := origEdges n edge
  let allEdgePairs : List ((Nat × Nat) × (Nat × Nat)) :=
    E.flatMap (fun a => E.map (fun b => (a, b)))
  let disjPairs := allEdgePairs.filter (fun pr =>
    decide (pr.1.1 ≠ pr.2.1 ∧ pr.1.1 ≠ pr.2.2 ∧ pr.1.2 ≠ pr.2.1 ∧ pr.1.2 ≠ pr.2.2 ∧
            ¬ OpenSegmentCross (point pr.1.1) (point pr.1.2) (point pr.2.1) (point pr.2.2)))
  have hdisj : ∀ pr ∈ disjPairs,
      ClosedSegmentDisjoint (point pr.1.1) (point pr.1.2) (point pr.2.1) (point pr.2.2) := by
    intro pr hpr
    obtain ⟨hm, hf⟩ := List.mem_filter.mp hpr
    obtain ⟨a, haE, hmem⟩ := List.mem_flatMap.mp hm
    obtain ⟨b, hbE, hEq⟩ := List.mem_map.mp hmem
    subst hEq
    have hcond := of_decide_eq_true hf
    obtain ⟨ha2, ha1⟩ := (mem_allPairs n a.1 a.2).mp (List.mem_filter.mp haE).1
    obtain ⟨hb2, hb1⟩ := (mem_allPairs n b.1 b.2).mp (List.mem_filter.mp hbE).1
    exact closedSegmentDisjoint_of_not_openSegmentCross
      (hno_pass b hbE a.1 (Nat.lt_trans ha1 ha2) hcond.1 hcond.2.1)
      (hno_pass b hbE a.2 ha2 hcond.2.2.1 hcond.2.2.2.1)
      (hno_pass a haE b.1 (Nat.lt_trans hb1 hb2) (Ne.symm hcond.1) (Ne.symm hcond.2.2.1))
      (hno_pass a haE b.2 hb2 (Ne.symm hcond.2.1) (Ne.symm hcond.2.2.2.1))
      hcond.2.2.2.2
  obtain ⟨δ, hδ, hsep⟩ := exists_list_sep_pos point disjPairs hdisj
  let ε := δ / 5
  have hε0 : 0 < ε := by dsimp [ε]; linarith
  have hεδ : 4 * ε ≤ δ := by dsimp [ε]; linarith
  obtain ⟨q, hnear, _, hgenQ⟩ := exists_general_position_perturbation n point hε0
  apply eight_kn_real n k q edge hsym hgenQ
  intro es hnd hmem hpair
  apply hfree es hnd hmem
  apply List.Pairwise.imp_of_mem _ hpair
  intro a b ha hb hcrQ
  have haE : a ∈ E := hmem a ha
  have hbE : b ∈ E := hmem b hb
  obtain ⟨ha2, ha1⟩ := (mem_allPairs n a.1 a.2).mp (List.mem_filter.mp haE).1
  obtain ⟨hb2, hb1⟩ := (mem_allPairs n b.1 b.2).mp (List.mem_filter.mp hbE).1
  have hne : a.1 ≠ b.1 ∧ a.1 ≠ b.2 ∧ a.2 ≠ b.1 ∧ a.2 ≠ b.2 := by
    have hns := rproperCross_no_shared hcrQ
    exact ⟨fun h => hns.1 (by rw [h]), fun h => hns.2.1 (by rw [h]),
           fun h => hns.2.2.1 (by rw [h]), fun h => hns.2.2.2 (by rw [h])⟩
  by_contra hno
  have hpr : (a, b) ∈ disjPairs := by
    apply List.mem_filter.mpr
    refine ⟨?_, decide_eq_true ⟨hne.1, hne.2.1, hne.2.2.1, hne.2.2.2, hno⟩⟩
    exact List.mem_flatMap.mpr ⟨a, haE, List.mem_map.mpr ⟨b, hbE, rfl⟩⟩
  have hnoQ := closedSegment_perturb_disjoint (hsep (a, b) hpr) hεδ
    (hnear a.1 (Nat.lt_trans ha1 ha2)) (hnear a.2 ha2)
    (hnear b.1 (Nat.lt_trans hb1 hb2)) (hnear b.2 hb2)
  exact hnoQ (rproperCross_imp_openSegmentCross hcrQ)

#print axioms eight_kn_real_general
end PSS.Final
