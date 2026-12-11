module

public import ClearDenominators
public import VertexSplit
public import Mathlib.Data.Fintype.Pigeonhole

@[expose] public section

namespace PSS.RealGeom
open PSS.Dual PSS.Split PSS.Arrangement PSS.FrontierReach

/-- For `n ≥ 3`, general position (no 3 distinct collinear vertices) implies all vertices are distinct. -/
theorem points_injective_of_gen (n : Nat) (hn : 3 ≤ n) (p : Nat → RPoint)
    (hgen : ∀ i j l, i < n → j < n → l < n → i ≠ j → i ≠ l → j ≠ l →
      rorient (p i) (p j) (p l) ≠ 0) :
    ∀ i j, i < n → j < n → i ≠ j → p i ≠ p j := by
  intro i j hi hj hij heq
  have hex : ∃ l < n, l ≠ i ∧ l ≠ j := by
    by_cases h0 : 0 ≠ i ∧ 0 ≠ j
    · exact ⟨0, by omega, h0.1, h0.2⟩
    · by_cases h1 : 1 ≠ i ∧ 1 ≠ j
      · exact ⟨1, by omega, h1.1, h1.2⟩
      · exact ⟨2, by omega, by omega, by omega⟩
  obtain ⟨l, hl, hli, hlj⟩ := hex
  have hne := hgen i j l hi hj hl hij (Ne.symm hli) (Ne.symm hlj)
  rw [heq] at hne
  exact hne (by simp [rorient, rdet, rsub])

/-- Auxiliary bound on finitely many reals indexed by `i < m`. -/
theorem exists_abs_upper_nat (m : Nat) (f : Nat → ℝ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ i < m, |f i| ≤ B := by
  induction m with
  | zero => exact ⟨0, le_rfl, fun i hi => by omega⟩
  | succ m ih =>
    obtain ⟨B, hB, hle⟩ := ih
    refine ⟨max B |f m|, le_trans hB (le_max_left _ _), ?_⟩
    intro i hi
    by_cases h : i < m
    · exact le_trans (hle i h) (le_max_left _ _)
    · have heq : i = m := by omega
      subst heq
      exact le_max_right _ _

/-- There exists a horizontal shear making all x-coordinates of `n` distinct points pairwise distinct. -/
theorem exists_distinct_x_shear (n : Nat) (p : Nat → RPoint)
    (hinj : ∀ i j, i < n → j < n → i ≠ j → p i ≠ p j) :
    ∃ lam : ℝ, ∀ i j, i < n → j < n → i ≠ j →
      (shear lam (p i)).x ≠ (shear lam (p j)).x := by
  let bad (i j : Nat) : ℝ :=
    if (p i).y = (p j).y then 0 else -((p i).x - (p j).x) / ((p i).y - (p j).y)
  have hrow : ∀ i < n, ∃ B : ℝ, 0 ≤ B ∧ ∀ j < n, |bad i j| ≤ B :=
    fun i _ => exists_abs_upper_nat n (bad i)
  choose rowB hrowB0 hrowBle using hrow
  obtain ⟨B, hB0, hBle⟩ := exists_abs_upper_nat n (fun i => if hi : i < n then rowB i hi else 0)
  refine ⟨B + 1, ?_⟩
  intro i j hi hj hij heq
  simp only [shear] at heq
  by_cases hy : (p i).y = (p j).y
  · have hx : (p i).x = (p j).x := by rw [hy] at heq; linarith
    exact hinj i j hi hj hij (by cases hpi : p i; cases hpj : p j; simp_all)
  · have hdy : (p i).y - (p j).y ≠ 0 := sub_ne_zero.mpr hy
    have hlam : B + 1 = bad i j := by
      simp only [bad, hy, ite_false]
      have hmul : (B + 1) * ((p i).y - (p j).y) = -((p i).x - (p j).x) := by linarith
      exact eq_div_of_mul_eq hdy hmul
    have hbd1 : |bad i j| ≤ rowB i hi := hrowBle i hi j hj
    have hbd2 : rowB i hi ≤ B := by
      have h := hBle i hi
      simp only [hi, dite_true, abs_of_nonneg (hrowB0 i hi)] at h
      exact h
    have hle : bad i j ≤ B := le_trans (le_abs_self _) (le_trans hbd1 hbd2)
    linarith

/-- Rank of vertex `i` among `{0, ..., n-1}` ordered by increasing x-coordinate. -/
noncomputable def rankX (n : Nat) (p : Nat → RPoint) (i : Nat) : Nat := by
  classical
  exact (List.range n).countP (fun j => decide ((p j).x < (p i).x))

theorem rankX_lt (n : Nat) (p : Nat → RPoint) {i : Nat} (hi : i < n) :
    rankX n p i < n := by
  classical
  have hw : ∃ x, x ∈ List.range n ∧ decide ((p x).x < (p i).x) = false ∧ true = true :=
    ⟨i, List.mem_range.mpr hi, by simp, rfl⟩
  have h := countP_lt_of_imp_exists (List.range n)
    (fun j => decide ((p j).x < (p i).x)) (fun _ => true)
    (fun _ _ => rfl) hw
  simpa [rankX] using h

theorem rankX_strict_mono (n : Nat) (p : Nat → RPoint) {i j : Nat}
    (hi : i < n) (hlt : (p i).x < (p j).x) :
    rankX n p i < rankX n p j := by
  classical
  have himp : ∀ x, decide ((p x).x < (p i).x) = true → decide ((p x).x < (p j).x) = true := by
    intro x hx
    exact decide_eq_true (lt_trans (of_decide_eq_true hx) hlt)
  have hw : ∃ x, x ∈ List.range n ∧
      decide ((p x).x < (p i).x) = false ∧ decide ((p x).x < (p j).x) = true :=
    ⟨i, List.mem_range.mpr hi, by simp, decide_eq_true hlt⟩
  exact countP_lt_of_imp_exists (List.range n) _ _ himp hw

theorem rankX_injective (n : Nat) (p : Nat → RPoint)
    (hdx : ∀ i j, i < n → j < n → i ≠ j → (p i).x ≠ (p j).x) :
    ∀ i j, i < n → j < n → rankX n p i = rankX n p j → i = j := by
  intro i j hi hj heq
  by_contra hne
  rcases lt_or_gt_of_ne (hdx i j hi hj hne) with hlt | hgt
  · have := rankX_strict_mono n p hi hlt; omega
  · have := rankX_strict_mono n p hj hgt; omega

/-- Bijection relabeling `{0, ..., n-1}` into strictly increasing x-order. -/
theorem exists_x_order_relabeling (n : Nat) (p : Nat → RPoint)
    (hdx : ∀ i j, i < n → j < n → i ≠ j → (p i).x ≠ (p j).x) :
    ∃ (σ τ : Nat → Nat),
      (∀ i < n, σ i < n ∧ τ (σ i) = i) ∧
      (∀ i < n, τ i < n ∧ σ (τ i) = i) ∧
      (∀ i j, i < j → j < n → (p (σ i)).x < (p (σ j)).x) := by
  let f : Fin n → Fin n := fun i => ⟨rankX n p i.1, rankX_lt n p i.2⟩
  have hfinj : Function.Injective f := by
    intro a b hab
    apply Fin.ext
    exact rankX_injective n p hdx a.1 b.1 a.2 b.2 (congrArg Fin.val hab)
  have hfbi : Function.Bijective f := (Fintype.bijective_iff_injective_and_card f).mpr ⟨hfinj, rfl⟩
  let e : Fin n ≃ Fin n := Equiv.ofBijective f hfbi
  let σ : Nat → Nat := fun i => if h : i < n then (e.symm ⟨i, h⟩).1 else i
  let τ : Nat → Nat := fun i => if h : i < n then (e ⟨i, h⟩).1 else i
  have hσ : ∀ i < n, σ i < n ∧ τ (σ i) = i := by
    intro i hi
    have hlt : (e.symm ⟨i, hi⟩).1 < n := (e.symm ⟨i, hi⟩).2
    refine ⟨by simp [σ, hi, hlt], ?_⟩
    simp only [σ, τ, hi, hlt, dite_true, Fin.eta]
    exact congrArg Fin.val (e.apply_symm_apply ⟨i, hi⟩)
  have hτ : ∀ i < n, τ i < n ∧ σ (τ i) = i := by
    intro i hi
    have hlt : (e ⟨i, hi⟩).1 < n := (e ⟨i, hi⟩).2
    refine ⟨by simp [τ, hi, hlt], ?_⟩
    simp only [σ, τ, hi, hlt, dite_true, Fin.eta]
    exact congrArg Fin.val (e.symm_apply_apply ⟨i, hi⟩)
  refine ⟨σ, τ, hσ, hτ, ?_⟩
  intro i j hij hj
  have hi : i < n := Nat.lt_trans hij hj
  have hσi : σ i < n := (hσ i hi).1
  have hσj : σ j < n := (hσ j hj).1
  have hne : σ i ≠ σ j := by
    intro heq
    have := congrArg τ heq
    rw [(hσ i hi).2, (hσ j hj).2] at this
    omega
  rcases lt_or_gt_of_ne (hdx (σ i) (σ j) hσi hσj hne) with hlt | hgt
  · exact hlt
  · have hrank := rankX_strict_mono n p hσj hgt
    have hri : rankX n p (σ i) = i := by
      have := (hσ i hi).2
      simpa [τ, hσi, e, f] using this
    have hrj : rankX n p (σ j) = j := by
      have := (hσ j hj).2
      simpa [τ, hσj, e, f] using this
    omega

def relabelEdge (σ : Nat → Nat) (a : Nat × Nat) : Nat × Nat :=
  normalize (σ a.1, σ a.2)

theorem rproperCross_normalize (p : Nat → RPoint) (a b : Nat × Nat) :
    RProperCross (p (normalize a).1) (p (normalize a).2)
      (p (normalize b).1) (p (normalize b).2) ↔
    RProperCross (p a.1) (p a.2) (p b.1) (p b.2) := by
  unfold normalize
  split <;> split <;> simp only
  · exact rproperCross_reverse_second _ _ _ _
  · exact rproperCross_reverse_first _ _ _ _
  · exact (rproperCross_reverse_first _ _ _ _).trans (rproperCross_reverse_second _ _ _ _)

theorem relabelEdge_involutive (n : Nat) (σ τ : Nat → Nat)
    (hσ : ∀ i < n, σ i < n ∧ τ (σ i) = i)
    {a : Nat × Nat} (ha1 : a.1 < a.2) (ha2 : a.2 < n) :
    relabelEdge τ (relabelEdge σ a) = a := by
  have h1 : a.1 < n := Nat.lt_trans ha1 ha2
  unfold relabelEdge normalize
  split_ifs with h1' h2' h3'
  · simp only [(hσ a.1 h1).2, (hσ a.2 ha2).2]
  · exfalso; simp only [(hσ a.1 h1).2, (hσ a.2 ha2).2] at h2'; omega
  · exfalso; simp only [(hσ a.1 h1).2, (hσ a.2 ha2).2] at h3'; omega
  · simp only [(hσ a.1 h1).2, (hσ a.2 ha2).2]

theorem relabelEdge_mem (n : Nat) (edge : Nat → Nat → Bool)
    (hsym : ∀ u v, edge u v = edge v u)
    (σ τ : Nat → Nat)
    (hσ : ∀ i < n, σ i < n ∧ τ (σ i) = i)
    {a : Nat × Nat} (ha : a ∈ origEdges n (fun u v => edge (σ u) (σ v))) :
    relabelEdge σ a ∈ origEdges n edge := by
  obtain ⟨hm, he⟩ := List.mem_filter.mp ha
  obtain ⟨ha2, ha1⟩ := (mem_allPairs n a.1 a.2).mp hm
  have h1 : a.1 < n := Nat.lt_trans ha1 ha2
  have hne : σ a.1 ≠ σ a.2 := by
    intro heq
    have := congrArg τ heq
    rw [(hσ a.1 h1).2, (hσ a.2 ha2).2] at this
    omega
  apply List.mem_filter.mpr
  unfold relabelEdge normalize
  split_ifs with hlt
  · exact ⟨(mem_allPairs n _ _).mpr ⟨(hσ a.2 ha2).1, hlt⟩, he⟩
  · have hgt : σ a.2 < σ a.1 := by omega
    exact ⟨(mem_allPairs n _ _).mpr ⟨(hσ a.1 h1).1, hgt⟩, by rw [hsym]; exact he⟩

theorem relabelEdge_mem_inv (n : Nat) (edge : Nat → Nat → Bool)
    (hsym : ∀ u v, edge u v = edge v u)
    (σ τ : Nat → Nat)
    (hτ : ∀ i < n, τ i < n ∧ σ (τ i) = i)
    {a : Nat × Nat} (ha : a ∈ origEdges n edge) :
    relabelEdge τ a ∈ origEdges n (fun u v => edge (σ u) (σ v)) := by
  obtain ⟨hm, he⟩ := List.mem_filter.mp ha
  obtain ⟨ha2, ha1⟩ := (mem_allPairs n a.1 a.2).mp hm
  have h1 : a.1 < n := Nat.lt_trans ha1 ha2
  have hne : τ a.1 ≠ τ a.2 := by
    intro heq
    have := congrArg σ heq
    rw [(hτ a.1 h1).2, (hτ a.2 ha2).2] at this
    omega
  apply List.mem_filter.mpr
  unfold relabelEdge normalize
  split_ifs with hlt
  · exact ⟨(mem_allPairs n _ _).mpr ⟨(hτ a.2 ha2).1, hlt⟩,
           by simp only [(hτ a.1 h1).2, (hτ a.2 ha2).2, he]⟩
  · have hgt : τ a.2 < τ a.1 := by omega
    exact ⟨(mem_allPairs n _ _).mpr ⟨(hτ a.1 h1).1, hgt⟩,
           by simp only [(hτ a.1 h1).2, (hτ a.2 ha2).2]; rw [hsym]; exact he⟩

theorem relabel_origEdges_length (n : Nat) (edge : Nat → Nat → Bool)
    (hsym : ∀ u v, edge u v = edge v u)
    (σ τ : Nat → Nat)
    (hσ : ∀ i < n, σ i < n ∧ τ (σ i) = i)
    (hτ : ∀ i < n, τ i < n ∧ σ (τ i) = i) :
    (origEdges n (fun u v => edge (σ u) (σ v))).length = (origEdges n edge).length := by
  let edge' := fun u v => edge (σ u) (σ v)
  have h1 : (origEdges n edge').length ≤ (origEdges n edge).length := by
    have hnd : ((origEdges n edge').map (relabelEdge σ)).Nodup := by
      simp only [List.Nodup, List.pairwise_map]
      apply List.Pairwise.imp_of_mem _ (origEdges_nodup n edge')
      intro a b ha hb hne heq
      obtain ⟨ha2, ha1⟩ := (mem_allPairs n a.1 a.2).mp (List.mem_filter.mp ha).1
      obtain ⟨hb2, hb1⟩ := (mem_allPairs n b.1 b.2).mp (List.mem_filter.mp hb).1
      have h := congrArg (relabelEdge τ) heq
      rw [relabelEdge_involutive n σ τ hσ ha1 ha2, relabelEdge_involutive n σ τ hσ hb1 hb2] at h
      exact hne h
    have hsub : ∀ x ∈ (origEdges n edge').map (relabelEdge σ), x ∈ origEdges n edge := by
      intro x hx
      obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hx
      exact relabelEdge_mem n edge hsym σ τ hσ ha
    have hle := nodup_subset_length _ _ hnd hsub
    simpa using hle
  have h2 : (origEdges n edge).length ≤ (origEdges n edge').length := by
    have hnd : ((origEdges n edge).map (relabelEdge τ)).Nodup := by
      simp only [List.Nodup, List.pairwise_map]
      apply List.Pairwise.imp_of_mem _ (origEdges_nodup n edge)
      intro a b ha hb hne heq
      obtain ⟨ha2, ha1⟩ := (mem_allPairs n a.1 a.2).mp (List.mem_filter.mp ha).1
      obtain ⟨hb2, hb1⟩ := (mem_allPairs n b.1 b.2).mp (List.mem_filter.mp hb).1
      have h := congrArg (relabelEdge σ) heq
      rw [relabelEdge_involutive n τ σ hτ ha1 ha2, relabelEdge_involutive n τ σ hτ hb1 hb2] at h
      exact hne h
    have hsub : ∀ x ∈ (origEdges n edge).map (relabelEdge τ), x ∈ origEdges n edge' := by
      intro x hx
      obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hx
      exact relabelEdge_mem_inv n edge hsym σ τ hτ ha
    have hle := nodup_subset_length _ _ hnd hsub
    simpa using hle
  exact Nat.le_antisymm h1 h2

/-- Full strict reduction from a real-coordinate geometric graph in general position (`n ≥ 3`)
to an x-ordered integer-coordinate geometric graph in general position with the same edge count
and crossing-free property. -/
theorem real_to_integer_reduction (n k : Nat) (hn : 3 ≤ n)
    (point : Nat → RPoint) (edge : Nat → Nat → Bool)
    (hsym : ∀ u v, edge u v = edge v u)
    (hgen : ∀ i j l, i < n → j < n → l < n → i ≠ j → i ≠ l → j ≠ l →
      rorient (point i) (point j) (point l) ≠ 0)
    (hfree : ∀ es : List (Nat × Nat), es.Nodup → (∀ a ∈ es, a ∈ origEdges n edge) →
      es.Pairwise (fun a b => RProperCross (point a.1) (point a.2) (point b.1) (point b.2)) →
      es.length < k) :
    ∃ (z : Nat → Point) (edge' : Nat → Nat → Bool),
      (∀ i j, i < j → j < n → (z i).x < (z j).x) ∧
      (∀ i j l, i < n → j < n → l < n → i ≠ j → i ≠ l → j ≠ l →
        orient (z i) (z j) (z l) ≠ 0) ∧
      (∀ es : List (Nat × Nat), es.Nodup → (∀ a ∈ es, a ∈ origEdges n edge') →
        es.Pairwise (fun a b => ProperCross (z a.1) (z a.2) (z b.1) (z b.2)) →
        es.length < k) ∧
      (origEdges n edge').length = (origEdges n edge).length := by
  have hinj := points_injective_of_gen n hn point hgen
  obtain ⟨lam, hdx⟩ := exists_distinct_x_shear n point hinj
  let pS : Nat → RPoint := fun i => shear lam (point i)
  obtain ⟨σ, τ, hσ, hτ, hxS⟩ := exists_x_order_relabeling n pS hdx
  let pR : Nat → RPoint := fun i => pS (σ i)
  let edge' : Nat → Nat → Bool := fun u v => edge (σ u) (σ v)
  have hgenR : ∀ i j l, i < n → j < n → l < n → i ≠ j → i ≠ l → j ≠ l →
      rorient (pR i) (pR j) (pR l) ≠ 0 := by
    intro i j l hi hj hl h1 h2 h3
    simp only [pR, pS, rorient_shear]
    have hne1 : σ i ≠ σ j := fun heq => h1 (by have := congrArg τ heq; rw [(hσ i hi).2, (hσ j hj).2] at this; exact this)
    have hne2 : σ i ≠ σ l := fun heq => h2 (by have := congrArg τ heq; rw [(hσ i hi).2, (hσ l hl).2] at this; exact this)
    have hne3 : σ j ≠ σ l := fun heq => h3 (by have := congrArg τ heq; rw [(hσ j hj).2, (hσ l hl).2] at this; exact this)
    exact hgen (σ i) (σ j) (σ l) (hσ i hi).1 (hσ j hj).1 (hσ l hl).1 hne1 hne2 hne3
  obtain ⟨q, hxq, hsignQ⟩ := rational_approximation n pR hxS hgenR
  obtain ⟨z, hxz_iff, hsignZ⟩ := clear_denominators n q
  have hxz : ∀ i j, i < j → j < n → (z i).x < (z j).x := by
    intro i j hij hj
    exact (hxz_iff i j (Nat.lt_trans hij hj) hj).mpr (hxq i j hij hj)
  have hsignZR : ∀ i j l, i < n → j < n → l < n → i ≠ j → i ≠ l → j ≠ l →
      (0 < orient (z i) (z j) (z l) ↔ 0 < rorient (pR i) (pR j) (pR l)) ∧
      (orient (z i) (z j) (z l) < 0 ↔ rorient (pR i) (pR j) (pR l) < 0) ∧
      orient (z i) (z j) (z l) ≠ 0 := by
    intro i j l hi hj hl h1 h2 h3
    obtain ⟨hq1, hq2, hq3⟩ := hsignQ i j l hi hj hl h1 h2 h3
    obtain ⟨hz1, hz2, hz3⟩ := hsignZ i j l hi hj hl
    exact ⟨hz1.trans hq1, hz2.trans hq2, hz3.mpr hq3⟩
  have hgenZ : ∀ i j l, i < n → j < n → l < n → i ≠ j → i ≠ l → j ≠ l →
      orient (z i) (z j) (z l) ≠ 0 :=
    fun i j l hi hj hl h1 h2 h3 => (hsignZR i j l hi hj hl h1 h2 h3).2.2
  have hfreeZ : ∀ es : List (Nat × Nat), es.Nodup → (∀ a ∈ es, a ∈ origEdges n edge') →
      es.Pairwise (fun a b => ProperCross (z a.1) (z a.2) (z b.1) (z b.2)) →
      es.length < k := by
    intro es hnd hmem hpair
    let es0 := es.map (relabelEdge σ)
    have hnd0 : es0.Nodup := by
      simp only [es0, List.Nodup, List.pairwise_map]
      apply List.Pairwise.imp_of_mem _ hnd
      intro a b ha hb hne heq
      obtain ⟨ha2, ha1⟩ := (mem_allPairs n a.1 a.2).mp (List.mem_filter.mp (hmem a ha)).1
      obtain ⟨hb2, hb1⟩ := (mem_allPairs n b.1 b.2).mp (List.mem_filter.mp (hmem b hb)).1
      have h := congrArg (relabelEdge τ) heq
      rw [relabelEdge_involutive n σ τ hσ ha1 ha2, relabelEdge_involutive n σ τ hσ hb1 hb2] at h
      exact hne h
    have hmem0 : ∀ a ∈ es0, a ∈ origEdges n edge := by
      intro a ha
      obtain ⟨b, hb, rfl⟩ := List.mem_map.mp ha
      exact relabelEdge_mem n edge hsym σ τ hσ (hmem b hb)
    have hpair0 : es0.Pairwise (fun a b => RProperCross (point a.1) (point a.2) (point b.1) (point b.2)) := by
      simp only [es0, List.pairwise_map]
      apply List.Pairwise.imp_of_mem _ hpair
      intro a b ha hb hc
      obtain ⟨ha2, ha1⟩ := (mem_allPairs n a.1 a.2).mp (List.mem_filter.mp (hmem a ha)).1
      obtain ⟨hb2, hb1⟩ := (mem_allPairs n b.1 b.2).mp (List.mem_filter.mp (hmem b hb)).1
      have ha1n : a.1 < n := Nat.lt_trans ha1 ha2
      have hb1n : b.1 < n := Nat.lt_trans hb1 hb2
      have hne_ac : a.1 ≠ b.1 := fun he => by
        have h1 := hc.1; rw [← he, PSS.Trace.orient_self_left] at h1
        exact PSS.Trace.opp_ne_zero_left h1 rfl
      have hne_ad : a.1 ≠ b.2 := fun he => by
        have h1 := hc.1; rw [← he, PSS.Trace.orient_self_left] at h1
        exact PSS.Trace.opp_ne_zero_right h1 rfl
      have hne_bc : a.2 ≠ b.1 := fun he => by
        have h1 := hc.1; rw [← he, PSS.Trace.orient_self_right] at h1
        exact PSS.Trace.opp_ne_zero_left h1 rfl
      have hne_bd : a.2 ≠ b.2 := fun he => by
        have h1 := hc.1; rw [← he, PSS.Trace.orient_self_right] at h1
        exact PSS.Trace.opp_ne_zero_right h1 rfl
      have s1 := hsignZR a.1 a.2 b.1 ha1n ha2 hb1n (by omega) hne_ac hne_bc
      have s2 := hsignZR a.1 a.2 b.2 ha1n ha2 hb2 (by omega) hne_ad hne_bd
      have s3 := hsignZR b.1 b.2 a.1 hb1n hb2 ha1n (by omega) (Ne.symm hne_ac) (Ne.symm hne_ad)
      have s4 := hsignZR b.1 b.2 a.2 hb1n hb2 ha2 (by omega) (Ne.symm hne_bc) (Ne.symm hne_bd)
      have hcrR : RProperCross (pR a.1) (pR a.2) (pR b.1) (pR b.2) := by
        simp only [ProperCross, Opp] at hc
        simp only [RProperCross, ROpp]
        rw [s1.1, s1.2.1, s2.1, s2.2.1, s3.1, s3.2.1, s4.1, s4.2.1] at hc
        exact hc
      have hcrP : RProperCross (point (σ a.1)) (point (σ a.2)) (point (σ b.1)) (point (σ b.2)) := by
        simpa [pR, pS, rproperCross_shear] using hcrR
      exact (rproperCross_normalize point (σ a.1, σ a.2) (σ b.1, σ b.2)).mpr hcrP
    have hlt := hfree es0 hnd0 hmem0 hpair0
    simpa [es0] using hlt
  exact ⟨z, edge', hxz, hgenZ, hfreeZ, relabel_origEdges_length n edge hsym σ τ hσ hτ⟩

#print axioms real_to_integer_reduction
end PSS.RealGeom
