module

public import CollinearPerturbation
public import Mathlib.Combinatorics.SimpleGraph.Finite

@[expose] public section

namespace PSS.Final
open PSS.RealGeom PSS.Split PSS.Arrangement

/-- Convert a standard `ℝ × ℝ` point into `RPoint`. -/
def ofProd (p : ℝ × ℝ) : RPoint := ⟨p.1, p.2⟩

private theorem pairwise_rel_or_rev {α : Type*} {R : α → α → Prop} {l : List α}
    (hp : l.Pairwise R) {a b : α} (ha : a ∈ l) (hb : b ∈ l) (hne : a ≠ b) :
    R a b ∨ R b a := by
  induction hp with
  | nil => cases ha
  | cons h1 _ ih =>
    rcases List.mem_cons.mp ha with rfl | ha'
    · rcases List.mem_cons.mp hb with rfl | hb'
      · exact (hne rfl).elim
      · exact Or.inl (h1 _ hb')
    · rcases List.mem_cons.mp hb with rfl | hb'
      · exact Or.inr (h1 _ ha')
      · exact ih ha' hb'

/-- Open-segment crossing predicate on unordered graph edges `Sym2 V`. -/
def Sym2Cross {V : Type*} (p : V → ℝ × ℝ) (e₁ e₂ : Sym2 V) : Prop :=
  ∃ a b c d : V, e₁ = s(a, b) ∧ e₂ = s(c, d) ∧
    OpenSegmentCross (ofProd (p a)) (ofProd (p b)) (ofProd (p c)) (ofProd (p d))

/-- Theorem 1.2 (Mathlib `SimpleGraph` interface, without general-position assumption):
For any finite simple graph `G` embedded in `ℝ²` such that no edge passes through a
non-endpoint vertex and no `k` edges pairwise cross in their open interiors,
`G.edgeFinset.card ≤ 8 * k * Fintype.card V`. -/
theorem theorem_1_2_simpleGraph {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (k : ℕ) (p : V → ℝ × ℝ)
    (hno_pass : ∀ u v w : V, G.Adj u v → w ≠ u → w ≠ v →
      ¬ OnClosedSegment (ofProd (p u)) (ofProd (p v)) (ofProd (p w)))
    (hfree : ∀ s : Finset (Sym2 V), (∀ e ∈ s, e ∈ G.edgeFinset) →
      (s : Set (Sym2 V)).Pairwise (Sym2Cross p) →
      s.card < k) :
    G.edgeFinset.card ≤ 8 * k * Fintype.card V := by
  classical
  let n := Fintype.card V
  let eV : Fin n ≃ V := (Fintype.equivFin V).symm
  let point : Nat → RPoint := fun i =>
    if h : i < n then ofProd (p (eV ⟨i, h⟩)) else ⟨0, 0⟩
  let edge : Nat → Nat → Bool := fun i j =>
    if h : i < n ∧ j < n then decide (G.Adj (eV ⟨i, h.1⟩) (eV ⟨j, h.2⟩)) else false
  have hsym : ∀ u v, edge u v = edge v u := by
    intro u v
    unfold edge
    by_cases hu : u < n
    · by_cases hv : v < n
      · simp only [hu, hv, and_self, dite_true, G.adj_comm]
      · simp [hu, hv]
    · simp [hu]
  have hno_pass' : ∀ a ∈ origEdges n edge, ∀ w < n, w ≠ a.1 → w ≠ a.2 →
      ¬ OnClosedSegment (point a.1) (point a.2) (point w) := by
    intro a ha w hw hw1 hw2
    obtain ⟨hm, he⟩ := List.mem_filter.mp ha
    obtain ⟨ha2, ha1⟩ := (mem_allPairs n a.1 a.2).mp hm
    have ha1n : a.1 < n := Nat.lt_trans ha1 ha2
    have hadj : G.Adj (eV ⟨a.1, ha1n⟩) (eV ⟨a.2, ha2⟩) := by
      simp only [edge, ha1n, ha2, and_self, dite_true, decide_eq_true_eq] at he
      exact he
    have hne1 : eV ⟨w, hw⟩ ≠ eV ⟨a.1, ha1n⟩ := fun h => hw1 (congrArg Fin.val (eV.injective h))
    have hne2 : eV ⟨w, hw⟩ ≠ eV ⟨a.2, ha2⟩ := fun h => hw2 (congrArg Fin.val (eV.injective h))
    simpa only [point, ha1n, ha2, hw, dite_true] using
      hno_pass (eV ⟨a.1, ha1n⟩) (eV ⟨a.2, ha2⟩) (eV ⟨w, hw⟩) hadj hne1 hne2
  have hfree' : ∀ es : List (Nat × Nat), es.Nodup → (∀ a ∈ es, a ∈ origEdges n edge) →
      es.Pairwise (fun a b => OpenSegmentCross (point a.1) (point a.2) (point b.1) (point b.2)) →
      es.length < k := by
    intro es hnd hmem hpair
    let f : {a : Nat × Nat // a ∈ es} → Sym2 V := fun x =>
      have hx := (mem_allPairs n x.1.1 x.1.2).mp (List.mem_filter.mp (hmem x.1 x.2)).1
      s(eV ⟨x.1.1, Nat.lt_trans hx.2 hx.1⟩, eV ⟨x.1.2, hx.1⟩)
    have hfinj : Function.Injective f := by
      intro x y hxy
      have hx := (mem_allPairs n x.1.1 x.1.2).mp (List.mem_filter.mp (hmem x.1 x.2)).1
      have hy := (mem_allPairs n y.1.1 y.1.2).mp (List.mem_filter.mp (hmem y.1 y.2)).1
      simp only [f, Sym2.eq_iff] at hxy
      apply Subtype.ext
      rcases hxy with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · have e1 : x.1.1 = y.1.1 := congrArg Fin.val (eV.injective h1)
        have e2 : x.1.2 = y.1.2 := congrArg Fin.val (eV.injective h2)
        exact Prod.ext e1 e2
      · have e1 : x.1.1 = y.1.2 := congrArg Fin.val (eV.injective h1)
        have e2 : x.1.2 = y.1.1 := congrArg Fin.val (eV.injective h2)
        omega
    let S : Finset (Sym2 V) := (es.attach.map f).toFinset
    have hnd_map : (es.attach.map f).Nodup := by
      rw [List.nodup_map_iff hfinj]
      exact List.nodup_attach.mpr hnd
    have hcard : S.card = es.length := by
      rw [List.toFinset_card_of_nodup hnd_map, List.length_map, List.length_attach]
    have hsub : ∀ e ∈ S, e ∈ G.edgeFinset := by
      intro e he
      rw [List.mem_toFinset] at he
      obtain ⟨x, _, rfl⟩ := List.mem_map.mp he
      have hxE := List.mem_filter.mp (hmem x.1 x.2)
      have hx := (mem_allPairs n x.1.1 x.1.2).mp hxE.1
      have h1 : x.1.1 < n := Nat.lt_trans hx.2 hx.1
      have hadj : G.Adj (eV ⟨x.1.1, h1⟩) (eV ⟨x.1.2, hx.1⟩) := by
        simpa only [edge, h1, hx.1, and_self, dite_true, decide_eq_true_eq] using hxE.2
      exact G.mem_edgeFinset.mpr hadj
    have hpw : (S : Set (Sym2 V)).Pairwise (Sym2Cross p) := by
      intro e₁ he₁ e₂ he₂ hne
      rw [Finset.mem_coe, List.mem_toFinset] at he₁ he₂
      obtain ⟨x, _, rfl⟩ := List.mem_map.mp he₁
      obtain ⟨y, _, rfl⟩ := List.mem_map.mp he₂
      have hxy_ne : x.1 ≠ y.1 := fun h => hne (congrArg f (Subtype.ext h))
      have hcross_xy : OpenSegmentCross (point x.1.1) (point x.1.2) (point y.1.1) (point y.1.2) := by
        rcases pairwise_rel_or_rev hpair x.2 y.2 hxy_ne with h | h
        · exact h
        · rcases h with ⟨t, s, ht0, ht1, hs0, hs1, hx, hy⟩
          exact ⟨s, t, hs0, hs1, ht0, ht1, hx.symm, hy.symm⟩
      have hx := (mem_allPairs n x.1.1 x.1.2).mp (List.mem_filter.mp (hmem x.1 x.2)).1
      have hy := (mem_allPairs n y.1.1 y.1.2).mp (List.mem_filter.mp (hmem y.1 y.2)).1
      have hx1 : x.1.1 < n := Nat.lt_trans hx.2 hx.1
      have hy1 : y.1.1 < n := Nat.lt_trans hy.2 hy.1
      refine ⟨eV ⟨x.1.1, hx1⟩, eV ⟨x.1.2, hx.1⟩, eV ⟨y.1.1, hy1⟩, eV ⟨y.1.2, hy.1⟩, rfl, rfl, ?_⟩
      simpa only [point, hx1, hx.1, hy1, hy.1, dite_true] using hcross_xy
    rw [← hcard]
    exact hfree S hsub hpw
  have hbound := eight_kn_real_general n k point edge hsym hno_pass' hfree'
  have hcard_eq : G.edgeFinset.card = (origEdges n edge).length := by
    let g : {a : Nat × Nat // a ∈ origEdges n edge} → Sym2 V := fun x =>
      have hx := (mem_allPairs n x.1.1 x.1.2).mp (List.mem_filter.mp x.2).1
      s(eV ⟨x.1.1, Nat.lt_trans hx.2 hx.1⟩, eV ⟨x.1.2, hx.1⟩)
    have hginj : Function.Injective g := by
      intro x y hxy
      have hx := (mem_allPairs n x.1.1 x.1.2).mp (List.mem_filter.mp x.2).1
      have hy := (mem_allPairs n y.1.1 y.1.2).mp (List.mem_filter.mp y.2).1
      simp only [g, Sym2.eq_iff] at hxy
      apply Subtype.ext
      rcases hxy with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Prod.ext (congrArg Fin.val (eV.injective h1)) (congrArg Fin.val (eV.injective h2))
      · have e1 : x.1.1 = y.1.2 := congrArg Fin.val (eV.injective h1)
        have e2 : x.1.2 = y.1.1 := congrArg Fin.val (eV.injective h2)
        omega
    let img : Finset (Sym2 V) := ((origEdges n edge).attach.map g).toFinset
    have hnd_img : ((origEdges n edge).attach.map g).Nodup := by
      rw [List.nodup_map_iff hginj]
      exact List.nodup_attach.mpr (origEdges_nodup n edge)
    have himg_eq : img = G.edgeFinset := by
      ext e
      simp only [img, List.mem_toFinset, List.mem_map, List.mem_attach, true_and, Subtype.exists]
      constructor
      · rintro ⟨a, ha, rfl⟩
        have haE := List.mem_filter.mp ha
        have hx := (mem_allPairs n a.1 a.2).mp haE.1
        have h1 : a.1 < n := Nat.lt_trans hx.2 hx.1
        have hadj : G.Adj (eV ⟨a.1, h1⟩) (eV ⟨a.2, hx.1⟩) := by
          simpa only [edge, h1, hx.1, and_self, dite_true, decide_eq_true_eq] using haE.2
        exact G.mem_edgeFinset.mpr hadj
      · intro he
        induction e using Sym2.ind with
        | _ u v =>
          have hadj : G.Adj u v := G.mem_edgeFinset.mp he
          let i := eV.symm u
          let j := eV.symm v
          have hij_ne : i.1 ≠ j.1 := fun h => G.ne_of_adj hadj (by
            have : i = j := Fin.ext h
            exact eV.symm.injective this)
          rcases lt_or_gt_of_ne hij_ne with hlt | hgt
          · refine ⟨(i.1, j.1), ?_, ?_⟩
            · apply List.mem_filter.mpr
              refine ⟨(mem_allPairs n i.1 j.1).mpr ⟨j.2, hlt⟩, ?_⟩
              simp only [edge, i.2, j.2, and_self, dite_true, decide_eq_true_eq]
              simpa [i, j] using hadj
            · change s(eV ⟨i.1, i.2⟩, eV ⟨j.1, j.2⟩) = s(u, v)
              rw [Fin.eta, Fin.eta, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
          · refine ⟨(j.1, i.1), ?_, ?_⟩
            · apply List.mem_filter.mpr
              refine ⟨(mem_allPairs n j.1 i.1).mpr ⟨i.2, hgt⟩, ?_⟩
              simp only [edge, i.2, j.2, and_self, dite_true, decide_eq_true_eq]
              simpa [i, j] using (G.adj_comm u v).mp hadj
            · change s(eV ⟨j.1, j.2⟩, eV ⟨i.1, i.2⟩) = s(u, v)
              rw [Fin.eta, Fin.eta, Equiv.apply_symm_apply, Equiv.apply_symm_apply, Sym2.eq_swap]
    rw [← himg_eq, List.toFinset_card_of_nodup hnd_img, List.length_map, List.length_attach]
  rw [hcard_eq]
  exact hbound

#print axioms theorem_1_2_simpleGraph
end PSS.Final
