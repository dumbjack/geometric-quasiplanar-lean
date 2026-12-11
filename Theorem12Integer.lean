module

public import GenericInteger

@[expose] public section
namespace PSS.Final
open PSS.Dual PSS.Split PSS.Arrangement PSS.Paper PSS.Perturb

theorem eight_kn_integer (n k : Nat) (point : Nat → Point) (edge : Nat → Nat → Bool)
    (hx : ∀ i j, i < j → j < n → (point i).x < (point j).x)
    (hgen : ∀ i j l, i < n → j < n → l < n → i ≠ j → i ≠ l → j ≠ l →
       orient (point i) (point j) (point l) ≠ 0)
    (hfree : ∀ es : List (Nat × Nat), es.Nodup → (∀ a ∈ es, a ∈ origEdges n edge) →
      es.Pairwise (fun a b => ProperCross (point a.1) (point a.2) (point b.1) (point b.2)) →
      es.length < k) :
    (origEdges n edge).length ≤ 8*k*n := by
  obtain ⟨B,hB,hy⟩ := finite_abs_bound (fun i => (point i).y) n
  let L := 4*B+2
  have hL : 2 ≤ L := by dsimp [L]; omega
  have hlarge : 4*B < L := by dsimp [L]; omega
  let p := splitPoint point L
  have hxp := splitPoint_x_order n point L hL hx
  obtain ⟨q,S,off,hxq,ho,heqx,hS,hg,hsmall,hsgn⟩ := integer_generic_perturbation n p hxp
  have hpres : ∀ a b : Nat × Nat, a ∈ origEdges n edge → b ∈ origEdges n edge →
      ProperCross (q (splitPair a).1) (q (splitPair a).2) (q (splitPair b).1) (q (splitPair b).2) →
      ProperCross (point a.1) (point a.2) (point b.1) (point b.2) := by
    intro a b ha hb hc
    obtain ⟨haN,haord⟩ := (PSS.Arrangement.mem_allPairs n a.1 a.2).mp (List.mem_filter.mp ha).1
    obtain ⟨hbN,hbord⟩ := (PSS.Arrangement.mem_allPairs n b.1 b.2).mp (List.mem_filter.mp hb).1
    obtain ⟨h1,h2,h3,h4⟩ := split_cross_distinct q n hxq haord hbord haN hbN hc
    have sg : ∀ i j l, i < 2*n → j < 2*n → l < 2*n →
      i/2 ≠ j/2 → i/2 ≠ l/2 → j/2 ≠ l/2 →
      (0 < orient (q i) (q j) (q l) ↔ 0 < orient (point (i/2)) (point (j/2)) (point (l/2))) ∧
      (orient (q i) (q j) (q l) < 0 ↔ orient (point (i/2)) (point (j/2)) (point (l/2)) < 0) := by
      intro i j l hi hj hl hn1 hn2 hn3
      have hne := hgen (i/2) (j/2) (l/2) (by omega) (by omega) (by omega) hn1 hn2 hn3
      have hsign := split_orientation_sign point L B i j l hlarge hB
        (hy _ (by omega)) (hy _ (by omega)) (hy _ (by omega)) hne
      have hne' : orient (p i) (p j) (p l) ≠ 0 := by
        intro hzero
        by_cases hp : 0 < orient (point (i/2)) (point (j/2)) (point (l/2))
        · have hh := hsign.1.mpr hp
          change 0 < orient (p i) (p j) (p l) at hh
          omega
        · have hh := hsign.2.mpr (by omega)
          change orient (p i) (p j) (p l) < 0 at hh
          omega
      have hq := hsgn i j l hi hj hl hne'
      exact ⟨hq.1.trans hsign.1,hq.2.trans hsign.2⟩
    have sa := sg (2*a.1+1) (2*a.2) (2*b.1+1) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    have sb := sg (2*a.1+1) (2*a.2) (2*b.2) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    have sc := sg (2*b.1+1) (2*b.2) (2*a.1+1) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    have sd := sg (2*b.1+1) (2*b.2) (2*a.2) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    have hdiv : ∀ u : Nat, (2*u+1)/2=u ∧ (2*u)/2=u := by intro u; omega
    simp only [(hdiv _).1,(hdiv _).2] at sa sb sc sd
    simp only [splitPair,ProperCross,Opp] at hc ⊢
    rw [sa.1,sa.2,sb.1,sb.2,sc.1,sc.2,sd.1,sd.2] at hc
    exact hc
  have hfree' := split_family_free n k point q edge hxq hpres hfree
  have hroles : ∀ u v, u < v → v < 2*n → boundedSplitEdge n edge u v = true →
      u%2=1 ∧ ¬v%2=1 := by
    intro u v huv _ he
    have he' : splitEdge edge u v = true := by
      simp [boundedSplitEdge,Bool.and_eq_true] at he
      exact he.2
    obtain ⟨hu,hv,_⟩ := splitEdge_roles edge huv he'
    omega
  have hfinal := eight_kn_split_integer n k q S off hxq ho (boundedSplitEdge n edge)
    (boundedSplit_symm n edge) hg hS hsmall (fun u => u%2=1) hroles hfree'
  rw [boundedSplit_count] at hfinal
  exact hfinal

#print axioms eight_kn_integer
end PSS.Final
