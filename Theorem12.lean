module

public import RealGraphReduction
public import Theorem12Integer

@[expose] public section

namespace PSS.Final
open PSS.RealGeom PSS.Dual PSS.Split PSS.Arrangement

/-- Theorem 1.2 (real-coordinate geometric graph version, orientation-crossing formulation):
Any geometric graph on `n` vertices embedded in `ℝ²` in general position (no three distinct
vertices collinear) with no `k` pairwise properly crossing edges has at most `8 * k * n` edges. -/
theorem eight_kn_real (n k : Nat) (point : Nat → RPoint) (edge : Nat → Nat → Bool)
    (hsym : ∀ u v, edge u v = edge v u)
    (hgen : ∀ i j l, i < n → j < n → l < n → i ≠ j → i ≠ l → j ≠ l →
      rorient (point i) (point j) (point l) ≠ 0)
    (hfree : ∀ es : List (Nat × Nat), es.Nodup → (∀ a ∈ es, a ∈ origEdges n edge) →
      es.Pairwise (fun a b => RProperCross (point a.1) (point a.2) (point b.1) (point b.2)) →
      es.length < k) :
    (origEdges n edge).length ≤ 8 * k * n := by
  by_cases hn : 3 ≤ n
  · obtain ⟨z, edge', hxz, hgenZ, hfreeZ, hlen⟩ :=
      real_to_integer_reduction n k hn point edge hsym hgen hfree
    rw [← hlen]
    exact eight_kn_integer n k z edge' hxz hgenZ hfreeZ
  · have hk : 1 ≤ k := hfree [] List.nodup_nil (fun _ h => by cases h) List.Pairwise.nil
    have hle : (origEdges n edge).length ≤ (allPairs n).length := List.length_filter_le _ _
    have hn_cases : n = 0 ∨ n = 1 ∨ n = 2 := by omega
    rcases hn_cases with rfl | rfl | rfl
    · have h0 : (allPairs 0).length = 0 := rfl; omega
    · have h1 : (allPairs 1).length = 0 := rfl; omega
    · have h2 : (allPairs 2).length = 1 := rfl; omega

/-- Theorem 1.2 (real-coordinate geometric graph version, open-segment intersection formulation):
Any geometric graph on `n` vertices embedded in `ℝ²` in general position (no three distinct
vertices collinear) with no `k` edges whose open straight-line segments pairwise intersect
has at most `8 * k * n` edges. -/
theorem eight_kn_real_segment (n k : Nat) (point : Nat → RPoint) (edge : Nat → Nat → Bool)
    (hsym : ∀ u v, edge u v = edge v u)
    (hgen : ∀ i j l, i < n → j < n → l < n → i ≠ j → i ≠ l → j ≠ l →
      rorient (point i) (point j) (point l) ≠ 0)
    (hfree : ∀ es : List (Nat × Nat), es.Nodup → (∀ a ∈ es, a ∈ origEdges n edge) →
      es.Pairwise (fun a b => OpenSegmentCross (point a.1) (point a.2) (point b.1) (point b.2)) →
      es.length < k) :
    (origEdges n edge).length ≤ 8 * k * n := by
  apply eight_kn_real n k point edge hsym hgen
  intro es hnd hmem hpair
  exact hfree es hnd hmem (List.Pairwise.imp (fun h => rproperCross_imp_openSegmentCross h) hpair)

#print axioms eight_kn_real
#print axioms eight_kn_real_segment
end PSS.Final
