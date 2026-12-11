module

public import RawGeometry

@[expose] public section
namespace PSS.Paper
open PSS.SuffixCut PSS.FrontierReach PSS.Trace PSS.Charging PSS.Dual

/-- The final numerical conclusion from a raw finite geometric sweep and
its crossing accounting. No post-cut geometric realization assumption. -/
theorem eight_kn_of_raw_geometry
    (n k e : Nat) (source : Nat → Prop) (es : List SweepStep)
    (hv : validSweep n k source es)
    (hr : ∀ l : Line, l.2 < 2*n → position k l es = rightRank (2*n) (lineIndex l))
    (point : Nat → Point) (edge : Nat → Nat → Prop)
    (scale : Int) (offset : Nat → Int) (hs : 0 < scale)
    (hg : geometricSweep n k point edge scale offset es)
    (used unused : List (Nat × Nat))
    (hlen1 : used.length = e) (hlen2 : unused.length = (activeGates (rawGates es)).length)
    (hnd : (used++unused).Nodup)
    (hvalid : ∀ a ∈ used++unused, a.1 < a.2 ∧ a.2 < 4*n)
    (hfree : ∀ edges : List (Nat × Nat), edges.Nodup →
      (∀ a ∈ edges, edge a.1 a.2) →
      edges.Pairwise (fun a b => ProperCross (point a.1) (point a.2) (point b.1) (point b.2)) →
      edges.length < k) : e ≤ 8*k*n := by
  apply eight_kn_of_certified_sweep n k e source es hv hr point edge
    used unused hlen1 hlen2 hnd hvalid _ hfree
  intro h C hh hc hn
  have hv' := inserted_valid C n k source es hv
  have hr' : ∀ l : Line, l.2 < 2*n →
      position k l (insertCuts C es) = rightRank (2*n) (lineIndex l) := by
    intro l hl
    rw [inserted_position]
    exact hr l hl
  have hg' := geometric_inserted C n k point edge scale offset es hg
  exact ⟨geometryOfSweep n k h source (insertCuts C es) hv' hr' point edge scale offset hg' hh hc hn hs,rfl,rfl⟩

#print axioms eight_kn_of_raw_geometry
end PSS.Paper
