module

public import ChargeAssembly

@[expose] public section
namespace PSS.Charging
open PSS.FrontierReach

/-- Rank arithmetic of Lemma 4.5, on zero-based ranks in the full arrangement.
The order-at-infinity claims are separate geometric obligations. -/
theorem initial_above (k h r : Nat) (hr : r < 2*((k+h)/2)) :
    r < k+h := by omega

theorem final_below (N k h m r : Nat)
    (hw : 2*k+h ≤ N) (hm : m ≤ N-2*k-h)
    (hr : N-2*((k+h)/2) ≤ r) :
    k+m ≤ r := by omega

/-- Transfer the marked-line count to the previously verified jump budget
once the actual mark enumeration and token correspondence are supplied. -/
theorem good_at_least_k_from_tokens (M : Model) (F : EndpointFacts M)
    (I : List Nat) (marks : List Mark) (k h : Nat)
    (es : List PSS.SuffixCut.ProcessEvent)
    (hn : I.Nodup) (hi : ∀ u ∈ I, M.initial u)
    (hp : ∀ p : Mark, M.P p.1 p.2 → p ∈ marks)
    (hm : marks.Nodup) (token : Mark → Nat × Nat)
    (hinj : ∀ a ∈ marks, ∀ b ∈ marks, token a = token b → a = b)
    (ht : ∀ a ∈ marks, token a ∈ jumpTokens h es)
    (hsize : I.length = (k+h)/2) (hh : 0 < h)
    (hc : cutCount es < h) :
    k ≤ (goodList M I).length := by
  apply good_at_least_k M F I marks k h hn hi hp hsize hh
  exact charge_length_le_budget marks token hm hinj ht hc

#print axioms initial_above
#print axioms final_below
#print axioms good_at_least_k_from_tokens
end PSS.Charging
