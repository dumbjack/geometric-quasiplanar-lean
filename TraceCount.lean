module

public import TraceSemantics

@[expose] public section
namespace PSS.Trace
open PSS.Charging PSS.FrontierReach PSS.SuffixCut

/-- Enumerate marks by decoding the finite token pool. No completeness
assumption on a user-supplied list of marks is needed. -/
noncomputable def decode (A : Trace) (q : Nat × Nat) : Mark := by
  classical
  exact if h : ∃ p : Mark, P A p.1 p.2 ∧ token A p = q
    then Classical.choose h else (black 0,0)

theorem decode_token (A : Trace) (p : Mark) (hp : P A p.1 p.2) :
    decode A (token A p) = p := by
  classical
  unfold decode
  let h : ∃ x : Mark, P A x.1 x.2 ∧ token A x = token A p := ⟨p,hp,rfl⟩
  rw [dif_pos h]
  exact token_injective A (Classical.choose_spec h).1 hp (Classical.choose_spec h).2

theorem good_at_least_k_trace (A : Trace) (R : RoleSeparated A)
    (I : List Nat) (k h : Nat) (es : List ProcessEvent)
    (hn : I.Nodup) (hi : ∀ u ∈ I, A.initial u)
    (ht : ∀ p : Mark, P A p.1 p.2 → token A p ∈ jumpTokens h es)
    (hsize : I.length = (k+h)/2) (hh : 0 < h) (hc : cutCount es < h) :
    k ≤ (goodList (model A R) I).length := by
  let marks := (jumpTokens h es).map (decode A)
  apply good_at_least_k (model A R) (endpointFacts A R) I marks k h hn hi
  · intro p hp
    exact List.mem_map.mpr ⟨token A p, ht p hp, decode_token A p hp⟩
  · exact hsize
  · exact hh
  · have hb := jumpTokens_le_cuts h es
    simp [marks]
    omega

#print axioms decode_token
#print axioms good_at_least_k_trace
end PSS.Trace
