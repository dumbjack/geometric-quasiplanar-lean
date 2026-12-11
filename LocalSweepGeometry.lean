module

public import Lemma47

@[expose] public section
namespace PSS.Paper
open PSS.Dual

/-- An explicit sample just to the left of a rational crossing.
All computations clear the positive denominators. -/
def affineNumerator (a b num den : Int) : Int := a*num+b*den

theorem left_sample_identity (a b num den Q : Int) :
    affineNumerator a b (Q*num-1) (Q*den) =
      Q*affineNumerator a b num den-a := by
  simp only [affineNumerator,Int.mul_sub,Int.mul_one,Int.mul_add]
  simp [Int.mul_assoc,Int.mul_left_comm,Int.mul_comm]
  omega

theorem left_sample_preserves_strict (a b c d num den Q : Int)
    (hQ : 0 < Q) (hgap : c-a < Q)
    (h : affineNumerator a b num den < affineNumerator c d num den) :
    affineNumerator a b (Q*num-1) (Q*den) <
      affineNumerator c d (Q*num-1) (Q*den) := by
  have hg := Int.mul_le_mul_of_nonneg_left
    (show affineNumerator a b num den+1 ≤ affineNumerator c d num den by omega)
    (Int.le_of_lt hQ)
  rw [Int.mul_add,Int.mul_one] at hg
  rw [left_sample_identity,left_sample_identity]
  omega

/-- A single left sample preserves every strict height order in a
finite integer line arrangement, including the perturbed grey lines. -/
theorem finite_left_sample (a b : Nat → Int) (N : Nat) (num den : Int) :
    ∃ Q : Int, 0 < Q ∧ ∀ i j, i < N → j < N →
      affineNumerator (a i) (b i) num den < affineNumerator (a j) (b j) num den →
      affineNumerator (a i) (b i) (Q*num-1) (Q*den) <
      affineNumerator (a j) (b j) (Q*num-1) (Q*den) := by
  obtain ⟨B,hB,hbound⟩ := finite_abs_bound a N
  refine ⟨2*B+1,by omega,?_⟩
  intro i j hi hj h
  exact left_sample_preserves_strict _ _ _ _ _ _ _ (by omega)
    (by have h1 := hbound i hi; have h2 := hbound j hj; omega) h

/-- With finite integer abscissas and strictly positive offsets, a
single vertical scaling bounds every grey displacement at every
forward black-black intersection. -/
theorem finite_offset_scale (x delta : Nat → Int) (N : Nat)
    (hdelta : ∀ w < N, 0 < delta w) :
    ∃ M : Int, 0 < M ∧ ∀ u v w, u < N → v < N → w < N → x u < x v →
      0 < delta w*(x v-x u) ∧ delta w*(x v-x u) < M := by
  obtain ⟨B,hB,hx⟩ := finite_abs_bound x N
  obtain ⟨C,hC,hd⟩ := finite_abs_bound delta N
  refine ⟨C*(2*B)+1,?_ ,?_⟩
  · have hz := Int.mul_nonneg hC (show 0 ≤ 2*B by omega)
    omega
  · intro u v w hu hv hw huv
    have h1 := hx u hu
    have h2 := hx v hv
    have h3 := hd w hw
    have hpos := hdelta w hw
    have hdiff : 0 < x v-x u := by omega
    have hle : x v-x u ≤ 2*B := by omega
    have hm1 := Int.mul_le_mul_of_nonneg_left hle (Int.le_of_lt hpos)
    have hm2 := Int.mul_le_mul_of_nonneg_right h3.2 (show 0 ≤ 2*B by omega)
    exact ⟨Int.mul_pos hpos hdiff,by omega⟩

#print axioms left_sample_identity
#print axioms left_sample_preserves_strict
#print axioms finite_left_sample
#print axioms finite_offset_scale
end PSS.Paper
