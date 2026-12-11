module

public import FinitePerturbation

@[expose] public section
namespace PSS.Perturb
open PSS.Dual PSS.Split PSS.Arrangement PSS.Paper PSS.FrontierReach

def delta (i j : Nat) : Int := if i=j then 1 else 0
def weight (e : Nat × Nat) (j : Nat) : Int := delta j e.1 - delta j e.2
def denom (point : Nat → Point) (e : Nat × Nat) : Int :=
  (point (e.2/2)).x-(point (e.1/2)).x
def coeff (point : Nat → Point) (e f : Nat × Nat) (j : Nat) : Int :=
  weight e j * denom point f - weight f j * denom point e

theorem some_coeff_nonzero (point : Nat → Point) (e f : Nat × Nat)
    (he : e.1 < e.2) (hf : f.1 < f.2) (hne : e ≠ f)
    (hd : 0 < denom point e) (hd' : 0 < denom point f) :
    ∃ j, coeff point e f j ≠ 0 := by
  by_cases h : e.1 < f.1
  · refine ⟨e.1,?_⟩
    simp [coeff,weight,delta,show e.1 ≠ e.2 by omega,show e.1 ≠ f.1 by omega,
      show e.1 ≠ f.2 by omega]
    omega
  · by_cases h' : f.1 < e.1
    · refine ⟨f.1,?_⟩
      simp [coeff,weight,delta,show f.1 ≠ f.2 by omega,show f.1 ≠ e.1 by omega,
        show f.1 ≠ e.2 by omega]
      omega
    · have hsame : e.1=f.1 := by omega
      have hdiff : e.2 ≠ f.2 := by
        intro hh
        exact hne (Prod.ext hsame hh)
      refine ⟨e.2,?_⟩
      simp [coeff,weight,delta,show e.2 ≠ e.1 by omega,show e.2 ≠ f.1 by omega,hdiff]
      omega

def perturbPoint (point : Nat → Point) (M : Int) (x : Nat → Int) (i : Nat) : Point :=
  ⟨(point i).x,M*(point i).y+x (2*i)⟩
def offset (x : Nat → Int) (i : Nat) : Int := 1+x (2*i+1)
def intercept (point : Nat → Point) (M S : Int) (x : Nat → Int) (l : Nat) : Int :=
  -S*(M*(point (l/2)).y+x (2*(l/2))) - (if l%2=1 then 1+x l else 0)
def adjustedCoeff (point : Nat → Point) (S : Int) (e f : Nat × Nat) (j : Nat) : Int :=
  if j%2=1 then -coeff point e f j
  else -S*(coeff point e f j+coeff point e f (j+1))

theorem adjusted_nonzero (point : Nat → Point) (S : Int) (e f : Nat × Nat)
    (hS : 0 < S) (h : ∃ j, coeff point e f j ≠ 0) :
    ∃ j, adjustedCoeff point S e f j ≠ 0 := by
  obtain ⟨j,hj⟩ := h
  by_cases ho : j%2=1
  · exact ⟨j,by simp [adjustedCoeff,ho,hj]⟩
  · have he : (j+1)%2=1 := by omega
    by_cases hn : coeff point e f (j+1)=0
    · exact ⟨j,by simp [adjustedCoeff,ho,hn,hj,show S≠0 by omega]⟩
    · exact ⟨j+1,by simp [adjustedCoeff,he,hn]⟩

theorem intercept_increment (point : Nat → Point) (M S : Int) (x : Nat → Int)
    (l j : Nat) (t : Int) :
    intercept point M S (increment x j t) l =
    intercept point M S x l +
    (if j%2=1 then -delta j l else -S*(delta j l+delta (j+1) l))*t := by
  by_cases hj : j%2=1
  · have hn : 2*(l/2) ≠ j := by omega
    by_cases he : j=l
    · subst l
      simp [intercept,increment,delta,hj,hn]
      omega
    · simp [intercept,increment,delta,hj,hn,he,Ne.symm he]
  · have hj0 : j%2=0 := by omega
    by_cases h1 : l=j
    · subst l
      have h0 : 2*(j/2)=j := by omega
      simp [intercept,increment,delta,hj,h0,Int.mul_add]
      omega
    · by_cases h2 : l=j+1
      · subst l
        have ho : (j+1)%2=1 := by omega
        have h0 : 2*((j+1)/2)=j := by omega
        simp [intercept,increment,delta,hj,ho,h0,Int.mul_add]
        omega
      · have h0 : 2*(l/2) ≠ j := by omega
        simp [intercept,increment,delta,hj,h0,h1,h2,Ne.symm h1,Ne.symm h2]

def crossingDifference (point : Nat → Point) (M S : Int)
    (e f : Nat × Nat) (x : Nat → Int) : Int :=
  (intercept point M S x e.1 - intercept point M S x e.2)*denom point f -
    (intercept point M S x f.1 - intercept point M S x f.2)*denom point e

theorem crossingDifference_increment (point : Nat → Point) (M S : Int)
    (e f : Nat × Nat) (x : Nat → Int) (j : Nat) (t : Int) :
    crossingDifference point M S e f (increment x j t) =
      crossingDifference point M S e f x + adjustedCoeff point S e f j*t := by
  unfold crossingDifference
  simp only [intercept_increment]
  by_cases hj : j%2=1 <;>
    simp [adjustedCoeff,coeff,weight,hj,Int.add_mul,Int.mul_add,Int.sub_mul,Int.mul_sub,
      Int.neg_mul,Int.mul_neg,Int.mul_assoc,Int.mul_left_comm,Int.mul_comm] <;> omega

theorem denom_pos (n : Nat) (point : Nat → Point)
    (hx : ∀ i j, i < j → j < 2*n → (point i).x < (point j).x)
    {e : Nat × Nat} (he : e ∈ crossingPairs (2*n)) : 0 < denom point e := by
  have hv := (mem_crossingPairs (2*n) e.1 e.2).mp he
  have h := hx (e.1/2) (e.2/2) hv.2.2 (by omega)
  unfold denom
  omega

def eventPairs (n : Nat) : List ((Nat × Nat) × (Nat × Nat)) :=
  ((crossingPairs (2*n)).flatMap (fun e => (crossingPairs (2*n)).map (fun f => (e,f)))).filter
    (fun ef => decide (ef.1 ≠ ef.2))

theorem mem_eventPairs (n : Nat) (e f : Nat × Nat) :
    (e,f) ∈ eventPairs n ↔ e ∈ crossingPairs (2*n) ∧ f ∈ crossingPairs (2*n) ∧ e ≠ f := by
  simp [eventPairs,List.mem_flatMap,List.mem_map,and_assoc]

def constraint (n : Nat) (point : Nat → Point)
    (hx : ∀ i j, i < j → j < 2*n → (point i).x < (point j).x)
    (M S : Int) (hS : 0 < S) (ef : {ef // ef ∈ eventPairs n}) : AffineConstraint where
  eval := crossingDifference point M S ef.val.1 ef.val.2
  coeff := adjustedCoeff point S ef.val.1 ef.val.2
  law := crossingDifference_increment point M S ef.val.1 ef.val.2
  nonzero := by
    have h := (mem_eventPairs n ef.val.1 ef.val.2).mp ef.property
    have he := (mem_crossingPairs (2*n) ef.val.1.1 ef.val.1.2).mp h.1
    have hf := (mem_crossingPairs (2*n) ef.val.2.1 ef.val.2.2).mp h.2.1
    exact adjusted_nonzero _ _ _ _ hS (some_coeff_nonzero _ _ _ he.2.1 hf.2.1 h.2.2
      (denom_pos n point hx h.1) (denom_pos n point hx h.2.1))

theorem grid_general_position (n : Nat) (point : Nat → Point)
    (hx : ∀ i j, i < j → j < 2*n → (point i).x < (point j).x)
    (M S : Int) (hS : 0 < S) :
    ∃ x : Nat → Int, (∀ j, 0 ≤ x j ∧ x j ≤ (gridBudget (eventPairs n).length : Int)) ∧
      ∀ e f, e ∈ crossingPairs (2*n) → f ∈ crossingPairs (2*n) → e ≠ f →
        crossingDifference point M S e f x ≠ 0 := by
  let cs := (eventPairs n).attach.map (constraint n point hx M S hS)
  obtain ⟨x,hx',hc⟩ := avoid_affine_constraints cs
  refine ⟨x,by simpa [cs] using hx',?_⟩
  intro e f he hf hne
  have hm := (mem_eventPairs n e f).mpr ⟨he,hf,hne⟩
  let ef : {ef // ef ∈ eventPairs n} := ⟨(e,f),hm⟩
  exact hc (constraint n point hx M S hS ef)
    (List.mem_map.mpr ⟨ef,by simp,rfl⟩)

#print axioms some_coeff_nonzero
#print axioms adjusted_nonzero
#print axioms intercept_increment
#print axioms crossingDifference_increment
#print axioms denom_pos
#print axioms mem_eventPairs
#print axioms grid_general_position
end PSS.Perturb
