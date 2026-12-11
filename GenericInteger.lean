module

public import GeneralPosition

@[expose] public section
namespace PSS.Perturb
open PSS.Dual PSS.Split PSS.Arrangement PSS.Paper

theorem product_band (a b B J : Int) (hB : 0 ≤ B) (hJ : 0 ≤ J)
    (ha : -B ≤ a ∧ a ≤ B) (hb : -J ≤ b ∧ b ≤ J) :
    -(B*J) ≤ a*b ∧ a*b ≤ B*J := by
  by_cases hp : 0 ≤ a
  · have h1 := Int.mul_le_mul_of_nonneg_left hb.1 hp
    have h2 := Int.mul_le_mul_of_nonneg_left hb.2 hp
    have h3 := Int.mul_le_mul_of_nonneg_right ha.2 hJ
    simp only [Int.mul_neg] at h1
    omega
  · have h1 := Int.mul_le_mul_of_nonpos_left (show a≤0 by omega) hb.2
    have h2 := Int.mul_le_mul_of_nonpos_left (show a≤0 by omega) hb.1
    have h3 := Int.mul_le_mul_of_nonneg_right ha.1 hJ
    simp only [Int.neg_mul,Int.mul_neg] at h2 h3
    omega

theorem perturb_orient_identity (point : Nat → Point) (M : Int) (x : Nat → Int) (i j l : Nat) :
    orient (perturbPoint point M x i) (perturbPoint point M x j) (perturbPoint point M x l) =
    M*orient (point i) (point j) (point l) +
      ((point j).x-(point i).x)*(x (2*l)-x (2*i)) -
      ((point l).x-(point i).x)*(x (2*j)-x (2*i)) := by
  simp [orient,det,sub,perturbPoint,Int.mul_sub,Int.sub_mul,Int.mul_add,Int.add_mul,
    Int.mul_assoc,Int.mul_left_comm,Int.mul_comm]
  omega

theorem perturb_orient_sign (point : Nat → Point) (M B J : Int) (x : Nat → Int)
    (i j l : Nat) (hB : 0 ≤ B) (hJ : 0 ≤ J) (hM : 2*(2*B*J) < M)
    (hi : -B ≤ (point i).x ∧ (point i).x ≤ B)
    (hj : -B ≤ (point j).x ∧ (point j).x ≤ B)
    (hl : -B ≤ (point l).x ∧ (point l).x ≤ B)
    (hgrid : ∀ r, 0 ≤ x r ∧ x r ≤ J)
    (hne : orient (point i) (point j) (point l) ≠ 0) :
    (0 < orient (perturbPoint point M x i) (perturbPoint point M x j) (perturbPoint point M x l) ↔
      0 < orient (point i) (point j) (point l)) ∧
    (orient (perturbPoint point M x i) (perturbPoint point M x j) (perturbPoint point M x l) < 0 ↔
      orient (point i) (point j) (point l) < 0) := by
  have hnon := Int.mul_nonneg (show 0≤2*B by omega) hJ
  have hxi := hgrid (2*i)
  have hxj := hgrid (2*j)
  have hxl := hgrid (2*l)
  have h1 := product_band ((point j).x-(point i).x) (x (2*l)-x (2*i)) (2*B) J
    (by omega) hJ (by omega) (by omega)
  have h2 := product_band ((point l).x-(point i).x) (x (2*j)-x (2*i)) (2*B) J
    (by omega) hJ (by omega) (by omega)
  have h := perturb_orient_identity point M x i j l
  by_cases hp : 0 < orient (point i) (point j) (point l)
  · have hm := Int.mul_le_mul_of_nonneg_left (show 1 ≤ orient (point i) (point j) (point l) by omega) (show 0≤M by omega)
    rw [Int.mul_one] at hm
    omega
  · have hm := Int.mul_le_mul_of_nonneg_left (show orient (point i) (point j) (point l) ≤ -1 by omega) (show 0≤M by omega)
    rw [Int.mul_neg,Int.mul_one] at hm
    omega

theorem perturb_intercept_eq (n : Nat) (point : Nat → Point) (M S : Int) (x : Nat → Int)
    (hx : ∀ i j, i < j → j < 2*n → (point i).x < (point j).x)
    (ho : ∀ i < 2*n, 0 < offset x i) (l : Nat) :
    (dualPairs n (perturbPoint point M x) S (offset x) hx ho).intercept l =
      intercept point M S x l := by
  unfold dualPairs intercept perturbPoint offset
  dsimp only
  by_cases h : l%2=1
  · have he : 2*(l/2)+1=l := by omega
    simp [h,he]
  · simp [h]

theorem grid_to_general_position (n : Nat) (point : Nat → Point) (M S : Int) (x : Nat → Int)
    (hx : ∀ i j, i < j → j < 2*n → (point i).x < (point j).x)
    (ho : ∀ i < 2*n, 0 < offset x i)
    (hg : ∀ e f, e ∈ crossingPairs (2*n) → f ∈ crossingPairs (2*n) → e ≠ f →
       crossingDifference point M S e f x ≠ 0) :
    NoSimultaneousCrossings (dualPairs n (perturbPoint point M x) S (offset x) hx ho) := by
  intro e he f hf hne
  let A := dualPairs n (perturbPoint point M x) S (offset x) hx ho
  have he' := valid_mem.mpr he
  have hf' := valid_mem.mpr hf
  change (crossingKey A e).num * (crossingKey A f).den ≠
    (crossingKey A f).num * (crossingKey A e).den
  rw [(crossingKey_fields A e he').1,(crossingKey_fields A e he').2,
    (crossingKey_fields A f hf').1,(crossingKey_fields A f hf').2]
  change (A.intercept e.1-A.intercept e.2)*denom point f ≠
    (A.intercept f.1-A.intercept f.2)*denom point e
  simp only [A,perturb_intercept_eq]
  have h := hg e f he hf hne
  unfold crossingDifference at h
  omega

theorem integer_generic_perturbation (n : Nat) (point : Nat → Point)
    (hx : ∀ i j, i < j → j < 2*n → (point i).x < (point j).x) :
    ∃ (q : Nat → Point) (S : Int) (off : Nat → Int)
      (hq : ∀ i j, i < j → j < 2*n → (q i).x < (q j).x)
      (ho : ∀ i < 2*n, 0 < off i),
      (∀ i, (q i).x = (point i).x) ∧ 0 < S ∧
      NoSimultaneousCrossings (dualPairs n q S off hq ho) ∧
      (∀ u v w, u < v → v < 2*n → w < 2*n →
        0 < off w*((q v).x-(q u).x) ∧ off w*((q v).x-(q u).x) < S) ∧
      (∀ i j l, i < 2*n → j < 2*n → l < 2*n →
        orient (point i) (point j) (point l) ≠ 0 →
        (0 < orient (q i) (q j) (q l) ↔ 0 < orient (point i) (point j) (point l)) ∧
        (orient (q i) (q j) (q l) < 0 ↔ orient (point i) (point j) (point l) < 0)) := by
  obtain ⟨B,hB,hbound⟩ := finite_abs_bound (fun i => (point i).x) (2*n)
  let J : Int := gridBudget (eventPairs n).length
  have hJ : 0 ≤ J := by dsimp [J]; omega
  let M := 2*(2*B*J)+1
  let S := (J+1)*(2*B)+1
  have hs0 := Int.mul_nonneg (show 0≤J+1 by omega) (show 0≤2*B by omega)
  have hS : 0 < S := by dsimp [S]; omega
  obtain ⟨x,hgrid,havoid⟩ := grid_general_position n point hx M S hS
  let q := perturbPoint point M x
  let off := offset x
  have ho : ∀ i < 2*n, 0 < off i := by
    intro i _
    have h := (hgrid (2*i+1)).1
    dsimp [off,offset]
    omega
  refine ⟨q,S,off,hx,ho,fun _ => rfl,hS,grid_to_general_position n point M S x hx ho havoid,?_,?_⟩
  · intro u v w huv hv hw
    have hu := hbound u (by omega)
    have hv' := hbound v hv
    have hpos : 0 < (point v).x-(point u).x := by have := hx u v huv hv; omega
    have h := hgrid (2*w+1)
    have hoff : off w ≤ J+1 := by dsimp [off,offset,J]; omega
    have hmul := Int.mul_le_mul hoff (show (point v).x-(point u).x ≤ 2*B by omega)
      (show 0≤(point v).x-(point u).x by omega) (show 0≤J+1 by omega)
    change 0 < off w*((point v).x-(point u).x) ∧ off w*((point v).x-(point u).x) < S
    exact ⟨Int.mul_pos (ho w hw) hpos,by dsimp [S]; omega⟩
  · intro i j l hi hj hl hn
    exact perturb_orient_sign point M B J x i j l hB hJ (by dsimp [M]; omega)
      (hbound i hi) (hbound j hj) (hbound l hl) hgrid hn

#print axioms product_band
#print axioms perturb_orient_identity
#print axioms perturb_orient_sign
#print axioms perturb_intercept_eq
#print axioms grid_to_general_position
#print axioms integer_generic_perturbation
end PSS.Perturb
