module

public import Lemma45

@[expose] public section
namespace PSS.Paper
open PSS.SuffixCut PSS.FrontierReach

/-- Elementary ordered-field laws used below, expressed explicitly so
the core Lean build does not require Mathlib. This is a parameter, not
an axiom or a claimed instantiation of the real numbers. -/
structure ScalarLaws (K : Type) [LE K] [LT K] [Add K] [Sub K] [Mul K] [Div K]
    [OfNat K 0] [OfNat K 1] : Prop where
  le_refl : ∀ a : K, a ≤ a
  le_total : ∀ a b : K, a ≤ b ∨ b ≤ a
  le_trans : ∀ {a b c : K}, a ≤ b → b ≤ c → a ≤ c
  le_of_lt : ∀ {a b : K}, a < b → a ≤ b
  lt_of_le_of_lt : ∀ {a b c : K}, a ≤ b → b < c → a < c
  lt_of_lt_of_le : ∀ {a b c : K}, a < b → b ≤ c → a < c
  sub_one_lt : ∀ a : K, a-1 < a
  lt_add_one : ∀ a : K, a < a+1
  sub_pos : ∀ {a b : K}, a < b → 0 < b-a
  sub_mul : ∀ a b x : K, (a-b)*x = a*x-b*x
  add_comm : ∀ a b : K, a+b = b+a
  add_lt_left : ∀ {a b : K}, a < b → ∀ x, x+a < x+b
  sub_lt_sub_iff : ∀ a b c d : K, a-b < c-d ↔ a+d < c+b
  lt_div_iff : ∀ {a b c : K}, 0 < c → (a < b/c ↔ c*a < b)
  div_lt_iff : ∀ {a b c : K}, 0 < c → (a/c < b ↔ a < c*b)

section
variable {K : Type} [LE K] [LT K] [Add K] [Sub K] [Mul K] [Div K]
    [OfNat K 0] [OfNat K 1]

structure FieldPairs (K : Type) [LT K] (p : Nat) where
  slope : Nat → K
  intercept : Nat → K
  slopes : ∀ i j, i < j → j < p → slope i < slope j
  grayBelow : ∀ i, i < p → intercept (2*i+1) < intercept (2*i)

def fieldHeight {p : Nat} (A : FieldPairs K p) (i : Nat) (x : K) : K :=
  A.slope (i/2)*x + A.intercept i

theorem finite_bounds (L : ScalarLaws K) (f : Nat → K) (N : Nat) :
    ∃ a b : K, ∀ i, i < N → a ≤ f i ∧ f i ≤ b := by
  induction N with
  | zero => exact ⟨0,0,by omega⟩
  | succ N ih =>
    obtain ⟨a,b,h⟩ := ih
    rcases L.le_total a (f N) with ha | ha <;>
      rcases L.le_total b (f N) with hb | hb
    · refine ⟨a,f N,?_⟩
      intro i hi
      by_cases he : i=N
      · subst i; exact ⟨ha,L.le_refl _⟩
      · exact ⟨(h i (by omega)).1,L.le_trans (h i (by omega)).2 hb⟩
    · refine ⟨a,b,?_⟩
      intro i hi
      by_cases he : i=N
      · subst i; exact ⟨ha,hb⟩
      · exact h i (by omega)
    · refine ⟨f N,f N,?_⟩
      intro i hi
      by_cases he : i=N
      · subst i; exact ⟨L.le_refl _,L.le_refl _⟩
      · exact ⟨L.le_trans ha (h i (by omega)).1,L.le_trans (h i (by omega)).2 hb⟩
    · refine ⟨f N,b,?_⟩
      intro i hi
      by_cases he : i=N
      · subst i; exact ⟨L.le_refl _,hb⟩
      · exact ⟨L.le_trans ha (h i (by omega)).1,(h i (by omega)).2⟩

theorem finite_bounds2 (L : ScalarLaws K) (f : Nat → Nat → K) (N : Nat) :
    ∃ a b : K, ∀ i, i < N → ∀ j, j < N → a ≤ f i j ∧ f i j ≤ b := by
  classical
  let a : Nat → K := fun i => Classical.choose (finite_bounds L (f i) N)
  let b : Nat → K := fun i => Classical.choose (Classical.choose_spec (finite_bounds L (f i) N))
  have h : ∀ i j, j < N → a i ≤ f i j ∧ f i j ≤ b i := by
    intro i j hj
    exact Classical.choose_spec (Classical.choose_spec (finite_bounds L (f i) N)) j hj
  obtain ⟨lo,_,hl⟩ := finite_bounds L a N
  obtain ⟨_,hi,hh⟩ := finite_bounds L b N
  exact ⟨lo,hi,fun i hi' j hj => ⟨L.le_trans (hl i hi').1 (h i j hj).1,
    L.le_trans (h i j hj).2 (hh i hi').2⟩⟩

theorem crossing_left (L : ScalarLaws K) (a b c d x : K)
    (hab : a < b) (hx : x < (c-d)/(b-a)) :
    b*x+d < a*x+c := by
  have h := (L.lt_div_iff (L.sub_pos hab)).mp hx
  rw [L.sub_mul] at h
  have h' := (L.sub_lt_sub_iff (b*x) (a*x) c d).mp h
  rwa [L.add_comm c (a*x)] at h'

theorem crossing_right (L : ScalarLaws K) (a b c d x : K)
    (hab : a < b) (hx : (c-d)/(b-a) < x) :
    a*x+c < b*x+d := by
  have h := (L.div_lt_iff (L.sub_pos hab)).mp hx
  rw [L.sub_mul] at h
  have h' := (L.sub_lt_sub_iff c d (b*x) (a*x)).mp h
  rwa [L.add_comm c (a*x)] at h'

theorem field_same_pair (L : ScalarLaws K) {p : Nat} (A : FieldPairs K p)
    (i j : Nat) (hi : i < 2*p) (he : i/2 = j/2) (hr : i%2 < j%2) (x : K) :
    fieldHeight A j x < fieldHeight A i x := by
  have h0 : i = 2*(i/2) := by omega
  have h1 : j = 2*(i/2)+1 := by omega
  have hg := A.grayBelow (i/2) (by omega)
  have h : A.intercept j < A.intercept i := by
    rw [h1, congrArg A.intercept h0]
    exact hg
  unfold fieldHeight
  rw [← he]
  exact L.add_lt_left h _

theorem field_endpoint_rays (L : ScalarLaws K) {p : Nat} (A : FieldPairs K p) :
    ∃ xl xr : K,
      (∀ i j, i < 2*p → j < 2*p → i < j →
        ∀ x, x ≤ xl → fieldHeight A j x < fieldHeight A i x) ∧
      (∀ i j, i < 2*p → j < 2*p → rightRank p i < rightRank p j →
        ∀ x, xr ≤ x → fieldHeight A j x < fieldHeight A i x) := by
  let f := fun i j => (A.intercept i-A.intercept j)/(A.slope (j/2)-A.slope (i/2))
  obtain ⟨lo,hi,hb⟩ := finite_bounds2 L f (2*p)
  refine ⟨lo-1,hi+1,?_,?_⟩
  · intro i j hi' hj hij x hx
    by_cases he : i/2 = j/2
    · exact field_same_pair L A i j hi' he (by omega) x
    · have hs := A.slopes (i/2) (j/2) (by omega) (by omega)
      have h := L.lt_of_lt_of_le (L.lt_of_le_of_lt hx (L.sub_one_lt lo)) (hb i hi' j hj).1
      exact crossing_left L _ _ _ _ _ hs h
  · intro i j hi' hj hij x hx
    rcases (rightRank_order p i j hi' hj).mp hij with h | ⟨h,h'⟩
    · have hs := A.slopes (j/2) (i/2) h (by omega)
      have hh := L.lt_of_le_of_lt (hb j hj i hi').2 (L.lt_of_lt_of_le (L.lt_add_one hi) hx)
      exact crossing_right L _ _ _ _ _ hs hh
    · exact field_same_pair L A i j hi' h h' x

theorem lemma45_field_rays (L : ScalarLaws K) (n k h : Nat)
    (es : List (Option ProcessEvent)) (A : FieldPairs K (2*n))
    (hh : h ≤ 4*n-2*k) (hc : cutCount (networkEvents es) < h)
    (hn : ∀ i, 4*n-2*k-h ≤ i → ¬ ReachProcess h (networkEvents es) i) :
    ∃ (xl xr : K) (f0 fT : Nat), f0 < 4*n ∧ fT < 4*n ∧
      f0 = k+m h es 0-1 ∧ rightRank (2*n) fT = k+m h es es.length-1 ∧
      ∀ i, i < 4*n → selected k h i →
        (∀ x, x ≤ xl → fieldHeight A f0 x ≤ fieldHeight A i x) ∧
        (∀ x, xr ≤ x → fieldHeight A i x < fieldHeight A fT x) := by
  obtain ⟨xl,xr,hleft,hright⟩ := field_endpoint_rays L A
  obtain ⟨_,_,ht⟩ := lemma44 n k h es hh hc hn
  have h0 := ht 0 (by omega)
  have hT := ht es.length (by omega)
  obtain ⟨f0,hf0,hf0r,_⟩ := frontier_line_exists (2*n) k (m h es 0)
    (leftStrip (2*n)) h0.1 (by have := h0.2.1; omega)
  obtain ⟨fT,hfT,hfTr,_⟩ := frontier_line_exists (2*n) k (m h es es.length)
    (rightStrip (2*n)) hT.1 (by have := hT.2.1; omega)
  change f0 = k+m h es 0-1 at hf0r
  change rightRank (2*n) fT = k+m h es es.length-1 at hfTr
  refine ⟨xl,xr,f0,fT,by omega,by omega,hf0r,hfTr,?_⟩
  intro i hi hs
  obtain ⟨ha,hb⟩ := lemma45 n k h es hh hc hn i hi hs
  change i < k+m h es 0 at ha
  change k+m h es es.length ≤ rightRank (2*n) i at hb
  constructor
  · intro x hx
    by_cases he : i=f0
    · subst i; exact L.le_refl _
    · exact L.le_of_lt (hleft i f0 (by omega) hf0 (by omega) x hx)
  · intro x hx
    exact hright fT i hfT (by omega) (by omega) x hx

#print axioms finite_bounds
#print axioms finite_bounds2
#print axioms crossing_left
#print axioms crossing_right
#print axioms field_same_pair
#print axioms field_endpoint_rays
#print axioms lemma45_field_rays
end
end PSS.Paper
