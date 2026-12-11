module

public import GateSelection

@[expose] public section
namespace PSS.Dual

structure Point where
  x : Int
  y : Int
  deriving DecidableEq

def sub (a b : Point) : Point := ⟨a.x-b.x,a.y-b.y⟩
def det (a b : Point) : Int := a.x*b.y-a.y*b.x
def orient (a b c : Point) : Int := det (sub b a) (sub c a)
def Opp (a b : Int) : Prop := (a < 0 ∧ 0 < b) ∨ (0 < a ∧ b < 0)
def ProperCross (a b c d : Point) : Prop :=
  Opp (orient a b c) (orient a b d) ∧ Opp (orient c d a) (orient c d b)

/-- Numerator of the dual line y=x_point*t-y_point, at t=dy/dx,
with positive denominator dx. -/
def evalAt (a b c : Point) : Int :=
  c.x*(b.y-a.y)-c.y*(b.x-a.x)

theorem eval_difference (a b c : Point) :
    evalAt a b c - evalAt a b a = - orient a b c := by
  simp [evalAt,orient,det,sub,Int.mul_sub,Int.sub_mul,Int.mul_comm]
  omega

theorem eval_endpoints (a b : Point) : evalAt a b a = evalAt a b b := by
  simp [evalAt,Int.mul_sub,Int.mul_comm]
  omega

theorem cross_of_mutual_dual_sides (a b c d : Point)
    (h1 : evalAt a b a < evalAt a b c)
    (h2 : evalAt a b d < evalAt a b a)
    (h3 : evalAt c d a < evalAt c d c)
    (h4 : evalAt c d c < evalAt c d b) : ProperCross a b c d := by
  have e1 := eval_difference a b c
  have e2 := eval_difference a b d
  have e3 := eval_difference c d a
  have e4 := eval_difference c d b
  exact ⟨Or.inl ⟨by omega,by omega⟩,Or.inr ⟨by omega,by omega⟩⟩

theorem properCross_symm {a b c d : Point} (h : ProperCross a b c d) :
    ProperCross c d a b := ⟨h.2,h.1⟩

/-- Strict segment intersection at rational parameters U/D,V/D.
This avoids postulating the determinant criterion as a geometric axiom. -/
def RationalIntersection (a b c d : Point) : Prop :=
  ∃ D U V : Int, 0 < D ∧ 0 < U ∧ U < D ∧ 0 < V ∧ V < D ∧
    D*a.x+U*(b.x-a.x) = D*c.x+V*(d.x-c.x) ∧
    D*a.y+U*(b.y-a.y) = D*c.y+V*(d.y-c.y)

theorem det_x_identity (r s q : Point) :
    det q s*r.x-det q r*s.x = det r s*q.x := by
  simp only [det,Int.sub_mul]
  simp [Int.mul_assoc,Int.mul_left_comm,Int.mul_comm]
  omega

theorem det_y_identity (r s q : Point) :
    det q s*r.y-det q r*s.y = det r s*q.y := by
  simp only [det,Int.sub_mul]
  simp [Int.mul_assoc,Int.mul_left_comm,Int.mul_comm]
  omega

theorem orientation_identities (a b c d : Point) :
    let r := sub b a
    let s := sub d c
    let q := sub c a
    orient a b c = - det q r ∧
    orient a b d = det r s - det q r ∧
    orient c d a = det q s ∧
    orient c d b = det q s - det r s := by
  simp [orient,det,sub,Int.mul_sub,Int.sub_mul,Int.mul_comm]
  omega

theorem properCross_rational (a b c d : Point)
    (h : ProperCross a b c d) : RationalIntersection a b c d := by
  let r := sub b a
  let s := sub d c
  let q := sub c a
  let D := det r s
  let U := det q s
  let V := det q r
  have hi := orientation_identities a b c d
  change orient a b c = -V ∧ orient a b d = D-V ∧
    orient c d a = U ∧ orient c d b = U-D at hi
  have hx := det_x_identity r s q
  have hy := det_y_identity r s q
  change U*(b.x-a.x)-V*(d.x-c.x) = D*(c.x-a.x) at hx
  change U*(b.y-a.y)-V*(d.y-c.y) = D*(c.y-a.y) at hy
  simp only [Int.mul_sub] at hx hy
  rcases h.1 with h1 | h1
  · rcases h.2 with h2 | h2
    · omega
    · refine ⟨D,U,V,by omega,by omega,by omega,by omega,by omega,?_,?_⟩
      · simp only [Int.mul_sub]; omega
      · simp only [Int.mul_sub]; omega
  · rcases h.2 with h2 | h2
    · refine ⟨-D,-U,-V,by omega,by omega,by omega,by omega,by omega,?_,?_⟩
      · simp only [Int.neg_mul,Int.mul_sub]; omega
      · simp only [Int.neg_mul,Int.mul_sub]; omega
    · omega

#print axioms eval_difference
#print axioms eval_endpoints
#print axioms cross_of_mutual_dual_sides
#print axioms properCross_symm
#print axioms det_x_identity
#print axioms det_y_identity
#print axioms orientation_identities
#print axioms properCross_rational
end PSS.Dual
