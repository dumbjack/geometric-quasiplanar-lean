module

public import ChargeRankBridge

@[expose] public section
namespace PSS.Trace
open PSS.Charging

/-- Finite-time semantics: rank zero is top, time t is just before event t. -/
structure Trace where
  T : Nat
  rank : Line → Nat → Nat
  front : Nat → Nat
  initial : Nat → Prop
  isCut : Nat → Prop
  blocked : Nat → Prop
  rank_inj : ∀ t {a b}, rank a t = rank b t → a = b
  cut_disjoint : ∀ t, isCut t → ¬ blocked t
  cut_stationary : ∀ t l, isCut t → rank l (t+1) = rank l t
  boundary_exit : ∀ t l, t < T → blocked t →
    rank l t < front t → front (t+1) ≤ rank l (t+1) →
    rank l t + 1 = front t
  exit_kind : ∀ t l, t < T → rank l t < front t →
    front (t+1) ≤ rank l (t+1) → isCut t ∨
      (∃ u v, l = black u ∧ blocked t ∧
        front t ≤ rank (black v) t ∧ rank (black v) (t+1) < front (t+1))
  initial_above : ∀ u, initial u → rank (black u) 0 < front 0 ∧ rank (grey u) 0 < front 0
  initial_below : ∀ u, initial u → front T ≤ rank (black u) T ∧ front T ≤ rank (grey u) T

def Above (A : Trace) (l : Line) (t : Nat) : Prop := A.rank l t < A.front t
def Exit (A : Trace) (l : Line) (t : Nat) : Prop := Above A l t ∧ ¬ Above A l (t+1)
def Entry (A : Trace) (l : Line) (t : Nat) : Prop := ¬ Above A l t ∧ Above A l (t+1)
def P (A : Trace) (l : Line) (t : Nat) : Prop := t < A.T ∧ A.isCut t ∧ Exit A l t
def B (A : Trace) (u v t : Nat) : Prop :=
  t < A.T ∧ A.blocked t ∧ Exit A (black u) t ∧ Entry A (black v) t

/-- The no-role-mixing obligation is purely about blocked crossings. -/
def RoleSeparated (A : Trace) : Prop :=
  ∀ u v t x s, B A u v t → ¬ B A v x s

theorem interval_exit (Q : Nat → Prop) (a b : Nat)
    (ha : Q a) (hb : ¬ Q b) (hab : a ≤ b) :
    ∃ t, a ≤ t ∧ t < b ∧ Q t ∧ ¬ Q (t+1) := by
  classical
  induction b with
  | zero =>
    have he : a = 0 := by omega
    subst a
    exact False.elim (hb ha)
  | succ b ih =>
    by_cases h : Q b
    · have hle : a ≤ b := by
        by_cases he : a = b+1
        · subst a; exact False.elim (hb ha)
        · omega
      exact ⟨b,hle,by omega,h,hb⟩
    · have hle : a ≤ b := by
        by_cases he : a = b+1
        · subst a; exact False.elim (hb ha)
        · omega
      obtain ⟨t,h1,h2,h3,h4⟩ := ih h hle
      exact ⟨t,h1,by omega,h3,h4⟩

theorem exit_kind (A : Trace) (l : Line) (t : Nat) (ht : t < A.T)
    (he : Exit A l t) :
    P A l t ∨ ∃ u v, l = black u ∧ B A u v t := by
  have hbelow : A.front (t+1) ≤ A.rank l (t+1) := by
    exact Nat.le_of_not_gt he.2
  rcases A.exit_kind t l ht he.1 hbelow with hc | ⟨u,v,hl,hb,hr,hs⟩
  · exact Or.inl ⟨ht,hc,he⟩
  · subst l
    exact Or.inr ⟨u,v,rfl,ht,hb,he,Nat.not_lt.mpr hr,hs⟩

theorem uniqueDrop (A : Trace) {u x v t} (hu : B A u v t) (hx : B A x v t) : u = x := by
  have h1 := A.boundary_exit t (black u) hu.1 hu.2.1 hu.2.2.1.1 (Nat.le_of_not_gt hu.2.2.1.2)
  have h2 := A.boundary_exit t (black x) hx.1 hx.2.1 hx.2.2.1.1 (Nat.le_of_not_gt hx.2.2.1.2)
  exact congrArg Prod.snd (A.rank_inj t (by omega : A.rank (black u) t = A.rank (black x) t))

theorem entry_line_mark_on_exit (A : Trace) (R : RoleSeparated A)
    {u v t m} (hb : B A u v t) (hm : m < A.T) (he : Exit A (black v) m) :
    P A (black v) m := by
  rcases exit_kind A _ _ hm he with h | ⟨x,y,hxy,h⟩
  · exact h
  · have heq : v = x := congrArg Prod.snd hxy
    subst x
    exact False.elim (R u v t y m hb h)

theorem between (A : Trace) (R : RoleSeparated A) {u x v t s}
    (ht : B A u v t) (hs : B A x v s) (h : t < s) :
    ∃ m, P A (black v) m ∧ t < m ∧ m < s := by
  obtain ⟨m,h1,h2,h3,h4⟩ := interval_exit (Above A (black v)) (t+1) s
    ht.2.2.2.2 hs.2.2.2.1 (by omega)
  exact ⟨m,entry_line_mark_on_exit A R ht (by have := hs.1; omega) ⟨h3,h4⟩,by omega,h2⟩

theorem initialBefore (A : Trace) (R : RoleSeparated A) {u v t}
    (hi : A.initial v) (hb : B A u v t) : ∃ m, P A (black v) m ∧ m < t := by
  obtain ⟨m,_,hm,h1,h2⟩ := interval_exit (Above A (black v)) 0 t
    (A.initial_above v hi).1 hb.2.2.2.1 (by omega)
  exact ⟨m,entry_line_mark_on_exit A R hb (by have := hb.1; omega) ⟨h1,h2⟩,hm⟩

theorem initialAfter (A : Trace) (R : RoleSeparated A) {u v t}
    (hi : A.initial v) (hb : B A u v t) : ∃ m, P A (black v) m ∧ t < m := by
  obtain ⟨m,h1,h2,h3,h4⟩ := interval_exit (Above A (black v)) (t+1) A.T
    hb.2.2.2.2 (Nat.not_lt.mpr (A.initial_below v hi).1) (by have := hb.1; omega)
  exact ⟨m,entry_line_mark_on_exit A R hb h2 ⟨h3,h4⟩,by omega⟩

theorem greyMarked (A : Trace) {u} (hi : A.initial u) : ∃ m, P A (grey u) m := by
  obtain ⟨m,_,hm,h1,h2⟩ := interval_exit (Above A (grey u)) 0 A.T
    (A.initial_above u hi).2 (Nat.not_lt.mpr (A.initial_below u hi).2) (by omega)
  rcases exit_kind A _ _ hm ⟨h1,h2⟩ with h | ⟨x,y,h,_⟩
  · exact ⟨m,h⟩
  · have hh := congrArg Prod.fst h
    simp [grey,black] at hh

def model (A : Trace) (R : RoleSeparated A) : Model :=
  ⟨A.initial,P A,B A,uniqueDrop A,between A R,initialBefore A R⟩

theorem endpointFacts (A : Trace) (R : RoleSeparated A) : EndpointFacts (model A R) :=
  ⟨fun _ hi => greyMarked A hi,fun _ _ _ hi hb => initialAfter A R hi hb,R⟩

/-- Mark offset in the band swept by a frontier drop. -/
def token (A : Trace) (p : Mark) : Nat × Nat :=
  (p.2,A.rank p.1 p.2 - A.front (p.2+1))

theorem mark_band (A : Trace) {l t} (h : P A l t) :
    A.front (t+1) ≤ A.rank l t ∧
    A.rank l t - A.front (t+1) < A.front t - A.front (t+1) := by
  have h1 := A.cut_stationary t l h.2.1
  have h2 : A.rank l t < A.front t := h.2.2.1
  have h3 : A.front (t+1) ≤ A.rank l (t+1) := Nat.le_of_not_gt h.2.2.2
  omega

theorem token_injective (A : Trace) {a b : Mark} (ha : P A a.1 a.2)
    (hb : P A b.1 b.2) (he : token A a = token A b) : a = b := by
  rcases a with ⟨l,t⟩
  rcases b with ⟨m,s⟩
  have hts : t = s := congrArg Prod.fst he
  subst s
  have hoff : A.rank l t - A.front (t+1) = A.rank m t - A.front (t+1) := congrArg Prod.snd he
  have h1 := (mark_band A ha).1
  have h2 := (mark_band A hb).1
  change A.front (t+1) ≤ A.rank l t at h1
  change A.front (t+1) ≤ A.rank m t at h2
  have h : l = m := A.rank_inj t (by omega)
  subst m
  rfl

#print axioms interval_exit
#print axioms exit_kind
#print axioms uniqueDrop
#print axioms entry_line_mark_on_exit
#print axioms between
#print axioms initialBefore
#print axioms initialAfter
#print axioms greyMarked
#print axioms endpointFacts
#print axioms mark_band
#print axioms token_injective
end PSS.Trace
