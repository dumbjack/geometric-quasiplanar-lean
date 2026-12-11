module

public import TraceCount

@[expose] public section
namespace PSS.Trace
open PSS.Charging

/-- First blocked exit of a black line, chronologically. -/
def FirstBlocked (A : Trace) (u v t : Nat) : Prop :=
  B A u v t ∧ ∀ x s, B A u x s → t ≤ s

theorem first_blocked_exists (A : Trace) (R : RoleSeparated A) {u}
    (hi : A.initial u) (hg : Good (model A R) u) :
    ∃ v t, FirstBlocked A u v t := by
  obtain ⟨t,_,ht,ha,hb⟩ := interval_exit (Above A (black u)) 0 A.T
    (A.initial_above u hi).1 (Nat.not_lt.mpr (A.initial_below u hi).1) (by omega)
  have hex : ∃ s, ∃ v, B A u v s := by
    rcases exit_kind A _ _ ht ⟨ha,hb⟩ with hp | ⟨x,v,he,hc⟩
    · exact False.elim (hg.1 t hp)
    · have heq : u = x := congrArg Prod.snd he
      subst x
      exact ⟨t,v,hc⟩
  obtain ⟨s,⟨v,hv⟩,hmin⟩ := exists_least (fun s => ∃ v, B A u v s) hex
  exact ⟨v,s,hv,fun x j hj => hmin j ⟨x,hj⟩⟩

theorem first_above (A : Trace) (R : RoleSeparated A) {u v t s}
    (hi : A.initial u) (hg : Good (model A R) u)
    (hf : FirstBlocked A u v t) (hs : s ≤ t) : Above A (black u) s := by
  classical
  apply Classical.byContradiction
  intro h
  obtain ⟨m,_,hm,ha,hb⟩ := interval_exit (Above A (black u)) 0 s
    (A.initial_above u hi).1 h (by omega)
  rcases exit_kind A _ _ (by have := hf.1.1; omega) ⟨ha,hb⟩ with hp | ⟨x,y,he,hc⟩
  · exact hg.1 m hp
  · have heq : u = x := congrArg Prod.snd he
    subst x
    have := hf.2 y m hc
    omega

theorem receiver_stays_above (A : Trace) (R : RoleSeparated A) {u v t s}
    (hg : Good (model A R) u) (hb : B A u v t) (hs : t < s) (hT : s ≤ A.T) :
    Above A (black v) s := by
  classical
  apply Classical.byContradiction
  intro h
  obtain ⟨m,hm1,hm2,ha,hb'⟩ := interval_exit (Above A (black v)) (t+1) s
    hb.2.2.2.2 h (by omega)
  have hp := entry_line_mark_on_exit A R hb (by omega) ⟨ha,hb'⟩
  have hn := (hg.2.2 v t hb).2.1 m hp
  omega

/-- A grey line has no blocked exit. If it has no marks, it cannot
start above and later end below. -/
theorem grey_no_mark_backward (A : Trace) (v a b : Nat)
    (hn : ∀ m, ¬ P A (grey v) m) (hab : a ≤ b) (hbT : b ≤ A.T)
    (hb : ¬ Above A (grey v) b) :
    ¬ Above A (grey v) a := by
  intro ha
  obtain ⟨m,_,hm,h1,h2⟩ := interval_exit (Above A (grey v)) a b ha hb hab
  rcases exit_kind A _ _ (by omega) ⟨h1,h2⟩ with hp | ⟨x,y,h,_⟩
  · exact hn m hp
  · have hh := congrArg Prod.fst h
    simp [grey,black] at hh

theorem grey_has_exit (A : Trace) (v a b : Nat)
    (hab : a ≤ b) (hbT : b ≤ A.T) (ha : Above A (grey v) a)
    (hb : ¬ Above A (grey v) b) :
    ∃ m, a ≤ m ∧ m < b ∧ P A (grey v) m := by
  obtain ⟨m,h1,h2,h3,h4⟩ := interval_exit (Above A (grey v)) a b ha hb hab
  rcases exit_kind A _ _ (by omega) ⟨h3,h4⟩ with hp | ⟨x,y,h,_⟩
  · exact ⟨m,h1,h2,hp⟩
  · have hh := congrArg Prod.fst h
    simp [grey,black] at hh

theorem grey_once_stays_below (A : Trace) (R : RoleSeparated A) {u a b}
    (hi : A.initial u) (hg : Good (model A R) u)
    (ha : ¬ Above A (grey u) a) (hab : a ≤ b) (hbT : b ≤ A.T) :
    ¬ Above A (grey u) b := by
  intro hb
  obtain ⟨m,_,hm,hp⟩ := grey_has_exit A u 0 a (by omega) (by omega)
    (A.initial_above u hi).2 ha
  obtain ⟨n,hn,_,hq⟩ := grey_has_exit A u b A.T hbT (by omega) hb
    (Nat.not_lt.mpr (A.initial_below u hi).2)
  obtain ⟨j,_,hj⟩ := hg.2.1
  have h1 := hj m hp
  have h2 := hj n hq
  omega

/-- Close parallel partners must have the same side at other blocked
crossings. The downward black's grey partner is below after its own
crossing; the upward black's grey partner is below before it.
These are explicit remaining geometric obligations. -/
structure Partners (A : Trace) : Prop where
  ownDown : ∀ {u v t}, B A u v t → ¬ Above A (grey u) (t+1)
  ownUp : ∀ {u v t}, B A u v t → ¬ Above A (grey v) t
  other : ∀ {u v t w}, B A u v t → w ≠ u → w ≠ v →
    (Above A (black w) t ↔ Above A (grey w) t)

theorem receivers_distinct (A : Trace) (R : RoleSeparated A) {u v x y t s}
    (hg : Good (model A R) u) (hb : B A u v t) (hc : B A x y s) (ht : t < s) :
    v ≠ y := by
  intro he
  subst y
  have h := (hg.2.2 v t hb).2.2.1 x s hc
  omega

theorem opposite_roles_distinct (A : Trace) (R : RoleSeparated A) {u v x y t s}
    (hb : B A u v t) (hc : B A x y s) : v ≠ x ∧ u ≠ y := by
  constructor
  · intro he
    subst x
    exact R u v t y s hb hc
  · intro he
    subst y
    exact R x u s v t hc hb

/-- Four side relations in the proof of Lemma 4.7.
They are derived, not assumed; partner geometry is the remaining input. -/
theorem four_sides (A : Trace) (R : RoleSeparated A) (G : Partners A)
    {u v x y t s} (hiu : A.initial u) (hix : A.initial x)
    (hgu : Good (model A R) u) (hgx : Good (model A R) x)
    (hfu : FirstBlocked A u v t) (hfx : FirstBlocked A x y s)
    (hne : u ≠ x) (ht : t < s) :
    Above A (black x) t ∧ ¬ Above A (black y) t ∧
    ¬ Above A (black u) s ∧ Above A (black v) s := by
  have hb := hfu.1
  have hc := hfx.1
  have hroles := opposite_roles_distinct A R hb hc
  have hrecv := receivers_distinct A R hgu hb hc ht
  have hsT : s ≤ A.T := by have := hc.1; omega
  refine ⟨first_above A R hix hgx hfx (by omega),?_,?_,receiver_stays_above A R hgu hb ht hsT⟩
  · intro hy
    have hp := (G.other hb (Ne.symm hroles.2) (Ne.symm hrecv)).mp hy
    have hn := (hgx.2.2 y s hc).2.2.2.2
    exact grey_no_mark_backward A y t s hn (by omega) hsT (G.ownUp hc) hp
  · intro hu
    have hp := (G.other hc hne hroles.2).mp hu
    exact grey_once_stays_below A R hiu hgu (G.ownDown hb) (by omega) hsT hp

theorem first_times_distinct (A : Trace) {u v x y t s}
    (hb : B A u v t) (hc : B A x y s) (hne : u ≠ x) :
    t ≠ s := by
  intro he
  subst s
  have h1 := A.boundary_exit t (black u) hb.1 hb.2.1 hb.2.2.1.1
    (Nat.le_of_not_gt hb.2.2.1.2)
  have h2 := A.boundary_exit t (black x) hc.1 hc.2.1 hc.2.2.1.1
    (Nat.le_of_not_gt hc.2.2.1.2)
  exact hne (congrArg Prod.snd (A.rank_inj t (by omega : A.rank (black u) t = A.rank (black x) t)))

#print axioms first_blocked_exists
#print axioms first_above
#print axioms receiver_stays_above
#print axioms grey_no_mark_backward
#print axioms grey_has_exit
#print axioms grey_once_stays_below
#print axioms receivers_distinct
#print axioms opposite_roles_distinct
#print axioms four_sides
#print axioms first_times_distinct
end PSS.Trace
