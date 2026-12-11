module

public import LinePosition

@[expose] public section
namespace PSS.Charging
abbrev Line := Bool × Nat -- false black, true grey
abbrev Mark := Line × Nat
def black (u : Nat) : Line := (false,u)
def grey (u : Nat) : Line := (true,u)
structure Model where
  initial : Nat → Prop
  P : Line → Nat → Prop
  B : Nat → Nat → Nat → Prop -- downward black, upward black, time
  uniqueDrop : ∀ {u x v t}, B u v t → B x v t → u = x
  between : ∀ {u x v t s}, B u v t → B x v s → t < s →
    ∃ m, P (black v) m ∧ t < m ∧ m < s
  initialBefore : ∀ {u v t}, initial v → B u v t →
    ∃ m, P (black v) m ∧ m < t

def First (M : Model) (l : Line) (m : Nat) : Prop :=
  M.P l m ∧ ∀ t, M.P l t → m ≤ t

def Next (M : Model) (l : Line) (t m : Nat) : Prop :=
  M.P l m ∧ t < m ∧ ∀ s, M.P l s → t < s → m ≤ s

inductive BlackCharge (M : Model) : Line → Nat → Nat → Prop
  | self {v m} : M.initial v → First M (black v) m →
      BlackCharge M (black v) v m
  | after {u v t m} : M.B u v t → Next M (black v) t m →
      BlackCharge M (black u) v m

inductive GreyCharge (M : Model) : Line → Nat → Nat → Prop
  | self {v m} : M.initial v → First M (grey v) m →
      GreyCharge M (grey v) v m
  | second {v m} : M.initial v → M.P (grey v) m →
      (∃ s, M.P (grey v) s ∧ s < m) →
      GreyCharge M (black v) v m
  | external {u v t m} : ¬ M.initial v → M.B u v t →
      (∀ s, M.P (black v) s → s ≤ t) →
      First M (grey v) m → GreyCharge M (black u) v m

theorem blackCharge_injective (M : Model) {a b v m}
    (ha : BlackCharge M a v m) (hb : BlackCharge M b v m) : a = b := by
  cases ha with
  | self hv hf =>
    cases hb with
    | self => rfl
    | after hc hn =>
      obtain ⟨s,hs,hst⟩ := M.initialBefore hv hc
      have := hf.2 s hs
      have := hn.2.1
      omega
  | after hc hn =>
    cases hb with
    | self hv hf =>
      obtain ⟨s,hs,hst⟩ := M.initialBefore hv hc
      have := hf.2 s hs
      have := hn.2.1
      omega
    | after hd hj =>
      rename_i u t x s
      by_cases he : t = s
      · subst s
        exact congrArg black (M.uniqueDrop hc hd)
      · rcases Nat.lt_or_gt_of_ne he with ht | ht
        · obtain ⟨r,hr,htr,hrs⟩ := M.between hc hd ht
          have := hn.2.2 r hr htr
          have := hj.2.1
          omega
        · obtain ⟨r,hr,htr,hrs⟩ := M.between hd hc ht
          have := hj.2.2 r hr htr
          have := hn.2.1
          omega

theorem greyCharge_injective (M : Model) {a b v m}
    (ha : GreyCharge M a v m) (hb : GreyCharge M b v m) : a = b := by
  cases ha with
  | self hv hf =>
    cases hb with
    | self => rfl
    | second _ _ hs =>
      obtain ⟨s,hs,hsm⟩ := hs
      have := hf.2 s hs
      omega
    | external hn => exact False.elim (hn hv)
  | second hv hp hs =>
    cases hb with
    | self _ hf =>
      obtain ⟨s,hs,hsm⟩ := hs
      have := hf.2 s hs
      omega
    | second => rfl
    | external hn => exact False.elim (hn hv)
  | external hv hc hn hf =>
    cases hb with
    | self hi => exact False.elim (hv hi)
    | second hi => exact False.elim (hv hi)
    | external hnot hd hj hfirst =>
      rename_i u t x s
      by_cases he : t = s
      · subst s
        exact congrArg black (M.uniqueDrop hc hd)
      · rcases Nat.lt_or_gt_of_ne he with ht | ht
        · obtain ⟨r,hr,htr,hrs⟩ := M.between hc hd ht
          have := hn r hr
          omega
        · obtain ⟨r,hr,htr,hrs⟩ := M.between hd hc ht
          have := hj r hr
          omega

def Charge (M : Model) (a : Line) (p : Mark) : Prop :=
  if p.1.1 then GreyCharge M a p.1.2 p.2
  else BlackCharge M a p.1.2 p.2

theorem charge_injective (M : Model) {a b p}
    (ha : Charge M a p) (hb : Charge M b p) : a = b := by
  rcases p with ⟨⟨c,v⟩,m⟩
  cases c
  · exact blackCharge_injective M ha hb
  · exact greyCharge_injective M ha hb

theorem charge_valid (M : Model) {a p} (ha : Charge M a p) :
    M.P p.1 p.2 := by
  rcases p with ⟨⟨c,v⟩,m⟩
  cases c
  · change BlackCharge M a v m at ha
    cases ha with
    | self _ hf => exact hf.1
    | after _ hn => exact hn.1
  · change GreyCharge M a v m at ha
    cases ha with
    | self _ hf => exact hf.1
    | second _ hp _ => exact hp
    | external _ _ _ hf => exact hf.1

#print axioms blackCharge_injective
#print axioms greyCharge_injective
#print axioms charge_injective
#print axioms charge_valid
end PSS.Charging
