module

public import FourCaseCharge

@[expose] public section
namespace PSS.Charging

theorem exists_least (p : Nat → Prop) (he : ∃ n, p n) :
    ∃ m, p m ∧ ∀ t, p t → m ≤ t := by
  obtain ⟨n,hn⟩ := he
  induction n using Nat.strongRecOn with
  | ind n ih =>
    classical
    by_cases h : ∃ t, t < n ∧ p t
    · obtain ⟨t,ht,hp⟩ := h
      exact ih t ht hp
    · refine ⟨n,hn,?_⟩
      intro t ht
      by_cases hlt : t < n
      · exact False.elim (h ⟨t,hlt,ht⟩)
      · omega

theorem exists_first (M : Model) (l : Line) (h : ∃ t, M.P l t) :
    ∃ m, First M l m := exists_least _ h

theorem exists_next (M : Model) (l : Line) (t : Nat)
    (h : ∃ m, M.P l m ∧ t < m) : ∃ m, Next M l t m := by
  obtain ⟨m,hm,hmin⟩ := exists_least (fun m => M.P l m ∧ t < m) h
  exact ⟨m,hm.1,hm.2,fun s hs ht => hmin s ⟨hs,ht⟩⟩

/-- Conditions (a)-(d), with the later crossing condition expressed using
incoming and outgoing blocked-boundary crossings. -/
def Good (M : Model) (u : Nat) : Prop :=
  (∀ m, ¬ M.P (black u) m) ∧
  (∃ m, M.P (grey u) m ∧ ∀ s, M.P (grey u) s → s = m) ∧
  (∀ v t, M.B u v t → ¬ M.initial v ∧
    (∀ s, M.P (black v) s → s ≤ t) ∧
    (∀ x s, M.B x v s → s ≤ t) ∧
    (∀ x s, M.B v x s → s ≤ t) ∧
    (∀ s, ¬ M.P (grey v) s))

/-- Extra semantic obligations from the line arrangement. Not axioms:
the caller must supply proofs of these fields. -/
structure EndpointFacts (M : Model) : Prop where
  greyMarked : ∀ u, M.initial u → ∃ m, M.P (grey u) m
  initialAfter : ∀ u v t, M.initial v → M.B u v t →
    ∃ m, M.P (black v) m ∧ t < m
  noRoleMix : ∀ u v t x s, M.B u v t → ¬ M.B v x s

theorem good_or_charge (M : Model) (F : EndpointFacts M) (u : Nat)
    (hi : M.initial u) : Good M u ∨ ∃ p, Charge M (black u) p := by
  classical
  by_cases ha : ∃ m, M.P (black u) m
  · obtain ⟨m,hm⟩ := exists_first M _ ha
    exact Or.inr ⟨(black u,m), BlackCharge.self hi hm⟩
  · have hnone : ∀ m, ¬ M.P (black u) m := fun m hm => ha ⟨m,hm⟩
    obtain ⟨m,hm⟩ := exists_first M _ (F.greyMarked u hi)
    by_cases hb : ∃ s, M.P (grey u) s ∧ m < s
    · obtain ⟨s,hs,hms⟩ := hb
      exact Or.inr ⟨(grey u,s),GreyCharge.second hi hs ⟨m,hm.1,hms⟩⟩
    · have hone : ∀ s, M.P (grey u) s → s = m := by
        intro s hs
        have := hm.2 s hs
        have hle : s ≤ m := by
          by_cases hh : m < s
          · exact False.elim (hb ⟨s,hs,hh⟩)
          · omega
        omega
      by_cases hc : ∃ v t, M.B u v t ∧ ∃ s, M.P (black v) s ∧ t < s
      · obtain ⟨v,t,hcross,hmark⟩ := hc
        obtain ⟨s,hs⟩ := exists_next M _ t hmark
        exact Or.inr ⟨(black v,s),BlackCharge.after hcross hs⟩
      · have hafter : ∀ v t, M.B u v t → ∀ s, M.P (black v) s → s ≤ t := by
          intro v t hcross s hs
          by_cases hh : t < s
          · exact False.elim (hc ⟨v,t,hcross,s,hs,hh⟩)
          · omega
        have hext : ∀ v t, M.B u v t → ¬ M.initial v := by
          intro v t hcross hv
          obtain ⟨s,hs,ht⟩ := F.initialAfter u v t hv hcross
          have := hafter v t hcross s hs
          omega
        by_cases hd : ∃ v t, M.B u v t ∧ ∃ s, M.P (grey v) s
        · obtain ⟨v,t,hcross,hmark⟩ := hd
          obtain ⟨s,hs⟩ := exists_first M _ hmark
          exact Or.inr ⟨(grey v,s),GreyCharge.external (hext v t hcross) hcross
            (hafter v t hcross) hs⟩
        · apply Or.inl
          refine ⟨hnone,⟨m,hm.1,hone⟩,?_⟩
          intro v t hcross
          refine ⟨hext v t hcross,hafter v t hcross,?_,?_,?_⟩
          · intro x s hx
            by_cases hh : t < s
            · obtain ⟨r,hr,htr,hrs⟩ := M.between hcross hx hh
              have := hafter v t hcross r hr
              omega
            · omega
          · intro x s hx
            exact False.elim (F.noRoleMix u v t x s hcross hx)
          · intro s hs
            exact hd ⟨v,t,hcross,s,hs⟩

theorem rejected_charge (M : Model) (F : EndpointFacts M) (u : Nat)
    (hi : M.initial u) (hn : ¬ Good M u) :
    ∃ p, Charge M (black u) p :=
  (good_or_charge M F u hi).resolve_left hn

theorem grey_charge (M : Model) (F : EndpointFacts M) (u : Nat)
    (hi : M.initial u) : ∃ p, Charge M (grey u) p := by
  obtain ⟨m,hm⟩ := exists_first M _ (F.greyMarked u hi)
  exact ⟨(grey u,m),GreyCharge.self hi hm⟩

#print axioms exists_least
#print axioms exists_first
#print axioms exists_next
#print axioms good_or_charge
#print axioms rejected_charge
#print axioms grey_charge
end PSS.Charging
