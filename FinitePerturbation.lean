module

public import VertexSplit

@[expose] public section
namespace PSS.Perturb
open PSS.Dual PSS.Split PSS.Arrangement PSS.FrontierReach

noncomputable def rootChoice (ab : Int × Int) : Nat := by
  classical
  exact if h : ∃ t : Nat, ab.1 * (t : Int) + ab.2 = 0
    then Classical.choose h else 0

theorem affine_root_unique (a b : Int) (t s : Nat) (ha : a ≠ 0)
    (ht : a*(t : Int)+b=0) (hs : a*(s : Int)+b=0) : t=s := by
  have he : a*((t : Int)-(s : Int))=0 := by rw [Int.mul_sub]; omega
  rcases Int.mul_eq_zero.mp he with h | h
  · exact False.elim (ha h)
  · omega

theorem choose_grid (cs : List (Int × Int))
    (hn : ∀ ab ∈ cs, ab.1 ≠ 0 ∨ ab.2 ≠ 0) :
    ∃ t : Nat, t ≤ cs.length ∧ ∀ ab ∈ cs, ab.1*(t : Int)+ab.2 ≠ 0 := by
  classical
  let roots := cs.map rootChoice
  have hex : ∃ t ∈ List.range (cs.length+1), t ∉ roots := by
    by_cases hh : ∃ t ∈ List.range (cs.length+1), t ∉ roots
    · exact hh
    · have hsub : ∀ t ∈ List.range (cs.length+1), t ∈ roots := by
        intro t ht
        by_cases hm : t ∈ roots
        · exact hm
        · exact False.elim (hh ⟨t,ht,hm⟩)
      have h := nodup_subset_length _ _ (List.nodup_range) hsub
      simp [roots] at h
      omega
  obtain ⟨t,ht,hnot⟩ := hex
  refine ⟨t,by have := List.mem_range.mp ht; omega,?_⟩
  intro ab hab hzero
  have ha : ab.1 ≠ 0 := by
    intro h
    have hb := (hn ab hab).resolve_left (fun hn => hn h)
    simp [h] at hzero
    exact hb hzero
  have ex : ∃ t : Nat, ab.1*(t : Int)+ab.2=0 := ⟨t,hzero⟩
  have hroot : rootChoice ab = t := by
    unfold rootChoice
    rw [dif_pos ex]
    exact affine_root_unique _ _ _ _ ha (Classical.choose_spec ex) hzero
  exact hnot (List.mem_map.mpr ⟨ab,hab,hroot⟩)

def increment (x : Nat → Int) (i : Nat) (t : Int) : Nat → Int :=
  fun j => x j + if j=i then t else 0

structure AffineConstraint where
  eval : (Nat → Int) → Int
  coeff : Nat → Int
  law : ∀ x i t, eval (increment x i t) = eval x + coeff i*t
  nonzero : ∃ i, coeff i ≠ 0

def gridBudget : Nat → Nat
  | 0 => 0
  | n+1 => gridBudget n + (n+1)

theorem avoid_affine_constraints (cs : List AffineConstraint) :
    ∃ x : Nat → Int, (∀ i, 0 ≤ x i ∧ x i ≤ (gridBudget cs.length : Int)) ∧
      (∀ c ∈ cs, c.eval x ≠ 0) := by
  induction cs with
  | nil => exact ⟨fun _ => 0,by simp [gridBudget],by simp⟩
  | cons c cs ih =>
    obtain ⟨x,hx,hcs⟩ := ih
    obtain ⟨i,hi⟩ := c.nonzero
    let vals := (c::cs).map (fun d => (d.coeff i,d.eval x))
    have hvals : ∀ ab ∈ vals, ab.1 ≠ 0 ∨ ab.2 ≠ 0 := by
      intro ab hab
      obtain ⟨d,hd,rfl⟩ := List.mem_map.mp hab
      rcases List.mem_cons.mp hd with h | h
      · subst d; exact Or.inl hi
      · exact Or.inr (hcs d h)
    obtain ⟨t,ht,ha⟩ := choose_grid vals hvals
    have ht' : t ≤ cs.length+1 := by simpa [vals] using ht
    refine ⟨increment x i t,?_,?_⟩
    · intro j
      have hj := hx j
      unfold increment
      simp only [List.length_cons,gridBudget,Int.natCast_add,Int.natCast_succ]
      split <;> omega
    · intro d hd
      rw [d.law]
      have hh := ha (d.coeff i,d.eval x) (List.mem_map.mpr ⟨d,hd,rfl⟩)
      simpa [Int.add_comm] using hh

#print axioms affine_root_unique
#print axioms choose_grid
#print axioms avoid_affine_constraints
end PSS.Perturb
