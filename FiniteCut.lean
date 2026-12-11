module

public import BinaryBridgeDraft

@[expose] public section

namespace PSS.SuffixCut

/-- A legal network has width w and each active gate is within its bounds. -/
def Legal (w : Nat) (gs : List Nat) : Prop :=
  ∀ g ∈ gs, g + 1 < w

/-- Restrict a cut to vertices in the finite time-expanded network. -/
def restrictCut (w T : Nat) (C : Cut) : Cut :=
  C.filter (fun x => decide (x.1 ≤ T ∧ x.2 < w))

theorem mem_restrictCut (w T : Nat) (C : Cut) (x : Nat × Nat) :
    x ∈ restrictCut w T C ↔ x ∈ C ∧ x.1 ≤ T ∧ x.2 < w := by
  simp [restrictCut]

theorem reach_wire_lt (h w : Nat) (C : Cut) (gs : List Nat) (i : Nat)
    (hh : h ≤ w) (hg : Legal w gs) (hr : Reach h C gs i) : i < w := by
  induction gs generalizing i with
  | nil =>
    exact Nat.lt_of_lt_of_le hr.1 hh
  | cons g gs ih =>
    obtain ⟨_, p, hp, ha⟩ := hr
    have ht : Legal w gs := fun x hx => hg x (List.mem_cons_of_mem g hx)
    have hpw := ih p ht hp
    have hgw := hg g (by simp)
    unfold Allowed at ha
    rcases ha with he | ⟨he1,he2⟩ | ⟨he1,he2⟩ <;> omega

/-- Restricting a cut does not create new reachable vertices at legal layers. -/
theorem reach_restrictCut (h w T : Nat) (C : Cut) (gs : List Nat) (i : Nat)
    (hh : h ≤ w) (hg : Legal w gs) (ht : gs.length ≤ T)
    (hr : Reach h (restrictCut w T C) gs i) : Reach h C gs i := by
  induction gs generalizing i with
  | nil =>
    change i < h ∧ (0,i) ∉ restrictCut w T C at hr
    exact ⟨hr.1, fun hm => hr.2 ((mem_restrictCut w T C (0,i)).mpr
      ⟨hm, Nat.zero_le T, Nat.lt_of_lt_of_le hr.1 hh⟩)⟩
  | cons g gs ih =>
    have hiw := reach_wire_lt h w (restrictCut w T C) (g::gs) i hh hg hr
    obtain ⟨hn,p,hp,ha⟩ := hr
    have htail : Legal w gs := fun x hx => hg x (List.mem_cons_of_mem g hx)
    have htime : gs.length + 1 ≤ T := ht
    have htime' : gs.length ≤ T := by omega
    exact ⟨fun hm => hn ((mem_restrictCut w T C (gs.length+1,i)).mpr
      ⟨hm,htime,hiw⟩), p, ih p htail htime' hp, ha⟩

/-- For actual binary sorting failure, a separator exists consisting only of legal vertices. -/
theorem finite_separator (h z : Nat) (gs : List Nat) (j : Nat)
    (hg : Legal (h+z) gs) (hf : suf (run (initial h z) gs) j < h) :
    ∃ C : Cut, C.length < h ∧
      (∀ x ∈ C, x.1 ≤ gs.length ∧ x.2 < h+z) ∧
      (∀ i, j ≤ i → ¬ Reach h C gs i) := by
  obtain ⟨C,hc,hs⟩ := separator_of_binary_failure h z gs j hg hf
  let D := restrictCut (h+z) gs.length C
  refine ⟨D, ?_, ?_, ?_⟩
  · have hle : D.length ≤ C.length := List.length_filter_le _ _
    omega
  · intro x hx
    exact ((mem_restrictCut (h+z) gs.length C x).mp hx).2
  · intro i hi hr
    exact hs i hi (reach_restrictCut h (h+z) gs.length C gs i (by omega) hg (by omega) hr)

#print axioms finite_separator
end PSS.SuffixCut
