module

public import PairHeight
public import TraceCount

@[expose] public section
namespace PSS.Paper
open PSS.SuffixCut PSS.FrontierReach PSS.Charging PSS.Trace

def lineIndex (l : Line) : Nat := 2*l.2 + if l.1 then 1 else 0

def atEvent (es : List (Option ProcessEvent)) (t : Nat) : Option ProcessEvent :=
  (es.drop (es.length-(t+1))).headD none

theorem strip_step (es : List (Option ProcessEvent)) (t : Nat) (ht : t < es.length) :
    stripEvents es (t+1) = networkEvents (atEvent es t :: es.drop (es.length-t)) := by
  have hd := List.drop_eq_getElem_cons (l := es) (i := es.length-(t+1)) (by omega)
  have ha : es.length-(t+1)+1 = es.length-t := by omega
  rw [ha] at hd
  unfold stripEvents at *
  unfold atEvent
  rw [hd]
  rfl

theorem m_step (h : Nat) (es : List (Option ProcessEvent)) (t : Nat) (ht : t < es.length) :
    m h es (t+1) = frontier (snapshot h (networkEvents (atEvent es t :: es.drop (es.length-t)))).wires := by
  unfold m
  rw [strip_step es t ht]

theorem m_none (h : Nat) (es : List (Option ProcessEvent)) (t : Nat) (ht : t < es.length)
    (he : atEvent es t = none) : m h es (t+1) = m h es t := by
  rw [m_step h es t ht, he]
  rfl

theorem m_blocked (h : Nat) (es : List (Option ProcessEvent)) (t g : Nat) (ht : t < es.length)
    (he : atEvent es t = some (.blocked g)) : m h es (t+1) = m h es t := by
  rw [m_step h es t ht, he]
  rfl

theorem m_functional (h : Nat) (es : List (Option ProcessEvent)) (t g : Nat) (ht : t < es.length)
    (he : atEvent es t = some (.functional g)) :
    m h es (t+1) = frontier (gateUpdate g (snapshot h (stripEvents es t)).wires) := by
  rw [m_step h es t ht, he]
  rfl

/-- The sweep interface: rank changes are literal adjacent transpositions.
Blocked crossings are oriented from the source class to its complement.
Outside gates do not touch the interior boundary of the middle network. -/
structure Arrangement (n k : Nat) (es : List (Option ProcessEvent)) where
  rank : Line → Nat → Nat
  source : Nat → Prop
  injective : ∀ t {a b}, rank a t = rank b t → a = b
  left : ∀ l, l.2 < 2*n → rank l 0 = lineIndex l
  right : ∀ l, l.2 < 2*n → rank l es.length = rightRank (2*n) (lineIndex l)
  outer : ∀ t, t < es.length → atEvent es t = none →
    ∃ g, (g < k ∨ 4*n-k-1 ≤ g) ∧
      ∀ l, rank l (t+1) = swapPosition g (rank l t)
  functional : ∀ t g, t < es.length → atEvent es t = some (.functional g) →
    ∀ l, rank l (t+1) = swapPosition (k+g) (rank l t)
  blocked : ∀ t g, t < es.length → atEvent es t = some (.blocked g) →
    ∀ l, rank l (t+1) = swapPosition (k+g) (rank l t)
  blocked_pair : ∀ t g, t < es.length → atEvent es t = some (.blocked g) →
    ∃ u v, u < 2*n ∧ v < 2*n ∧ source u ∧ ¬ source v ∧ rank (black u) t = k+g ∧ rank (black v) t = k+g+1
  cut : ∀ t i, t < es.length → atEvent es t = some (.cut i) →
    ∀ l, rank l (t+1) = rank l t

theorem functional_no_exit (g k i : Nat) (R : List Nat)
    (hi : i < k+frontier R) :
    swapPosition (k+g) i < k+frontier (gateUpdate g R) := by
  have hm := frontier_gate_ge g R
  by_cases h : i = k+g
  · subst i
    simp [swapPosition]
    have hh := functional_preserves_above g g R (by omega)
    simp [swapPosition] at hh
    omega
  · by_cases h' : i = k+g+1
    · rw [h']
      simp [swapPosition]
      omega
    · simp [swapPosition,h,h']
      omega

theorem blocked_entry (g i m : Nat) (he : g+1=m)
    (h1 : m ≤ i) (h2 : swapPosition g i < m) : i = g+1 := by
  by_cases h : i=g
  · omega
  · by_cases h' : i=g+1
    · exact h'
    · simp [swapPosition,h,h'] at h2
      omega

def initialPair (k h u : Nat) : Prop := u < (k+h)/2

theorem index_selected (n k h u : Nat) (hw : k+h ≤ 4*n)
    (hu : initialPair k h u) (c : Bool) :
    (c,u).2 < 2*n ∧ lineIndex (c,u) < 4*n ∧ selected k h (lineIndex (c,u)) := by
  unfold initialPair at hu
  cases c <;> simp [lineIndex,selected] <;> omega

def toTrace (n k h : Nat) (es : List (Option ProcessEvent)) (A : Arrangement n k es)
    (hh : h ≤ 4*n-2*k) (hc : cutCount (networkEvents es) < h)
    (hn : ∀ i, 4*n-2*k-h ≤ i → ¬ ReachProcess h (networkEvents es) i) : Trace where
  T := es.length
  rank := A.rank
  front := fun t => k+m h es t
  initial := initialPair k h
  isCut := fun t => ∃ i, t < es.length ∧ atEvent es t = some (.cut i)
  blocked := fun t => ∃ g, t < es.length ∧ atEvent es t = some (.blocked g)
  rank_inj := A.injective
  cut_disjoint := by
    rintro t ⟨i,_,hi⟩ ⟨g,_,hg⟩
    rw [hi] at hg
    cases hg
  cut_stationary := by
    rintro t l ⟨i,ht,he⟩
    exact A.cut t i ht he l
  boundary_exit := by
    rintro t l ht ⟨g,_,he⟩ ha hb
    rw [m_blocked h es t g ht he,A.blocked t g ht he l] at hb
    obtain ⟨hp,hf⟩ := (blocked_above_to_below_iff (k+g) (A.rank l t) _).mp ⟨ha,hb⟩
    omega
  exit_kind := by
    intro t l ht ha hb
    have hmt := (lemma44 n k h es hh hc hn).2.2 t (by omega)
    cases he : atEvent es t with
    | none =>
      obtain ⟨g,hg,hr⟩ := A.outer t ht he
      rw [m_none h es t ht he,hr l] at hb
      obtain ⟨_,hg'⟩ := (blocked_above_to_below_iff g (A.rank l t) _).mp ⟨ha,hb⟩
      omega
    | some e =>
      cases e with
      | functional g =>
        rw [m_functional h es t g ht he,A.functional t g ht he l] at hb
        exact False.elim (Nat.not_lt_of_ge hb (functional_no_exit g k (A.rank l t) _ ha))
      | blocked g =>
        rw [m_blocked h es t g ht he,A.blocked t g ht he l] at hb
        obtain ⟨hl,hf⟩ := (blocked_above_to_below_iff (k+g) (A.rank l t) _).mp ⟨ha,hb⟩
        obtain ⟨u,v,_,_,_,_,hu,hv⟩ := A.blocked_pair t g ht he
        refine Or.inr ⟨u,v,A.injective t (hl.trans hu.symm),⟨g,ht,rfl⟩,?_,?_⟩
        · omega
        · rw [m_blocked h es t g ht he,A.blocked t g ht he (black v),hv,hf]
          simp [swapPosition]
      | cut i => exact Or.inl ⟨i,ht,rfl⟩
  initial_above := by
    intro u hu
    have hw : k+h ≤ 4*n := by omega
    have hb := index_selected n k h u hw hu false
    have hg := index_selected n k h u hw hu true
    constructor
    · rw [A.left (black u) hb.1]
      exact (lemma45 n k h es hh hc hn _ hb.2.1 hb.2.2).1
    · rw [A.left (grey u) hg.1]
      exact (lemma45 n k h es hh hc hn _ hg.2.1 hg.2.2).1
  initial_below := by
    intro u hu
    have hw : k+h ≤ 4*n := by omega
    have hb := index_selected n k h u hw hu false
    have hg := index_selected n k h u hw hu true
    constructor
    · rw [A.right (black u) hb.1]
      exact (lemma45 n k h es hh hc hn _ hb.2.1 hb.2.2).2
    · rw [A.right (grey u) hg.1]
      exact (lemma45 n k h es hh hc hn _ hg.2.1 hg.2.2).2



theorem trace_blocked_roles (n k h : Nat) (es : List (Option ProcessEvent)) (A : Arrangement n k es)
    (hh : h ≤ 4*n-2*k) (hc : cutCount (networkEvents es) < h)
    (hn : ∀ i, 4*n-2*k-h ≤ i → ¬ ReachProcess h (networkEvents es) i)
    {u v t : Nat} (hb : B (toTrace n k h es A hh hc hn) u v t) :
    u < 2*n ∧ v < 2*n ∧ A.source u ∧ ¬ A.source v := by
  rcases hb with ⟨ht,⟨g,_,he⟩,⟨ha,hb⟩,⟨hd,hf⟩⟩
  change t < es.length at ht
  change atEvent es t = some (.blocked g) at he
  change A.rank (black u) t < k+m h es t at ha
  change ¬ A.rank (black u) (t+1) < k+m h es (t+1) at hb
  change ¬ A.rank (black v) t < k+m h es t at hd
  change A.rank (black v) (t+1) < k+m h es (t+1) at hf
  rw [m_blocked h es t g ht he,A.blocked t g ht he (black u)] at hb
  rw [m_blocked h es t g ht he,A.blocked t g ht he (black v)] at hf
  obtain ⟨hu,hfront⟩ := (blocked_above_to_below_iff (k+g) (A.rank (black u) t) _).mp
    ⟨ha,Nat.le_of_not_gt hb⟩
  have hv := blocked_entry (k+g) (A.rank (black v) t) _ hfront.symm (Nat.le_of_not_gt hd) hf
  obtain ⟨a,b,ha0,hb0,ha,hb,hra,hrb⟩ := A.blocked_pair t g ht he
  have h1 : u = a := congrArg Prod.snd (A.injective t (hu.trans hra.symm))
  have h2 : v = b := congrArg Prod.snd (A.injective t (hv.trans hrb.symm))
  simpa [h1,h2] using And.intro ha0 (And.intro hb0 (And.intro ha hb))

theorem trace_role_separated (n k h : Nat) (es : List (Option ProcessEvent)) (A : Arrangement n k es)
    (hh : h ≤ 4*n-2*k) (hc : cutCount (networkEvents es) < h)
    (hn : ∀ i, 4*n-2*k-h ≤ i → ¬ ReachProcess h (networkEvents es) i) :
    RoleSeparated (toTrace n k h es A hh hc hn) := by
  intro u v t x s hb hs
  exact (trace_blocked_roles n k h es A hh hc hn hb).2.2.2
    (trace_blocked_roles n k h es A hh hc hn hs).2.2.1

def fullTokens (h : Nat) (es : List (Option ProcessEvent)) : List (Nat × Nat) :=
  ((List.range es.length).map (fun t =>
    (List.range (m h es t - m h es (t+1))).map (fun j => (t,j)))).flatten

theorem flatten_length_sum {α : Type} (xs : List (List α)) :
    xs.flatten.length = (xs.map List.length).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [ih]

theorem fullTokens_length (h : Nat) (es : List (Option ProcessEvent)) :
    (fullTokens h es).length = jumpSum h es := by
  unfold fullTokens
  rw [flatten_length_sum, List.map_map, jumpSum_indexed]
  simp [Function.comp_def]

theorem fullTokens_mem (h : Nat) (es : List (Option ProcessEvent)) (t j : Nat)
    (ht : t < es.length) (hj : j < m h es t - m h es (t+1)) :
    (t,j) ∈ fullTokens h es := by
  unfold fullTokens
  apply List.mem_flatten.mpr
  refine ⟨_, List.mem_map.mpr ⟨t,List.mem_range.mpr ht,rfl⟩,?_⟩
  exact List.mem_map.mpr ⟨j,List.mem_range.mpr hj,rfl⟩

theorem trace_token_mem (n k h : Nat) (es : List (Option ProcessEvent)) (A : Arrangement n k es)
    (hh : h ≤ 4*n-2*k) (hc : cutCount (networkEvents es) < h)
    (hn : ∀ i, 4*n-2*k-h ≤ i → ¬ ReachProcess h (networkEvents es) i)
    (p : Mark) (hp : P (toTrace n k h es A hh hc hn) p.1 p.2) :
    token (toTrace n k h es A hh hc hn) p ∈ fullTokens h es := by
  have hb := (mark_band (toTrace n k h es A hh hc hn) hp).2
  change A.rank p.1 p.2 - (k+m h es (p.2+1)) <
    (k+m h es p.2) - (k+m h es (p.2+1)) at hb
  change (p.2, A.rank p.1 p.2 - (k+m h es (p.2+1))) ∈ fullTokens h es
  exact fullTokens_mem h es p.2 _ hp.1 (by omega)

noncomputable def selectedGood (n k h : Nat) (es : List (Option ProcessEvent)) (A : Arrangement n k es)
    (hh : h ≤ 4*n-2*k) (hc : cutCount (networkEvents es) < h)
    (hn : ∀ i, 4*n-2*k-h ≤ i → ¬ ReachProcess h (networkEvents es) i) : List Nat :=
  goodList (model (toTrace n k h es A hh hc hn)
    (trace_role_separated n k h es A hh hc hn)) (List.range ((k+h)/2))

/-- Lemma 4.6 in the actual finite sweep model, with no mark pool,
exit dichotomy, role-separation, or initial-mark assumptions. -/
theorem lemma46 (n k h : Nat) (es : List (Option ProcessEvent)) (A : Arrangement n k es)
    (hh : h ≤ 4*n-2*k) (hc : cutCount (networkEvents es) < h)
    (hn : ∀ i, 4*n-2*k-h ≤ i → ¬ ReachProcess h (networkEvents es) i) :
    k ≤ (selectedGood n k h es A hh hc hn).length ∧
    (selectedGood n k h es A hh hc hn).Nodup ∧
    ∀ u ∈ selectedGood n k h es A hh hc hn,
      u < (k+h)/2 ∧ Good (model (toTrace n k h es A hh hc hn)
        (trace_role_separated n k h es A hh hc hn)) u := by
  let T := toTrace n k h es A hh hc hn
  let R := trace_role_separated n k h es A hh hc hn
  let marks := (fullTokens h es).map (decode T)
  have hb : marks.length ≤ h-1 := by
    simp only [marks,List.length_map,fullTokens_length]
    exact (lemma44 n k h es hh hc hn).1
  refine ⟨?_,?_,?_⟩
  · apply good_at_least_k (model T R) (endpointFacts T R) _ marks k h
    · exact List.nodup_range
    · intro u hu
      exact List.mem_range.mp hu
    · intro p hp
      exact List.mem_map.mpr ⟨token T p,trace_token_mem n k h es A hh hc hn p hp,decode_token T p hp⟩
    · simp
    · omega
    · exact hb
  · exact good_nodup (model T R) _ List.nodup_range
  · intro u hu
    have hp := (mem_goodList (model T R) _ u).mp hu
    exact ⟨List.mem_range.mp hp.1,hp.2⟩

/-- Expose the four paper conditions without requiring unfolding of Good. -/
theorem lemma46_explicit (n k h : Nat) (es : List (Option ProcessEvent)) (A : Arrangement n k es)
    (hh : h ≤ 4*n-2*k) (hc : cutCount (networkEvents es) < h)
    (hn : ∀ i, 4*n-2*k-h ≤ i → ¬ ReachProcess h (networkEvents es) i) :
    let T := toTrace n k h es A hh hc hn
    ∃ L : List Nat, L.Nodup ∧ k ≤ L.length ∧
      ∀ u ∈ L, u < (k+h)/2 ∧
        (∀ s, ¬ P T (black u) s) ∧
        (∃ s, P T (grey u) s ∧ ∀ r, P T (grey u) r → r=s) ∧
        (∀ v t, B T u v t → v < 2*n ∧ ¬ initialPair k h v ∧
          (∀ s, P T (black v) s → s ≤ t) ∧
          (∀ x s, B T x v s → s ≤ t) ∧
          (∀ x s, B T v x s → s ≤ t) ∧
          (∀ s, ¬ P T (grey v) s)) := by
  let T := toTrace n k h es A hh hc hn
  obtain ⟨hl,hd,hg⟩ := lemma46 n k h es A hh hc hn
  refine ⟨selectedGood n k h es A hh hc hn,hd,hl,?_⟩
  intro u hu
  obtain ⟨hi,ha,hb,hc'⟩ := hg u hu
  refine ⟨hi,ha,hb,?_⟩
  intro v t ht
  exact ⟨(trace_blocked_roles n k h es A hh hc hn ht).2.1,hc' v t ht⟩

#print axioms strip_step
#print axioms m_step
#print axioms m_none
#print axioms m_blocked
#print axioms m_functional
#print axioms functional_no_exit
#print axioms blocked_entry
#print axioms index_selected
#print axioms toTrace
#print axioms trace_blocked_roles
#print axioms trace_role_separated
#print axioms flatten_length_sum
#print axioms fullTokens_length
#print axioms fullTokens_mem
#print axioms trace_token_mem
#print axioms lemma46
#print axioms lemma46_explicit
end PSS.Paper
