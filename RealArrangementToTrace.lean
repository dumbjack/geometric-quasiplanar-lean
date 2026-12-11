module

public import PairHeight
public import LinePosition
public import TraceSemantics

@[expose] public section

namespace PSS.Arrangement

open PSS.Paper PSS.FrontierReach PSS.SuffixCut PSS.Trace

/-- Every increasing pair of line indices below `N`, in lexicographic order. -/
def allPairs : Nat → List (Nat × Nat)
  | 0 => []
  | n + 1 => allPairs n ++ (List.range n).map (fun i => (i,n))

theorem mem_allPairs (n i j : Nat) :
    (i,j) ∈ allPairs n ↔ j < n ∧ i < j := by
  induction n with
  | zero => simp [allPairs]
  | succ n ih =>
      simp only [allPairs, List.mem_append, ih, List.mem_map, List.mem_range]
      constructor
      · rintro (h | ⟨a,ha,he⟩)
        · exact ⟨by omega, h.2⟩
        · cases he
          exact ⟨by omega, ha⟩
      · rintro ⟨hj, hij⟩
        by_cases hjn : j < n
        · exact Or.inl ⟨hjn, hij⟩
        · have hje : j = n := by omega
          subst j
          exact Or.inr ⟨i, by simpa using hij, by rfl⟩

theorem allPairs_nodup (n : Nat) : (allPairs n).Nodup := by
  induction n with
  | zero => simp [allPairs]
  | succ n ih =>
      simp only [allPairs, List.Nodup, List.pairwise_append, List.pairwise_map]
      refine ⟨ih, ?_, ?_⟩
      · exact List.Pairwise.imp
          (R := fun a b : Nat => a ≠ b)
          (S := fun a b : Nat => (a,n) ≠ (b,n))
          (by intro a b hab he; exact hab (congrArg Prod.fst he))
          List.nodup_range
      · intro a ha b hb he
        obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hb
        have hja := (mem_allPairs n a.1 a.2).mp ha
        have hsec := congrArg Prod.snd he
        have hbound : a.2 < n := hja.1
        simp at hsec
        omega

/-- Pairs of lines belonging to different parallel partner classes. -/
def crossingPairs (p : Nat) : List (Nat × Nat) :=
  (allPairs (2*p)).filter (fun e => decide (e.1 / 2 ≠ e.2 / 2))

theorem crossingPairs_nodup (p : Nat) : (crossingPairs p).Nodup := by
  unfold crossingPairs
  exact List.Pairwise.filter _ (allPairs_nodup (2*p))

theorem mem_crossingPairs (p i j : Nat) :
    (i,j) ∈ crossingPairs p ↔
      j < 2*p ∧ i < j ∧ i/2 < j/2 := by
  rw [crossingPairs, List.mem_filter, mem_allPairs]
  constructor
  · rintro ⟨⟨hj,hij⟩,hneq⟩
    have hdiv : i/2 ≤ j/2 := by
      apply (Nat.le_div_iff_mul_le (by omega)).2
      exact Nat.le_trans (Nat.div_mul_le_self i 2) (by omega)
    have hlt : i/2 < j/2 := by
      have hne : i/2 ≠ j/2 := of_decide_eq_true hneq
      omega
    exact ⟨hj,hij,hlt⟩
  · rintro ⟨hj,hij,hlt⟩
    have hneq : i/2 ≠ j/2 := by omega
    exact ⟨⟨hj,hij⟩, decide_eq_true hneq⟩

/-- A rational abscissa represented without quotient reduction. -/
structure FractionKey where
  num : Int
  den : Int
  den_pos : 0 < den

/-- Cross-multiplication order on fractions with positive denominators. -/
def fractionLe (a b : FractionKey) : Bool :=
  decide (a.num * b.den ≤ b.num * a.den)

theorem fractionLe_trans (a b c : FractionKey)
    (hab : fractionLe a b = true) (hbc : fractionLe b c = true) :
    fractionLe a c = true := by
  simp only [fractionLe, decide_eq_true_eq] at hab hbc ⊢
  have h1 : (a.num * c.den) * b.den ≤ (b.num * a.den) * c.den := by
    have h := Int.mul_le_mul_of_nonneg_right hab (Int.le_of_lt c.den_pos)
    simpa [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm] using h
  have h2 : (b.num * a.den) * c.den ≤ (c.num * a.den) * b.den := by
    have h := Int.mul_le_mul_of_nonneg_left hbc (Int.le_of_lt a.den_pos)
    simpa [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm] using h
  exact Int.le_of_mul_le_mul_right (Int.le_trans h1 h2) b.den_pos

theorem fractionLe_total (a b : FractionKey) :
    (fractionLe a b || fractionLe b a) = true := by
  by_cases h : a.num * b.den ≤ b.num * a.den
  · simp [fractionLe, h]
  · have h' : b.num * a.den ≤ a.num * b.den := by
      rcases Int.le_total (a.num * b.den) (b.num * a.den) with h' | h'
      · exact False.elim (h h')
      · exact h'
    simp [fractionLe, h, h']

/-- A pair denotes an actual crossing exactly when it is increasing,
in range, and belongs to different parallel partner classes. -/
def validCrossingPair (p : Nat) (e : Nat × Nat) : Prop :=
  e.1 < e.2 ∧ e.2 < 2*p ∧ e.1/2 < e.2/2

/-- The x-coordinate of the intersection of two nonparallel lines.
Invalid pairs are assigned the harmless dummy value zero so that the
comparison relation is total on the ambient pair type. -/
noncomputable def crossingKey {p : Nat} (A : PairedLines p) (e : Nat × Nat) : FractionKey := by
  classical
  exact if h : validCrossingPair p e then
    ⟨A.intercept e.1 - A.intercept e.2,
      A.slope (e.2/2) - A.slope (e.1/2),
      by
        have hbound : e.2 < p * 2 := by
          simpa [Nat.mul_comm] using h.2.1
        have hj : e.2/2 < p :=
          (Nat.div_lt_iff_lt_mul (k := 2) (x := e.2) (y := p) (by omega)).2 hbound
        have hs := A.slopes (e.1/2) (e.2/2) h.2.2 hj
        omega⟩
  else ⟨0,1,by omega⟩

noncomputable def crossingLe {p : Nat} (A : PairedLines p) (e f : Nat × Nat) : Bool :=
  fractionLe (crossingKey A e) (crossingKey A f)

theorem crossingLe_trans {p : Nat} (A : PairedLines p)
    (e f g : Nat × Nat) (he : crossingLe A e f = true)
    (hf : crossingLe A f g = true) :
    crossingLe A e g = true :=
  fractionLe_trans _ _ _ he hf

theorem crossingLe_total {p : Nat} (A : PairedLines p) (e f : Nat × Nat) :
    (crossingLe A e f || crossingLe A f e) = true := by
  unfold crossingLe
  exact fractionLe_total _ _

/-- The canonical chronological list of all crossings, sorted by their
actual dual-line intersection abscissa. -/
noncomputable def chronologicalCrossings {p : Nat} (A : PairedLines p) : List (Nat × Nat) :=
  (crossingPairs p).mergeSort (crossingLe A)

theorem chronologicalCrossings_perm {p : Nat} (A : PairedLines p) :
    (chronologicalCrossings A).Perm (crossingPairs p) :=
  List.mergeSort_perm _ _

theorem chronologicalCrossings_sorted {p : Nat} (A : PairedLines p) :
    List.Pairwise (fun e f => crossingLe A e f = true) (chronologicalCrossings A) :=
  List.pairwise_mergeSort
    (fun e f g he hf => crossingLe_trans A e f g he hf)
    (fun e f => crossingLe_total A e f)
    _

theorem chronologicalCrossings_nodup {p : Nat} (A : PairedLines p) :
    (chronologicalCrossings A).Nodup := by
  apply (List.mergeSort_perm _ _).nodup_iff.mpr
  exact crossingPairs_nodup p

/-- General position in the sweep direction: distinct line-pair
intersections have distinct abscissas. -/
def NoSimultaneousCrossings {p : Nat} (A : PairedLines p) : Prop :=
  ∀ e ∈ crossingPairs p, ∀ f ∈ crossingPairs p, e ≠ f →
    (crossingKey A e).num * (crossingKey A f).den ≠
      (crossingKey A f).num * (crossingKey A e).den


/-- The height of line `i` at a rational abscissa, with the positive
denominator cleared. -/
def heightNumerator {p : Nat} (A : PairedLines p) (i : Nat) (x : FractionKey) : Int :=
  A.slope (i/2) * x.num + A.intercept i * x.den

/-- The two lines named by a crossing event have exactly the same height
at its rational intersection abscissa. -/
theorem crossing_height_eq {p : Nat} (A : PairedLines p) (e : Nat × Nat)
    (hv : validCrossingPair p e) :
    heightNumerator A e.1 (crossingKey A e) =
      heightNumerator A e.2 (crossingKey A e) := by
  simp only [heightNumerator, crossingKey, dif_pos hv]
  let a := A.slope (e.1/2)
  let b := A.slope (e.2/2)
  let c := A.intercept e.1
  let d := A.intercept e.2
  change a * (c-d) + c * (b-a) = b * (c-d) + d * (b-a)
  calc
    a * (c-d) + c * (b-a) = c*b - a*d := by
      rw [Int.mul_sub, Int.mul_sub]
      have hac : a*c = c*a := Int.mul_comm a c
      omega
    _ = b*c - d*a := by
      rw [Int.mul_comm c b, Int.mul_comm a d]
    _ = b * (c-d) + d * (b-a) := by
      rw [Int.mul_sub, Int.mul_sub]
      have hbd : b*d = d*b := Int.mul_comm b d
      omega

/-- Before the intersection, the lower-slope line is strictly above
the higher-slope line. -/
theorem before_crossing_order {p : Nat} (A : PairedLines p)
    (e : Nat × Nat) (hv : validCrossingPair p e) (x : FractionKey)
    (hx : x.num * (crossingKey A e).den <
      (crossingKey A e).num * x.den) :
    heightNumerator A e.2 x < heightNumerator A e.1 x := by
  have hdiff :
      heightNumerator A e.1 x - heightNumerator A e.2 x =
        (crossingKey A e).num * x.den -
          (crossingKey A e).den * x.num := by
    simp only [heightNumerator, crossingKey, dif_pos hv]
    let a := A.slope (e.1/2)
    let b := A.slope (e.2/2)
    let c := A.intercept e.1
    let d := A.intercept e.2
    change a*x.num + c*x.den - (b*x.num + d*x.den) =
      (c-d)*x.den - (b-a)*x.num
    have hlinear :
        a*x.num + c*x.den - (b*x.num + d*x.den) =
          c*x.den - d*x.den - (b*x.num - a*x.num) := by omega
    rw [Int.sub_mul, Int.sub_mul]
    exact hlinear
  have hcomm : (crossingKey A e).den * x.num =
      x.num * (crossingKey A e).den := Int.mul_comm _ _
  have hpos : 0 < heightNumerator A e.1 x - heightNumerator A e.2 x := by
    rw [hdiff]
    omega
  omega

/-- After the intersection, the higher-slope line is strictly above
the lower-slope line. -/
theorem after_crossing_order {p : Nat} (A : PairedLines p)
    (e : Nat × Nat) (hv : validCrossingPair p e) (x : FractionKey)
    (hx : (crossingKey A e).num * x.den <
      x.num * (crossingKey A e).den) :
    heightNumerator A e.1 x < heightNumerator A e.2 x := by
  have hdiff :
      heightNumerator A e.1 x - heightNumerator A e.2 x =
        (crossingKey A e).num * x.den -
          (crossingKey A e).den * x.num := by
    simp only [heightNumerator, crossingKey, dif_pos hv]
    let a := A.slope (e.1/2)
    let b := A.slope (e.2/2)
    let c := A.intercept e.1
    let d := A.intercept e.2
    change a*x.num + c*x.den - (b*x.num + d*x.den) =
      (c-d)*x.den - (b-a)*x.num
    have hlinear :
        a*x.num + c*x.den - (b*x.num + d*x.den) =
          c*x.den - d*x.den - (b*x.num - a*x.num) := by omega
    rw [Int.sub_mul, Int.sub_mul]
    exact hlinear
  have hcomm : (crossingKey A e).den * x.num =
      x.num * (crossingKey A e).den := Int.mul_comm _ _
  have hneg : heightNumerator A e.1 x - heightNumerator A e.2 x < 0 := by
    rw [hdiff]
    omega
  omega

/-- A sorted crossing schedule is strictly chronological when distinct
crossing abscissas are guaranteed by general position. -/
theorem pairwise_strict_of_schedule {p : Nat} (A : PairedLines p)
    (xs : List (Nat × Nat))
    (hsorted : List.Pairwise (fun e f => crossingLe A e f = true) xs)
    (hnodup : xs.Nodup)
    (hmem : ∀ e ∈ xs, e ∈ crossingPairs p)
    (hg : NoSimultaneousCrossings A) :
    List.Pairwise (fun e f =>
      (crossingKey A e).num * (crossingKey A f).den <
        (crossingKey A f).num * (crossingKey A e).den) xs := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    have hs := List.pairwise_cons.mp hsorted
    have hn := List.nodup_cons.mp hnodup
    apply List.Pairwise.cons
    · intro b hb
      have hle := hs.1 b hb
      have hne : a ≠ b := by
        intro he
        subst b
        exact hn.1 hb
      have hneq := hg a (hmem a (by simp)) b (hmem b (by simp [hb])) hne
      have hle' : (crossingKey A a).num * (crossingKey A b).den ≤
          (crossingKey A b).num * (crossingKey A a).den :=
        of_decide_eq_true hle
      omega
    · exact ih hs.2 hn.2 (by
        intro e he
        exact hmem e (by simp [he]))

theorem chronologicalCrossings_strict {p : Nat} (A : PairedLines p)
    (hg : NoSimultaneousCrossings A) :
    List.Pairwise (fun e f =>
      (crossingKey A e).num * (crossingKey A f).den <
        (crossingKey A f).num * (crossingKey A e).den)
      (chronologicalCrossings A) :=
  pairwise_strict_of_schedule A _ (chronologicalCrossings_sorted A)
    (chronologicalCrossings_nodup A)
    (fun e he => (chronologicalCrossings_perm A).mem_iff.mp he) hg



/-- The two possible classifications of a geometric crossing. -/
inductive CrossingKind where
  | functional
  | blocked
  deriving DecidableEq, Repr

/-- A finite graph together with its paired dual-line realization.
`edge` is Boolean so the event classification is executable. -/
structure GraphArrangement (p : Nat) where
  lines : PairedLines p
  edge : Nat → Nat → Bool
  edge_symm : ∀ u v, edge u v = edge v u
  generalPosition : NoSimultaneousCrossings lines

/-- Only a crossing of two black partner lines representing an edge is
blocked. Grey-line crossings and nonedges are functional. -/
def isBlockedCrossing {p : Nat} (G : GraphArrangement p) (e : Nat × Nat) : Bool :=
  decide (e.1 % 2 = 0) && decide (e.2 % 2 = 0) &&
    G.edge (e.1 / 2) (e.2 / 2)

def classifyCrossing {p : Nat} (G : GraphArrangement p) (e : Nat × Nat) : CrossingKind :=
  if isBlockedCrossing G e then .blocked else .functional

structure CrossingRecord where
  pair : Nat × Nat
  kind : CrossingKind
  deriving DecidableEq, Repr

/-- The complete, sorted event timeline of all nonparallel line pairs. -/
noncomputable def crossingTimeline {p : Nat} (G : GraphArrangement p) : List CrossingRecord :=
  (chronologicalCrossings G.lines).map fun e =>
    ⟨e, classifyCrossing G e⟩

theorem crossingTime_lt {p : Nat} (A : PairedLines p) (e : Nat × Nat)
    (he : e ∈ crossingPairs p) :
    (chronologicalCrossings A).idxOf e < (chronologicalCrossings A).length := by
  apply List.idxOf_lt_length_of_mem
  exact (chronologicalCrossings_perm A).mem_iff.mpr he

theorem crossingTimeline_length {p : Nat} (G : GraphArrangement p) :
    (crossingTimeline G).length = (crossingPairs p).length := by
  simp [crossingTimeline, chronologicalCrossings_perm G.lines |>.length_eq]

theorem crossingTimeline_nodup {p : Nat} (G : GraphArrangement p) :
    (crossingTimeline G).Nodup := by
  simp only [crossingTimeline, List.Nodup, List.pairwise_map]
  apply List.Pairwise.imp
    (R := fun a b : Nat × Nat => a ≠ b)
    (S := fun a b : Nat × Nat => CrossingRecord.mk a (classifyCrossing G a) ≠
      CrossingRecord.mk b (classifyCrossing G b))
  · intro a b hab he
    exact hab (congrArg CrossingRecord.pair he)
  · exact chronologicalCrossings_nodup G.lines

theorem crossingTimeline_mem_pair {p : Nat} (G : GraphArrangement p)
    (r : CrossingRecord) (hr : r ∈ crossingTimeline G) :
    r.pair ∈ crossingPairs p := by
  obtain ⟨e, he, hEq⟩ := List.mem_map.mp hr
  subst r
  exact (chronologicalCrossings_perm G.lines).mem_iff.mp he

theorem crossingTimeline_kind {p : Nat} (G : GraphArrangement p)
    (e : Nat × Nat) (he : e ∈ chronologicalCrossings G.lines) :
    ∃ r ∈ crossingTimeline G, r.pair = e ∧ r.kind = classifyCrossing G e := by
  refine ⟨⟨e, classifyCrossing G e⟩, List.mem_map.mpr ⟨e, he, rfl⟩, rfl, rfl⟩


end PSS.Arrangement


namespace PSS.Arrangement
open PSS.Paper PSS.FrontierReach PSS.SuffixCut PSS.Trace

theorem div2_lt_of_lt_of_ne {i j : Nat} (hij : i < j)
    (hne : i/2 ≠ j/2) : i/2 < j/2 := by
  have hle : i/2 ≤ j/2 := by
    apply (Nat.le_div_iff_mul_le (by omega)).2
    exact Nat.le_trans (Nat.div_mul_le_self i 2) (by omega)
  omega

/-- Canonical increasing representative of an unordered pair of line indices. -/
def orderedLinePair (i j : Nat) : Nat × Nat :=
  if i < j then (i,j) else (j,i)

theorem orderedLinePair_valid {p : Nat} {i j : Nat}
    (hi : i < 2*p) (hj : j < 2*p) (hne : i ≠ j)
    (hclass : i/2 ≠ j/2) :
    validCrossingPair p (orderedLinePair i j) := by
  unfold orderedLinePair validCrossingPair
  by_cases h : i < j
  · simp [h]
    exact ⟨hj,div2_lt_of_lt_of_ne h hclass⟩
  · have hji : j < i := by omega
    simp [h]
    exact ⟨hji,hi,div2_lt_of_lt_of_ne hji (Ne.symm hclass)⟩

theorem crossingKey_fields {p : Nat} (A : PairedLines p)
    (e : Nat × Nat) (hv : validCrossingPair p e) :
    (crossingKey A e).num = A.intercept e.1 - A.intercept e.2 ∧
    (crossingKey A e).den = A.slope (e.2/2) - A.slope (e.1/2) := by
  simp [crossingKey, hv]

/-- Two different members of one black-grey parallel pair never have
the same height at any abscissa. -/
theorem heightNumerator_ne_same_pair {p : Nat} (A : PairedLines p)
    {i j : Nat} (hi : i < 2*p) (hj : j < 2*p)
    (hclass : i/2 = j/2) (hne : i ≠ j) (x : FractionKey) :
    heightNumerator A i x ≠ heightNumerator A j x := by
  have hiForm : i = 2*(i/2) ∨ i = 2*(i/2)+1 := by omega
  have hjForm : j = 2*(j/2) ∨ j = 2*(j/2)+1 := by omega
  have hgap : A.intercept i ≠ A.intercept j := by
    have hg := A.grayBelow (i/2) (by omega)
    have hjForm' : j = 2*(i/2) ∨ j = 2*(i/2)+1 := by
      simpa [hclass] using hjForm
    rcases hiForm with hi0 | hi1 <;> rcases hjForm' with hj0 | hj1
    · omega
    · rw [hi0,hj1]
      intro he
      omega
    · rw [hi1,hj0]
      intro he
      omega
    · omega
  intro he
  have hdiff :
      heightNumerator A i x - heightNumerator A j x =
        (A.intercept i - A.intercept j) * x.den := by
    unfold heightNumerator
    rw [hclass]
    simp only [Int.sub_mul]
    omega
  have hz : (A.intercept i - A.intercept j) * x.den = 0 := by
    rw [← hdiff]
    omega
  rcases Int.mul_eq_zero.mp hz with hzero | hzero
  · exact hgap (by omega)
  · have hd := x.den_pos
    omega

/-- At a simple crossing, no third line can pass through the same
intersection point. This is exactly where the no-simultaneous-crossings
general-position hypothesis is used. -/
theorem no_third_line_tie {p : Nat} (A : PairedLines p)
    (hg : NoSimultaneousCrossings A) (e : Nat × Nat)
    (hv : validCrossingPair p e) (c : Nat)
    (hc : c < 2*p) (hca : c ≠ e.1) (hcb : c ≠ e.2)
    (heq : heightNumerator A c (crossingKey A e) =
      heightNumerator A e.1 (crossingKey A e)) : False := by
  have heq₂ :
      heightNumerator A c (crossingKey A e) =
        heightNumerator A e.2 (crossingKey A e) := by
    rw [heq, crossing_height_eq A e hv]
  by_cases h1 : c/2 = e.1/2
  · exact heightNumerator_ne_same_pair A hc (by omega) h1 hca
      (crossingKey A e) heq
  · by_cases h2 : c/2 = e.2/2
    · exact heightNumerator_ne_same_pair A hc (by omega) h2 hcb
        (crossingKey A e) heq₂
    · let f := orderedLinePair c e.1
      have he1 : e.1 < 2*p := Nat.lt_trans hv.1 hv.2.1
      have hf : validCrossingPair p f :=
        orderedLinePair_valid hc he1 hca h1
      have hmemE : e ∈ crossingPairs p := (mem_crossingPairs p e.1 e.2).2
        ⟨hv.2.1,hv.1,hv.2.2⟩
      have hmemF : f ∈ crossingPairs p := by
        exact (mem_crossingPairs p f.1 f.2).2
          ⟨hf.2.1,hf.1,hf.2.2⟩
      have hne : f ≠ e := by
        intro h
        by_cases hlt : c < e.1
        · simp [f,orderedLinePair,hlt] at h
          exact hca (congrArg Prod.fst h)
        · have hgt : e.1 < c := by omega
          simp [f,orderedLinePair,hlt] at h
          exact hcb (congrArg Prod.snd h)
      have hke := crossingKey_fields A e hv
      have hkf := crossingKey_fields A f hf
      have halg :
          A.slope (c/2) * (A.intercept e.1 - A.intercept e.2) +
            A.intercept c * (A.slope (e.2/2) - A.slope (e.1/2)) =
          A.slope (e.1/2) * (A.intercept e.1 - A.intercept e.2) +
            A.intercept e.1 * (A.slope (e.2/2) - A.slope (e.1/2)) := by
        simpa [heightNumerator,hke.1,hke.2] using heq
      have hkey :
          (crossingKey A e).num * (crossingKey A f).den =
            (crossingKey A f).num * (crossingKey A e).den := by
        by_cases hlt : c < e.1
        · have hnum : (crossingKey A f).num =
              A.intercept c - A.intercept e.1 := by
            simpa [f,orderedLinePair,hlt] using hkf.1
          have hden : (crossingKey A f).den =
              A.slope (e.1/2) - A.slope (c/2) := by
            simpa [f,orderedLinePair,hlt] using hkf.2
          rw [hke.1,hke.2,hnum,hden]
          have hId :
              (A.intercept e.1 - A.intercept e.2) *
                  (A.slope (c/2) - A.slope (e.1/2)) =
                (A.intercept e.1 - A.intercept c) *
                  (A.slope (e.2/2) - A.slope (e.1/2)) := by
            have h' := halg
            simp only [Int.mul_sub] at h'
            simp only [Int.sub_mul,Int.mul_sub]
            simp only [Int.mul_comm (A.intercept e.1) (A.slope (e.1/2)),
              Int.mul_comm (A.intercept e.1) (A.slope (c/2)),
              Int.mul_comm (A.intercept e.2) (A.slope (e.1/2)),
              Int.mul_comm (A.intercept e.2) (A.slope (c/2)),
              Int.mul_comm (A.intercept e.1) (A.slope (e.2/2)),
              Int.mul_comm (A.intercept c) (A.slope (e.2/2)),
              Int.mul_comm (A.intercept c) (A.slope (e.1/2))] at h' ⊢
            omega
          have hneg := congrArg Neg.neg hId
          have hnum' : A.intercept c - A.intercept e.1 =
              -(A.intercept e.1 - A.intercept c) := by omega
          have hden' : A.slope (e.1/2) - A.slope (c/2) =
              -(A.slope (c/2) - A.slope (e.1/2)) := by omega
          rw [hnum',hden']
          rw [Int.neg_mul,Int.mul_neg]
          exact hneg
        · have hgt : e.1 < c := by omega
          have hnum : (crossingKey A f).num =
              A.intercept e.1 - A.intercept c := by
            simpa [f,orderedLinePair,hlt] using hkf.1
          have hden : (crossingKey A f).den =
              A.slope (c/2) - A.slope (e.1/2) := by
            simpa [f,orderedLinePair,hlt] using hkf.2
          rw [hke.1,hke.2,hnum,hden]
          have hId :
              (A.intercept e.1 - A.intercept e.2) *
                  (A.slope (c/2) - A.slope (e.1/2)) =
                (A.intercept e.1 - A.intercept c) *
                  (A.slope (e.2/2) - A.slope (e.1/2)) := by
            have h' := halg
            simp only [Int.mul_sub] at h'
            simp only [Int.sub_mul,Int.mul_sub]
            simp only [Int.mul_comm (A.intercept e.1) (A.slope (e.1/2)),
              Int.mul_comm (A.intercept e.1) (A.slope (c/2)),
              Int.mul_comm (A.intercept e.2) (A.slope (e.1/2)),
              Int.mul_comm (A.intercept e.2) (A.slope (c/2)),
              Int.mul_comm (A.intercept e.1) (A.slope (e.2/2)),
              Int.mul_comm (A.intercept c) (A.slope (e.2/2)),
              Int.mul_comm (A.intercept c) (A.slope (e.1/2))] at h' ⊢
            omega
          exact hId
      exact (hg e hmemE f hmemF (Ne.symm hne)) hkey

#print axioms orderedLinePair_valid
#print axioms crossingKey_fields
#print axioms heightNumerator_ne_same_pair
#print axioms no_third_line_tie


/-- If two affine lines have the same slope, their vertex-pair indices
are equal. The strict slope ordering is injective. -/
theorem slope_injective {p : Nat} (A : PairedLines p)
    {u v : Nat} (hu : u < p) (hv : v < p)
    (he : A.slope u = A.slope v) : u = v := by
  by_cases hEq : u = v
  · exact hEq
  · have hlt : u < v ∨ v < u := by omega
    rcases hlt with hlt | hlt
    · have hs := A.slopes u v hlt hv
      omega
    · have hs := A.slopes v u hlt hu
      omega

theorem slope_ne_of_height_eq {p : Nat} (A : PairedLines p)
    {i j : Nat} (hi : i < 2*p) (hj : j < 2*p) (hne : i ≠ j)
    (x : FractionKey)
    (he : heightNumerator A i x = heightNumerator A j x) :
    A.slope (i/2) ≠ A.slope (j/2) := by
  intro hs
  have hclass : i/2 = j/2 :=
    slope_injective A (by omega) (by omega) hs
  exact (heightNumerator_ne_same_pair A hi hj hclass hne x) he

/-- The infinitesimal order immediately before a crossing: higher
intersection height comes first, and ties are broken by increasing slope. -/
def lineBeforeAt {p : Nat} (A : PairedLines p) (e : Nat × Nat)
    (i j : Nat) : Prop :=
  heightNumerator A j (crossingKey A e) < heightNumerator A i (crossingKey A e) ∨
    (heightNumerator A i (crossingKey A e) =
      heightNumerator A j (crossingKey A e) ∧
      A.slope (i/2) < A.slope (j/2))

theorem lineBeforeAt_irrefl {p : Nat} (A : PairedLines p) (e : Nat × Nat) (i : Nat) :
    ¬ lineBeforeAt A e i i := by
  simp [lineBeforeAt]

theorem lineBeforeAt_trans {p : Nat} (A : PairedLines p) (e : Nat × Nat)
    {i j k : Nat} (hij : lineBeforeAt A e i j)
    (hjk : lineBeforeAt A e j k) : lineBeforeAt A e i k := by
  unfold lineBeforeAt at *
  rcases hij with hij | ⟨hij,hijS⟩ <;>
    rcases hjk with hjk | ⟨hjk,hjkS⟩
  · exact Or.inl (by omega)
  · exact Or.inl (by omega)
  · exact Or.inl (by omega)
  · exact Or.inr ⟨by omega, by omega⟩

theorem lineBeforeAt_total {p : Nat} (A : PairedLines p)
    (e : Nat × Nat) {i j : Nat} (hi : i < 2*p) (hj : j < 2*p)
    (hne : i ≠ j) :
    lineBeforeAt A e i j ∨ lineBeforeAt A e j i := by
  unfold lineBeforeAt
  by_cases he : heightNumerator A i (crossingKey A e) =
      heightNumerator A j (crossingKey A e)
  · have hs := slope_ne_of_height_eq A hi hj hne (crossingKey A e) he
    have hlt : A.slope (i/2) < A.slope (j/2) ∨
        A.slope (j/2) < A.slope (i/2) := by omega
    rcases hlt with hlt | hlt
    · exact Or.inl (Or.inr ⟨he,hlt⟩)
    · exact Or.inr (Or.inr ⟨he.symm,hlt⟩)
  · have hlt :
      heightNumerator A i (crossingKey A e) <
        heightNumerator A j (crossingKey A e) ∨
      heightNumerator A j (crossingKey A e) <
        heightNumerator A i (crossingKey A e) := by omega
    rcases hlt with hlt | hlt
    · exact Or.inr (Or.inl hlt)
    · exact Or.inl (Or.inl hlt)

/-- A general finite counting lemma: if every p-element is a q-element
and at least one element is q-only, then q has strictly larger count. -/
theorem countP_le_of_imp {α : Type} (xs : List α) (p q : α → Bool)
    (himp : ∀ x, p x = true → q x = true) :
    xs.countP p ≤ xs.countP q := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    rw [List.countP_cons, List.countP_cons]
    by_cases hp : p a = true
    · have hq := himp a hp
      simp [hp,hq]
      exact ih
    · by_cases hq : q a = true
      · simp [hp,hq]
        omega
      · simp [hp,hq]
        exact ih

theorem countP_lt_of_imp_exists {α : Type} (xs : List α) (p q : α → Bool)
    (himp : ∀ x, p x = true → q x = true)
    (hw : ∃ x, x ∈ xs ∧ p x = false ∧ q x = true) :
    xs.countP p < xs.countP q := by
  induction xs with
  | nil => simp at hw
  | cons a xs ih =>
    rw [List.countP_cons, List.countP_cons]
    by_cases hp : p a = true
    · have hq := himp a hp
      have hw' : ∃ x, x ∈ xs ∧ p x = false ∧ q x = true := by
        rcases hw with ⟨x,hx,hpx,hqx⟩
        simp only [List.mem_cons] at hx
        rcases hx with rfl | hx
        · simp [hp] at hpx
        · exact ⟨x,hx,hpx,hqx⟩
      simp [hp,hq]
      exact ih hw'
    · by_cases hq : q a = true
      · have hle := countP_le_of_imp xs p q himp
        simp [hp,hq]
        omega
      · have hw' : ∃ x, x ∈ xs ∧ p x = false ∧ q x = true := by
          rcases hw with ⟨x,hx,hpx,hqx⟩
          simp only [List.mem_cons] at hx
          rcases hx with rfl | hx
          · simp [hq] at hqx
          · exact ⟨x,hx,hpx,hqx⟩
        simp [hp,hq]
        exact ih hw'

/-- Rank of a line immediately before the crossing `e`, counted from
the top (zero based). -/
noncomputable def rankBefore {p : Nat} (A : PairedLines p) (e : Nat × Nat) (i : Nat) : Nat := by
  classical
  exact (List.range (2*p)).countP (fun j => decide (lineBeforeAt A e j i))

theorem rankBefore_lt {p : Nat} (A : PairedLines p) (e : Nat × Nat)
    {i : Nat} (hi : i < 2*p) : rankBefore A e i < 2*p := by
  classical
  have hw : ∃ j, j ∈ List.range (2*p) ∧
      decide (lineBeforeAt A e j i) = false ∧ true = true :=
    ⟨i,List.mem_range.mpr hi,by simp [lineBeforeAt],rfl⟩
  have h := countP_lt_of_imp_exists (List.range (2*p))
    (fun j => decide (lineBeforeAt A e j i)) (fun _ => true)
    (by intro j hj; trivial) hw
  simpa [rankBefore] using h

theorem rankBefore_lt_of_before {p : Nat} (A : PairedLines p)
    (e : Nat × Nat) {i j : Nat} (hi : i < 2*p)
    (hij : lineBeforeAt A e i j) :
    rankBefore A e i < rankBefore A e j := by
  classical
  have himp : ∀ x, decide (lineBeforeAt A e x i) = true →
      decide (lineBeforeAt A e x j) = true := by
    intro x hx
    exact decide_eq_true (lineBeforeAt_trans A e (of_decide_eq_true hx) hij)
  have hw : ∃ x, x ∈ List.range (2*p) ∧
      decide (lineBeforeAt A e x i) = false ∧
      decide (lineBeforeAt A e x j) = true := by
    refine ⟨i,List.mem_range.mpr hi,?_,?_⟩
    · simp [lineBeforeAt]
    · exact decide_eq_true hij
  exact countP_lt_of_imp_exists _ _ _ himp hw

theorem rankBefore_injective {p : Nat} (A : PairedLines p)
    (e : Nat × Nat) {i j : Nat} (hi : i < 2*p) (hj : j < 2*p)
    (he : rankBefore A e i = rankBefore A e j) : i = j := by
  classical
  by_cases hEq : i = j
  · exact hEq
  · rcases lineBeforeAt_total A e hi hj hEq with h | h
    · have hlt := rankBefore_lt_of_before A e hi h
      omega
    · have hlt := rankBefore_lt_of_before A e hj h
      omega

#print axioms slope_injective
#print axioms slope_ne_of_height_eq
#print axioms lineBeforeAt_trans
#print axioms lineBeforeAt_total
#print axioms countP_le_of_imp
#print axioms countP_lt_of_imp_exists
#print axioms rankBefore_lt
#print axioms rankBefore_lt_of_before
#print axioms rankBefore_injective


/-- If two distinct lines have equal height at the abscissa of event `e`,
their unordered pair must be exactly the event pair. This is the full
simple-intersection consequence of `NoSimultaneousCrossings`. -/
theorem crossing_tie_pair_eq {p : Nat} (A : PairedLines p)
    (hg : NoSimultaneousCrossings A) (e : Nat × Nat)
    (hv : validCrossingPair p e) {i j : Nat}
    (hi : i < 2*p) (hj : j < 2*p) (hne : i ≠ j)
    (heq : heightNumerator A i (crossingKey A e) =
      heightNumerator A j (crossingKey A e)) :
    orderedLinePair i j = e := by
  have hclass : i/2 ≠ j/2 := by
    intro h
    exact (heightNumerator_ne_same_pair A hi hj h hne (crossingKey A e)) heq
  let f := orderedLinePair i j
  have hf : validCrossingPair p f :=
    orderedLinePair_valid hi hj hne hclass
  have hmemE : e ∈ crossingPairs p :=
    (mem_crossingPairs p e.1 e.2).2 ⟨hv.2.1,hv.1,hv.2.2⟩
  have hmemF : f ∈ crossingPairs p :=
    (mem_crossingPairs p f.1 f.2).2 ⟨hf.2.1,hf.1,hf.2.2⟩
  have hkf := crossingKey_fields A f hf
  have hId :
      (A.intercept i - A.intercept j) * (crossingKey A e).den =
        (A.slope (j/2) - A.slope (i/2)) * (crossingKey A e).num := by
    have h' := heq
    simp only [heightNumerator] at h'
    simp only [Int.sub_mul]
    omega
  have hkey :
      (crossingKey A e).num * (crossingKey A f).den =
        (crossingKey A f).num * (crossingKey A e).den := by
    by_cases hij : i < j
    · have hnum : (crossingKey A f).num =
          A.intercept i - A.intercept j := by
        simpa [f,orderedLinePair,hij] using hkf.1
      have hden : (crossingKey A f).den =
          A.slope (j/2) - A.slope (i/2) := by
        simpa [f,orderedLinePair,hij] using hkf.2
      rw [hnum,hden]
      calc
        (crossingKey A e).num *
            (A.slope (j/2) - A.slope (i/2)) =
          (A.slope (j/2) - A.slope (i/2)) *
            (crossingKey A e).num := Int.mul_comm _ _
        _ = (A.intercept i - A.intercept j) *
            (crossingKey A e).den := hId.symm
    · have hji : j < i := by omega
      have hnum : (crossingKey A f).num =
          A.intercept j - A.intercept i := by
        simpa [f,orderedLinePair,hij] using hkf.1
      have hden : (crossingKey A f).den =
          A.slope (i/2) - A.slope (j/2) := by
        simpa [f,orderedLinePair,hij] using hkf.2
      rw [hnum,hden]
      have hneg :
          (A.intercept j - A.intercept i) * (crossingKey A e).den =
            (A.slope (i/2) - A.slope (j/2)) * (crossingKey A e).num := by
        calc
          (A.intercept j - A.intercept i) * (crossingKey A e).den =
            (-(A.intercept i - A.intercept j)) * (crossingKey A e).den := by
              congr 1 <;> omega
          _ = -((A.intercept i - A.intercept j) * (crossingKey A e).den) := by
              rw [Int.neg_mul]
          _ = -((A.slope (j/2) - A.slope (i/2)) * (crossingKey A e).num) := by
              rw [hId]
          _ = (-(A.slope (j/2) - A.slope (i/2))) * (crossingKey A e).num := by
              rw [Int.neg_mul]
          _ = (A.slope (i/2) - A.slope (j/2)) * (crossingKey A e).num := by
              congr 1 <;> omega
      calc
        (crossingKey A e).num *
            (A.slope (i/2) - A.slope (j/2)) =
          (A.slope (i/2) - A.slope (j/2)) *
            (crossingKey A e).num := Int.mul_comm _ _
        _ = (A.intercept j - A.intercept i) *
            (crossingKey A e).den := hneg.symm
  by_cases hfe : f = e
  · exact hfe
  · have hbad := hg e hmemE f hmemF (Ne.symm hfe)
    exact False.elim (hbad hkey)

#print axioms crossing_tie_pair_eq


/-- No pair other than the event pair has equal height at this event. -/
theorem height_ne_of_pair_ne {p : Nat} (A : PairedLines p)
    (hg : NoSimultaneousCrossings A) (e : Nat × Nat)
    (hv : validCrossingPair p e) {i j : Nat}
    (hi : i < 2*p) (hj : j < 2*p) (hne : i ≠ j)
    (hpair : orderedLinePair i j ≠ e) :
    heightNumerator A i (crossingKey A e) ≠
      heightNumerator A j (crossingKey A e) := by
  intro heq
  exact hpair (crossing_tie_pair_eq A hg e hv hi hj hne heq)

/-- The infinitesimal order immediately after a crossing, with ties
broken by decreasing slope. -/
def lineAfterAt {p : Nat} (A : PairedLines p) (e : Nat × Nat)
    (i j : Nat) : Prop :=
  heightNumerator A j (crossingKey A e) < heightNumerator A i (crossingKey A e) ∨
    (heightNumerator A i (crossingKey A e) =
      heightNumerator A j (crossingKey A e) ∧
      A.slope (j/2) < A.slope (i/2))

theorem lineBefore_iff_after_of_height_ne {p : Nat} (A : PairedLines p)
    (e : Nat × Nat) (i j : Nat)
    (h : heightNumerator A i (crossingKey A e) ≠
      heightNumerator A j (crossingKey A e)) :
    lineBeforeAt A e i j ↔ lineAfterAt A e i j := by
  simp [lineBeforeAt,lineAfterAt,h]

noncomputable def rankAfter {p : Nat} (A : PairedLines p) (e : Nat × Nat) (i : Nat) : Nat := by
  classical
  exact (List.range (2*p)).countP (fun j => decide (lineAfterAt A e j i))

theorem countP_congr_of_mem {α : Type} (xs : List α) (p q : α → Bool)
    (h : ∀ x, x ∈ xs → p x = q x) :
    xs.countP p = xs.countP q := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    have ha := h a (by simp)
    have ht : ∀ x, x ∈ xs → p x = q x := by
      intro x hx
      exact h x (by simp [hx])
    simp [List.countP_cons,ha,ih ht]

/-- If two predicates agree except that q adds one previously absent
element, their finite counts differ by exactly one. -/
theorem countP_flip_one {α : Type} (xs : List α) (p q : α → Bool)
    (a : α) (hn : xs.Nodup) (ha : a ∈ xs)
    (hagree : ∀ x, x ∈ xs → x ≠ a → p x = q x)
    (hp : p a = false) (hq : q a = true) :
    xs.countP q = xs.countP p + 1 := by
  induction xs generalizing a with
  | nil => simp at ha
  | cons x xs ih =>
    have hnodup := List.nodup_cons.mp hn
    by_cases hxa : x = a
    · subst x
      have htail : ∀ y, y ∈ xs → p y = q y := by
        intro y hy
        exact hagree y (by simp [hy]) (by
          intro he
          subst y
          exact hnodup.1 hy)
      have heq := countP_congr_of_mem xs p q htail
      simp [List.countP_cons,hp,hq,heq]
    · have hhead : p x = q x := hagree x (by simp) hxa
      have haTail : a ∈ xs := by
        rcases List.mem_cons.mp ha with h | h
        · exact False.elim (hxa h.symm)
        · exact h
      have htail : ∀ y, y ∈ xs → y ≠ a → p y = q y := by
        intro y hy hya
        exact hagree y (by simp [hy]) hya
      have htailCount := ih a hnodup.2 haTail htail hp hq
      simp [List.countP_cons,hhead,htailCount]
      omega

#print axioms height_ne_of_pair_ne
#print axioms lineBefore_iff_after_of_height_ne
#print axioms countP_congr_of_mem
#print axioms countP_flip_one


