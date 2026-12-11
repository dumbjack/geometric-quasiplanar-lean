module

public import Lemma44

@[expose] public section
namespace PSS.Paper
open PSS.SuffixCut PSS.FrontierReach

/-- Index pairs in increasing slope order, black first and gray second.
The right order reverses pairs, preserving the order inside each pair. -/
def rightRank (p i : Nat) : Nat := 2*(p-1-i/2)+i%2

theorem rightRank_bound (p i : Nat) (hi : i < 2*p) :
    rightRank p i < 2*p := by unfold rightRank; omega

theorem rightRank_involution (p i : Nat) (hi : i < 2*p) :
    rightRank p (rightRank p i) = i := by unfold rightRank; omega

theorem rightRank_order (p i j : Nat) (hi : i < 2*p) (hj : j < 2*p) :
    rightRank p i < rightRank p j ↔
      j/2 < i/2 ∨ (i/2 = j/2 ∧ i%2 < j%2) := by
  unfold rightRank
  omega

def selected (k h i : Nat) : Prop := i < 2*((k+h)/2)

def aboveRank (k m r : Nat) : Prop := r < k+m
def belowRank (k m r : Nat) : Prop := k+m ≤ r

/-- A ranked strip supplies the unique full arrangement level of every
line; ranks are zero-based, and equality with the frontier counts as above. -/
structure RankedStrip (p : Nat) where
  rank : Nat → Nat
  bounded : ∀ i, i < 2*p → rank i < 2*p
  unique : ∀ i j, i < 2*p → j < 2*p → rank i = rank j → i = j
  onto : ∀ r, r < 2*p → ∃ i, i < 2*p ∧ rank i = r

def leftStrip (p : Nat) : RankedStrip p :=
  ⟨id, fun _ h => h, fun _ _ _ _ h => h, fun r hr => ⟨r,hr,rfl⟩⟩

def rightStrip (p : Nat) : RankedStrip p :=
  ⟨rightRank p, rightRank_bound p,
    fun i j hi hj he => by
      have h := congrArg (rightRank p) he
      simpa [rightRank_involution p i hi, rightRank_involution p j hj] using h,
    fun r hr => ⟨rightRank p r,rightRank_bound p r hr,rightRank_involution p r hr⟩⟩

theorem frontier_line_exists (p k m : Nat) (s : RankedStrip p)
    (hm : 0 < m) (hk : k+m ≤ 2*p) :
    ∃ i, i < 2*p ∧ s.rank i = k+m-1 ∧
      ∀ j, j < 2*p → (aboveRank k m (s.rank j) ↔ s.rank j ≤ s.rank i) := by
  obtain ⟨i,hi,he⟩ := s.onto (k+m-1) (by omega)
  refine ⟨i,hi,he,?_⟩
  intro j hj
  unfold aboveRank
  omega

/-- In the last strip the first q lines by slope lie among the bottom q
levels. Unlike full reversal, this respects parallel black/gray partners. -/
theorem selected_right_bound (p k h i : Nat) (hi : i < 2*p)
    (hs : selected k h i) :
    2*p-2*((k+h)/2) ≤ rightRank p i := by
  unfold selected at hs
  unfold rightRank
  omega

/-- Lemma 4.5 in the paired arrangement rank model, with the actual
network frontier of Lemma 4.4 and both endpoint strips. -/
theorem lemma45 (n k h : Nat) (es : List (Option ProcessEvent))
    (hh : h ≤ 4*n-2*k) (hc : cutCount (networkEvents es) < h)
    (hn : ∀ i, 4*n-2*k-h ≤ i → ¬ ReachProcess h (networkEvents es) i) :
    ∀ i, i < 4*n → selected k h i →
      aboveRank k (m h es 0) ((leftStrip (2*n)).rank i) ∧
      belowRank k (m h es es.length) ((rightStrip (2*n)).rank i) := by
  obtain ⟨_,he,_⟩ := lemma44 n k h es hh hc hn
  intro i hi hs
  have hr := selected_right_bound (2*n) k h i (by omega) hs
  rw [m_zero]
  change i < k+h ∧ k + m h es es.length ≤ rightRank (2*n) i
  unfold selected at hs
  omega

#print axioms rightRank_bound
#print axioms rightRank_involution
#print axioms rightRank_order
#print axioms frontier_line_exists
#print axioms selected_right_bound
#print axioms lemma45
end PSS.Paper
