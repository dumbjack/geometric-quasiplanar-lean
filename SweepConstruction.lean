module

public import EdgeBound

@[expose] public section
namespace PSS.Paper
open PSS.SuffixCut PSS.FrontierReach PSS.Trace PSS.Charging

inductive SweepStep where
  | outer (g : Nat)
  | functional (g : Nat)
  | blocked (g : Nat)
  | cut (i : Nat)

def project : SweepStep → Option ProcessEvent
  | .outer _ => none
  | .functional g => some (.functional g)
  | .blocked g => some (.blocked g)
  | .cut i => some (.cut i)

def move (k : Nat) (e : SweepStep) (i : Nat) : Nat :=
  match e with
  | .outer g => swapPosition g i
  | .functional g => swapPosition (k+g) i
  | .blocked g => swapPosition (k+g) i
  | .cut _ => i

def position (k : Nat) (l : Line) : List SweepStep → Nat
  | [] => lineIndex l
  | e::es => move k e (position k l es)

theorem lineIndex_injective {a b : Line} (he : lineIndex a = lineIndex b) : a = b := by
  rcases a with ⟨a,i⟩
  rcases b with ⟨b,j⟩
  cases a <;> cases b <;> simp [lineIndex] at he ⊢ <;> omega

theorem position_injective (k : Nat) (es : List SweepStep) {a b : Line}
    (he : position k a es = position k b es) : a = b := by
  induction es with
  | nil => exact lineIndex_injective he
  | cons e es ih =>
    apply ih
    cases e with
    | outer g =>
      have h := congrArg (swapPosition g) he
      simpa [position,move,swapPosition_involutive] using h
    | functional g =>
      have h := congrArg (swapPosition (k+g)) he
      simpa [position,move,swapPosition_involutive] using h
    | blocked g =>
      have h := congrArg (swapPosition (k+g)) he
      simpa [position,move,swapPosition_involutive] using h
    | cut i => exact he

def validStep (n k : Nat) (source : Nat → Prop) (e : SweepStep) (es : List SweepStep) : Prop :=
  match e with
  | .outer g => g < k ∨ 4*n-k-1 ≤ g
  | .functional g => g+1 < 4*n-2*k
  | .blocked g => g+1 < 4*n-2*k ∧
      ∃ u v, u < 2*n ∧ v < 2*n ∧ source u ∧ ¬ source v ∧
        position k (black u) es = k+g ∧ position k (black v) es = k+g+1
  | .cut i => True

def validSweep (n k : Nat) (source : Nat → Prop) : List SweepStep → Prop
  | [] => True
  | e::es => validStep n k source e es ∧ validSweep n k source es

theorem validSweep_drop (n k : Nat) (source : Nat → Prop) (es : List SweepStep)
    (hv : validSweep n k source es) (i : Nat) : validSweep n k source (es.drop i) := by
  induction i generalizing es with
  | zero => simpa using hv
  | succ i ih =>
    cases es with
    | nil => trivial
    | cons e es => exact ih es hv.2

def physicalRank (k : Nat) (es : List SweepStep) (l : Line) (t : Nat) : Nat :=
  position k l (es.drop (es.length-t))

theorem physical_step (k : Nat) (es : List SweepStep) (t : Nat) (ht : t < es.length) :
    ∃ e, es.drop (es.length-(t+1)) = e :: es.drop (es.length-t) ∧
      atEvent (es.map project) t = project e ∧
      ∀ l, physicalRank k es l (t+1) = move k e (physicalRank k es l t) := by
  have hd := List.drop_eq_getElem_cons (l := es) (i := es.length-(t+1)) (by omega)
  have ha : es.length-(t+1)+1 = es.length-t := by omega
  rw [ha] at hd
  refine ⟨_,hd,?_,?_⟩
  · unfold atEvent
    rw [List.length_map, ← List.map_drop, hd]
    rfl
  · intro l
    unfold physicalRank
    rw [hd]
    rfl

/-- Construct the previously assumed Arrangement from a literal finite sweep.
All ranks, injectivity, and local transposition rules are computed, not supplied. -/
def arrangementOfSweep (n k : Nat) (source : Nat → Prop) (es : List SweepStep)
    (hv : validSweep n k source es)
    (hr : ∀ l : Line, l.2 < 2*n → position k l es = rightRank (2*n) (lineIndex l)) :
    Arrangement n k (es.map project) where
  rank := physicalRank k es
  source := source
  injective := by intro t a b he; exact position_injective k _ he
  left := by intro l hl; simp [physicalRank,position]
  right := by intro l hl; simpa [physicalRank] using hr l hl
  outer := by
    intro t ht he
    rw [List.length_map] at ht
    obtain ⟨e,hd,hp,hm⟩ := physical_step k es t ht
    have hval := validSweep_drop n k source es hv (es.length-(t+1))
    rw [hd] at hval
    cases e <;> simp [project] at hp
    · exact ⟨_,hval.1,hm⟩
    · rw [he] at hp; contradiction
    · rw [he] at hp; contradiction
    · rw [he] at hp; contradiction
  functional := by
    intro t g ht he l
    rw [List.length_map] at ht
    obtain ⟨e,_,hp,hm⟩ := physical_step k es t ht
    rw [he] at hp
    cases e <;> simp [project] at hp
    case functional => subst g; exact hm l
  blocked := by
    intro t g ht he l
    rw [List.length_map] at ht
    obtain ⟨e,_,hp,hm⟩ := physical_step k es t ht
    rw [he] at hp
    cases e <;> simp [project] at hp
    case blocked => subst g; exact hm l
  blocked_pair := by
    intro t g ht he
    rw [List.length_map] at ht
    obtain ⟨e,hd,hp,_⟩ := physical_step k es t ht
    have hval := validSweep_drop n k source es hv (es.length-(t+1))
    rw [hd] at hval
    rw [he] at hp
    cases e <;> simp [project] at hp
    case blocked => subst g; exact hval.1.2
  cut := by
    intro t i ht he l
    rw [List.length_map] at ht
    obtain ⟨e,_,hp,hm⟩ := physical_step k es t ht
    rw [he] at hp
    cases e <;> simp [project] at hp
    case cut => subst i; exact hm l

#print axioms lineIndex_injective
#print axioms position_injective
#print axioms validSweep_drop
#print axioms physical_step
#print axioms arrangementOfSweep
end PSS.Paper
