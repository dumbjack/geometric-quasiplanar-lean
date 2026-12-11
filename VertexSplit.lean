module

public import DistinctEdges
public import GeometricEdgeCount

@[expose] public section
namespace PSS.Split
open PSS.Dual PSS.Arrangement PSS.FrontierReach

def origEdges (n : Nat) (edge : Nat → Nat → Bool) : List (Nat × Nat) :=
  (allPairs n).filter (fun e => edge e.1 e.2)

def splitPair (e : Nat × Nat) : Nat × Nat := (2*e.1+1,2*e.2)
def collapsePair (e : Nat × Nat) : Nat × Nat := (e.1/2,e.2/2)
def splitEdge (edge : Nat → Nat → Bool) (u v : Nat) : Bool :=
  if u < v then (u%2 == 1) && (v%2 == 0) && edge (u/2) (v/2)
  else if v < u then (v%2 == 1) && (u%2 == 0) && edge (v/2) (u/2)
  else false

theorem collapse_split (e : Nat × Nat) : collapsePair (splitPair e) = e := by
  rcases e with ⟨u,v⟩
  unfold collapsePair splitPair
  simp only
  apply Prod.ext <;> omega

theorem splitPair_injective {a b : Nat × Nat} (he : splitPair a = splitPair b) : a = b := by
  simpa only [collapse_split] using congrArg collapsePair he

theorem splitEdge_symm (edge : Nat → Nat → Bool) (u v : Nat) :
    splitEdge edge u v = splitEdge edge v u := by
  unfold splitEdge
  by_cases h : u < v
  · have hn : ¬ v < u := by omega
    simp [h,hn]
  · by_cases hv : v < u
    · simp [h,hv]
    · simp [h,hv]

theorem splitEdge_roles (edge : Nat → Nat → Bool) {u v : Nat}
    (huv : u < v) (he : splitEdge edge u v = true) :
    u%2 = 1 ∧ v%2 = 0 ∧ edge (u/2) (v/2) = true := by
  simpa [splitEdge,huv,Bool.and_eq_true,and_assoc] using he

theorem splitEdge_original_order (edge : Nat → Nat → Bool) {u v : Nat}
    (huv : u < v) (he : splitEdge edge u v = true) : u/2 < v/2 := by
  obtain ⟨hu,hv,_⟩ := splitEdge_roles edge huv he
  omega

theorem origEdges_nodup (n : Nat) (edge : Nat → Nat → Bool) :
    (origEdges n edge).Nodup := List.Pairwise.filter _ (allPairs_nodup n)

theorem split_edge_membership (n : Nat) (edge : Nat → Nat → Bool) (a : Nat × Nat) :
    a ∈ vertexEdges n (splitEdge edge) ↔ a ∈ (origEdges n edge).map splitPair := by
  constructor
  · intro ha
    obtain ⟨hord,hbound,he⟩ := (mem_vertexEdges n _ a).mp ha
    obtain ⟨hu,hv,he'⟩ := splitEdge_roles edge hord he
    have hc := splitEdge_original_order edge hord he
    refine List.mem_map.mpr ⟨collapsePair a,?_,?_⟩
    · apply List.mem_filter.mpr
      exact ⟨(mem_allPairs n _ _).mpr ⟨by change a.2/2 < n; omega,by exact hc⟩,he'⟩
    · apply Prod.ext <;> simp [splitPair,collapsePair] <;> omega
  · intro ha
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp ha
    obtain ⟨hm,he⟩ := List.mem_filter.mp hb
    have hb' := (mem_allPairs n b.1 b.2).mp hm
    have hord : 2*b.1+1 < 2*b.2 := by omega
    have hu : (2*b.1+1)/2=b.1 := by omega
    have hv : (2*b.2)/2=b.2 := by omega
    have hpar1 : (2*b.1+1)%2=1 := by omega
    have hpar2 : (2*b.2)%2=0 := by omega
    apply (mem_vertexEdges n _ _).mpr
    exact ⟨hord,by simp [splitPair]; omega,by simp [splitPair,splitEdge,hord,hu,hv,hpar1,hpar2,he]⟩

theorem split_edge_count (n : Nat) (edge : Nat → Nat → Bool) :
    (vertexEdges n (splitEdge edge)).length = (origEdges n edge).length := by
  have hn : ((origEdges n edge).map splitPair).Nodup := by
    simp only [List.Nodup,List.pairwise_map]
    exact List.Pairwise.imp (fun hne he => hne (splitPair_injective he)) (origEdges_nodup n edge)
  have h1 := nodup_subset_length _ _ (vertexEdges_nodup n (splitEdge edge))
    (fun a ha => (split_edge_membership n edge a).mp ha)
  have h2 := nodup_subset_length _ _ hn
    (fun a ha => (split_edge_membership n edge a).mpr ha)
  simp at h1 h2
  omega

theorem crossing_overlap_x (a b c d : Point) (hab : a.x < b.x) (hcd : c.x < d.x)
    (h : ProperCross a b c d) : a.x < d.x ∧ c.x < b.x := by
  obtain ⟨D,U,V,hD,hU,hUD,hV,hVD,hx,_⟩ := properCross_rational a b c d h
  have h1 := Int.mul_pos hU (by omega : 0 < b.x-a.x)
  have h2 := Int.mul_pos (by omega : 0 < D-U) (by omega : 0 < b.x-a.x)
  have h3 := Int.mul_pos hV (by omega : 0 < d.x-c.x)
  have h4 := Int.mul_pos (by omega : 0 < D-V) (by omega : 0 < d.x-c.x)
  simp only [Int.sub_mul,Int.mul_sub] at h1 h2 h3 h4 hx
  constructor
  · apply Int.lt_of_not_ge
    intro hn
    have hm := Int.mul_le_mul_of_nonneg_left hn (Int.le_of_lt hD)
    omega
  · apply Int.lt_of_not_ge
    intro hn
    have hm := Int.mul_le_mul_of_nonneg_left hn (Int.le_of_lt hD)
    omega

theorem split_cross_distinct (q : Nat → Point) (n : Nat)
    (hx : ∀ i j, i < j → j < 2*n → (q i).x < (q j).x)
    {a b : Nat × Nat} (ha : a.1 < a.2) (hb : b.1 < b.2)
    (haN : a.2 < n) (hbN : b.2 < n)
    (hc : ProperCross (q (splitPair a).1) (q (splitPair a).2)
      (q (splitPair b).1) (q (splitPair b).2)) :
    a.1 ≠ b.1 ∧ a.1 ≠ b.2 ∧ a.2 ≠ b.1 ∧ a.2 ≠ b.2 := by
  have hax : (q (2*a.1+1)).x < (q (2*a.2)).x := hx _ _ (by omega) (by omega)
  have hbx : (q (2*b.1+1)).x < (q (2*b.2)).x := hx _ _ (by omega) (by omega)
  change ProperCross (q (2*a.1+1)) (q (2*a.2)) (q (2*b.1+1)) (q (2*b.2)) at hc
  have hov := crossing_overlap_x _ _ _ _ hax hbx hc
  refine ⟨?_,?_,?_,?_⟩
  · intro he
    have hh := hc.1
    rw [← he, PSS.Trace.orient_self_left] at hh
    exact PSS.Trace.opp_ne_zero_left hh rfl
  · intro he
    have hh := hx (2*b.2) (2*a.1+1) (by omega) (by omega)
    omega
  · intro he
    have hh := hx (2*a.2) (2*b.1+1) (by omega) (by omega)
    omega
  · intro he
    have hh := hc.1
    rw [← he,PSS.Trace.orient_self_right] at hh
    exact PSS.Trace.opp_ne_zero_right hh rfl

def splitPoint (point : Nat → Point) (L : Int) (i : Nat) : Point :=
  ⟨L*(point (i/2)).x + (i%2 : Nat), (point (i/2)).y⟩

theorem splitPoint_x_order (n : Nat) (point : Nat → Point) (L : Int)
    (hL : 2 ≤ L) (hx : ∀ i j, i < j → j < n → (point i).x < (point j).x) :
    ∀ i j, i < j → j < 2*n → (splitPoint point L i).x < (splitPoint point L j).x := by
  intro i j hij hj
  by_cases he : i/2 = j/2
  · simp only [splitPoint,he]
    omega
  · have h := hx (i/2) (j/2) (by omega) (by omega)
    have hh := Int.mul_le_mul_of_nonneg_left (show (point (i/2)).x+1 ≤ (point (j/2)).x by omega) (show 0 ≤ L by omega)
    simp only [Int.mul_add,Int.mul_one] at hh
    simp only [splitPoint]
    omega

theorem split_orientation_identity (point : Nat → Point) (L : Int) (i j k : Nat) :
    orient (splitPoint point L i) (splitPoint point L j) (splitPoint point L k) =
    L*orient (point (i/2)) (point (j/2)) (point (k/2)) +
    (((j%2 : Nat) : Int)-((i%2 : Nat) : Int))*((point (k/2)).y-(point (i/2)).y) -
    (((k%2 : Nat) : Int)-((i%2 : Nat) : Int))*((point (j/2)).y-(point (i/2)).y) := by
  simp [orient,det,sub,splitPoint,Int.add_mul,Int.mul_add,Int.sub_mul,Int.mul_sub,
    Int.mul_assoc,Int.mul_left_comm,Int.mul_comm]
  omega

theorem bit_error_bound (i j : Nat) (x B : Int) (hx : -2*B ≤ x ∧ x ≤ 2*B) :
    -2*B ≤ (((j%2 : Nat) : Int)-((i%2 : Nat) : Int))*x ∧
    (((j%2 : Nat) : Int)-((i%2 : Nat) : Int))*x ≤ 2*B := by
  have hi : i%2=0 ∨ i%2=1 := by omega
  have hj : j%2=0 ∨ j%2=1 := by omega
  rcases hi with hi|hi <;> rcases hj with hj|hj <;>
    simp [hi,hj,Int.sub_mul] <;> omega

theorem split_orientation_sign (point : Nat → Point) (L B : Int) (i j k : Nat)
    (hL : 4*B < L) (hB : 0 ≤ B)
    (hi : -B ≤ (point (i/2)).y ∧ (point (i/2)).y ≤ B)
    (hj : -B ≤ (point (j/2)).y ∧ (point (j/2)).y ≤ B)
    (hk : -B ≤ (point (k/2)).y ∧ (point (k/2)).y ≤ B)
    (hne : orient (point (i/2)) (point (j/2)) (point (k/2)) ≠ 0) :
    (0 < orient (splitPoint point L i) (splitPoint point L j) (splitPoint point L k) ↔
      0 < orient (point (i/2)) (point (j/2)) (point (k/2))) ∧
    (orient (splitPoint point L i) (splitPoint point L j) (splitPoint point L k) < 0 ↔
      orient (point (i/2)) (point (j/2)) (point (k/2)) < 0) := by
  have h1 := bit_error_bound i j ((point (k/2)).y-(point (i/2)).y) B (by omega)
  have h2 := bit_error_bound i k ((point (j/2)).y-(point (i/2)).y) B (by omega)
  have he := split_orientation_identity point L i j k
  by_cases hp : 0 < orient (point (i/2)) (point (j/2)) (point (k/2))
  · have hm := Int.mul_le_mul_of_nonneg_left (show 1 ≤ orient (point (i/2)) (point (j/2)) (point (k/2)) by omega) (show 0 ≤ L by omega)
    rw [Int.mul_one] at hm
    omega
  · have hm := Int.mul_le_mul_of_nonneg_left (show orient (point (i/2)) (point (j/2)) (point (k/2)) ≤ -1 by omega) (show 0 ≤ L by omega)
    rw [Int.mul_neg,Int.mul_one] at hm
    omega

theorem split_preserves_crossing (n : Nat) (point : Nat → Point) (L B : Int)
    (hL : 2 ≤ L) (hlarge : 4*B < L) (hB : 0 ≤ B)
    (hy : ∀ i, i < n → -B ≤ (point i).y ∧ (point i).y ≤ B)
    (hx : ∀ i j, i < j → j < n → (point i).x < (point j).x)
    (hgen : ∀ i j k, i < n → j < n → k < n → i ≠ j → i ≠ k → j ≠ k →
       orient (point i) (point j) (point k) ≠ 0)
    {a b : Nat × Nat} (ha : a.1 < a.2) (hb : b.1 < b.2)
    (haN : a.2 < n) (hbN : b.2 < n)
    (hc : ProperCross (splitPoint point L (splitPair a).1) (splitPoint point L (splitPair a).2)
      (splitPoint point L (splitPair b).1) (splitPoint point L (splitPair b).2)) :
    ProperCross (point a.1) (point a.2) (point b.1) (point b.2) := by
  obtain ⟨h1,h2,h3,h4⟩ := split_cross_distinct (splitPoint point L) n
    (splitPoint_x_order n point L hL hx) ha hb haN hbN hc
  have sign : ∀ i j k, i/2 < n → j/2 < n → k/2 < n →
    i/2 ≠ j/2 → i/2 ≠ k/2 → j/2 ≠ k/2 →
    (0 < orient (splitPoint point L i) (splitPoint point L j) (splitPoint point L k) ↔
      0 < orient (point (i/2)) (point (j/2)) (point (k/2))) ∧
    (orient (splitPoint point L i) (splitPoint point L j) (splitPoint point L k) < 0 ↔
      orient (point (i/2)) (point (j/2)) (point (k/2)) < 0) := by
    intro i j k hi hj hk hne1 hne2 hne3
    exact split_orientation_sign point L B i j k hlarge hB (hy _ hi) (hy _ hj) (hy _ hk)
      (hgen _ _ _ hi hj hk hne1 hne2 hne3)
  have sa := sign (2*a.1+1) (2*a.2) (2*b.1+1) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  have sb := sign (2*a.1+1) (2*a.2) (2*b.2) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  have sc := sign (2*b.1+1) (2*b.2) (2*a.1+1) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  have sd := sign (2*b.1+1) (2*b.2) (2*a.2) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  have hdiv : ∀ u : Nat, (2*u+1)/2=u ∧ (2*u)/2=u := by intro u; omega
  simp only [(hdiv _).1,(hdiv _).2] at sa sb sc sd
  simp only [splitPair,ProperCross,Opp] at hc ⊢
  rw [sa.1,sa.2,sb.1,sb.2,sc.1,sc.2,sd.1,sd.2] at hc
  exact hc

theorem orient_swap (a b c : Point) : orient b a c = - orient a b c := by
  simp [orient,det,sub,Int.mul_sub,Int.sub_mul,Int.mul_comm]
  omega

theorem cross_reverse_first (a b c d : Point) :
    ProperCross b a c d ↔ ProperCross a b c d := by
  unfold ProperCross Opp
  rw [orient_swap a b c,orient_swap a b d]
  omega

theorem cross_reverse_second (a b c d : Point) :
    ProperCross a b d c ↔ ProperCross a b c d := by
  unfold ProperCross Opp
  rw [orient_swap c d a,orient_swap c d b]
  omega

def normalize (a : Nat × Nat) : Nat × Nat :=
  if a.1 < a.2 then a else (a.2,a.1)

theorem normalize_order (a : Nat × Nat) (h : a.1 ≠ a.2) :
    (normalize a).1 < (normalize a).2 := by
  unfold normalize
  split <;> simp_all <;> omega

theorem cross_normalize (q : Nat → Point) (a b : Nat × Nat) :
    ProperCross (q (normalize a).1) (q (normalize a).2)
      (q (normalize b).1) (q (normalize b).2) ↔
    ProperCross (q a.1) (q a.2) (q b.1) (q b.2) := by
  unfold normalize
  split <;> split <;> simp only
  · exact cross_reverse_second _ _ _ _
  · exact cross_reverse_first _ _ _ _
  · exact (cross_reverse_first _ _ _ _).trans (cross_reverse_second _ _ _ _)

def boundedSplitEdge (n : Nat) (edge : Nat → Nat → Bool) (u v : Nat) : Bool :=
  decide (u < 2*n ∧ v < 2*n) && splitEdge edge u v

theorem boundedSplit_symm (n : Nat) (edge : Nat → Nat → Bool) (u v : Nat) :
    boundedSplitEdge n edge u v = boundedSplitEdge n edge v u := by
  unfold boundedSplitEdge
  rw [splitEdge_symm edge u v]
  simp [and_comm]

theorem boundedSplit_count (n : Nat) (edge : Nat → Nat → Bool) :
    (vertexEdges n (boundedSplitEdge n edge)).length = (origEdges n edge).length := by
  have h1 := nodup_subset_length _ _ (vertexEdges_nodup n (boundedSplitEdge n edge))
    (fun a ha => by
      obtain ⟨hord,hbound,he⟩ := (mem_vertexEdges n _ a).mp ha
      exact (mem_vertexEdges n (splitEdge edge) a).mpr
        ⟨hord,hbound,(show decide (a.1 < 2*n ∧ a.2 < 2*n) = true ∧ splitEdge edge a.1 a.2 = true by simpa [boundedSplitEdge,Bool.and_eq_true] using he).2⟩)
  have h2 := nodup_subset_length _ _ (vertexEdges_nodup n (splitEdge edge))
    (fun a ha => by
      obtain ⟨hord,hbound,he⟩ := (mem_vertexEdges n _ a).mp ha
      exact (mem_vertexEdges n (boundedSplitEdge n edge) a).mpr
        ⟨hord,hbound,by simp [boundedSplitEdge,show a.1 < 2*n by omega,hbound,he]⟩)
  have h3 := split_edge_count n edge
  omega

theorem boundedSplit_normalize (n : Nat) (edge : Nat → Nat → Bool) (a : Nat × Nat)
    (he : boundedSplitEdge n edge a.1 a.2 = true) :
    normalize a ∈ vertexEdges n (splitEdge edge) := by
  have hb : decide (a.1 < 2*n ∧ a.2 < 2*n) = true ∧ splitEdge edge a.1 a.2 = true := by
    simpa [boundedSplitEdge,Bool.and_eq_true] using he
  have hbounds := of_decide_eq_true hb.1
  have hsplit := hb.2
  unfold normalize
  split
  · rename_i h
    exact (mem_vertexEdges n _ a).mpr ⟨h,hbounds.2,hsplit⟩
  · rename_i h
    have hrev : a.2 < a.1 := by
      by_cases hn : a.2 < a.1
      · exact hn
      · simp [splitEdge,h,hn] at hsplit
    exact (mem_vertexEdges n _ (a.2,a.1)).mpr
      ⟨hrev,hbounds.1,by rw [splitEdge_symm]; exact hsplit⟩

def originalOf (a : Nat × Nat) : Nat × Nat := collapsePair (normalize a)

theorem originalOf_mem (n : Nat) (edge : Nat → Nat → Bool) (a : Nat × Nat)
    (he : boundedSplitEdge n edge a.1 a.2 = true) :
    originalOf a ∈ origEdges n edge ∧ splitPair (originalOf a) = normalize a := by
  obtain ⟨b,hb,hba⟩ := List.mem_map.mp
    ((split_edge_membership n edge (normalize a)).mp (boundedSplit_normalize n edge a he))
  have hh := congrArg collapsePair hba
  rw [collapse_split] at hh
  exact ⟨by simpa [originalOf,← hh] using hb,by simp [originalOf,← hh,hba]⟩

theorem split_family_free (n k : Nat) (point q : Nat → Point) (edge : Nat → Nat → Bool)
    (hx : ∀ i j, i < j → j < 2*n → (q i).x < (q j).x)
    (hpres : ∀ a b : Nat × Nat, a ∈ origEdges n edge → b ∈ origEdges n edge →
      ProperCross (q (splitPair a).1) (q (splitPair a).2) (q (splitPair b).1) (q (splitPair b).2) →
      ProperCross (point a.1) (point a.2) (point b.1) (point b.2))
    (hfree : ∀ es : List (Nat × Nat), es.Nodup → (∀ a ∈ es, a ∈ origEdges n edge) →
      es.Pairwise (fun a b => ProperCross (point a.1) (point a.2) (point b.1) (point b.2)) →
      es.length < k) :
    ∀ es : List (Nat × Nat), es.Nodup →
      (∀ a ∈ es, boundedSplitEdge n edge a.1 a.2 = true) →
      es.Pairwise (fun a b => ProperCross (q a.1) (q a.2) (q b.1) (q b.2)) →
      es.length < k := by
  intro es _ he hp
  let os := es.map originalOf
  have hmem : ∀ a ∈ os, a ∈ origEdges n edge := by
    intro a ha
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp ha
    exact (originalOf_mem n edge b (he b hb)).1
  have hpair : os.Pairwise (fun a b => ProperCross (point a.1) (point a.2) (point b.1) (point b.2)) := by
    simp only [os,List.pairwise_map]
    apply List.Pairwise.imp_of_mem _ hp
    intro a b ha hb hc
    obtain ⟨ha1,ha2⟩ := originalOf_mem n edge a (he a ha)
    obtain ⟨hb1,hb2⟩ := originalOf_mem n edge b (he b hb)
    apply hpres _ _ ha1 hb1
    rw [ha2,hb2]
    exact (cross_normalize q a b).mpr hc
  have hn : os.Nodup := by
    apply List.Pairwise.imp _ hpair
    intro a b hab heq
    subst b
    exact PSS.Trace.opp_ne_zero_left hab.1 (PSS.Trace.orient_self_left _ _)
  have h := hfree os hn hmem hpair
  simpa [os] using h

theorem integer_split_exists (n k : Nat) (point : Nat → Point) (edge : Nat → Nat → Bool)
    (hx : ∀ i j, i < j → j < n → (point i).x < (point j).x)
    (hgen : ∀ i j l, i < n → j < n → l < n → i ≠ j → i ≠ l → j ≠ l →
       orient (point i) (point j) (point l) ≠ 0)
    (hfree : ∀ es : List (Nat × Nat), es.Nodup → (∀ a ∈ es, a ∈ origEdges n edge) →
      es.Pairwise (fun a b => ProperCross (point a.1) (point a.2) (point b.1) (point b.2)) →
      es.length < k) :
    ∃ q : Nat → Point,
      (∀ i j, i < j → j < 2*n → (q i).x < (q j).x) ∧
      (∀ es : List (Nat × Nat), es.Nodup →
       (∀ a ∈ es, boundedSplitEdge n edge a.1 a.2 = true) →
       es.Pairwise (fun a b => ProperCross (q a.1) (q a.2) (q b.1) (q b.2)) →
       es.length < k) ∧
      (vertexEdges n (boundedSplitEdge n edge)).length = (origEdges n edge).length := by
  obtain ⟨B,hB,hy⟩ := PSS.Paper.finite_abs_bound (fun i => (point i).y) n
  let L := 4*B+2
  have hL : 2 ≤ L := by dsimp [L]; omega
  have hlarge : 4*B < L := by dsimp [L]; omega
  have hx' := splitPoint_x_order n point L hL hx
  refine ⟨splitPoint point L,hx',?_,boundedSplit_count n edge⟩
  apply split_family_free n k point (splitPoint point L) edge hx' _ hfree
  intro a b ha hb hc
  obtain ⟨ha1,ha2⟩ := (mem_allPairs n a.1 a.2).mp (List.mem_filter.mp ha).1
  obtain ⟨hb1,hb2⟩ := (mem_allPairs n b.1 b.2).mp (List.mem_filter.mp hb).1
  exact split_preserves_crossing n point L B hL hlarge hB hy hx hgen ha2 hb2 ha1 hb1 hc

#print axioms collapse_split
#print axioms splitPair_injective
#print axioms splitEdge_symm
#print axioms splitEdge_roles
#print axioms splitEdge_original_order
#print axioms origEdges_nodup
#print axioms split_edge_membership
#print axioms split_edge_count
#print axioms crossing_overlap_x
#print axioms split_cross_distinct
#print axioms splitPoint_x_order
#print axioms split_orientation_identity
#print axioms bit_error_bound
#print axioms split_orientation_sign
#print axioms split_preserves_crossing
#print axioms orient_swap
#print axioms cross_reverse_first
#print axioms cross_reverse_second
#print axioms normalize_order
#print axioms cross_normalize
#print axioms boundedSplit_symm
#print axioms boundedSplit_count
#print axioms boundedSplit_normalize
#print axioms originalOf_mem
#print axioms split_family_free
#print axioms integer_split_exists
end PSS.Split
