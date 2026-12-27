import Std

namespace ScaleCube

/-- A vertex of depth `d` is a bit followed by a vertex of depth `d - 1`. -/
abbrev Vertex : Nat → Type
  | 0 => Unit
  | d + 1 => Bool × Vertex d

/-- Each edge is oriented from the zero bit to the one bit in its changing
coordinate. At a given depth it either crosses the two halves, or lies in
one half and is an edge there. -/
def Edge : Nat → Type
  | 0 => Empty
  | d + 1 => Sum (Vertex d) (Bool × Edge d)

abbrev Flow (d : Nat) := Edge d → Int

def source : (d : Nat) → Edge d → Vertex d
  | 0, edge => nomatch edge
  | _ + 1, .inl v => (false, v)
  | d + 1, .inr (side, edge) => (side, source d edge)

def target : (d : Nat) → Edge d → Vertex d
  | 0, edge => nomatch edge
  | _ + 1, .inl v => (true, v)
  | d + 1, .inr (side, edge) => (side, target d edge)

def vertexSum : (d : Nat) → (Vertex d → Int) → Int
  | 0, f => f ()
  | d + 1, f => vertexSum d (fun v => f (false, v)) + vertexSum d (fun v => f (true, v))

/-- Net outflow consists of the outflow within the vertex's half and the
signed contribution of its unique edge crossing from one half to the other. -/
def divergence : (d : Nat) → Flow d → Vertex d → Int
  | 0, _, _ => 0
  | d + 1, f, (false, v) => divergence d (fun e => f (.inr (false, e))) v + f (.inl v)
  | d + 1, f, (true, v) => divergence d (fun e => f (.inr (true, e))) v - f (.inl v)

def RangeAtMost (d : Nat) (f : Vertex d → Int) (bound : Int) : Prop :=
  ∀ x y, f x - f y ≤ bound

private theorem vertexSum_zero (d : Nat) : vertexSum d (fun _ => 0) = 0 := by
  induction d with
  | zero => rfl
  | succ d ih => simp [vertexSum, ih]

private theorem vertexSum_add (d : Nat) (f g : Vertex d → Int) :
    vertexSum d (fun v => f v + g v) = vertexSum d f + vertexSum d g := by
  induction d with
  | zero => rfl
  | succ d ih =>
    simp only [vertexSum, ih]
    omega

private theorem vertexSum_sub (d : Nat) (f g : Vertex d → Int) :
    vertexSum d (fun v => f v - g v) = vertexSum d f - vertexSum d g := by
  induction d with
  | zero => rfl
  | succ d ih =>
    simp only [vertexSum, ih]
    omega

private theorem vertexSum_strictMono (d : Nat) (f g : Vertex d → Int)
    (order : ∀ v, f v < g v) : vertexSum d f < vertexSum d g := by
  induction d with
  | zero => exact order ()
  | succ d ih =>
    have left := ih (fun v => f (false, v)) (fun v => g (false, v)) (fun v => order (false, v))
    have right := ih (fun v => f (true, v)) (fun v => g (true, v)) (fun v => order (true, v))
    simp only [vertexSum]
    omega

private def half (s : Int) : Bool → Int
  | false => s / 2
  | true => s - s / 2

/-- Distribute an integer by taking its floor and ceiling halves at each split.
This definition works for negative totals as well. -/
def distribute : (d : Nat) → Int → Vertex d → Int
  | 0, total, _ => total
  | d + 1, total, (side, v) => distribute d (half total side) v

theorem distribute_sum (d : Nat) (total : Int) :
    vertexSum d (distribute d total) = total := by
  induction d generalizing total with
  | zero => rfl
  | succ d ih =>
    simp only [vertexSum, distribute, ih, half]
    omega

private theorem half_difference {s t : Int} (close : s - t ≤ 1) (x y : Bool) :
    half s x - half t y ≤ 1 := by
  cases x <;> cases y <;> simp only [half] <;> omega

/-- Two allocations whose totals differ by at most one in the indicated
direction have leaf values differing by at most one in that direction. -/
theorem distribute_difference (d : Nat) (s t : Int) (close : s - t ≤ 1)
    (x y : Vertex d) : distribute d s x - distribute d t y ≤ 1 := by
  induction d generalizing s t with
  | zero => exact close
  | succ d ih =>
    obtain ⟨sideX, x⟩ := x
    obtain ⟨sideY, y⟩ := y
    exact ih _ _ (half_difference close sideX sideY) x y

theorem zero_sum_abs_bounds (d : Nat) (f : Vertex d → Int) (R : Int)
    (sumZero : vertexSum d f = 0) (within : RangeAtMost d f R) :
    ∀ v, -R ≤ f v ∧ f v ≤ R := by
  intro v
  constructor
  · by_cases bound : -R ≤ f v
    · exact bound
    · have allNegative (y : Vertex d) : f y < 0 := by
        have hy := within y v
        omega
      have totalNegative := vertexSum_strictMono d f (fun _ => 0) allNegative
      rw [sumZero, vertexSum_zero] at totalNegative
      omega
  · by_cases bound : f v ≤ R
    · exact bound
    · have allPositive (y : Vertex d) : 0 < f y := by
        have hy := within v y
        omega
      have totalPositive := vertexSum_strictMono d (fun _ => 0) f allPositive
      rw [sumZero, vertexSum_zero] at totalPositive
      omega

theorem distribute_abs_bounds (d : Nat) (f : Vertex d → Int) (R : Int)
    (bounded : ∀ v, -R ≤ f v ∧ f v ≤ R) :
    ∀ v, -(R + 1) ≤ distribute d (vertexSum d f) v ∧
      distribute d (vertexSum d f) v ≤ R + 1 := by
  let send := distribute d (vertexSum d f)
  have close (x y : Vertex d) : send x - send y ≤ 1 := distribute_difference d _ _ (by omega) x y
  intro v
  change -(R + 1) ≤ send v ∧ send v ≤ R + 1
  constructor
  · by_cases bound : -(R + 1) ≤ send v
    · exact bound
    · have smaller (y : Vertex d) : send y < f y := by
        have diff := close y v
        have lower := (bounded y).1
        omega
      have totalSmaller := vertexSum_strictMono d send f smaller
      change vertexSum d (distribute d (vertexSum d f)) < vertexSum d f at totalSmaller
      rw [distribute_sum] at totalSmaller
      omega
  · by_cases bound : send v ≤ R + 1
    · exact bound
    · have larger (y : Vertex d) : f y < send y := by
        have diff := close v y
        have upper := (bounded y).2
        omega
      have totalLarger := vertexSum_strictMono d f send larger
      change vertexSum d f < vertexSum d (distribute d (vertexSum d f)) at totalLarger
      rw [distribute_sum] at totalLarger
      omega

private def joinFlows {d : Nat} (cross : Vertex d → Int) (left right : Flow d) : Flow (d + 1)
  | .inl v => cross v
  | .inr (false, e) => left e
  | .inr (true, e) => right e

/-- Integral demands of total zero and range at most `R` have a flow on
the depth-`d` cube with the stated divergence and magnitudes at most `R+d`. -/
theorem exists_integer_cube_flow (d : Nat) (demand : Vertex d → Int) (R : Int)
    (sumZero : vertexSum d demand = 0) (within : RangeAtMost d demand R) :
    ∃ flow : Flow d, (∀ v, divergence d flow v = demand v) ∧
      ∀ e, -(R + (d : Int)) ≤ flow e ∧ flow e ≤ R + (d : Int) := by
  induction d generalizing R with
  | zero =>
    refine ⟨(fun edge => nomatch edge), ?_, ?_⟩
    · intro v
      cases v
      exact sumZero.symm
    · intro edge
      nomatch edge
  | succ d ih =>
    let left : Vertex d → Int := fun v => demand (false, v)
    let right : Vertex d → Int := fun v => demand (true, v)
    let cross := distribute d (vertexSum d left)
    let leftRest : Vertex d → Int := fun v => left v - cross v
    let rightRest : Vertex d → Int := fun v => right v + cross v
    have total : vertexSum d left + vertexSum d right = 0 := sumZero
    have crossTotal : vertexSum d cross = vertexSum d left := distribute_sum d _
    have leftZero : vertexSum d leftRest = 0 := by
      simp only [leftRest, vertexSum_sub, crossTotal, Int.sub_self]
    have rightZero : vertexSum d rightRest = 0 := by
      simp only [rightRest, vertexSum_add, crossTotal]
      omega
    have close (x y : Vertex d) : cross x - cross y ≤ 1 :=
      distribute_difference d _ _ (by omega) x y
    have leftRange : RangeAtMost d leftRest (R + 1) := by
      intro x y
      have before : left x - left y ≤ R := within (false, x) (false, y)
      have extra := close y x
      dsimp only [leftRest]
      omega
    have rightRange : RangeAtMost d rightRest (R + 1) := by
      intro x y
      have before : right x - right y ≤ R := within (true, x) (true, y)
      have extra := close x y
      dsimp only [rightRest]
      omega
    have crossBound : ∀ v, -(R + 1) ≤ cross v ∧ cross v ≤ R + 1 :=
      distribute_abs_bounds d left R (fun v => zero_sum_abs_bounds _ _ _ sumZero within (false, v))
    obtain ⟨leftFlow, leftDiv, leftBound⟩ := ih leftRest (R + 1) leftZero leftRange
    obtain ⟨rightFlow, rightDiv, rightBound⟩ := ih rightRest (R + 1) rightZero rightRange
    refine ⟨joinFlows cross leftFlow rightFlow, ?_, ?_⟩
    · rintro ⟨side, v⟩
      cases side
      · change divergence d leftFlow v + cross v = left v
        rw [leftDiv]
        dsimp only [leftRest]
        omega
      · change divergence d rightFlow v - cross v = right v
        rw [rightDiv]
        dsimp only [rightRest]
        omega
    · rintro (v | ⟨side, e⟩)
      · change -(R + ((d + 1 : Nat) : Int)) ≤ cross v ∧ cross v ≤ R + ((d + 1 : Nat) : Int)
        have bound := crossBound v
        omega
      · cases side
        · have bound := leftBound e
          change -(R + ((d + 1 : Nat) : Int)) ≤ leftFlow e ∧ leftFlow e ≤ R + ((d + 1 : Nat) : Int)
          omega
        · have bound := rightBound e
          change -(R + ((d + 1 : Nat) : Int)) ≤ rightFlow e ∧ rightFlow e ≤ R + ((d + 1 : Nat) : Int)
          omega

instance vertexDecEq (d : Nat) : DecidableEq (Vertex d) :=
  match d with
  | 0 => inferInstanceAs (DecidableEq Unit)
  | d + 1 =>
    letI : DecidableEq (Vertex d) := vertexDecEq d
    inferInstanceAs (DecidableEq (Bool × Vertex d))

private theorem vertex_pair_eq {d : Nat} (s t : Bool) (v w : Vertex d) :
    ((s, v) : Vertex (d + 1)) = (t, w) ↔ s = t ∧ v = w := by
  constructor
  · intro same
    exact ⟨congrArg (fun x : Vertex (d + 1) => x.1) same,
      congrArg (fun x : Vertex (d + 1) => x.2) same⟩
  · rintro ⟨rfl, rfl⟩
    rfl

def edgeSum : (d : Nat) → (Edge d → Int) → Int
  | 0, _ => 0
  | d + 1, f => vertexSum d (fun v => f (.inl v)) +
    edgeSum d (fun e => f (.inr (false, e))) +
    edgeSum d (fun e => f (.inr (true, e)))

private theorem edgeSum_zero (d : Nat) : edgeSum d (fun _ => 0) = 0 := by
  induction d with
  | zero => rfl
  | succ d ih => simp [edgeSum, ih, vertexSum_zero]

private theorem vertexSum_point (d : Nat) (point : Vertex d) (f : Vertex d → Int) :
    vertexSum d (fun v => if v = point then f v else 0) = f point := by
  induction d with
  | zero => cases point; rfl
  | succ d ih =>
    obtain ⟨side, point⟩ := point
    cases side <;> simp [vertexSum, vertex_pair_eq (d := d), ih, vertexSum_zero]

def signedIncidence (d : Nat) (f : Flow d) (point : Vertex d) (edge : Edge d) : Int :=
  (if source d edge = point then f edge else 0) -
    (if target d edge = point then f edge else 0)

private theorem incidence_cross (d : Nat) (f : Flow (d + 1)) (side : Bool) (v w : Vertex d) :
    signedIncidence (d + 1) f (side, v) (.inl w) =
      if w = v then if side then - f (.inl w) else f (.inl w) else 0 := by
  cases side <;> by_cases h : w = v <;>
    simp [signedIncidence, source, target, vertex_pair_eq (d := d), h]

private theorem incidence_same_half (d : Nat) (f : Flow (d + 1))
    (side : Bool) (v : Vertex d) (e : Edge d) :
    signedIncidence (d + 1) f (side, v) (.inr (side, e)) =
      signedIncidence d (fun edge => f (.inr (side, edge))) v e := by
  simp [signedIncidence, source, target, vertex_pair_eq (d := d)]

private theorem incidence_other_half (d : Nat) (f : Flow (d + 1))
    {vertexSide edgeSide : Bool} (distinct : edgeSide ≠ vertexSide) (v : Vertex d) (e : Edge d) :
    signedIncidence (d + 1) f (vertexSide, v) (.inr (edgeSide, e)) = 0 := by
  simp [signedIncidence, source, target, vertex_pair_eq (d := d), distinct]

/-- Recursive divergence agrees with the signed outflow summed over all edges. -/
theorem divergence_eq_edgeSum (d : Nat) (f : Flow d) (point : Vertex d) :
    divergence d f point = edgeSum d (signedIncidence d f point) := by
  induction d with
  | zero => rfl
  | succ d ih =>
    obtain ⟨side, v⟩ := point
    cases side <;>
      simp [divergence, edgeSum, incidence_cross, incidence_same_half, incidence_other_half,
        edgeSum_zero, vertexSum_point, ← ih] <;> omega

/-- Two bit vectors are adjacent exactly when they differ in one coordinate. -/
def Adjacent : (d : Nat) → Vertex d → Vertex d → Prop
  | 0, _, _ => False
  | d + 1, (leftBit, v), (rightBit, w) =>
    (leftBit ≠ rightBit ∧ v = w) ∨ (leftBit = rightBit ∧ Adjacent d v w)

theorem adjacent_of_edge (d : Nat) (edge : Edge d) : Adjacent d (source d edge) (target d edge) := by
  induction d with
  | zero => nomatch edge
  | succ d ih =>
    rcases edge with v | ⟨side, e⟩
    · exact Or.inl ⟨by decide, rfl⟩
    · exact Or.inr ⟨rfl, ih e⟩

private theorem adjacent_symm (d : Nat) (a b : Vertex d) (adjacent : Adjacent d a b) :
    Adjacent d b a := by
  induction d with
  | zero => exact adjacent
  | succ d ih =>
    obtain ⟨leftBit, v⟩ := a
    obtain ⟨rightBit, w⟩ := b
    rcases adjacent with ⟨different, sameTail⟩ | ⟨sameBit, adjacentTail⟩
    · exact Or.inl ⟨Ne.symm different, sameTail.symm⟩
    · exact Or.inr ⟨sameBit.symm, ih v w adjacentTail⟩

theorem adjacent_iff_edge (d : Nat) (a b : Vertex d) :
    Adjacent d a b ↔ ∃ e : Edge d,
      (source d e = a ∧ target d e = b) ∨ (source d e = b ∧ target d e = a) := by
  constructor
  · intro adjacent
    induction d with
    | zero => exact False.elim adjacent
    | succ d ih =>
      obtain ⟨leftBit, v⟩ := a
      obtain ⟨rightBit, w⟩ := b
      rcases adjacent with ⟨different, sameTail⟩ | ⟨sameBit, adjacentTail⟩
      · subst w
        cases leftBit <;> cases rightBit
        · exact False.elim (different rfl)
        · exact ⟨Sum.inl v, Or.inl ⟨rfl, rfl⟩⟩
        · exact ⟨Sum.inl v, Or.inr ⟨rfl, rfl⟩⟩
        · exact False.elim (different rfl)
      · subst rightBit
        obtain ⟨e, ends⟩ := ih v w adjacentTail
        refine ⟨Sum.inr (leftBit, e), ?_⟩
        rcases ends with ⟨hs, ht⟩ | ⟨hs, ht⟩
        · exact Or.inl ⟨congrArg (fun x : Vertex d => (leftBit, x)) hs,
            congrArg (fun x : Vertex d => (leftBit, x)) ht⟩
        · exact Or.inr ⟨congrArg (fun x : Vertex d => (leftBit, x)) hs,
            congrArg (fun x : Vertex d => (leftBit, x)) ht⟩
  · rintro ⟨e, ⟨hsource, htarget⟩ | ⟨hsource, htarget⟩⟩
    · rw [← hsource, ← htarget]
      exact adjacent_of_edge d e
    · rw [← hsource, ← htarget]
      exact adjacent_symm _ _ _ (adjacent_of_edge d e)

/-- The cube flow stated using the signed incidence sum and absolute values. -/
theorem exists_integer_cube_flow_incidence (d : Nat) (demand : Vertex d → Int) (R : Int)
    (sumZero : vertexSum d demand = 0) (within : RangeAtMost d demand R) :
    ∃ flow : Flow d,
      (∀ v, edgeSum d (signedIncidence d flow v) = demand v) ∧
      (∀ e, ((flow e).natAbs : Int) ≤ R + (d : Int)) := by
  obtain ⟨flow, outflow, bound⟩ := exists_integer_cube_flow d demand R sumZero within
  refine ⟨flow, ?_, ?_⟩
  · intro v
    exact (divergence_eq_edgeSum d flow v).symm.trans (outflow v)
  · intro e
    obtain ⟨lower, upper⟩ := bound e
    by_cases nonnegative : 0 ≤ flow e
    · rwa [Int.natAbs_of_nonneg nonnegative]
    · have absNeg := Int.natAbs_of_nonneg (show 0 ≤ -(flow e) by omega)
      rw [Int.natAbs_neg] at absNeg
      omega

#print axioms distribute_sum
#print axioms distribute_difference
#print axioms zero_sum_abs_bounds
#print axioms distribute_abs_bounds
#print axioms exists_integer_cube_flow
#print axioms divergence_eq_edgeSum
#print axioms adjacent_of_edge
#print axioms adjacent_iff_edge
#print axioms exists_integer_cube_flow_incidence

end ScaleCube
