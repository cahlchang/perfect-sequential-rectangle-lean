import Staggered
import Collar

namespace ScaleStaggeredBoard

open ScaleGrid ScaleStaggered

/-- Only the first and last cuts on each inner line need to be bounded
by the walls. The inner cuts themselves are ordered by their side lengths. -/
structure WallBounds (k first step : Nat) (frame : Rect) (xOrigin yOrigin : Int) : Prop where
  left : ∀ c < k, frame.left ≤ rowCut k first step (rowStart k first step xOrigin) c 0
  right : ∀ c < k, rowCut k first step (rowStart k first step xOrigin) c k ≤ frame.right
  bottom : ∀ a < k, frame.bottom ≤ columnCut k first step (columnStart k first step yOrigin) a 0
  top : ∀ a < k, columnCut k first step (columnStart k first step yOrigin) a k ≤ frame.top

/-- The first and last inner lines are copied into the two collar lines. -/
def innerLine (k line : Nat) : Nat := min (line - 1) (k - 1)

private theorem innerLine_lt {k : Nat} (positive : 0 < k) (j : Nat) : innerLine k j < k := by
  unfold innerLine
  exact Nat.lt_of_le_of_lt (Nat.min_le_right ..) (by omega)

private theorem innerLine_interior {k j : Nat} (inside : j < k) : innerLine k (j + 1) = j := by
  simp only [innerLine, Nat.add_sub_cancel]
  exact Nat.min_eq_left (by omega)

private theorem innerLine_lower (k : Nat) : innerLine k 1 = innerLine k 0 := by simp [innerLine]

private theorem innerLine_upper (k : Nat) : innerLine k (k + 1) = innerLine k k := by
  simp only [innerLine, Nat.add_sub_cancel, Nat.min_self]
  exact Nat.min_eq_right (Nat.sub_le ..)

/-- There are `k+2` cells per axis. Cut indices `0` and `k+2` are
the walls; cut indices `1` through `k+1` are copied from the inner board. -/
def paddedCut (k : Nat) (low high : Int) (cut : Nat → Nat → Int) (position line : Nat) : Int :=
  if position = 0 then low
  else if position = k + 2 then high
  else cut (innerLine k line) (position - 1)

private theorem padded_middle (k : Nat) (low high : Int) (cut : Nat → Nat → Int) (i j : Nat)
    (positive : 0 < i) (inside : i < k + 2) :
    paddedCut k low high cut i j = cut (innerLine k j) (i - 1) := by
  simp [paddedCut, Nat.ne_of_gt positive, Nat.ne_of_lt inside]

private theorem padded_inner (k : Nat) (low high : Int) (cut : Nat → Nat → Int) (i j : Nat)
    (hi : i ≤ k) (hj : j < k) : paddedCut k low high cut (i + 1) (j + 1) = cut j i := by
  rw [padded_middle k low high cut (i + 1) (j + 1) (by omega) (by omega),
    innerLine_interior hj, Nat.add_sub_cancel]

private theorem padded_interior_indices (k : Nat) (low high : Int) (cut : Nat → Nat → Int) (i j : Nat)
    (iPos : 0 < i) (iBound : i ≤ k + 1) (jPos : 0 < j) (jBound : j ≤ k) :
    paddedCut k low high cut i j = cut (j - 1) (i - 1) := by
  have sameLine : innerLine k j = j - 1 := Nat.min_eq_left (by omega)
  rw [padded_middle k low high cut i j iPos (by omega), sameLine]

private theorem padded_same_line (k : Nat) (low high : Int) (cut : Nat → Nat → Int) (i j j' : Nat)
    (eq : innerLine k j = innerLine k j') : paddedCut k low high cut i j = paddedCut k low high cut i j' := by
  simp [paddedCut, eq]

private theorem padded_ordered (k : Nat) (positive : 0 < k) (low high : Int) (cut : Nat → Nat → Int)
    (inner : ∀ a c, a < k → c < k → cut c a ≤ cut c (a + 1))
    (lower : ∀ c < k, low ≤ cut c 0) (upper : ∀ c < k, cut c k ≤ high)
    (i j : Nat) (hi : i < k + 2) : paddedCut k low high cut i j ≤ paddedCut k low high cut (i + 1) j := by
  have lineBound := innerLine_lt positive j
  by_cases atLeft : i = 0
  · subst i
    rw [padded_middle k low high cut 1 j (by omega) (by omega)]
    simpa only [paddedCut, ite_true, Nat.reduceSub] using lower (innerLine k j) lineBound
  · by_cases atRight : i = k + 1
    · subst i
      rw [padded_middle k low high cut (k + 1) j (by omega) (by omega), Nat.add_sub_cancel]
      simpa [paddedCut] using upper (innerLine k j) lineBound
    · rw [padded_middle k low high cut i j (by omega) hi,
        padded_middle k low high cut (i + 1) j (by omega) (by omega)]
      rw [show i + 1 - 1 = i - 1 + 1 by omega]
      exact inner (i - 1) (innerLine k j) (by omega) lineBound

private theorem rowCut_ordered (k first step : Nat) (xOrigin : Int) (a c : Nat) :
    rowCut k first step (rowStart k first step xOrigin) c a ≤
      rowCut k first step (rowStart k first step xOrigin) c (a + 1) := by
  rw [rowCut]
  have nonnegative : 0 ≤ side k first step a c := by unfold side; exact Int.natCast_nonneg _
  omega

private theorem columnCut_ordered (k first step : Nat) (yOrigin : Int) (a c : Nat) :
    columnCut k first step (columnStart k first step yOrigin) a c ≤
      columnCut k first step (columnStart k first step yOrigin) a (c + 1) := by
  rw [columnCut]
  have nonnegative : 0 ≤ side k first step a c := by unfold side; exact Int.natCast_nonneg _
  omega

/-- The board consists of `k` inner rows and columns plus a collar on all four sides. -/
def board (k first step : Nat) (positive : 0 < k) (frame : Rect) (xOrigin yOrigin : Int)
    (walls : WallBounds k first step frame xOrigin yOrigin) : ScaleCollar.Grid (k + 1) (k + 1) where
  frame := frame
  x := paddedCut k frame.left frame.right (rowCut k first step (rowStart k first step xOrigin))
  y i j := paddedCut k frame.bottom frame.top (columnCut k first step (columnStart k first step yOrigin)) j i
  xOrdered i hi j _ := padded_ordered k positive frame.left frame.right _
    (fun a c _ _ => rowCut_ordered k first step xOrigin a c) walls.left walls.right i j hi
  yOrdered i _ j hj := padded_ordered k positive frame.bottom frame.top _
    (fun c a _ _ => columnCut_ordered k first step yOrigin a c) walls.bottom walls.top j i hj
  leftWall := by intro j hj; simp [paddedCut]
  rightWall := by intro j hj; simp [paddedCut]
  bottomWall := by intro i hi; simp [paddedCut]
  topWall := by intro i hi; simp [paddedCut]

/-- Interior joints inherit the alternate alignment. A joint bordering a
collar has aligned cuts because two adjacent lines are copies. -/
theorem board_joint_aligned (k first step : Nat) (positive : 0 < k) (frame : Rect) (xOrigin yOrigin : Int)
    (walls : WallBounds k first step frame xOrigin yOrigin) (i j : Nat) (hi : i < k + 1) (hj : j < k + 1) :
    let g := board k first step positive frame xOrigin yOrigin walls
    g.x (i + 1) (j + 1) = g.x (i + 1) j ∨ g.y (i + 1) (j + 1) = g.y i (j + 1) := by
  dsimp only [board]
  let horizontal := rowCut k first step (rowStart k first step xOrigin)
  let vertical := columnCut k first step (columnStart k first step yOrigin)
  change paddedCut k frame.left frame.right horizontal (i + 1) (j + 1) =
    paddedCut k frame.left frame.right horizontal (i + 1) j ∨
    paddedCut k frame.bottom frame.top vertical (j + 1) (i + 1) =
      paddedCut k frame.bottom frame.top vertical (j + 1) i
  by_cases bottom : j = 0
  · subst j
    exact .inl (padded_same_line k frame.left frame.right horizontal (i + 1) 1 0 (innerLine_lower k))
  by_cases top : j = k
  · subst j
    exact .inl (padded_same_line k frame.left frame.right horizontal (i + 1) (k + 1) k (innerLine_upper k))
  by_cases left : i = 0
  · subst i
    exact .inr (padded_same_line k frame.bottom frame.top vertical (j + 1) 1 0 (innerLine_lower k))
  by_cases right : i = k
  · subst i
    exact .inr (padded_same_line k frame.bottom frame.top vertical (j + 1) (k + 1) k (innerLine_upper k))
  have i0 : i - 1 + 1 = i := by omega
  have j0 : j - 1 + 1 = j := by omega
  have aligned := joint_aligned (k := k) (a := i - 1) (c := j - 1) first step xOrigin yOrigin (by omega) (by omega)
  rw [padded_interior_indices k _ _ _ (i + 1) (j + 1) (by omega) (by omega) (by omega) (by omega),
    padded_interior_indices k _ _ _ (i + 1) j (by omega) (by omega) (by omega) (by omega),
    padded_interior_indices k _ _ _ (j + 1) (i + 1) (by omega) (by omega) (by omega) (by omega),
    padded_interior_indices k _ _ _ (j + 1) i (by omega) (by omega) (by omega) (by omega)]
  simp only [Nat.add_sub_cancel]
  simpa only [i0, j0] using aligned.imp Eq.symm Eq.symm

theorem board_covers (k first step : Nat) (positive : 0 < k) (frame : Rect) (xOrigin yOrigin : Int)
    (walls : WallBounds k first step frame xOrigin yOrigin) (u v : Int) :
    sumAt (fun rect => cellAt rect u v) (board k first step positive frame xOrigin yOrigin walls).cells =
      cellAt frame u v :=
  ScaleCollar.covers_without_patches _
    (fun i hi j hj => board_joint_aligned k first step positive frame xOrigin yOrigin walls i j hi hj) u v

/-- The interior cell at column `a` and row `c` has the assigned side in both axes. -/
theorem inner_cell_dimensions (k first step : Nat) (positive : 0 < k) (frame : Rect) (xOrigin yOrigin : Int)
    (walls : WallBounds k first step frame xOrigin yOrigin) (a c : Nat) (ha : a < k) (hc : c < k) :
    let rect := (board k first step positive frame xOrigin yOrigin walls).cell
      ⟨a + 1, by omega⟩ ⟨c + 1, by omega⟩
    rect.right - rect.left = side k first step a c ∧ rect.top - rect.bottom = side k first step a c := by
  dsimp only [ScaleCollar.Grid.cell, board]
  rw [padded_inner k _ _ _ (a + 1) c (by omega) hc, padded_inner k _ _ _ a c (by omega) hc,
    padded_inner k _ _ _ (c + 1) a (by omega) ha, padded_inner k _ _ _ c a (by omega) ha]
  simp only [rowCut, columnCut]
  omega

#print axioms board_joint_aligned
#print axioms board_covers
#print axioms inner_cell_dimensions

end ScaleStaggeredBoard
