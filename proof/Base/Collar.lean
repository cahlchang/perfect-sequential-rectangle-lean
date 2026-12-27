import GridFacts

namespace ScaleCollar

open ScaleGrid

/-- Sum the entries with indices from zero through `n - 1`. -/
def rangeSum : Nat → (Nat → Int) → Int
  | 0, _ => 0
  | n + 1, f => rangeSum n f + f n

private theorem sum_congr (n : Nat) (f g : Nat → Int) (same : ∀ i < n, f i = g i) :
    rangeSum n f = rangeSum n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [rangeSum, ih (fun i hi => same i (by omega)), same n (by omega)]

private theorem sum_add (n : Nat) (f g : Nat → Int) :
    rangeSum n (fun i => f i + g i) = rangeSum n f + rangeSum n g := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [rangeSum, ih]; omega

private theorem sum_sub (n : Nat) (f g : Nat → Int) :
    rangeSum n (fun i => f i - g i) = rangeSum n f - rangeSum n g := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [rangeSum, ih]; omega

private theorem sum_zero (n : Nat) : rangeSum n (fun _ => 0) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [rangeSum, ih]

private theorem sum_mul_left (n : Nat) (factor : Int) (f : Nat → Int) :
    rangeSum n (fun i => factor * f i) = factor * rangeSum n f := by
  induction n with
  | zero => simp [rangeSum]
  | succ n ih => simp [rangeSum, ih, Int.mul_add]

private theorem sum_swap (n m : Nat) (f : Nat → Nat → Int) :
    rangeSum n (fun j => rangeSum m (fun i => f i j)) =
      rangeSum m (fun i => rangeSum n (fun j => f i j)) := by
  induction n with
  | zero => simp [rangeSum, sum_zero]
  | succ n ih => simp only [rangeSum, sum_add, ih]

private theorem sum_telescope (n : Nat) (f : Nat → Int) :
    rangeSum n (fun i => f i - f (i + 1)) = f 0 - f n := by
  induction n with
  | zero => simp [rangeSum]
  | succ n ih => simp only [rangeSum, ih]; omega

private theorem parts_left (n : Nat) (f g : Nat → Int) :
    rangeSum (n + 1) (fun i => (f i - f (i + 1)) * g i) =
      f 0 * g 0 - f (n + 1) * g n + rangeSum n (fun i => f (i + 1) * (g (i + 1) - g i)) := by
  induction n with
  | zero => simp [rangeSum, Int.sub_mul]
  | succ n ih =>
    conv =>
      lhs
      rw [rangeSum]
    rw [ih]
    conv =>
      rhs
      rw [rangeSum]
    simp only [Int.sub_mul, Int.mul_sub]
    omega

private theorem parts_right (n : Nat) (f g : Nat → Int) :
    rangeSum (n + 1) (fun i => f i * (g i - g (i + 1))) =
      f 0 * g 0 - f n * g (n + 1) + rangeSum n (fun i => (f (i + 1) - f i) * g (i + 1)) := by
  induction n with
  | zero => simp [rangeSum, Int.mul_sub]
  | succ n ih =>
    change rangeSum (n + 1) (fun i => f i * (g i - g (i + 1))) +
        f (n + 1) * (g (n + 1) - g (n + 2)) =
      f 0 * g 0 - f (n + 1) * g (n + 2) +
        (rangeSum n (fun i => (f (i + 1) - f i) * g (i + 1)) +
          (f (n + 1) - f n) * g (n + 1))
    rw [ih]
    simp only [Int.sub_mul, Int.mul_sub]
    omega

private theorem grid_sum (cols rows : Nat) (X Y : Nat → Nat → Int) (left right bottom top : Int)
    (wallLeft : ∀ j < rows + 1, X 0 j = left)
    (wallRight : ∀ j < rows + 1, X (cols + 1) j = right)
    (wallBottom : ∀ i < cols + 1, Y i 0 = bottom)
    (wallTop : ∀ i < cols + 1, Y i (rows + 1) = top) :
    rangeSum (rows + 1) (fun j =>
        rangeSum (cols + 1) (fun i => (X i j - X (i + 1) j) * (Y i j - Y i (j + 1)))) =
      (left - right) * (bottom - top) +
        rangeSum rows (fun j => rangeSum cols (fun i =>
          (X (i + 1) (j + 1) - X (i + 1) j) * (Y (i + 1) (j + 1) - Y i (j + 1)))) := by
  let jump (i j : Nat) := Y (i + 1) j - Y i j
  have row (j : Nat) (hj : j < rows + 1) :
      rangeSum (cols + 1) (fun i => (X i j - X (i + 1) j) * (Y i j - Y i (j + 1))) =
        left * (Y 0 j - Y 0 (j + 1)) - right * (Y cols j - Y cols (j + 1)) +
          rangeSum cols (fun i => X (i + 1) j * (jump i j - jump i (j + 1))) := by
    rw [parts_left cols (fun i => X i j) (fun i => Y i j - Y i (j + 1)), wallLeft j hj, wallRight j hj]
    congr 1
    apply sum_congr
    intro i _
    have regroup :
        (Y (i + 1) j - Y (i + 1) (j + 1)) - (Y i j - Y i (j + 1)) =
          jump i j - jump i (j + 1) := by dsimp [jump]; omega
    rw [regroup]
  have edgeLeft : rangeSum (rows + 1) (fun j => left * (Y 0 j - Y 0 (j + 1))) =
      left * (bottom - top) := by
    rw [sum_mul_left, sum_telescope, wallBottom 0 (by omega), wallTop 0 (by omega)]
  have edgeRight : rangeSum (rows + 1) (fun j => right * (Y cols j - Y cols (j + 1))) =
      right * (bottom - top) := by
    rw [sum_mul_left, sum_telescope, wallBottom cols (by omega), wallTop cols (by omega)]
  have interior :
      rangeSum (rows + 1) (fun j => rangeSum cols (fun i => X (i + 1) j * (jump i j - jump i (j + 1)))) =
        rangeSum rows (fun j => rangeSum cols (fun i =>
          (X (i + 1) (j + 1) - X (i + 1) j) * jump i (j + 1))) := by
    rw [sum_swap (rows + 1) cols, sum_swap rows cols]
    apply sum_congr
    intro i hi
    rw [parts_right rows (fun j => X (i + 1) j) (jump i)]
    have first : jump i 0 = 0 := by
      simp only [jump, wallBottom (i + 1) (by omega), wallBottom i (by omega), Int.sub_self]
    have last : jump i (rows + 1) = 0 := by
      simp only [jump, wallTop (i + 1) (by omega), wallTop i (by omega), Int.sub_self]
    simp [first, last]
  calc
    _ = rangeSum (rows + 1) (fun j =>
          left * (Y 0 j - Y 0 (j + 1)) - right * (Y cols j - Y cols (j + 1)) +
            rangeSum cols (fun i => X (i + 1) j * (jump i j - jump i (j + 1)))) :=
      sum_congr _ _ _ row
    _ = _ := by rw [sum_add, sum_sub, edgeLeft, edgeRight, interior, ← Int.sub_mul]

private theorem finRange_sum {n : Nat} (f : Fin n → Int) (g : Nat → Int)
    (same : ∀ i : Fin n, f i = g i) :
    ((List.finRange n).map f).sum = rangeSum n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.finRange_succ_last]
    simp only [List.map_append, List.map_map, List.map_cons, List.map_nil,
      List.sum_append, List.sum_cons, List.sum_nil, Int.add_zero, rangeSum]
    rw [ih (f ∘ Fin.castSucc) (fun i => same i.castSucc), same (Fin.last n)]
    rfl

private theorem sumAt_append (f : Rect → Int) (first second : List Rect) :
    sumAt f (first ++ second) = sumAt f first + sumAt f second := by
  induction first with
  | nil => simp [sumAt]
  | cons head rest ih =>
    simp only [List.cons_append, sumAt, ih]
    omega

private theorem sumAt_flatMap {α : Type} (f : Rect → Int) (rects : α → List Rect) (indices : List α) :
    sumAt f (indices.flatMap rects) = (indices.map (fun i => sumAt f (rects i))).sum := by
  induction indices with
  | nil => rfl
  | cons first rest ih => simp [sumAt_append, ih]

private theorem sumAt_map {α : Type} (f : Rect → Int) (rect : α → Rect) (indices : List α) :
    sumAt f (indices.map rect) = (indices.map (fun i => f (rect i))).sum := by
  induction indices with
  | nil => rfl
  | cons first rest ih => simp [sumAt, ih]

/-- A grid with `cols + 1` columns and `rows + 1` rows. The indices of
internal intersections range from one through `cols` and `rows`.
Only indices within the listed cell and wall ranges are constrained. -/
structure Grid (cols rows : Nat) where
  frame : Rect
  x : Nat → Nat → Int
  y : Nat → Nat → Int
  xOrdered : ∀ i < cols + 1, ∀ j < rows + 1, x i j ≤ x (i + 1) j
  yOrdered : ∀ i < cols + 1, ∀ j < rows + 1, y i j ≤ y i (j + 1)
  leftWall : ∀ j < rows + 1, x 0 j = frame.left
  rightWall : ∀ j < rows + 1, x (cols + 1) j = frame.right
  bottomWall : ∀ i < cols + 1, y i 0 = frame.bottom
  topWall : ∀ i < cols + 1, y i (rows + 1) = frame.top

def Grid.cell {cols rows : Nat} (g : Grid cols rows) (i : Fin (cols + 1)) (j : Fin (rows + 1)) : Rect :=
  ⟨g.x i j, g.x ((i : Nat) + 1) j, g.y i j, g.y i ((j : Nat) + 1),
    g.xOrdered i i.isLt j j.isLt, g.yOrdered i i.isLt j j.isLt⟩

def Grid.cells {cols rows : Nat} (g : Grid cols rows) : List Rect :=
  (List.finRange (rows + 1)).flatMap fun j => (List.finRange (cols + 1)).map fun i => g.cell i j

/-- The residual corner count at internal grid intersection `(i,j)`,
viewed as a function of a test point `(u,v)`. -/
def Grid.jointDefect {cols rows : Nat} (g : Grid cols rows) (i j : Nat) (u v : Int) : Int :=
  (pointAt (g.x i j) u - pointAt (g.x i (j - 1)) u) *
    (pointAt (g.y i j) v - pointAt (g.y (i - 1) j) v)

private theorem cells_corner_sum {cols rows : Nat} (g : Grid cols rows) (u v : Int) :
    sumAt (fun r => cornerAt r u v) g.cells =
      rangeSum (rows + 1) (fun j => rangeSum (cols + 1) (fun i =>
        (pointAt (g.x i j) u - pointAt (g.x (i + 1) j) u) *
          (pointAt (g.y i j) v - pointAt (g.y i (j + 1)) v))) := by
  unfold Grid.cells
  rw [sumAt_flatMap]
  apply finRange_sum
  intro j
  rw [sumAt_map]
  apply finRange_sum
  intro i
  rfl

/-- All grid cells together contribute the four corners of the frame plus
one product of differences per interior intersection. -/
theorem grid_corner_identity {cols rows : Nat} (g : Grid cols rows) (u v : Int) :
    sumAt (fun r => cornerAt r u v) g.cells =
      cornerAt g.frame u v + rangeSum rows (fun j =>
        rangeSum cols (fun i => g.jointDefect (i + 1) (j + 1) u v)) := by
  rw [cells_corner_sum]
  have result := grid_sum cols rows (fun i j => pointAt (g.x i j) u) (fun i j => pointAt (g.y i j) v)
    (pointAt g.frame.left u) (pointAt g.frame.right u) (pointAt g.frame.bottom v) (pointAt g.frame.top v)
    (fun j hj => congrArg (fun x => pointAt x u) (g.leftWall j hj))
    (fun j hj => congrArg (fun x => pointAt x u) (g.rightWall j hj))
    (fun i hi => congrArg (fun y => pointAt y v) (g.bottomWall i hi))
    (fun i hi => congrArg (fun y => pointAt y v) (g.topWall i hi))
  simpa [Grid.jointDefect, cornerAt] using result

/-- Lists of corrective rectangles are used only at the internal intersections. -/
def patches (cols rows : Nat) (fill : Nat → Nat → List Rect) : List Rect :=
  (List.finRange rows).flatMap fun j : Fin rows =>
    (List.finRange cols).flatMap fun i : Fin cols => fill (i.val + 1) (j.val + 1)

private theorem patches_corner_sum (cols rows : Nat) (fill : Nat → Nat → List Rect) (u v : Int) :
    sumAt (fun r => cornerAt r u v) (patches cols rows fill) =
      rangeSum rows (fun j => rangeSum cols (fun i => sumAt (fun r => cornerAt r u v) (fill (i + 1) (j + 1)))) := by
  unfold patches
  rw [sumAt_flatMap]
  apply finRange_sum
  intro j
  rw [sumAt_flatMap]
  apply finRange_sum
  intro i
  rfl

/-- Cancellation at every interior intersection yields exactly one cover
per unit cell in the frame, and zero outside. -/
theorem covers_with_patches {cols rows : Nat} (g : Grid cols rows) (fill : Nat → Nat → List Rect)
    (cancel : ∀ i < cols, ∀ j < rows, ∀ u v : Int,
      sumAt (fun r => cornerAt r u v) (fill (i + 1) (j + 1)) =
        -g.jointDefect (i + 1) (j + 1) u v) :
    ∀ u v : Int, sumAt (fun r => cellAt r u v) (g.cells ++ patches cols rows fill) = cellAt g.frame u v := by
  apply coversExactly_of_cornerCounts_eq
  intro u v
  rw [sumAt_append, grid_corner_identity, patches_corner_sum, Int.add_assoc, ← sum_add]
  have interior : rangeSum rows (fun j =>
      rangeSum cols (fun i => g.jointDefect (i + 1) (j + 1) u v) +
      rangeSum cols (fun i => sumAt (fun r => cornerAt r u v) (fill (i + 1) (j + 1)))) = 0 := by
    calc
      _ = rangeSum rows (fun _ => 0) := by
        apply sum_congr
        intro j hj
        rw [← sum_add]
        calc
          _ = rangeSum cols (fun _ => 0) := by
            apply sum_congr
            intro i hi
            rw [cancel i hi j hj u v]
            omega
          _ = 0 := sum_zero cols
      _ = 0 := sum_zero rows
  rw [interior, Int.add_zero]

theorem empty_patch_cancels {cols rows : Nat} (g : Grid cols rows) (i j : Nat)
    (aligned : g.x i j = g.x i (j - 1) ∨ g.y i j = g.y (i - 1) j) (u v : Int) :
    sumAt (fun r => cornerAt r u v) [] = -g.jointDefect i j u v := by
  rcases aligned with horizontal | vertical
  · simp [Grid.jointDefect, sumAt, horizontal]
  · simp [Grid.jointDefect, sumAt, vertical]

private theorem empty_flatMap {α : Type} (items : List α) :
    items.flatMap (fun _ => ([] : List Rect)) = [] := by
  induction items <;> simp_all

/-- A shared cut in either coordinate at each interior intersection removes
the need for patches. The frame walls are already aligned by the grid fields. -/
theorem covers_without_patches {cols rows : Nat} (g : Grid cols rows)
    (aligned : ∀ i < cols, ∀ j < rows,
      g.x (i + 1) (j + 1) = g.x (i + 1) j ∨ g.y (i + 1) (j + 1) = g.y i (j + 1)) :
    ∀ u v : Int, sumAt (fun r => cellAt r u v) g.cells = cellAt g.frame u v := by
  have covered := covers_with_patches g (fun _ _ => []) (fun i hi j hj =>
    empty_patch_cancels g (i + 1) (j + 1) (by simpa using aligned i hi j hj))
  simpa [patches, empty_flatMap] using covered

/-- The gap when the upper cut is left of the lower cut and the right cut
is above the left cut in the vertical coordinate. -/
def gapRect (xUpper xLower yLeft yRight : Int) (hx : xUpper ≤ xLower) (hy : yLeft ≤ yRight) : Rect :=
  ⟨xUpper, xLower, yLeft, yRight, hx, hy⟩

theorem gap_patch_cancels {cols rows : Nat} (g : Grid cols rows) (i j : Nat)
    (hx : g.x i j ≤ g.x i (j - 1)) (hy : g.y (i - 1) j ≤ g.y i j) (u v : Int) :
    sumAt (fun r => cornerAt r u v) [gapRect _ _ _ _ hx hy] = -g.jointDefect i j u v := by
  simp only [sumAt, cornerAt, gapRect, Grid.jointDefect, Int.add_zero, Int.mul_sub]
  omega

#print axioms grid_corner_identity
#print axioms covers_with_patches
#print axioms empty_patch_cancels
#print axioms covers_without_patches
#print axioms gap_patch_cancels

end ScaleCollar
