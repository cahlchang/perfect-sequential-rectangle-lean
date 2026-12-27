import Std

namespace ScaleGrid

def squareSum : Nat → Nat
  | 0 => 0
  | n + 1 => squareSum n + (n + 1) * (n + 1)

theorem six_mul_squareSum (n : Nat) :
    6 * squareSum n = n * (n + 1) * (2 * n + 1) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [squareSum, Nat.mul_add, ih]
    simp only [Nat.add_mul, Nat.mul_add, Nat.mul_one, Nat.one_mul]
    simp only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
    simp only [← Nat.mul_assoc]
    simp only [Nat.mul_comm _ (2 : Nat), Nat.mul_comm _ (6 : Nat)]
    omega

theorem scaleArea (r : Nat) :
    let m := 2 * r
    let n := 3 * m * m
    (m * (n + 1)) * (m * (2 * n + 1) / 2) = squareSum n := by
  dsimp only
  let m := 2 * r
  let n := 3 * m * m
  change (m * (n + 1)) * (m * (2 * n + 1) / 2) = squareSum n
  have half : m * (2 * n + 1) / 2 = r * (2 * n + 1) := by
    unfold m
    rw [Nat.mul_assoc]
    omega
  rw [half]
  have hn : 6 * m * r = n := by
    unfold n m
    simp only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
  have area : 6 * ((m * (n + 1)) * (r * (2 * n + 1))) =
      n * (n + 1) * (2 * n + 1) := by
    calc
      _ = (6 * m * r) * (n + 1) * (2 * n + 1) := by ac_rfl
      _ = _ := by rw [hn]
  rw [← six_mul_squareSum] at area
  omega

/-- Half-open rectangles with integer endpoints, allowing zero side lengths. -/
structure Rect where
  left : Int
  right : Int
  bottom : Int
  top : Int
  left_le_right : left ≤ right
  bottom_le_top : bottom ≤ top

def cellAt (r : Rect) (x y : Int) : Int :=
  if r.left ≤ x ∧ x < r.right ∧ r.bottom ≤ y ∧ y < r.top then 1 else 0

def pointAt (endpoint position : Int) : Int :=
  if endpoint = position then 1 else 0

/-- Signs are positive on the lower-left and upper-right corners. -/
def cornerAt (r : Rect) (x y : Int) : Int :=
  (pointAt r.left x - pointAt r.right x) * (pointAt r.bottom y - pointAt r.top y)

def sumAt (f : Rect → Int) : List Rect → Int
  | [] => 0
  | r :: rest => f r + sumAt f rest

/-- Sum at the consecutive integer points beginning at `origin`. -/
def prefixSum (f : Int → Int) (origin : Int) : Nat → Int
  | 0 => 0
  | k + 1 => prefixSum f origin k + f (origin + (k : Int))

def boxSum (f : Int → Int → Int) (x0 y0 : Int) (nx ny : Nat) : Int :=
  prefixSum (fun x => prefixSum (f x) y0 ny) x0 nx

private theorem prefix_add (f g : Int → Int) (origin : Int) (n : Nat) :
    prefixSum (fun x => f x + g x) origin n = prefixSum f origin n + prefixSum g origin n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [prefixSum, ih]
    omega

private theorem prefix_sub (f g : Int → Int) (origin : Int) (n : Nat) :
    prefixSum (fun x => f x - g x) origin n = prefixSum f origin n - prefixSum g origin n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [prefixSum, ih]
    omega

private theorem prefix_mul_right (f : Int → Int) (a origin : Int) (n : Nat) :
    prefixSum (fun x => f x * a) origin n = prefixSum f origin n * a := by
  induction n with
  | zero => simp [prefixSum]
  | succ n ih => simp [prefixSum, ih, Int.add_mul]

private theorem prefix_mul_left (f : Int → Int) (a origin : Int) (n : Nat) :
    prefixSum (fun x => a * f x) origin n = a * prefixSum f origin n := by
  simpa [Int.mul_comm] using prefix_mul_right f a origin n

private theorem prefix_zero (origin : Int) (n : Nat) :
    prefixSum (fun _ => 0) origin n = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [prefixSum, ih]

private theorem prefix_pointAt (endpoint origin : Int) (n : Nat) :
    prefixSum (pointAt endpoint) origin n =
      if origin ≤ endpoint ∧ endpoint < origin + (n : Int) then 1 else 0 := by
  induction n with
  | zero => simp [prefixSum]
  | succ n ih =>
    simp only [prefixSum, ih, pointAt, Int.natCast_succ]
    split <;> split <;> split <;> omega

private theorem prefix_interval (lo hi origin x : Int)
    (ordered : lo ≤ hi) (loBound : origin ≤ lo) (xBound : origin ≤ x) :
    prefixSum (fun p => pointAt lo p - pointAt hi p) origin
      ((x - origin).toNat + 1) = if lo ≤ x ∧ x < hi then 1 else 0 := by
  rw [prefix_sub, prefix_pointAt, prefix_pointAt]
  have hiBound : origin ≤ hi := by omega
  simp only [loBound, hiBound, true_and, Int.natCast_succ]
  have limit : origin + (((x - origin).toNat : Int) + 1) = x + 1 := by omega
  rw [limit]
  split <;> split <;> split <;> omega

private theorem boxSum_corner (r : Rect) (x0 y0 x y : Int)
    (hx : x0 ≤ x) (hy : y0 ≤ y) (hl : x0 ≤ r.left) (hb : y0 ≤ r.bottom) :
    boxSum (cornerAt r) x0 y0 ((x - x0).toNat + 1) ((y - y0).toNat + 1) =
      cellAt r x y := by
  have row (u : Int) :
      prefixSum (cornerAt r u) y0 ((y - y0).toNat + 1) =
        (pointAt r.left u - pointAt r.right u) *
          (if r.bottom ≤ y ∧ y < r.top then 1 else 0) := by
    change prefixSum (fun v => (pointAt r.left u - pointAt r.right u) *
      (pointAt r.bottom v - pointAt r.top v)) y0 ((y - y0).toNat + 1) = _
    rw [prefix_mul_left, prefix_interval _ _ _ _ r.bottom_le_top hb hy]
  simp only [boxSum, row, prefix_mul_right]
  rw [prefix_interval _ _ _ _ r.left_le_right hl hx]
  unfold cellAt
  split <;> split <;> split <;> simp_all <;> omega

private theorem boxSum_add (f g : Int → Int → Int) (x0 y0 : Int) (nx ny : Nat) :
    boxSum (fun x y => f x y + g x y) x0 y0 nx ny =
      boxSum f x0 y0 nx ny + boxSum g x0 y0 nx ny := by
  simp only [boxSum, prefix_add]

private theorem boxSum_corners (tiles : List Rect) (x0 y0 x y : Int)
    (hx : x0 ≤ x) (hy : y0 ≤ y)
    (bounds : ∀ r ∈ tiles, x0 ≤ r.left ∧ y0 ≤ r.bottom) :
    boxSum (fun u v => sumAt (fun r => cornerAt r u v) tiles)
      x0 y0 ((x - x0).toNat + 1) ((y - y0).toNat + 1) =
      sumAt (fun r => cellAt r x y) tiles := by
  induction tiles with
  | nil => simp [sumAt, boxSum, prefix_zero]
  | cons r rest ih =>
    obtain ⟨hl, hb⟩ := bounds r (by simp)
    simp only [sumAt]
    rw [boxSum_add, boxSum_corner r x0 y0 x y hx hy hl hb,
      ih (fun t h => bounds t (by simp [h]))]

private def lowerBound (coordinate : Rect → Int) (start : Int) : List Rect → Int
  | [] => start
  | r :: rest => min (coordinate r) (lowerBound coordinate start rest)

private theorem lowerBound_start (coordinate : Rect → Int) (start : Int)
    (rs : List Rect) : lowerBound coordinate start rs ≤ start := by
  induction rs with
  | nil => exact Int.le_refl _
  | cons r rest ih =>
    exact Int.le_trans (Int.min_le_right _ _) ih

private theorem lowerBound_mem (coordinate : Rect → Int) (start : Int)
    (rs : List Rect) (r : Rect) (mem : r ∈ rs) :
    lowerBound coordinate start rs ≤ coordinate r := by
  induction rs with
  | nil => simp at mem
  | cons p rest ih =>
    rcases List.mem_cons.mp mem with h | h
    · subst p
      exact Int.min_le_left _ _
    · exact Int.le_trans (Int.min_le_right _ _) (ih h)

/-- Equality of signed corner counts implies equality of all unit-cell counts. -/
theorem cellCounts_eq_of_cornerCounts_eq (tiles target : List Rect)
    (corners : ∀ x y : Int,
      sumAt (fun r => cornerAt r x y) tiles = sumAt (fun r => cornerAt r x y) target) :
    ∀ x y : Int,
      sumAt (fun r => cellAt r x y) tiles = sumAt (fun r => cellAt r x y) target := by
  intro x y
  let x0 := lowerBound Rect.left x (tiles ++ target)
  let y0 := lowerBound Rect.bottom y (tiles ++ target)
  have hx : x0 ≤ x := lowerBound_start _ _ _
  have hy : y0 ≤ y := lowerBound_start _ _ _
  have lower (r : Rect) (h : r ∈ tiles ++ target) : x0 ≤ r.left ∧ y0 ≤ r.bottom :=
    ⟨lowerBound_mem _ _ _ _ h, lowerBound_mem _ _ _ _ h⟩
  rw [← boxSum_corners tiles x0 y0 x y hx hy (fun r h => lower r (by simp [h])),
    ← boxSum_corners target x0 y0 x y hx hy (fun r h => lower r (by simp [h]))]
  simp only [corners]

/-- With the frame's signed corners, each cell in the frame has count one
and each cell outside it has count zero. -/
theorem coversExactly_of_cornerCounts_eq (tiles : List Rect) (frame : Rect)
    (corners : ∀ x y : Int, sumAt (fun r => cornerAt r x y) tiles = cornerAt frame x y) :
    ∀ x y : Int, sumAt (fun r => cellAt r x y) tiles = cellAt frame x y := by
  simpa [sumAt] using cellCounts_eq_of_cornerCounts_eq tiles [frame] (by simpa [sumAt] using corners)

def pointCorner (cx cy x y : Int) : Int := pointAt cx x * pointAt cy y

theorem cornerAt_eq_signed_points (r : Rect) (x y : Int) :
    cornerAt r x y =
      pointCorner r.left r.bottom x y + pointCorner r.right r.top x y -
        pointCorner r.left r.top x y - pointCorner r.right r.bottom x y := by
  simp only [cornerAt, pointCorner, Int.sub_mul, Int.mul_sub]
  omega

/-- Both orders of the two steps in BOARDS §3 reach the same diagonal. -/
theorem mixedGrid_diagonal (large gap stride rowShift : Int) :
    (large + (stride - (gap + stride)), gap - rowShift + (large + rowShift)) =
      (large - gap, large + gap) ∧
    (stride - gap + (large - stride), large + (gap + rowShift - rowShift)) =
      (large - gap, large + gap) := by
  simp only [Prod.mk.injEq]
  omega

/-- The four inward corners of the large squares and all four corners of
the small square in BOARDS §3 sum to zero, relative to the lower-left origin. -/
theorem mixedGrid_interiorCorners (large gap stride rowShift x y : Int)
    (gapNonnegative : 0 ≤ gap) :
    pointCorner large large x y + pointCorner (large - gap) (large + gap) x y -
        pointCorner (stride - gap + (large - stride)) large x y -
        pointCorner large (gap - rowShift + (large + rowShift)) x y +
        cornerAt ⟨large - gap, large, large, large + gap, by omega, by omega⟩ x y = 0 := by
  have upperLeft : stride - gap + (large - stride) = large - gap := by omega
  have lowerRight : gap - rowShift + (large + rowShift) = large + gap := by omega
  rw [upperLeft, lowerRight, cornerAt_eq_signed_points]
  dsimp only
  omega

/-- The four areas in SWAP §1 transfer a net amount of `unit ^ 2 * dx * dy`. -/
theorem swapArea (unit base dx dy : Int) :
    unit ^ 2 * ((base + dx) * (base + dy) + base * base -
      (base + dx) * base - base * (base + dy)) = unit ^ 2 * (dx * dy) := by
  have difference : (base + dx) * (base + dy) + base * base -
      (base + dx) * base - base * (base + dy) = dx * dy := by
    simp only [Int.mul_add, Int.add_mul]
    omega
  rw [difference]

theorem swapArea_binary (unit base : Int) (p : Nat) :
    let dx := (2 : Int) ^ (p / 2)
    let dy := (2 : Int) ^ ((p + 1) / 2)
    unit ^ 2 * ((base + dx) * (base + dy) + base * base -
      (base + dx) * base - base * (base + dy)) = unit ^ 2 * 2 ^ p := by
  have splitExponent : p / 2 + (p + 1) / 2 = p := by omega
  dsimp only
  rw [swapArea, ← Int.pow_add, splitExponent]

#print axioms six_mul_squareSum
#print axioms scaleArea
#print axioms cellCounts_eq_of_cornerCounts_eq
#print axioms coversExactly_of_cornerCounts_eq
#print axioms cornerAt_eq_signed_points
#print axioms mixedGrid_diagonal
#print axioms mixedGrid_interiorCorners
#print axioms swapArea
#print axioms swapArea_binary

end ScaleGrid
