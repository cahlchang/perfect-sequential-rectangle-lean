import Collar
import Refinement

namespace PSR.Mixed

open ScaleGrid ScaleCollar

structure Pattern where
  e : Nat
  first : Nat
  stride : Nat
  margin : Nat

def step (p : Pattern) : Int := p.stride
def run (p : Pattern) : Int := step p * (p.e : Int)
def base (p : Pattern) : Int := 4 * (p.margin : Int) + p.first + run p - step p

def large (p : Pattern) (a c : Nat) : Int :=
  base p + run p * (a : Int) - step p * (c : Int)

def small (p : Pattern) (a c : Nat) : Int :=
  (p.first : Int) + step p * (a : Int) + run p * (c : Int)

def triangular : Nat → Int
  | 0 => 0
  | n + 1 => triangular n + n

theorem triangular_twice (n : Nat) : 2 * triangular n = (n : Int) * ((n : Int) - 1) := by
  induction n with
  | zero => simp [triangular]
  | succ n ih =>
    simp only [triangular, Int.natCast_succ, Int.mul_add, Int.add_mul, Int.mul_sub,
      Int.mul_one, Int.one_mul] at *
    omega

def x (p : Pattern) (a c : Nat) : Int :=
  (step p - p.first) * (c : Int) - run p * triangular c +
    base p * (a : Int) - step p * ((a : Int) * (c : Int)) + run p * triangular a

def y (p : Pattern) (a c : Nat) : Int :=
  base p * (c : Int) - step p * triangular c +
    ((p.first : Int) - run p) * (a : Int) + run p * ((a : Int) * (c : Int)) +
    step p * triangular a

theorem origin (p : Pattern) : x p 0 0 = 0 ∧ y p 0 0 = 0 := by simp [x, y, triangular]

theorem x_east (p : Pattern) (a c : Nat) : x p (a + 1) c = x p a c + large p a c := by
  simp only [x, large, triangular, Int.natCast_succ, Int.add_mul, Int.mul_add,
    Int.one_mul, Int.mul_one]
  omega

theorem y_east (p : Pattern) (a c : Nat) :
    y p (a + 1) c = y p a c + small p a c - run p := by
  simp only [y, small, triangular, Int.natCast_succ, Int.add_mul, Int.mul_add,
    Int.one_mul, Int.mul_one]
  omega

theorem x_north (p : Pattern) (a c : Nat) :
    x p a (c + 1) = x p a c + step p - small p a c := by
  simp only [x, small, triangular, Int.natCast_succ, Int.mul_add, Int.mul_one]
  omega

theorem y_north (p : Pattern) (a c : Nat) : y p a (c + 1) = y p a c + large p a c := by
  simp only [y, large, triangular, Int.natCast_succ, Int.mul_add, Int.mul_one]
  omega

theorem small_east (p : Pattern) (a c : Nat) :
    small p (a + 1) c = small p a c + step p := by
  simp only [small, Int.natCast_succ, Int.mul_add, Int.mul_one]
  omega

theorem small_north (p : Pattern) (a c : Nat) :
    small p a (c + 1) = small p a c + run p := by
  simp only [small, Int.natCast_succ, Int.mul_add, Int.mul_one]
  omega

theorem diagonal (p : Pattern) (a c : Nat) :
    x p (a + 1) (c + 1) = x p a c + large p a c - small p a c ∧
      y p (a + 1) (c + 1) = y p a c + large p a c + small p a c := by
  constructor
  · rw [x_north, x_east, small_east]
    omega
  · rw [y_east, y_north, small_north]
    omega

theorem small_nonneg (p : Pattern) (a c : Nat) : 0 ≤ small p a c := by
  unfold small run step
  exact Int.add_nonneg (Int.add_nonneg (Int.natCast_nonneg _)
    (Int.mul_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _)))
    (Int.mul_nonneg (Int.mul_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _))
      (Int.natCast_nonneg _))

def smallSquare (p : Pattern) (ox oy : Int) (a c : Nat) : Rect :=
  gapRect (ox + x p a c + large p a c - small p a c) (ox + x p a c + large p a c)
    (oy + y p a c + large p a c) (oy + y p a c + large p a c + small p a c)
    (by have h := small_nonneg p a c; omega) (by have h := small_nonneg p a c; omega)

theorem smallSquare_extent (p : Pattern) (ox oy : Int) (a c : Nat) :
    extent (smallSquare p ox oy a c) = sq (small p a c).toNat := by
  have xSide := extent_x (smallSquare p ox oy a c)
  have ySide := extent_y (smallSquare p ox oy a c)
  change ((extent (smallSquare p ox oy a c)).1 : Int) =
    (ox + x p a c + large p a c) - (ox + x p a c + large p a c - small p a c) at xSide
  change ((extent (smallSquare p ox oy a c)).2 : Int) =
    (oy + y p a c + large p a c + small p a c) - (oy + y p a c + large p a c) at ySide
  have nonnegative := small_nonneg p a c
  apply Prod.ext
  · change (extent (smallSquare p ox oy a c)).1 = (small p a c).toNat
    omega
  · change (extent (smallSquare p ox oy a c)).2 = (small p a c).toNat
    omega

private def innerLine (lines j : Nat) : Nat := min (j - 1) (lines - 1)

private def paddedCut (width lines : Nat) (low high : Int)
    (cut : Nat → Nat → Int) (i j : Nat) : Int :=
  if i = 0 then low else if i = width + 2 then high else cut (innerLine lines j) (i - 1)

private theorem padded_middle (width lines : Nat) (low high : Int)
    (cut : Nat → Nat → Int) (i j : Nat) (hi : 0 < i) (hi' : i < width + 2) :
    paddedCut width lines low high cut i j = cut (innerLine lines j) (i - 1) := by
  simp [paddedCut, Nat.ne_of_gt hi, Nat.ne_of_lt hi']

private theorem padded_inner (width lines : Nat) (low high : Int)
    (cut : Nat → Nat → Int) (i j : Nat) (hi : i ≤ width) (hj : j < lines) :
    paddedCut width lines low high cut (i + 1) (j + 1) = cut j i := by
  rw [padded_middle width lines low high cut (i + 1) (j + 1) (by omega) (by omega)]
  have hc : innerLine lines (j + 1) = j := by simp [innerLine, Nat.min_eq_left (show j ≤ lines - 1 by omega)]
  simp [hc]

private theorem padded_first_line (width lines : Nat) (low high : Int)
    (cut : Nat → Nat → Int) (i : Nat) :
    paddedCut width lines low high cut i 1 = paddedCut width lines low high cut i 0 := by
  simp [paddedCut, innerLine]

private theorem padded_last_line (width lines : Nat) (low high : Int)
    (cut : Nat → Nat → Int) (i : Nat) :
    paddedCut width lines low high cut i (lines + 1) = paddedCut width lines low high cut i lines := by
  have same : innerLine lines (lines + 1) = innerLine lines lines := by
    simp [innerLine, Nat.min_eq_right (Nat.sub_le lines 1)]
  simp [paddedCut, same]

private theorem padded_ordered (width lines : Nat) (low high : Int) (cut : Nat → Nat → Int)
    (linesPos : 0 < lines) (ordered : ∀ a c, a < width → c < lines → cut c a ≤ cut c (a + 1))
    (lower : ∀ c < lines, low ≤ cut c 0) (upper : ∀ c < lines, cut c width ≤ high)
    (i j : Nat) (hi : i < width + 2) :
    paddedCut width lines low high cut i j ≤ paddedCut width lines low high cut (i + 1) j := by
  have lineBound : innerLine lines j < lines :=
    Nat.lt_of_le_of_lt (Nat.min_le_right ..) (by omega)
  by_cases first : i = 0
  · subst i
    rw [padded_middle width lines low high cut 1 j (by omega) (by omega)]
    simpa [paddedCut] using lower (innerLine lines j) lineBound
  · by_cases last : i = width + 1
    · subst i
      rw [padded_middle width lines low high cut (width + 1) j (by omega) (by omega)]
      simpa [paddedCut] using upper (innerLine lines j) lineBound
    · rw [padded_middle width lines low high cut i j (by omega) hi,
        padded_middle width lines low high cut (i + 1) j (by omega) (by omega)]
      have same : (i + 1) - 1 = (i - 1) + 1 := by omega
      rw [same]
      exact ordered (i - 1) (innerLine lines j) (by omega) lineBound

private theorem padded_span (width lines : Nat) (low high lower upper : Int)
    (cut : Nat → Nat → Int) (linesPos : 0 < lines)
    (firstSpan : ∀ c < lines, lower ≤ cut c 0 - low ∧ cut c 0 - low ≤ upper)
    (lastSpan : ∀ c < lines, lower ≤ high - cut c width ∧ high - cut c width ≤ upper)
    (innerSpan : ∀ a c, a < width → c < lines →
      lower ≤ cut c (a + 1) - cut c a ∧ cut c (a + 1) - cut c a ≤ upper)
    (i j : Nat) (hi : i < width + 2) :
    let span := paddedCut width lines low high cut (i + 1) j - paddedCut width lines low high cut i j
    lower ≤ span ∧ span ≤ upper := by
  have lineBound : innerLine lines j < lines :=
    Nat.lt_of_le_of_lt (Nat.min_le_right ..) (by omega)
  dsimp only
  by_cases first : i = 0
  · subst i
    rw [padded_middle width lines low high cut 1 j (by omega) (by omega)]
    simpa [paddedCut] using firstSpan (innerLine lines j) lineBound
  · by_cases last : i = width + 1
    · subst i
      rw [padded_middle width lines low high cut (width + 1) j (by omega) (by omega)]
      simpa [paddedCut] using lastSpan (innerLine lines j) lineBound
    · rw [padded_middle width lines low high cut i j (by omega) hi,
        padded_middle width lines low high cut (i + 1) j (by omega) (by omega)]
      rw [show (i + 1) - 1 = (i - 1) + 1 by omega]
      exact innerSpan (i - 1) (innerLine lines j) (by omega) lineBound

/-- Endpoints on each inner row and column, together with the side-length lower bound. -/
structure WallBounds (p : Pattern) (r : Rect) (ox oy : Int) : Prop where
  side : ∀ a ≤ p.e, ∀ c < p.e, 0 ≤ large p a c
  left : ∀ c < p.e, r.left ≤ ox + x p 0 c
  right : ∀ c < p.e, ox + x p (p.e + 1) c ≤ r.right
  bottom : ∀ a ≤ p.e, r.bottom ≤ oy + y p a 0
  top : ∀ a ≤ p.e, oy + y p a p.e ≤ r.top

def board (p : Pattern) (r : Rect) (ox oy : Int) (positive : 0 < p.e)
    (walls : WallBounds p r ox oy) : Grid (p.e + 2) (p.e + 1) where
  frame := r
  x := paddedCut (p.e + 1) p.e r.left r.right (fun c a => ox + x p a c)
  y := fun i j => paddedCut p.e (p.e + 1) r.bottom r.top (fun a c => oy + y p a c) j i
  xOrdered := by
    intro i hi j _
    exact padded_ordered (p.e + 1) p.e r.left r.right (fun c a => ox + x p a c)
      positive (fun a c ha hc => by have h := walls.side a (by omega) c hc; rw [x_east]; omega)
      walls.left walls.right i j (by omega)
  yOrdered := by
    intro i _ j hj
    exact padded_ordered p.e (p.e + 1) r.bottom r.top (fun a c => oy + y p a c)
      (by omega) (fun c a hc ha => by have h := walls.side a (by omega) c hc; rw [y_north]; omega)
      (fun a ha => walls.bottom a (by omega)) (fun a ha => walls.top a (by omega)) j i (by omega)
  leftWall := by intro j _; simp [paddedCut]
  rightWall := by intro j _; simp [paddedCut, Nat.add_assoc]
  bottomWall := by intro i _; simp [paddedCut]
  topWall := by intro i _; simp [paddedCut, Nat.add_assoc]

theorem board_x_inner (p : Pattern) (r : Rect) (ox oy : Int) (positive : 0 < p.e)
    (walls : WallBounds p r ox oy) {a c : Nat} (ha : a ≤ p.e + 1) (hc : c < p.e) :
    (board p r ox oy positive walls).x (a + 1) (c + 1) = ox + x p a c :=
  padded_inner (p.e + 1) p.e r.left r.right (fun c a => ox + x p a c) a c ha hc

theorem board_y_inner (p : Pattern) (r : Rect) (ox oy : Int) (positive : 0 < p.e)
    (walls : WallBounds p r ox oy) {a c : Nat} (ha : a ≤ p.e) (hc : c ≤ p.e) :
    (board p r ox oy positive walls).y (a + 1) (c + 1) = oy + y p a c :=
  padded_inner p.e (p.e + 1) r.bottom r.top (fun a c => oy + y p a c) c a hc (by omega)

theorem largeSquare_cell (p : Pattern) (r : Rect) (ox oy : Int) (positive : 0 < p.e)
    (walls : WallBounds p r ox oy) (a c : Nat) (ha : a ≤ p.e) (hc : c < p.e) :
    (board p r ox oy positive walls).cell ⟨a + 1, by omega⟩ ⟨c + 1, by omega⟩ =
      square (ox + x p a c, oy + y p a c) (large p a c).toNat := by
  have hx := board_x_inner p r ox oy positive walls (a := a) (c := c) (by omega) hc
  have hx' := board_x_inner p r ox oy positive walls (a := a + 1) (c := c) (by omega) hc
  have hy := board_y_inner p r ox oy positive walls (a := a) (c := c) ha (by omega)
  have hy' := board_y_inner p r ox oy positive walls (a := a) (c := c + 1) ha (by omega)
  have side := walls.side a ha c hc
  rw [x_east] at hx'
  rw [y_north] at hy'
  simp only [Grid.cell, square, Rect.mk.injEq]
  exact ⟨hx, by omega, hy, by omega⟩

theorem grid_cell_span (p : Pattern) (r : Rect) (ox oy lower upper : Int) (positive : 0 < p.e)
    (walls : WallBounds p r ox oy)
    (long : ∀ a ≤ p.e, ∀ c < p.e, lower ≤ large p a c ∧ large p a c ≤ upper)
    (left : ∀ c < p.e, lower ≤ ox + x p 0 c - r.left ∧ ox + x p 0 c - r.left ≤ upper)
    (right : ∀ c < p.e, lower ≤ r.right - (ox + x p (p.e + 1) c) ∧
      r.right - (ox + x p (p.e + 1) c) ≤ upper)
    (bottom : ∀ a ≤ p.e, lower ≤ oy + y p a 0 - r.bottom ∧ oy + y p a 0 - r.bottom ≤ upper)
    (top : ∀ a ≤ p.e, lower ≤ r.top - (oy + y p a p.e) ∧ r.top - (oy + y p a p.e) ≤ upper)
    (i : Fin (p.e + 3)) (j : Fin (p.e + 2)) :
    let dims := extent ((board p r ox oy positive walls).cell i j)
    lower ≤ (dims.1 : Int) ∧ (dims.1 : Int) ≤ upper ∧
      lower ≤ (dims.2 : Int) ∧ (dims.2 : Int) ≤ upper := by
  have horizontal := padded_span (p.e + 1) p.e r.left r.right lower upper
    (fun c a => ox + x p a c) positive left right
    (fun a c ha hc => by have h := long a (by omega) c hc; rw [x_east]; omega)
    i.val j.val (by have h := i.isLt; omega)
  have vertical := padded_span p.e (p.e + 1) r.bottom r.top lower upper
    (fun a c => oy + y p a c) (by omega)
    (fun a ha => bottom a (by omega)) (fun a ha => top a (by omega))
    (fun c a hc ha => by have h := long a (by omega) c hc; rw [y_north]; omega)
    j.val i.val (by have h := j.isLt; omega)
  dsimp only
  rw [extent_x, extent_y]
  exact ⟨horizontal.1, horizontal.2, vertical.1, vertical.2⟩

def patch (p : Pattern) (ox oy : Int) (i j : Nat) : List Rect :=
  if 2 ≤ i ∧ i ≤ p.e + 1 ∧ 2 ≤ j ∧ j ≤ p.e then
    [smallSquare p ox oy (i - 2) (j - 2)]
  else []

theorem patch_inner (p : Pattern) (ox oy : Int) (a c : Nat) (ha : a < p.e) (hc : c + 1 < p.e) :
    patch p ox oy (a + 2) (c + 2) = [smallSquare p ox oy a c] := by
  simp [patch, show 2 ≤ a + 2 ∧ a + 2 ≤ p.e + 1 ∧ 2 ≤ c + 2 ∧ c + 2 ≤ p.e by omega]

private theorem board_patch_inner (p : Pattern) (r : Rect) (ox oy : Int) (positive : 0 < p.e)
    (walls : WallBounds p r ox oy) (a c : Nat) (ha : a < p.e) (hc : c + 1 < p.e) (u v : Int) :
    sumAt (fun z => cornerAt z u v) (patch p ox oy (a + 2) (c + 2)) =
      -(board p r ox oy positive walls).jointDefect (a + 2) (c + 2) u v := by
  let g := board p r ox oy positive walls
  have xUpper : g.x (a + 2) (c + 2) = ox + x p a c + large p a c - small p a c := by
    have h := board_x_inner p r ox oy positive walls (a := a + 1) (c := c + 1) (by omega) hc
    rw [(diagonal p a c).1] at h
    change g.x (a + 2) (c + 2) = _ at h
    omega
  have xLower : g.x (a + 2) (c + 2 - 1) = ox + x p a c + large p a c := by
    have h := board_x_inner p r ox oy positive walls (a := a + 1) (c := c) (by omega) (by omega)
    rw [x_east] at h
    change g.x (a + 2) (c + 2 - 1) = _ at h
    omega
  have yLeft : g.y (a + 2 - 1) (c + 2) = oy + y p a c + large p a c := by
    have h := board_y_inner p r ox oy positive walls (a := a) (c := c + 1) (by omega) (by omega)
    rw [y_north] at h
    change g.y (a + 2 - 1) (c + 2) = _ at h
    omega
  have yRight : g.y (a + 2) (c + 2) = oy + y p a c + large p a c + small p a c := by
    have h := board_y_inner p r ox oy positive walls (a := a + 1) (c := c + 1) (by omega) (by omega)
    rw [(diagonal p a c).2] at h
    change g.y (a + 2) (c + 2) = _ at h
    omega
  have positiveGap := small_nonneg p a c
  have hx : g.x (a + 2) (c + 2) ≤ g.x (a + 2) (c + 2 - 1) := by omega
  have hy : g.y (a + 2 - 1) (c + 2) ≤ g.y (a + 2) (c + 2) := by omega
  have same : gapRect _ _ _ _ hx hy = smallSquare p ox oy a c := by
    simp only [gapRect, smallSquare, Rect.mk.injEq]
    exact ⟨xUpper, xLower, yLeft, yRight⟩
  rw [patch_inner p ox oy a c ha hc, ← same]
  exact gap_patch_cancels g (a + 2) (c + 2) hx hy u v

private theorem board_patch_boundary (p : Pattern) (r : Rect) (ox oy : Int) (positive : 0 < p.e)
    (walls : WallBounds p r ox oy) (i j : Nat) (hi : 0 < i ∧ i ≤ p.e + 2)
    (hj : 0 < j ∧ j ≤ p.e + 1) (boundary : ¬ (2 ≤ i ∧ i ≤ p.e + 1 ∧ 2 ≤ j ∧ j ≤ p.e))
    (u v : Int) :
    sumAt (fun z => cornerAt z u v) (patch p ox oy i j) =
      -(board p r ox oy positive walls).jointDefect i j u v := by
  rw [show patch p ox oy i j = [] by simp [patch, boundary]]
  apply empty_patch_cancels
  have edges : i = 1 ∨ i = p.e + 2 ∨ j = 1 ∨ j = p.e + 1 := by omega
  rcases edges with rfl | rfl | rfl | rfl
  · right
    exact padded_first_line p.e (p.e + 1) r.bottom r.top (fun a c => oy + y p a c) j
  · right
    exact padded_last_line p.e (p.e + 1) r.bottom r.top (fun a c => oy + y p a c) j
  · left
    exact padded_first_line (p.e + 1) p.e r.left r.right (fun c a => ox + x p a c) i
  · left
    exact padded_last_line (p.e + 1) p.e r.left r.right (fun c a => ox + x p a c) i

def pieces (p : Pattern) (r : Rect) (ox oy : Int) (positive : 0 < p.e)
    (walls : WallBounds p r ox oy) : List Rect :=
  (board p r ox oy positive walls).cells ++ patches (p.e + 2) (p.e + 1) (patch p ox oy)

theorem mixed_exact (p : Pattern) (r : Rect) (ox oy : Int) (positive : 0 < p.e)
    (walls : WallBounds p r ox oy) : exact r (pieces p r ox oy positive walls) := by
  apply covers_with_patches (board p r ox oy positive walls) (patch p ox oy)
  intro i hi j hj u v
  by_cases inside : 2 ≤ i + 1 ∧ i + 1 ≤ p.e + 1 ∧ 2 ≤ j + 1 ∧ j + 1 ≤ p.e
  · have h := board_patch_inner p r ox oy positive walls (i - 1) (j - 1) (by omega) (by omega) u v
    rwa [show i - 1 + 2 = i + 1 by omega, show j - 1 + 2 = j + 1 by omega] at h
  · exact board_patch_boundary p r ox oy positive walls (i + 1) (j + 1)
      (by omega) (by omega) inside u v

theorem mixed_refines (p : Pattern) (d : Dim) (ox oy : Int) (positive : 0 < p.e)
    (walls : WallBounds p (box d) ox oy) :
    Refines [d] ((pieces p (box d) ox oy positive walls).map extent) :=
  Refines.one ⟨_, List.Perm.refl _, mixed_exact p (box d) ox oy positive walls⟩

#print axioms triangular_twice
#print axioms x_east
#print axioms y_east
#print axioms x_north
#print axioms y_north
#print axioms diagonal
#print axioms largeSquare_cell
#print axioms smallSquare_extent
#print axioms grid_cell_span
#print axioms mixed_exact
#print axioms mixed_refines

end PSR.Mixed
