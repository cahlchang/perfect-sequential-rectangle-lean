import MixedBoard

namespace PSR.Mixed

open ScaleGrid ScaleCollar

/-- The full group stays below s and its coordinate error is small compared to the margin. -/
structure BlockBounds (p : Pattern) (s : Nat) : Prop where
  order : 2 ≤ p.e
  highest : (p.first : Int) + step p * ((p.e : Int) * ((p.e : Int) + 1) - 1) ≤ (s : Int)
  margin : 100 * (p.e : Int) * (s : Int) < (p.margin : Int)

def largeIndex (p : Pattern) (a c : Nat) : Nat := p.e * a + (p.e - 1 - c)
def smallIndex (p : Pattern) (a c : Nat) : Nat := a + p.e * c

theorem largeIndex_decode (p : Pattern) (a c : Nat) (hc : c < p.e) :
    largeIndex p a c / p.e = a ∧ largeIndex p a c % p.e = p.e - 1 - c := by
  have h : p.e - 1 - c < p.e := by omega
  simp [largeIndex, Nat.mul_add_div (show 0 < p.e by omega), Nat.div_eq_of_lt h, Nat.mod_eq_of_lt h]

theorem smallIndex_decode (p : Pattern) (a c : Nat) (ha : a < p.e) :
    smallIndex p a c % p.e = a ∧ smallIndex p a c / p.e = c := by
  simp [smallIndex, Nat.add_mul_div_left _ _ (show 0 < p.e by omega), Nat.div_eq_of_lt ha,
    Nat.mod_eq_of_lt ha]

theorem largeIndex_encode (p : Pattern) (i : Nat) (positive : 0 < p.e)
    (hi : i < p.e * (p.e + 1)) :
    i / p.e ≤ p.e ∧ p.e - 1 - i % p.e < p.e ∧
      largeIndex p (i / p.e) (p.e - 1 - i % p.e) = i := by
  have quotient : i / p.e < p.e + 1 :=
    (Nat.div_lt_iff_lt_mul positive).mpr (by simpa [Nat.mul_comm] using hi)
  have rem := Nat.mod_lt i positive
  exact ⟨by omega, by omega, by
    unfold largeIndex
    rw [show p.e - 1 - (p.e - 1 - i % p.e) = i % p.e by omega]
    exact Nat.div_add_mod i p.e⟩

theorem smallIndex_encode (p : Pattern) (i : Nat) (positive : 0 < p.e)
    (hi : i < p.e * (p.e - 1)) :
    i % p.e < p.e ∧ i / p.e < p.e - 1 ∧ smallIndex p (i % p.e) (i / p.e) = i := by
  refine ⟨Nat.mod_lt i positive, (Nat.div_lt_iff_lt_mul positive).mpr ?_, ?_⟩
  · simpa [Nat.mul_comm] using hi
  · simpa [smallIndex, Nat.add_comm] using Nat.div_add_mod i p.e

theorem large_index (p : Pattern) (a c : Nat) (hc : c < p.e) :
    large p a c = 4 * (p.margin : Int) + (p.first : Int) + step p * (largeIndex p a c : Int) := by
  have row : ((p.e - 1 - c : Nat) : Int) = (p.e : Int) - 1 - (c : Int) := by omega
  simp only [large, largeIndex, base, run, Int.natCast_add, Int.natCast_mul, row, Int.mul_sub,
    Int.mul_add, Int.mul_one, Int.mul_assoc]
  omega

theorem small_index (p : Pattern) (a c : Nat) :
    small p a c = (p.first : Int) + step p * (smallIndex p a c : Int) := by
  simp only [small, smallIndex, run, Int.natCast_add, Int.natCast_mul, Int.mul_add, Int.mul_assoc]
  omega

private theorem gapBudget {p : Pattern} {s : Nat} (bounds : BlockBounds p s) :
    0 ≤ step p ∧ step p ≤ (s : Int) ∧ 0 ≤ run p ∧ run p ≤ (s : Int) := by
  have en : 0 ≤ (p.e : Int) := Int.natCast_nonneg _
  have sn : 0 ≤ step p := Int.natCast_nonneg _
  have et : 2 ≤ p.e := bounds.order
  have top := bounds.highest
  have first := Int.natCast_nonneg p.first
  have index : (p.e : Int) ≤ (p.e : Int) * ((p.e : Int) + 1) - 1 := by
    have h := Int.mul_le_mul_of_nonneg_left (show (2 : Int) ≤ (p.e : Int) + 1 by omega) en
    omega
  have runBound := Int.mul_le_mul_of_nonneg_left index sn
  have stepBound := Int.mul_le_mul_of_nonneg_left (show (1 : Int) ≤ (p.e : Int) by omega) sn
  unfold run
  refine ⟨sn, ?_, Int.mul_nonneg sn en, ?_⟩
  · rw [Int.mul_one] at stepBound
    omega
  · omega

theorem large_range {p : Pattern} {s : Nat} (bounds : BlockBounds p s)
    {a c : Nat} (ha : a ≤ p.e) (hc : c < p.e) :
    4 * (p.margin : Int) ≤ large p a c ∧ large p a c ≤ 4 * (p.margin : Int) + s := by
  have hIndex := Int.mul_le_mul_of_nonneg_left (show (a : Int) ≤ (p.e : Int) by omega)
    (Int.natCast_nonneg p.e)
  have row : ((p.e - 1 - c : Nat) : Int) = (p.e : Int) - 1 - (c : Int) := by omega
  have largest : (largeIndex p a c : Int) ≤ (p.e : Int) * ((p.e : Int) + 1) - 1 := by
    simp only [largeIndex, Int.natCast_add, Int.natCast_mul, row, Int.mul_add, Int.mul_one]
    omega
  have h := Int.mul_le_mul_of_nonneg_left largest (show 0 ≤ step p from Int.natCast_nonneg _)
  have lower := Int.mul_nonneg (show 0 ≤ step p from Int.natCast_nonneg _)
    (Int.natCast_nonneg (largeIndex p a c))
  have first := Int.natCast_nonneg p.first
  have top := bounds.highest
  rw [large_index p a c hc]
  omega

theorem small_range {p : Pattern} {s : Nat} (bounds : BlockBounds p s)
    {a c : Nat} (ha : a ≤ p.e) (hc : c < p.e) : 0 ≤ small p a c ∧ small p a c ≤ (s : Int) := by
  have row := Int.mul_le_mul_of_nonneg_left (show (c : Int) + 1 ≤ (p.e : Int) by omega)
    (Int.natCast_nonneg p.e)
  have order := bounds.order
  have largest : (smallIndex p a c : Int) ≤ (p.e : Int) * ((p.e : Int) + 1) - 1 := by
    simp only [smallIndex, Int.natCast_add, Int.natCast_mul, Int.mul_add, Int.mul_one] at *
    omega
  have h := Int.mul_le_mul_of_nonneg_left largest (show 0 ≤ step p from Int.natCast_nonneg _)
  have top := bounds.highest
  exact ⟨small_nonneg p a c, by rw [small_index]; omega⟩

private theorem x_first_error {p : Pattern} {s : Nat} (bounds : BlockBounds p s)
    (c : Nat) (hc : c < p.e) : -((c : Int) * (s : Int)) ≤ x p 0 c ∧ x p 0 c ≤ (c : Int) * (s : Int) := by
  induction c with
  | zero => simp [(origin p).1]
  | succ c ih =>
    have previous := ih (by omega)
    have stride := gapBudget bounds
    have gap := small_range bounds (a := 0) (c := c) (by omega) (by omega)
    rw [x_north]
    simp only [Int.natCast_succ, Int.add_mul, Int.one_mul]
    omega

private theorem y_first_error {p : Pattern} {s : Nat} (bounds : BlockBounds p s)
    (a : Nat) (ha : a ≤ p.e) : -((a : Int) * (s : Int)) ≤ y p a 0 ∧ y p a 0 ≤ (a : Int) * (s : Int) := by
  induction a with
  | zero => simp [(origin p).2]
  | succ a ih =>
    have previous := ih (by omega)
    have stride := gapBudget bounds
    have order := bounds.order
    have gap := small_range bounds (a := a) (c := 0) (by omega) (by omega)
    rw [y_east]
    simp only [Int.natCast_succ, Int.add_mul, Int.one_mul]
    omega

theorem x_error {p : Pattern} {s : Nat} (bounds : BlockBounds p s)
    (a c : Nat) (ha : a ≤ p.e + 1) (hc : c < p.e) :
    -(((a : Int) + (c : Int)) * (s : Int)) ≤ x p a c - 4 * (p.margin : Int) * (a : Int) ∧
      x p a c - 4 * (p.margin : Int) * (a : Int) ≤ ((a : Int) + (c : Int)) * (s : Int) := by
  induction a with
  | zero => simpa using x_first_error bounds c hc
  | succ a ih =>
    have previous := ih (by omega)
    have increment := large_range bounds (a := a) (c := c) (by omega) hc
    rw [x_east]
    simp only [Int.natCast_succ, Int.add_mul, Int.mul_add, Int.one_mul, Int.mul_one] at *
    omega

theorem y_error {p : Pattern} {s : Nat} (bounds : BlockBounds p s)
    (a c : Nat) (ha : a ≤ p.e) (hc : c ≤ p.e) :
    -(((a : Int) + (c : Int)) * (s : Int)) ≤ y p a c - 4 * (p.margin : Int) * (c : Int) ∧
      y p a c - 4 * (p.margin : Int) * (c : Int) ≤ ((a : Int) + (c : Int)) * (s : Int) := by
  induction c with
  | zero => simpa using y_first_error bounds a ha
  | succ c ih =>
    have previous := ih (by omega)
    have increment := large_range bounds (a := a) (c := c) ha (by omega)
    rw [y_north]
    simp only [Int.natCast_succ, Int.add_mul, Int.mul_add, Int.one_mul, Int.mul_one] at *
    omega

private theorem error_le_margin {p : Pattern} {s a c : Nat} (bounds : BlockBounds p s)
    (steps : a + c ≤ 2 * p.e) : ((a : Int) + (c : Int)) * (s : Int) ≤ (p.margin : Int) := by
  have h := Int.mul_le_mul_of_nonneg_right (show (a : Int) + (c : Int) ≤ 2 * (p.e : Int) by omega)
    (Int.natCast_nonneg s)
  have margin := bounds.margin
  have nonnegative := Int.mul_nonneg (Int.natCast_nonneg p.e) (Int.natCast_nonneg s)
  simp only [Int.mul_assoc] at h margin
  omega

def boardDims (p : Pattern) : Dim :=
  (4 * p.margin * (p.e + 1) + 4 * p.margin, 4 * p.margin * p.e + 4 * p.margin)

def padding (p : Pattern) : Int := 2 * (p.margin : Int)

theorem row_wall_gaps {p : Pattern} {s : Nat} (bounds : BlockBounds p s)
    {c : Nat} (hc : c < p.e) :
    (p.margin : Int) ≤ padding p + x p 0 c ∧ padding p + x p 0 c ≤ 3 * (p.margin : Int) ∧
      (p.margin : Int) ≤ ((boardDims p).1 : Int) - (padding p + x p (p.e + 1) c) ∧
      ((boardDims p).1 : Int) - (padding p + x p (p.e + 1) c) ≤ 3 * (p.margin : Int) := by
  have atLeft := x_error bounds 0 c (by omega) hc
  have atRight := x_error bounds (p.e + 1) c (by omega) hc
  have leftError := error_le_margin bounds (a := 0) (c := c) (by omega)
  have rightError := error_le_margin bounds (a := p.e + 1) (c := c) (by omega)
  have castFour : ((4 : Nat) : Int) = 4 := rfl
  simp only [padding, boardDims, Int.natCast_add, Int.natCast_mul, Int.natCast_zero,
    Int.zero_add, Int.mul_zero, Int.sub_zero, castFour] at *
  omega

theorem column_wall_gaps {p : Pattern} {s : Nat} (bounds : BlockBounds p s)
    {a : Nat} (ha : a ≤ p.e) :
    (p.margin : Int) ≤ padding p + y p a 0 ∧ padding p + y p a 0 ≤ 3 * (p.margin : Int) ∧
      (p.margin : Int) ≤ ((boardDims p).2 : Int) - (padding p + y p a p.e) ∧
      ((boardDims p).2 : Int) - (padding p + y p a p.e) ≤ 3 * (p.margin : Int) := by
  have atBottom := y_error bounds a 0 ha (by omega)
  have atTop := y_error bounds a p.e ha (by omega)
  have bottomError := error_le_margin bounds (a := a) (c := 0) (by omega)
  have topError := error_le_margin bounds (a := a) (c := p.e) (by omega)
  have castFour : ((4 : Nat) : Int) = 4 := rfl
  simp only [padding, boardDims, Int.natCast_add, Int.natCast_mul, Int.natCast_zero,
    Int.add_zero, Int.mul_zero, Int.sub_zero, castFour] at *
  omega

theorem numeric_walls {p : Pattern} {s : Nat} (bounds : BlockBounds p s) :
    WallBounds p (box (boardDims p)) (padding p) (padding p) := by
  have nonnegative := Int.natCast_nonneg p.margin
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro a ha c hc
    have h := (large_range bounds ha hc).1
    omega
  · intro c hc
    have h := (row_wall_gaps bounds hc).1
    change 0 ≤ _
    omega
  · intro c hc
    have h := (row_wall_gaps bounds hc).2.2.1
    change _ ≤ ((boardDims p).1 : Int)
    omega
  · intro a ha
    have h := (column_wall_gaps bounds ha).1
    change 0 ≤ _
    omega
  · intro a ha
    have h := (column_wall_gaps bounds ha).2.2.1
    change _ ≤ ((boardDims p).2 : Int)
    omega

theorem board_dims_upper {p : Pattern} {s : Nat} (bounds : BlockBounds p s) :
    (boardDims p).1 < 10 * p.e * p.margin ∧ (boardDims p).2 < 10 * p.e * p.margin := by
  have order := bounds.order
  have nonnegative := Int.mul_nonneg
    (Int.mul_nonneg (by decide : (0 : Int) ≤ 100) (Int.natCast_nonneg p.e)) (Int.natCast_nonneg s)
  have big := bounds.margin
  have marginPos : 0 < p.margin := by omega
  have xSize : (boardDims p).1 = (4 * (p.e + 1) + 4) * p.margin := by
    simp only [boardDims, Nat.add_mul]
    ac_rfl
  have ySize : (boardDims p).2 = (4 * p.e + 4) * p.margin := by
    simp only [boardDims, Nat.add_mul]
    ac_rfl
  rw [xSize, ySize]
  exact ⟨Nat.mul_lt_mul_of_pos_right (by omega) marginPos,
    Nat.mul_lt_mul_of_pos_right (by omega) marginPos⟩

theorem block_cell_span {p : Pattern} {s : Nat} (bounds : BlockBounds p s)
    (i : Fin (p.e + 3)) (j : Fin (p.e + 2)) :
    let g := board p (box (boardDims p)) (padding p) (padding p)
      (by have h := bounds.order; omega) (numeric_walls bounds)
    let dims := extent (g.cell i j)
    p.margin ≤ dims.1 ∧ dims.1 ≤ 10 * p.margin ∧
      p.margin ≤ dims.2 ∧ dims.2 ≤ 10 * p.margin := by
  have order := bounds.order
  have compare := Int.mul_le_mul_of_nonneg_right (show (1 : Int) ≤ 100 * (p.e : Int) by omega)
    (Int.natCast_nonneg s)
  have margin := bounds.margin
  have sSmall : (s : Int) ≤ (p.margin : Int) := by omega
  have nonnegative := Int.natCast_nonneg p.margin
  have longs (a : Nat) (ha : a ≤ p.e) (c : Nat) (hc : c < p.e) :
      (p.margin : Int) ≤ large p a c ∧ large p a c ≤ 10 * (p.margin : Int) := by
    have h := large_range bounds ha hc
    omega
  have spans := grid_cell_span p (box (boardDims p)) (padding p) (padding p) (p.margin : Int)
    (10 * (p.margin : Int)) (by omega) (numeric_walls bounds) longs
    (fun c hc => by
      have h := row_wall_gaps bounds hc
      change (p.margin : Int) ≤ padding p + x p 0 c - 0 ∧
        padding p + x p 0 c - 0 ≤ 10 * (p.margin : Int)
      omega)
    (fun c hc => by
      have h := row_wall_gaps bounds hc
      change (p.margin : Int) ≤ ((boardDims p).1 : Int) - (padding p + x p (p.e + 1) c) ∧
        ((boardDims p).1 : Int) - (padding p + x p (p.e + 1) c) ≤ 10 * (p.margin : Int)
      omega)
    (fun a ha => by
      have h := column_wall_gaps bounds ha
      change (p.margin : Int) ≤ padding p + y p a 0 - 0 ∧
        padding p + y p a 0 - 0 ≤ 10 * (p.margin : Int)
      omega)
    (fun a ha => by
      have h := column_wall_gaps bounds ha
      change (p.margin : Int) ≤ ((boardDims p).2 : Int) - (padding p + y p a p.e) ∧
        ((boardDims p).2 : Int) - (padding p + y p a p.e) ≤ 10 * (p.margin : Int)
      omega)
    i j
  let g := board p (box (boardDims p)) (padding p) (padding p)
    (by omega) (numeric_walls bounds)
  change (p.margin : Int) ≤ ((extent (g.cell i j)).1 : Int) ∧
    ((extent (g.cell i j)).1 : Int) ≤ 10 * (p.margin : Int) ∧
    (p.margin : Int) ≤ ((extent (g.cell i j)).2 : Int) ∧
    ((extent (g.cell i j)).2 : Int) ≤ 10 * (p.margin : Int) at spans
  change p.margin ≤ (extent (g.cell i j)).1 ∧ (extent (g.cell i j)).1 ≤ 10 * p.margin ∧
    p.margin ≤ (extent (g.cell i j)).2 ∧ (extent (g.cell i j)).2 ≤ 10 * p.margin
  omega

def blockPieces {p : Pattern} {s : Nat} (bounds : BlockBounds p s) : List Rect :=
  pieces p (box (boardDims p)) (padding p) (padding p)
    (by have h := bounds.order; omega) (numeric_walls bounds)

theorem block_exact {p : Pattern} {s : Nat} (bounds : BlockBounds p s) :
    exact (box (boardDims p)) (blockPieces bounds) :=
  mixed_exact p _ _ _ _ _

theorem block_refines {p : Pattern} {s : Nat} (bounds : BlockBounds p s) :
    Refines [boardDims p] ((blockPieces bounds).map extent) :=
  mixed_refines p _ _ _ _ _

#print axioms large_index
#print axioms small_index
#print axioms largeIndex_decode
#print axioms smallIndex_decode
#print axioms largeIndex_encode
#print axioms smallIndex_encode
#print axioms numeric_walls
#print axioms board_dims_upper
#print axioms block_cell_span
#print axioms block_exact
#print axioms block_refines

end PSR.Mixed
