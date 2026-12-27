import StaggeredBoard

namespace ScaleStaggeredWalls

open ScaleGrid ScaleStaggered ScaleStaggeredBoard

def incrementCap (k step : Nat) : Int := ((k ^ 2 * step : Nat) : Int)

def boardWidth (k first tau : Nat) : Int := (k : Int) * (first : Int) + 16 * (tau : Int)

def squareFrame (k first tau : Nat) : Rect :=
  have nonnegative : 0 ≤ boardWidth k first tau := by
    unfold boardWidth
    exact Int.add_nonneg (Int.mul_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _))
      (Int.mul_nonneg (by decide) (Int.natCast_nonneg _))
  ⟨0, boardWidth k first tau, 0, boardWidth k first tau, nonnegative, nonnegative⟩

/-- At each end we measure the distance inward from the corresponding wall. -/
def EndMargins (k first tau : Nat) (cut : Nat → Int) : Prop :=
  6 * (tau : Int) ≤ cut 0 ∧ cut 0 ≤ 10 * (tau : Int) ∧
    6 * (tau : Int) ≤ boardWidth k first tau - cut k ∧ boardWidth k first tau - cut k ≤ 10 * (tau : Int)

theorem side_error {k a c : Nat} (first step : Nat) (ha : a < k) (hc : c < k) :
    0 ≤ side k first step a c - (first : Int) ∧ side k first step a c - (first : Int) ≤ incrementCap k step := by
  have nonnegative : 0 ≤ (step : Int) * (rankValue k a c : Int) :=
    Int.mul_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _)
  have natural : rankValue k a c * step ≤ k ^ 2 * step :=
    Nat.mul_le_mul_right step (by simpa only [Nat.pow_two] using Nat.le_of_lt (rankValue_lt ha hc))
  have upper : (step : Int) * (rankValue k a c : Int) ≤ incrementCap k step := by
    simpa only [incrementCap, Int.natCast_mul, Int.mul_comm] using Int.ofNat_le.mpr natural
  unfold side
  omega

private theorem row_start_increment (k first step : Nat) (origin : Int) (c : Nat) (hc : c + 1 < k) :
    -incrementCap k step ≤ rowStart k first step origin (c + 1) - rowStart k first step origin c ∧
      rowStart k first step origin (c + 1) - rowStart k first step origin c ≤ incrementCap k step := by
  have low := side_error first step (a := 0) (by omega : 0 < k) (show c < k by omega)
  have high := side_error first step (a := 0) (by omega : 0 < k) hc
  by_cases parity : c % 2 = 1
  · simp only [rowStart, parity, ite_true]
    omega
  · simp only [rowStart, parity, ite_false]
    omega

private theorem column_start_increment (k first step : Nat) (origin : Int) (a : Nat) (ha : a + 1 < k) :
    -incrementCap k step ≤ columnStart k first step origin (a + 1) - columnStart k first step origin a ∧
      columnStart k first step origin (a + 1) - columnStart k first step origin a ≤ incrementCap k step := by
  have low := side_error first step (c := 0) (show a < k by omega) (by omega : 0 < k)
  have high := side_error first step (c := 0) ha (by omega : 0 < k)
  by_cases parity : a % 2 = 0
  · simp only [columnStart, parity, ite_true]
    omega
  · simp only [columnStart, parity, ite_false]
    omega

private theorem offset_error (k : Nat) (cap origin : Int) (start : Nat → Int)
    (initial : start 0 = origin)
    (increments : ∀ i, i + 1 < k → -cap ≤ start (i + 1) - start i ∧ start (i + 1) - start i ≤ cap)
    (i : Nat) (inside : i < k) :
    -((i : Int) * cap) ≤ start i - origin ∧ start i - origin ≤ (i : Int) * cap := by
  induction i with
  | zero => simp [initial]
  | succ i ih =>
    have old := ih (by omega)
    have difference := increments i inside
    simp only [Int.natCast_succ, Int.add_mul, Int.one_mul]
    omega

private theorem prefix_error (k : Nat) (first cap : Int) (cut : Nat → Int)
    (increments : ∀ i, i < k → 0 ≤ cut (i + 1) - cut i - first ∧ cut (i + 1) - cut i - first ≤ cap)
    (i : Nat) (inside : i ≤ k) :
    0 ≤ cut i - cut 0 - (i : Int) * first ∧ cut i - cut 0 - (i : Int) * first ≤ (i : Int) * cap := by
  induction i with
  | zero => simp
  | succ i ih =>
    have old := ih (by omega)
    have difference := increments i (by omega)
    simp only [Int.natCast_succ, Int.add_mul, Int.one_mul]
    omega

private theorem row_cut_error {k c : Nat} (first step : Nat) (origin : Int) (hc : c < k) :
    let cut := rowCut k first step (rowStart k first step origin) c
    0 ≤ cut k - cut 0 - (k : Int) * (first : Int) ∧
      cut k - cut 0 - (k : Int) * (first : Int) ≤ (k : Int) * incrementCap k step := by
  refine prefix_error k (first : Int) (incrementCap k step)
    (rowCut k first step (rowStart k first step origin) c) (fun i hi => ?_) k (Nat.le_refl k)
  rw [rowCut]
  have bound := side_error first step hi hc
  omega

private theorem column_cut_error {k a : Nat} (first step : Nat) (origin : Int) (ha : a < k) :
    let cut := columnCut k first step (columnStart k first step origin) a
    0 ≤ cut k - cut 0 - (k : Int) * (first : Int) ∧
      cut k - cut 0 - (k : Int) * (first : Int) ≤ (k : Int) * incrementCap k step := by
  refine prefix_error k (first : Int) (incrementCap k step)
    (columnCut k first step (columnStart k first step origin) a) (fun i hi => ?_) k (Nat.le_refl k)
  rw [columnCut]
  have bound := side_error first step ha hi
  omega

private theorem cap_nonnegative (k step : Nat) : 0 ≤ incrementCap k step := Int.natCast_nonneg _

private theorem full_cap {k step tau : Nat} (budget : k ^ 3 * step ≤ tau) :
    (k : Int) * incrementCap k step ≤ (tau : Int) := by
  have expand : k * (k ^ 2 * step) = k ^ 3 * step := by
    simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul]
    ac_rfl
  rw [incrementCap, ← Int.natCast_mul, expand]
  exact Int.ofNat_le.mpr budget

private theorem end_margins {k first step tau line : Nat} (cut : Nat → Int) (lineBound : line < k)
    (budget : k ^ 3 * step ≤ tau)
    (startLow : -((line : Int) * incrementCap k step) ≤ cut 0 - 8 * (tau : Int))
    (startHigh : cut 0 - 8 * (tau : Int) ≤ (line : Int) * incrementCap k step)
    (cutLow : 0 ≤ cut k - cut 0 - (k : Int) * (first : Int))
    (cutHigh : cut k - cut 0 - (k : Int) * (first : Int) ≤ (k : Int) * incrementCap k step) :
    EndMargins k first tau cut := by
  have span := full_cap budget
  have originBound : (line : Int) * incrementCap k step ≤ (k : Int) * incrementCap k step :=
    Int.mul_le_mul_of_nonneg_right (Int.ofNat_le.mpr (Nat.le_of_lt lineBound)) (cap_nonnegative k step)
  unfold EndMargins boardWidth
  omega

/-- Every horizontal cut line gives both end distances within the collar range. -/
theorem row_end_margins {k c : Nat} (first step tau : Nat) (hc : c < k) (budget : k ^ 3 * step ≤ tau) :
    EndMargins k first tau (rowCut k first step (rowStart k first step (8 * (tau : Int))) c) := by
  have start := offset_error k (incrementCap k step) (8 * (tau : Int))
    (rowStart k first step (8 * (tau : Int))) rfl (row_start_increment k first step (8 * (tau : Int))) c hc
  have cut := row_cut_error first step (8 * (tau : Int)) hc
  exact end_margins _ hc budget start.1 start.2 cut.1 cut.2

/-- Every vertical cut line gives both end distances within the collar range. -/
theorem column_end_margins {k a : Nat} (first step tau : Nat) (ha : a < k) (budget : k ^ 3 * step ≤ tau) :
    EndMargins k first tau (columnCut k first step (columnStart k first step (8 * (tau : Int))) a) := by
  have start := offset_error k (incrementCap k step) (8 * (tau : Int))
    (columnStart k first step (8 * (tau : Int))) rfl (column_start_increment k first step (8 * (tau : Int))) a ha
  have cut := column_cut_error first step (8 * (tau : Int)) ha
  exact end_margins _ ha budget start.1 start.2 cut.1 cut.2

theorem square_wall_bounds (k first step tau : Nat) (budget : k ^ 3 * step ≤ tau) :
    WallBounds k first step (squareFrame k first tau) (8 * (tau : Int)) (8 * (tau : Int)) := by
  have tauNonnegative : 0 ≤ (tau : Int) := Int.natCast_nonneg _
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro c hc
    have h := (row_end_margins first step tau hc budget).1
    change 0 ≤ _
    omega
  · intro c hc
    have h := (row_end_margins first step tau hc budget).2.2.1
    change _ ≤ boardWidth k first tau
    omega
  · intro a ha
    have h := (column_end_margins first step tau ha budget).1
    change 0 ≤ _
    omega
  · intro a ha
    have h := (column_end_margins first step tau ha budget).2.2.1
    change _ ≤ boardWidth k first tau
    omega

/-- Square board coverage with wall bounds derived from the actual staggered cuts. -/
theorem square_board_covers (k first step tau : Nat) (positive : 0 < k) (budget : k ^ 3 * step ≤ tau)
    (u v : Int) :
    let frame := squareFrame k first tau
    let grid := board k first step positive frame (8 * (tau : Int)) (8 * (tau : Int))
      (square_wall_bounds k first step tau budget)
    sumAt (fun rect => cellAt rect u v) grid.cells = cellAt frame u v :=
  board_covers k first step positive (squareFrame k first tau) (8 * (tau : Int)) (8 * (tau : Int))
    (square_wall_bounds k first step tau budget) u v

#print axioms side_error
#print axioms row_end_margins
#print axioms column_end_margins
#print axioms square_wall_bounds
#print axioms square_board_covers

end ScaleStaggeredWalls
