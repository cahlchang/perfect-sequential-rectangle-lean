import PairFlow

namespace ScaleEdgeLift

open ScaleCube ScaleExchange
open ScalePairFlow (Matrix rowSum matrixSum)

private theorem sum_const (d : Nat) (c : Int) :
    vertexSum d (fun _ => c) = ((2 ^ d : Nat) : Int) * c := by
  induction d with
  | zero => simp [vertexSum]
  | succ d ih =>
    rw [show 2 ^ (d + 1) = 2 ^ d + 2 ^ d by rw [Nat.pow_succ]; omega]
    simp only [vertexSum, ih, Int.natCast_add, Int.add_mul]

private theorem sum_mul (d : Nat) (u : Int) (f : Vertex d → Int) :
    vertexSum d (fun v => u * f v) = u * vertexSum d f := by
  induction d with
  | zero => rfl
  | succ d ih => simp only [vertexSum, ih, Int.mul_add]

private theorem sum_mono (d : Nat) (f g : Vertex d → Int)
    (order : ∀ v, f v ≤ g v) : vertexSum d f ≤ vertexSum d g := by
  induction d with
  | zero => exact order ()
  | succ d ih =>
    exact Int.add_le_add (ih (fun v => f (false, v)) (fun v => g (false, v)) (fun v => order (false, v)))
      (ih (fun v => f (true, v)) (fun v => g (true, v)) (fun v => order (true, v)))

private theorem signed_abs_bounds (x : Int) : -(x.natAbs : Int) ≤ x ∧ x ≤ (x.natAbs : Int) := by
  by_cases hi : 0 ≤ x
  · have eq := Int.natAbs_of_nonneg hi
    omega
  · have eq := Int.natAbs_of_nonneg (show 0 ≤ -x by omega)
    rw [Int.natAbs_neg] at eq
    omega

private theorem abs_of_interval {x : Int} {n : Nat} (lo : -(n : Int) ≤ x) (hi : x ≤ (n : Int)) :
    x.natAbs ≤ n := by
  by_cases nonnegative : 0 ≤ x
  · have eq := Int.natAbs_of_nonneg nonnegative
    omega
  · have eq := Int.natAbs_of_nonneg (show 0 ≤ -x by omega)
    rw [Int.natAbs_neg] at eq
    omega

private theorem next_multiple (a n : Nat) (pos : 0 < n) : a < n * (a / n + 1) := by
  calc
    a = a % n + n * (a / n) := (Nat.mod_add_div a n).symm
    _ < n + n * (a / n) := Nat.add_lt_add_right (Nat.mod_lt a pos) _
    _ = _ := by rw [Nat.mul_succ, Nat.add_comm]

private theorem abs_scaled_share (d U : Nat) (s : Int) (v : Vertex d) :
    ((U : Int) * distribute d s v).natAbs ≤ ((U : Int) * s).natAbs / 2 ^ d + U := by
  let N := 2 ^ d
  let a := ((U : Int) * s).natAbs
  let quotient := a / N
  let f : Vertex d → Int := fun w => (U : Int) * distribute d s w
  have qGap : (a : Int) < (N : Int) * ((quotient : Int) + 1) := by
    have small := next_multiple a N (Nat.pow_pos (by decide : 0 < (2 : Nat)))
    have cast := Int.ofNat_lt.mpr small
    simpa only [Int.natCast_mul, Int.natCast_add, Int.natCast_one] using cast
  have total : vertexSum d f = (U : Int) * s := by
    dsimp only [f]
    rw [sum_mul, distribute_sum]
  have spread (p q : Vertex d) : f p - f q ≤ (U : Int) := by
    calc
      _ = (U : Int) * (distribute d s p - distribute d s q) := (Int.mul_sub _ _ _).symm
      _ ≤ (U : Int) * 1 :=
        Int.mul_le_mul_of_nonneg_left (distribute_difference d s s (by omega) p q) (by omega)
      _ = _ := Int.mul_one _
  have absBounds := signed_abs_bounds ((U : Int) * s)
  change -(a : Int) ≤ (U : Int) * s ∧ (U : Int) * s ≤ (a : Int) at absBounds
  change (f v).natAbs ≤ quotient + U
  apply abs_of_interval
  · by_cases lo : -((quotient + U : Nat) : Int) ≤ f v
    · exact lo
    · have low (w : Vertex d) : f w ≤ -((quotient : Int) + 1) := by
        have delta := spread w v
        omega
      have summed := sum_mono d f (fun _ => -((quotient : Int) + 1)) low
      rw [total, sum_const, Int.mul_neg] at summed
      change (U : Int) * s ≤ -((N : Int) * ((quotient : Int) + 1)) at summed
      omega
  · by_cases hi : f v ≤ ((quotient + U : Nat) : Int)
    · exact hi
    · have high (w : Vertex d) : (quotient : Int) + 1 ≤ f w := by
        have delta := spread v w
        omega
      have summed := sum_mono d (fun _ => (quotient : Int) + 1) f high
      rw [sum_const, total] at summed
      change (N : Int) * ((quotient : Int) + 1) ≤ (U : Int) * s at summed
      omega

/-- Split the quotient of an old flow among the 2^d matching pairs.
The allocations differ by at most one before restoring the old unit. -/
theorem exists_scaled_distribution (d U : Nat) (x : Int) (multiple : (U : Int) ∣ x) :
    ∃ portions : Vertex d → Int,
      vertexSum d (fun v => (U : Int) * portions v) = x ∧
      (∀ v, ((U : Int) * portions v).natAbs ≤ x.natAbs / 2 ^ d + U) ∧
      (∀ v w, portions v - portions w ≤ 1) := by
  obtain ⟨s, hs⟩ := multiple
  refine ⟨distribute d s, ?_, ?_, distribute_difference d s s (by omega)⟩
  · rw [sum_mul, distribute_sum, hs]
  · intro v
    rw [hs]
    exact abs_scaled_share d U s v

private theorem square_bound {a : Int} {B : Nat} (bound : a.natAbs ≤ B) :
    (a ^ 2).natAbs ≤ B ^ 2 := by
  rw [Int.natAbs_pow]
  exact Nat.pow_le_pow_left bound 2

/-- Round toward zero on one square unit, then correct the remainder
using a bounded two-term Bézout identity for the squares. -/
theorem split_two_bounded {a b : Int} (pair : BezoutPair a b) (x : Int) (B : Nat)
    (aPos : 0 < a) (bPos : 0 < b) (aBound : a.natAbs ≤ B) (bBound : b.natAbs ≤ B) :
    ∃ left right : Int, x = left + right ∧ a ^ 2 ∣ left ∧ b ^ 2 ∣ right ∧
      left.natAbs ≤ x.natAbs + B ^ 6 ∧ right.natAbs ≤ B ^ 6 := by
  let u := a ^ 2
  let v := b ^ 2
  have uPos : 0 < u := Int.pow_pos aPos
  have vPos : 0 < v := Int.pow_pos bPos
  obtain ⟨bezout, leftCoeffBound, rightCoeffBound⟩ := boundedBezout (squareBezout pair) uPos vPos
  let q := x.tdiv u
  let r := x.tmod u
  have split : r + u * q = x := Int.tmod_add_mul_tdiv x u
  have uBound : u.natAbs ≤ B ^ 2 := square_bound aBound
  have vBound : v.natAbs ≤ B ^ 2 := square_bound bBound
  have uAbsPos : 0 < u.natAbs := by
    have cast := Int.natAbs_of_nonneg (show 0 ≤ u by omega)
    omega
  have remainder : r.natAbs ≤ B ^ 2 := by
    change (x.tmod u).natAbs ≤ _
    rw [Int.natAbs_tmod]
    exact Nat.le_trans (Nat.le_of_lt (Nat.mod_lt _ uAbsPos)) uBound
  have base : (u * q).natAbs ≤ x.natAbs := by
    change (u * x.tdiv u).natAbs ≤ _
    rw [Int.natAbs_mul, Int.natAbs_tdiv, Nat.mul_comm]
    exact Nat.div_mul_le_self _ _
  have correction {unit coefficient : Int} (hu : unit.natAbs ≤ B ^ 2)
      (hc : coefficient.natAbs ≤ B ^ 2) : (unit * (r * coefficient)).natAbs ≤ B ^ 6 := by
    simp only [Int.natAbs_mul]
    have bd := Nat.mul_le_mul hu (Nat.mul_le_mul remainder hc)
    simpa only [← Nat.pow_add] using bd
  have corrections : u * (r * bezout.leftCoeff) + v * (r * bezout.rightCoeff) = r := by
    calc
      _ = r * (u * bezout.leftCoeff + v * bezout.rightCoeff) := by rw [Int.mul_add]; ac_rfl
      _ = r := by rw [bezout.eq_one, Int.mul_one]
  refine ⟨u * (q + r * bezout.leftCoeff), v * (r * bezout.rightCoeff), ?_, ⟨_, rfl⟩, ⟨_, rfl⟩, ?_, ?_⟩
  · rw [Int.mul_add u]
    omega
  · rw [Int.mul_add u]
    exact Nat.le_trans (Int.natAbs_add_le _ _)
      (Nat.add_le_add base (correction uBound (Nat.le_trans leftCoeffBound vBound)))
  · exact correction vBound (Nat.le_trans rightCoeffBound uBound)

private theorem scaled_dvd {unit part : Int} (U : Nat) (divides : unit ∣ part) :
    (U : Int) * unit ∣ (U : Int) * part := by
  obtain ⟨k, hk⟩ := divides
  exact ⟨k, by rw [hk, Int.mul_assoc]⟩

private theorem scaled_abs (U average extra : Nat) (s t : Int)
    (allocated : ((U : Int) * s).natAbs ≤ average + U) (piece : t.natAbs ≤ s.natAbs + extra) :
    ((U : Int) * t).natAbs ≤ average + U * (1 + extra) := by
  have castAbs : (U : Int).natAbs = U := by simp
  rw [Int.natAbs_mul, castAbs] at allocated ⊢
  calc
    _ ≤ U * (s.natAbs + extra) := Nat.mul_le_mul_left _ piece
    _ = U * s.natAbs + U * extra := Nat.mul_add _ _ _
    _ ≤ _ := by rw [Nat.mul_add, Nat.mul_one]; omega

private theorem bound_power_six {a : Int} {B : Nat} (pos : 0 < a) (bound : a.natAbs ≤ B) :
    B ^ 6 ≤ B ^ 12 := by
  have cast := Int.natAbs_of_nonneg (show 0 ≤ a by omega)
  have Bpos : 0 < B := by omega
  exact Nat.pow_le_pow_right Bpos (by decide)

/-- With the same list at both ends, send only between equal member indices.
Every component is a multiple of the old unit times that member's square. -/
theorem lift_equal_indices (d U B : Nat) (x : Int) (value : Vertex d → Bool → Int)
    (multiple : (U : Int) ∣ x) (pair : ∀ v, BezoutPair (value v false) (value v true))
    (positive : ∀ v a, 0 < value v a) (bounded : ∀ v a, (value v a).natAbs ≤ B) :
    ∃ lifted : Vertex d → Bool → Int,
      vertexSum d (fun v => lifted v false + lifted v true) = x ∧
      (∀ v a, (U : Int) * value v a ^ 2 ∣ lifted v a) ∧
      (∀ v a, (lifted v a).natAbs ≤ x.natAbs / 2 ^ d + U * (1 + B ^ 12)) := by
  obtain ⟨portions, total, portionBound, _⟩ := exists_scaled_distribution d U x multiple
  have perPair (v : Vertex d) : ∃ parts : Bool → Int,
      portions v = parts false + parts true ∧
      (∀ a, value v a ^ 2 ∣ parts a) ∧ (∀ a, (parts a).natAbs ≤ (portions v).natAbs + B ^ 12) := by
    obtain ⟨left, right, sum, leftDiv, rightDiv, leftBound, rightBound⟩ :=
      split_two_bounded (pair v) (portions v) B (positive v false) (positive v true)
        (bounded v false) (bounded v true)
    have correctionBound := bound_power_six (positive v false) (bounded v false)
    refine ⟨fun a => if a then right else left, sum, ?_, ?_⟩
    · intro a
      cases a <;> assumption
    · intro a
      cases a
      · exact Nat.le_trans leftBound (Nat.add_le_add_left correctionBound _)
      · exact Nat.le_trans rightBound (by omega)
  let parts (v : Vertex d) := Classical.choose (perPair v)
  have facts (v : Vertex d) := Classical.choose_spec (perPair v)
  let lifted (v : Vertex d) (a : Bool) := (U : Int) * parts v a
  have sum (v : Vertex d) : lifted v false + lifted v true = (U : Int) * portions v := by
    change (U : Int) * parts v false + (U : Int) * parts v true = _
    rw [← Int.mul_add, ← (facts v).1]
  refine ⟨lifted, ?_, ?_, ?_⟩
  · simpa only [sum] using total
  · intro v a
    exact scaled_dvd U ((facts v).2.1 a)
  · intro v a
    exact scaled_abs U _ _ _ _ (portionBound v) ((facts v).2.2 a)

/-- At the last coordinate, left and right pairs may differ. Each of
the four components keeps the old unit times both endpoint squares. -/
theorem lift_cross_indices (d U B : Nat) (x : Int) (left right : Vertex d → Bool → Int)
    (multiple : (U : Int) ∣ x)
    (leftPair : ∀ v, BezoutPair (left v false) (left v true))
    (rightPair : ∀ v, BezoutPair (right v false) (right v true))
    (leftPos : ∀ v a, 0 < left v a) (rightPos : ∀ v a, 0 < right v a)
    (leftBound : ∀ v a, (left v a).natAbs ≤ B) (rightBound : ∀ v a, (right v a).natAbs ≤ B) :
    ∃ lifted : Vertex d → Matrix,
      vertexSum d (fun v => matrixSum (lifted v)) = x ∧
      (∀ v a b, (U : Int) * (left v a ^ 2 * right v b ^ 2) ∣ lifted v a b) ∧
      (∀ v a b, (lifted v a b).natAbs ≤ x.natAbs / 2 ^ d + U * (1 + B ^ 12)) := by
  obtain ⟨portions, total, portionBound, _⟩ := exists_scaled_distribution d U x multiple
  have perPair (v : Vertex d) : ∃ parts : Matrix, matrixSum parts = portions v ∧
      (∀ a b, left v a ^ 2 * right v b ^ 2 ∣ parts a b) ∧
      (∀ a b, (parts a b).natAbs ≤ (portions v).natAbs + B ^ 12) := by
    obtain ⟨x00, x01, x10, x11, sum, d00, d01, d10, d11, b00, _, b01, b10, b11⟩ :=
      splitFourSquareMultiples_bounded (leftPair v) (rightPair v) (portions v) B
        ⟨leftPos v false, leftPos v true, rightPos v false, rightPos v true⟩
        ⟨leftBound v false, leftBound v true, rightBound v false, rightBound v true⟩
    let matrix : Matrix := fun a b => match a, b with
      | false, false => x00
      | false, true => x01
      | true, false => x10
      | true, true => x11
    refine ⟨matrix, ?_, ?_, ?_⟩
    · simp only [matrixSum, rowSum, matrix]
      omega
    · intro a b
      cases a <;> cases b <;> assumption
    · intro a b
      cases a <;> cases b <;> dsimp only [matrix] <;> omega
  let parts (v : Vertex d) := Classical.choose (perPair v)
  have facts (v : Vertex d) := Classical.choose_spec (perPair v)
  let lifted (v : Vertex d) (a b : Bool) := (U : Int) * parts v a b
  have sum (v : Vertex d) : matrixSum (lifted v) = (U : Int) * portions v := by
    calc
      matrixSum (lifted v) = (U : Int) * matrixSum (parts v) := by
        simp only [matrixSum, rowSum, lifted, Int.mul_add]
      _ = (U : Int) * portions v := congrArg ((U : Int) * ·) (facts v).1
  refine ⟨lifted, ?_, ?_, ?_⟩
  · simpa only [sum] using total
  · intro v a b
    exact scaled_dvd U ((facts v).2.1 a b)
  · intro v a b
    exact scaled_abs U _ _ _ _ (portionBound v) ((facts v).2.2 a b)

private theorem endpoint_square_dvd {U p r flow : Int} (old : p ^ 2 ∣ U)
    (newUnit : U * r ^ 2 ∣ flow) : (p * r) ^ 2 ∣ flow := by
  obtain ⟨a, ha⟩ := old
  rw [Int.mul_pow]
  apply Int.dvd_trans ?_ newUnit
  refine ⟨a, ?_⟩
  rw [ha]
  ac_rfl

theorem equal_index_endpoint_divisibility {U p q r flow : Int}
    (oldLeft : p ^ 2 ∣ U) (oldRight : q ^ 2 ∣ U) (lifted : U * r ^ 2 ∣ flow) :
    (p * r) ^ 2 ∣ flow ∧ (q * r) ^ 2 ∣ flow :=
  ⟨endpoint_square_dvd oldLeft lifted, endpoint_square_dvd oldRight lifted⟩

theorem cross_index_endpoint_divisibility {U p q r s flow : Int}
    (oldLeft : p ^ 2 ∣ U) (oldRight : q ^ 2 ∣ U) (lifted : U * (r ^ 2 * s ^ 2) ∣ flow) :
    (p * r) ^ 2 ∣ flow ∧ (q * s) ^ 2 ∣ flow := by
  constructor
  · apply endpoint_square_dvd oldLeft
    exact Int.dvd_trans ⟨s ^ 2, Int.mul_assoc _ _ _ |>.symm⟩ lifted
  · apply endpoint_square_dvd oldRight
    apply Int.dvd_trans ?_ lifted
    exact ⟨r ^ 2, by ac_rfl⟩

#print axioms exists_scaled_distribution
#print axioms split_two_bounded
#print axioms lift_equal_indices
#print axioms lift_cross_indices
#print axioms equal_index_endpoint_divisibility
#print axioms cross_index_endpoint_divisibility

end ScaleEdgeLift
