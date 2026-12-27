import FlowBudget

namespace ScaleFlowUnit

open ScaleCube ScalePairFlow ScaleFiberBalance ScaleNetwork ScaleDiagonal ScaleIterated ScaleFlowBudget

/-- A positive common multiple, expressed as bounded integer multiples of
each endpoint scale. -/
structure SmallCommonMultiple (left right cap : Nat) where
  value : Nat
  leftRatio : Nat
  rightRatio : Nat
  positive : 0 < value
  leftPositive : 0 < leftRatio
  rightPositive : 0 < rightRatio
  leftBound : leftRatio ≤ cap
  rightBound : rightRatio ≤ cap
  leftEq : value = left * leftRatio
  rightEq : value = right * rightRatio

theorem SmallCommonMultiple.scale_bounds {left right cap : Nat} (w : SmallCommonMultiple left right cap) :
    w.value ≤ left * cap ∧ w.value ≤ right * cap := by
  constructor
  · rw [w.leftEq]
    exact Nat.mul_le_mul_left left w.leftBound
  · rw [w.rightEq]
    exact Nat.mul_le_mul_left right w.rightBound

private def extendSame {left right B : Nat} (w : SmallCommonMultiple left right B)
    (a : Nat) (positive : 0 < a) : SmallCommonMultiple (left * a) (right * a) B where
  value := w.value * a
  leftRatio := w.leftRatio
  rightRatio := w.rightRatio
  positive := Nat.mul_pos w.positive positive
  leftPositive := w.leftPositive
  rightPositive := w.rightPositive
  leftBound := w.leftBound
  rightBound := w.rightBound
  leftEq := by rw [w.leftEq]; ac_rfl
  rightEq := by rw [w.rightEq]; ac_rfl

private def extendDifferent {left right B a b : Nat} (w : SmallCommonMultiple left right B)
    (aPos : 0 < a) (bPos : 0 < b) (aBound : a ≤ B) (bBound : b ≤ B) :
    SmallCommonMultiple (left * a) (right * b) (B ^ 2) where
  value := w.value * (a * b)
  leftRatio := w.leftRatio * b
  rightRatio := w.rightRatio * a
  positive := Nat.mul_pos w.positive (Nat.mul_pos aPos bPos)
  leftPositive := Nat.mul_pos w.leftPositive bPos
  rightPositive := Nat.mul_pos w.rightPositive aPos
  leftBound := by simpa only [Nat.pow_two] using Nat.mul_le_mul w.leftBound bBound
  rightBound := by simpa only [Nat.pow_two] using Nat.mul_le_mul w.rightBound aBound
  leftEq := by rw [w.leftEq]; ac_rfl
  rightEq := by rw [w.rightEq]; ac_rfl

private def inFiber {p B a b : Nat} (pPos : 0 < p) (aPos : 0 < a) (bPos : 0 < b)
    (aBound : a ≤ B) (bBound : b ≤ B) : SmallCommonMultiple (p * a) (p * b) B where
  value := p * (a * b)
  leftRatio := b
  rightRatio := a
  positive := Nat.mul_pos pPos (Nat.mul_pos aPos bPos)
  leftPositive := bPos
  rightPositive := aPos
  leftBound := bBound
  rightBound := aBound
  leftEq := by rw [Nat.mul_assoc]
  rightEq := by ac_rfl

private def widen {left right cap newCap : Nat} (w : SmallCommonMultiple left right cap)
    (bound : cap ≤ newCap) : SmallCommonMultiple left right newCap :=
  { w with leftBound := Nat.le_trans w.leftBound bound, rightBound := Nat.le_trans w.rightBound bound }

/-- Along an old edge the new common factor multiplies the previous common
multiple. Along a new internal edge the two new factors are the ratios. -/
theorem prime_unit_common {d B : Nat} (f : FactorList d B) (k : Nat) (e : PrimeEdge d k) :
    ∃ w : SmallCommonMultiple (scale f k ((primeGraph d k).src e)) (scale f k ((primeGraph d k).dst e)) B,
      primeUnit f k e = w.value ^ 2 := by
  induction k with
  | zero => nomatch e
  | succ k ih =>
    rcases e with ⟨e, v, a⟩ | ⟨x, e⟩
    · obtain ⟨w, unit⟩ := ih e
      refine ⟨extendSame w (f.value v a) (f.positive v a), ?_⟩
      simp only [primeUnit, unit, extendSame, Nat.mul_pow]
    · let left := pairSource d e
      let right := pairTarget d e
      refine ⟨inFiber (scale_limits f k x).1 (f.positive left.1 left.2) (f.positive right.1 right.2)
        (f.bounded left.1 left.2) (f.bounded right.1 right.2), ?_⟩
      simp only [primeUnit, inFiber, Nat.mul_pow] <;> rfl

/-- The final external edge may add different factors at its endpoints.
Each previous ratio is multiplied by at most one new factor. -/
theorem final_unit_common {d k lastDepth B : Nat} (f : FactorList d B)
    (last : PrimePoint d k → FactorList lastDepth B) (e : LiftEdge (PrimePoint d k) (PrimeEdge d k) lastDepth) :
    ∃ w : SmallCommonMultiple (finalScale f last ((finalGraph d k lastDepth).src e))
      (finalScale f last ((finalGraph d k lastDepth).dst e)) (B ^ 2), finalUnit f last e = (w.value : Int) ^ 2 := by
  rcases e with ⟨e, v, a, b⟩ | ⟨x, e⟩
  · obtain ⟨w, unit⟩ := prime_unit_common f k e
    let left := last ((primeGraph d k).src e)
    let right := last ((primeGraph d k).dst e)
    refine ⟨extendDifferent w (left.positive v a) (right.positive v b) (left.bounded v a) (right.bounded v b), ?_⟩
    simp only [finalUnit, liftUnit, unit, extendDifferent, Int.natCast_mul, Int.natCast_pow,
      Int.mul_pow, FactorList.integers] <;> rfl
  · let left := pairSource lastDepth e
    let right := pairTarget lastDepth e
    let localList := last x
    have basePos : 0 < B := Nat.lt_of_lt_of_le (localList.positive left.1 left.2) (localList.bounded left.1 left.2)
    have widenBound : B ≤ B ^ 2 := by
      simpa only [Nat.pow_two] using Nat.le_mul_of_pos_left B basePos
    refine ⟨widen (inFiber (scale_limits f k x).1 (localList.positive left.1 left.2)
        (localList.positive right.1 right.2) (localList.bounded left.1 left.2) (localList.bounded right.1 right.2))
      widenBound, ?_⟩
    simp only [finalUnit, liftUnit, widen, inFiber, Int.natCast_mul, Int.natCast_pow, Int.mul_pow,
      FactorList.integers] <;> rfl

/-- The bounded balanced flow has a squared common-multiple unit usable
at both stocks on each edge, with ratios bounded by `B^2`. -/
theorem exists_product_flow_common_units {d k lastDepth B : Nat} (f : FactorList d B)
    (last : PrimePoint d k → FactorList lastDepth B) (A : Nat) (base : 2 ≤ B) (power : 200000 ≤ B ^ 12)
    (depth : d ≤ 200000) (lastDepthBound : lastDepth ≤ 200000) (stages : k ≤ 79) (area : B ^ 174 ≤ A)
    (demand : LiftVertex (PrimePoint d k) lastDepth → Int)
    (units : ∀ x, (finalScale f last x : Int) ^ 2 ∣ demand x) (bounds : ∀ x, (demand x).natAbs ≤ A)
    (zero : primeSum d k (fun x => whole lastDepth (fun v a => demand (x, v, a))) = 0) :
    ∃ flow : LiftEdge (PrimePoint d k) (PrimeEdge d k) lastDepth → Int,
      (∀ x, ScaleNetwork.divergence (finalGraph d k lastDepth) flow x = demand x) ∧
      (∀ e, ∃ w : SmallCommonMultiple (finalScale f last ((finalGraph d k lastDepth).src e))
        (finalScale f last ((finalGraph d k lastDepth).dst e)) (B ^ 2),
        finalUnit f last e = (w.value : Int) ^ 2 ∧ (w.value : Int) ^ 2 ∣ flow e) ∧
      (∀ e, (flow e).natAbs ≤ growth ^ (k + 1) * A) ∧
      (∀ x, ((finalGraph d k lastDepth).incident x).length ≤ 2 ^ 26) := by
  obtain ⟨flow, balance, transferUnits, transferBounds, degree⟩ := exists_product_flow_budget f last A base power
    depth lastDepthBound stages area demand units bounds zero
  refine ⟨flow, balance, ?_, transferBounds, degree⟩
  intro e
  obtain ⟨w, square⟩ := final_unit_common f last e
  exact ⟨w, square, square ▸ transferUnits e⟩

#print axioms SmallCommonMultiple.scale_bounds
#print axioms prime_unit_common
#print axioms final_unit_common
#print axioms exists_product_flow_common_units

end ScaleFlowUnit
