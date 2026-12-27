import FlexibleCap
import Pads

namespace PSR

open ScaleFiberBalance ScaleNetwork ScaleIterated ScaleFlowBudget ScaleFlowUnit ScaleFlexibleCap

@[irreducible] def powTwo (exponent : Nat) : Nat := 2 ^ exponent
@[irreducible] def flowLimit (side exponent : Nat) : Nat := side ^ 2 * powTwo exponent
@[irreducible] def flowLength (d : Nat) : Nat := L d

theorem powTwo_eq (n : Nat) : powTwo n = 2 ^ n := by unfold powTwo; rfl
theorem flowLimit_eq (side exponent : Nat) : flowLimit side exponent = side ^ 2 * 2 ^ exponent := by
  unfold flowLimit powTwo
  rfl
theorem flowLength_eq (d : Nat) : flowLength d = L d := by unfold flowLength; rfl

abbrev topFactorCap : Nat := powTwo 50001
abbrev topT : Nat := powTwo 1600000
abbrev topL : Nat := flowLength 395000
abbrev topDemandLimit : Nat := flowLimit (topT * topL) 5100
abbrev topFlowLimit : Nat := flowLimit (topT * topL) 6700

abbrev TopVertex (d lastDepth : Nat) := LiftVertex (PrimePoint d 31) lastDepth
abbrev TopEdge (d lastDepth : Nat) := LiftEdge (PrimePoint d 31) (PrimeEdge d 31) lastDepth

private def topVertexDecEq (d lastDepth : Nat) : DecidableEq (TopVertex d lastDepth) :=
  letI : DecidableEq (PrimePoint d 31) := primeDecEq d 31
  inferInstanceAs (DecidableEq (PrimePoint d 31 × ScalePairFlow.Point lastDepth))

/-- The prime list and each last-coordinate list determine the bounds on their paired depths. -/
theorem graph_depth_bounds {d lastDepth : Nat}
    (primeLower : 2 ^ 49981 < 2 ^ (d + 1)) (primeUpper : 2 ^ (d + 1) ≤ 2 ^ 50000)
    (lastLower : 2 ^ 33997 ≤ 2 ^ (lastDepth + 1)) (lastUpper : 2 ^ (lastDepth + 1) ≤ 2 ^ 34000) :
    49981 ≤ d ∧ d ≤ 49999 ∧ 33996 ≤ lastDepth ∧ lastDepth ≤ 33999 := by
  have two : (1 : Nat) < 2 := by decide
  have pLo := (Nat.pow_lt_pow_iff_right two).mp primeLower
  have pHi := (Nat.pow_le_pow_iff_right two).mp primeUpper
  have lLo := (Nat.pow_le_pow_iff_right two).mp lastLower
  have lHi := (Nat.pow_le_pow_iff_right two).mp lastUpper
  omega

private theorem factor_base {b : Nat} (hb : 1 ≤ b) : 2 ≤ powTwo b := by
  unfold powTwo
  exact Nat.pow_le_pow_right (by decide : (0 : Nat) < 2) hb

private theorem factor_power {b : Nat} (hb : 18 ≤ b * 12) : 200000 ≤ powTwo b ^ 12 := by
  unfold powTwo
  calc
    _ ≤ 2 ^ 18 := by decide
    _ ≤ 2 ^ (b * 12) := Nat.pow_le_pow_right (by decide) hb
    _ = _ := Nat.pow_mul 2 b 12

private theorem area_threshold (b t l extra : Nat) (lPos : 0 < l)
    (exponents : b * (2 * 31 + 16) ≤ (t + l) * 2 + extra) :
    powTwo b ^ (2 * 31 + 16) ≤ flowLimit (powTwo t * flowLength l) extra := by
  unfold flowLimit flowLength powTwo L
  calc
    _ = 2 ^ (b * (2 * 31 + 16)) := (Nat.pow_mul 2 b (2 * 31 + 16)).symm
    _ ≤ 2 ^ ((t + l) * 2 + extra) := Nat.pow_le_pow_right (by decide) exponents
    _ = (2 ^ t * 2 ^ l) ^ 2 * 2 ^ extra := by rw [Nat.pow_add, Nat.pow_mul, Nat.pow_add]
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left
      (Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ lPos)) 2)

theorem top_area_threshold : topFactorCap ^ (2 * 31 + 16) ≤ topDemandLimit :=
  area_threshold 50001 1600000 395000 5100 (by decide) (by decide)

private theorem cap_le_length {b l : Nat} (lPos : 0 < l) (exponents : b * 2 ≤ l) :
    powTwo b ^ 2 ≤ flowLength l := by
  unfold powTwo flowLength L
  calc
    _ = 2 ^ (b * 2) := (Nat.pow_mul 2 b 2).symm
    _ ≤ 2 ^ l := Nat.pow_le_pow_right (by decide) exponents
    _ ≤ _ := Nat.le_mul_of_pos_left _ lPos

theorem top_common_cap_le_length : topFactorCap ^ 2 ≤ topL :=
  cap_le_length (by decide) (by decide)

private theorem growth_product (s b k start finish : Nat) (exponents : b * k + start = finish) :
    powTwo b ^ k * flowLimit s start = flowLimit s finish := by
  unfold flowLimit powTwo
  rw [← Nat.pow_mul]
  calc
    _ = s ^ 2 * (2 ^ (b * k) * 2 ^ start) := by ac_rfl
    _ = _ := by rw [← Nat.pow_add, exponents]

theorem top_flow_growth : growth ^ (31 + 1) * topDemandLimit = topFlowLimit := by
  rw [show growth = powTwo 50 from (powTwo_eq 50).symm]
  exact growth_product (topT * topL) 50 (31 + 1) 5100 6700 (by decide)

/-- Integer flows on the 31 prime coordinates and the final paired coordinate. -/
theorem top_flow_exists {d lastDepth : Nat}
    (primeDepth : 49981 ≤ d ∧ d ≤ 49999) (finalDepth : 33996 ≤ lastDepth ∧ lastDepth ≤ 33999)
    (f : FactorList d topFactorCap) (last : PrimePoint d 31 → FactorList lastDepth topFactorCap)
    (demand : TopVertex d lastDepth → Int)
    (units : ∀ x, (finalScale f last x : Int) ^ 2 ∣ demand x)
    (bounds : ∀ x, (demand x).natAbs ≤ topDemandLimit)
    (zero : primeSum d 31 (fun x => whole lastDepth (fun v a => demand (x, v, a))) = 0) :
    ∃ flow : TopEdge d lastDepth → Int,
      (∀ x, @divergence _ (topVertexDecEq d lastDepth) _ (finalGraph d 31 lastDepth) flow x = demand x) ∧
      (∀ e, ∃ w : SmallCommonMultiple (finalScale f last ((finalGraph d 31 lastDepth).src e))
        (finalScale f last ((finalGraph d 31 lastDepth).dst e)) (topFactorCap ^ 2),
        finalUnit f last e = (w.value : Int) ^ 2 ∧ (w.value : Int) ^ 2 ∣ flow e ∧
        w.value ≤ finalScale f last ((finalGraph d 31 lastDepth).src e) * topL ∧
        w.value ≤ finalScale f last ((finalGraph d 31 lastDepth).dst e) * topL) ∧
      (∀ e, (flow e).natAbs ≤ topFlowLimit) ∧
      (∀ x, ((finalGraph d 31 lastDepth).incident x).length ≤ 2 ^ 26) := by
  have base : 2 ≤ topFactorCap := factor_base (b := 50001) (by decide)
  have power : 200000 ≤ topFactorCap ^ 12 := factor_power (b := 50001) (by decide)
  obtain ⟨flow, balance, common, sizes, degree⟩ :=
    exists_product_flow_flexible f last topDemandLimit base power
      (by omega) (by omega) (by decide) top_area_threshold demand units bounds zero
  refine ⟨flow, balance, ?_, fun e => Nat.le_trans (sizes e) (Nat.le_of_eq top_flow_growth), degree⟩
  intro e
  obtain ⟨w, unit, divisible⟩ := common e
  have endpointBounds := w.scale_bounds
  exact ⟨w, unit, divisible,
    Nat.le_trans endpointBounds.1 (Nat.mul_le_mul_left _ top_common_cap_le_length),
    Nat.le_trans endpointBounds.2 (Nat.mul_le_mul_left _ top_common_cap_le_length)⟩

#print axioms graph_depth_bounds
#print axioms top_area_threshold
#print axioms top_common_cap_le_length
#print axioms top_flow_growth
#print axioms top_flow_exists

end PSR
