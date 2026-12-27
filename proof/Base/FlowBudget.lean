import Iterated

namespace ScaleFlowBudget

open ScaleCube ScalePairFlow ScaleFiberBalance ScaleNetwork ScaleIterated

abbrev growth : Nat := 2 ^ 50

/-- Both kinds of edge units grow by a bounded number of list factors. -/
theorem unit_cap_power (B k : Nat) (basePos : 0 < B) : unitCap B k ≤ B ^ (2 * k + 2) := by
  induction k with
  | zero => exact Nat.one_le_pow 2 B basePos
  | succ k ih =>
    change max (unitCap B k * B ^ 2) ((B ^ k) ^ 2 * (B ^ 2 * B ^ 2)) ≤ B ^ (2 * (k + 1) + 2)
    apply Nat.max_le_of_le_of_le
    · calc
        _ ≤ B ^ (2 * k + 2) * B ^ 2 := Nat.mul_le_mul_right _ ih
        _ = _ := by simp only [Nat.mul_succ, Nat.pow_add]
    · rw [← Nat.pow_mul, ← Nat.pow_add, ← Nat.pow_add]
      have exponent : k * 2 + (2 + 2) = 2 * (k + 1) + 2 := by omega
      rw [exponent]
      exact Nat.le_refl _

theorem unit_cap_79 (B k : Nat) (basePos : 0 < B) (stages : k ≤ 79) : unitCap B k ≤ B ^ 160 :=
  Nat.le_trans (unit_cap_power B k basePos) (Nat.pow_le_pow_right basePos (by omega))

private theorem double_power_budget (B : Nat) (base : 2 ≤ B) : 2 * B ^ 12 ≤ B ^ 14 := by
  calc
    _ ≤ B ^ 2 * B ^ 12 := Nat.mul_le_mul_right _
      (Nat.le_trans (by decide : 2 ≤ (2 : Nat) ^ 2) (Nat.pow_le_pow_left base 2))
    _ = _ := (Nat.pow_add B 2 12).symm

private theorem external_unit_budget (B k A : Nat) (base : 2 ≤ B) (power : 200000 ≤ B ^ 12)
    (stages : k ≤ 79) (area : B ^ 174 ≤ A) : unitCap B k * (1 + B ^ 12) ≤ A := by
  calc
    _ ≤ B ^ 160 * (2 * B ^ 12) := Nat.mul_le_mul (unit_cap_79 B k (by omega) stages) (by omega)
    _ ≤ B ^ 160 * B ^ 14 := Nat.mul_le_mul_left _ (double_power_budget B base)
    _ = B ^ 174 := (Nat.pow_add B 160 14).symm
    _ ≤ A := area

private theorem internal_unit_budget (B k d A : Nat) (base : 2 ≤ B) (power : 200000 ≤ B ^ 12)
    (depth : d ≤ 200000) (stages : k ≤ 79) (area : B ^ 174 ≤ A) : (B ^ k) ^ 2 * (d + B ^ 12) ≤ A := by
  calc
    _ ≤ (B ^ k) ^ 2 * (2 * B ^ 12) := Nat.mul_le_mul_left _ (by omega)
    _ ≤ (B ^ k) ^ 2 * B ^ 14 := Nat.mul_le_mul_left _ (double_power_budget B base)
    _ = B ^ (k * 2 + 14) := by rw [← Nat.pow_mul, ← Nat.pow_add]
    _ ≤ B ^ 174 := Nat.pow_le_pow_right (by omega) (by omega)
    _ ≤ A := area

theorem external_budget (B k d A old : Nat) (base : 2 ≤ B) (power : 200000 ≤ B ^ 12)
    (stages : k ≤ 79) (area : B ^ 174 ≤ A) (oldBound : old ≤ growth ^ k * (2 ^ (d + 1) * A)) :
    externalCap d B old (unitCap B k) ≤ 3 * (growth ^ k * A) := by
  let H := growth ^ k * A
  have powPos : 0 < 2 ^ d := Nat.pow_pos (by decide)
  have divided : old / 2 ^ d ≤ 2 * H := by
    apply Nat.le_of_mul_le_mul_right ?_ powPos
    calc
      _ ≤ old := Nat.div_mul_le_self ..
      _ ≤ growth ^ k * (2 ^ (d + 1) * A) := oldBound
      _ = (2 * H) * 2 ^ d := by rw [Nat.pow_succ]; dsimp only [H]; ac_rfl
  have AtoH : A ≤ H := Nat.le_mul_of_pos_left _ (Nat.pow_pos (by decide))
  have unitTerm := Nat.le_trans (external_unit_budget B k A base power stages area) AtoH
  unfold externalCap
  omega

private theorem old_degree_bound (k d : Nat) (stages : k ≤ 79) (depth : d ≤ 200000) :
    k * (2 * d + 1) ≤ 2 ^ 25 := by
  calc
    _ ≤ 79 * (2 * 200000 + 1) := Nat.mul_le_mul stages (by omega)
    _ ≤ _ := by decide

/-- Evaluate the post-cancellation bound once, for either kind of new coordinate. -/
theorem step_budget (B k d D A old : Nat) (base : 2 ≤ B) (power : 200000 ≤ B ^ 12)
    (depth : d ≤ 200000) (degree : D ≤ 2 ^ 25) (stages : k ≤ 79) (area : B ^ 174 ≤ A)
    (oldBound : old ≤ growth ^ k * (2 ^ (d + 1) * A)) :
    extensionCap d A D (externalCap d B old (unitCap B k)) B (B ^ k) ≤ growth ^ (k + 1) * A := by
  let H := growth ^ k * A
  let L := externalCap d B old (unitCap B k)
  let n := A + 2 * D * L
  have AtoH : A ≤ H := Nat.le_mul_of_pos_left _ (Nat.pow_pos (by decide))
  have Lbound : L ≤ 3 * H := external_budget B k d A old base power stages area oldBound
  have nBound : n ≤ 2 ^ 28 * H := by
    calc
      n ≤ H + (2 * 2 ^ 25) * (3 * H) :=
        Nat.add_le_add AtoH (Nat.mul_le_mul (Nat.mul_le_mul_left _ degree) Lbound)
      _ = (1 + 2 * 2 ^ 25 * 3) * H := by rw [Nat.add_mul, Nat.one_mul, Nat.mul_assoc (2 * 2 ^ 25)]
      _ ≤ _ := Nat.mul_le_mul_right _ (by decide)
  have overhead : (B ^ k) ^ 2 * (d + B ^ 12) ≤ H :=
    Nat.le_trans (internal_unit_budget B k d A base power depth stages area) AtoH
  have rowFactor : 2 * d + 1 ≤ 2 ^ 19 :=
    Nat.le_trans (show 2 * d + 1 ≤ 2 * 200000 + 1 by omega) (by decide)
  have scaled : 4 * n + (B ^ k) ^ 2 * (d + B ^ 12) ≤ (4 * 2 ^ 28 + 1) * H := by
    rw [Nat.add_mul, Nat.one_mul, Nat.mul_assoc]
    exact Nat.add_le_add (Nat.mul_le_mul_left _ nBound) overhead
  have limit : growth * H = growth ^ (k + 1) * A := by
    rw [Nat.pow_succ]
    dsimp only [H]
    ac_rfl
  rw [← limit]
  change max L ((2 * d + 1) * (4 * n + (B ^ k) ^ 2 * (d + B ^ 12)) + n) ≤ growth * H
  apply Nat.max_le_of_le_of_le
  · exact Nat.le_trans Lbound (Nat.mul_le_mul_right _ (by decide))
  · calc
      _ ≤ 2 ^ 19 * ((4 * 2 ^ 28 + 1) * H) + 2 ^ 28 * H :=
        Nat.add_le_add (Nat.mul_le_mul rowFactor scaled) nBound
      _ = (2 ^ 19 * (4 * 2 ^ 28 + 1) + 2 ^ 28) * H := by simp only [Nat.add_mul, Nat.mul_assoc]
      _ ≤ _ := Nat.mul_le_mul_right _ (by decide)

theorem prime_flow_budget (B d k A : Nat) (base : 2 ≤ B) (power : 200000 ≤ B ^ 12)
    (depth : d ≤ 200000) (stages : k ≤ 79) (area : B ^ 174 ≤ A) :
    primeFlowCap d B k A ≤ growth ^ k * A := by
  induction k generalizing A with
  | zero => simp [primeFlowCap]
  | succ k ih =>
    have previous : k ≤ 79 := by omega
    have wide : A ≤ 2 ^ (d + 1) * A := Nat.le_mul_of_pos_left _ (Nat.pow_pos (by decide))
    have budget := ih (2 ^ (d + 1) * A) previous (Nat.le_trans area wide)
    exact step_budget B k d (k * (2 * d + 1)) A _ base power depth (old_degree_bound k d previous depth)
      previous area budget

theorem final_flow_budget (B d k lastDepth A : Nat) (base : 2 ≤ B) (power : 200000 ≤ B ^ 12)
    (depth : d ≤ 200000) (last : lastDepth ≤ 200000) (stages : k ≤ 79) (area : B ^ 174 ≤ A) :
    finalFlowCap d k lastDepth A B ≤ growth ^ (k + 1) * A := by
  have wide : A ≤ 2 ^ (lastDepth + 1) * A := Nat.le_mul_of_pos_left _ (Nat.pow_pos (by decide))
  have budget := prime_flow_budget B d k (2 ^ (lastDepth + 1) * A) base power depth stages (Nat.le_trans area wide)
  exact step_budget B k lastDepth (k * (2 * d + 1)) A _ base power last (old_degree_bound k d stages depth)
    stages area budget

theorem final_degree_budget (d k lastDepth : Nat) (depth : d ≤ 200000)
    (last : lastDepth ≤ 200000) (stages : k ≤ 79) (point : LiftVertex (PrimePoint d k) lastDepth) :
    ((finalGraph d k lastDepth).incident point).length ≤ 2 ^ 26 := by
  rw [final_degree]
  calc
    _ ≤ 2 * (79 * (2 * 200000 + 1)) + (2 * 200000 + 1) :=
      Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.mul_le_mul stages (by omega))) (by omega)
    _ ≤ _ := by decide

/-- The product-flow theorem with explicit numerical growth and degree bounds. -/
theorem exists_product_flow_budget {d k lastDepth B : Nat} (f : FactorList d B)
    (last : PrimePoint d k → FactorList lastDepth B) (A : Nat) (base : 2 ≤ B) (power : 200000 ≤ B ^ 12)
    (depth : d ≤ 200000) (lastDepthBound : lastDepth ≤ 200000) (stages : k ≤ 79) (area : B ^ 174 ≤ A)
    (demand : LiftVertex (PrimePoint d k) lastDepth → Int)
    (units : ∀ x, (finalScale f last x : Int) ^ 2 ∣ demand x) (bounds : ∀ x, (demand x).natAbs ≤ A)
    (zero : primeSum d k (fun x => whole lastDepth (fun v a => demand (x, v, a))) = 0) :
    ∃ flow : LiftEdge (PrimePoint d k) (PrimeEdge d k) lastDepth → Int,
      (∀ x, ScaleNetwork.divergence (finalGraph d k lastDepth) flow x = demand x) ∧
      (∀ e, finalUnit f last e ∣ flow e) ∧
      (∀ e, (flow e).natAbs ≤ growth ^ (k + 1) * A) ∧
      (∀ x, ((finalGraph d k lastDepth).incident x).length ≤ 2 ^ 26) := by
  obtain ⟨flow, balance, transferUnits, transferBounds, _⟩ := exists_product_flow f last A demand units bounds zero
  exact ⟨flow, balance, transferUnits, fun e => Nat.le_trans (transferBounds e)
    (final_flow_budget B d k lastDepth A base power depth lastDepthBound stages area),
    final_degree_budget d k lastDepth depth lastDepthBound stages⟩

#print axioms unit_cap_power
#print axioms unit_cap_79
#print axioms external_budget
#print axioms step_budget
#print axioms prime_flow_budget
#print axioms final_flow_budget
#print axioms final_degree_budget
#print axioms exists_product_flow_budget

end ScaleFlowBudget
