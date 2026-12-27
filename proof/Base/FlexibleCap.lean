import FlowUnit

namespace ScaleFlexibleCap

open ScalePairFlow ScaleFiberBalance ScaleNetwork ScaleIterated ScaleFlowBudget ScaleFlowUnit

private theorem pad_bound (B q : Nat) (base : 2 ≤ B) (small : q ≤ B ^ 12) : q + B ^ 12 ≤ B ^ 14 := by
  have factor : 2 ≤ B ^ 2 := Nat.le_trans (by decide : 2 ≤ (2 : Nat) ^ 2) (Nat.pow_le_pow_left base 2)
  calc
    _ ≤ 2 * B ^ 12 := by omega
    _ ≤ B ^ 2 * B ^ 12 := Nat.mul_le_mul_right _ factor
    _ = _ := (Nat.pow_add B 2 12).symm

/-- The two additive costs depend on the number of coordinates already lifted. -/
theorem unit_terms (B k d A : Nat) (base : 2 ≤ B) (power : 200000 ≤ B ^ 12)
    (depth : d ≤ 200000) (area : B ^ (2 * k + 16) ≤ A) :
    unitCap B k * (1 + B ^ 12) ≤ A ∧ (B ^ k) ^ 2 * (d + B ^ 12) ≤ A := by
  have pos : 0 < B := by omega
  constructor
  · calc
      _ ≤ B ^ (2 * k + 2) * B ^ 14 := Nat.mul_le_mul (unit_cap_power B k pos) (pad_bound B 1 base (by omega))
      _ = B ^ (2 * k + 16) := (Nat.pow_add B (2 * k + 2) 14).symm
      _ ≤ A := area
  · calc
      _ ≤ (B ^ k) ^ 2 * B ^ 14 := Nat.mul_le_mul_left _ (pad_bound B d base (Nat.le_trans depth power))
      _ = B ^ (k * 2 + 14) := by rw [← Nat.pow_mul, ← Nat.pow_add]
      _ ≤ B ^ (2 * k + 16) := Nat.pow_le_pow_right pos (by omega)
      _ ≤ A := area

private theorem divided_budget (d k A old : Nat) (oldBound : old ≤ growth ^ k * (2 ^ (d + 1) * A)) :
    old / 2 ^ d ≤ 2 * (growth ^ k * A) := by
  have positive : 0 < 2 ^ d := Nat.pow_pos (by decide)
  apply Nat.le_of_mul_le_mul_right ?_ positive
  calc
    _ ≤ old := Nat.div_mul_le_self ..
    _ ≤ growth ^ k * (2 ^ (d + 1) * A) := oldBound
    _ = _ := by rw [Nat.pow_succ]; ac_rfl

private theorem degree_before (d k : Nat) (depth : d ≤ 200000) (stages : k ≤ 79) :
    k * (2 * d + 1) ≤ 2 ^ 25 := by
  calc
    _ ≤ 79 * (2 * 200000 + 1) := Nat.mul_le_mul stages (by omega)
    _ ≤ _ := by decide

/-- The post-cancellation arithmetic applies to either kind of coordinate.
Only the bounds on the external flow and the additive correction enter here. -/
private theorem step_envelope (d A D L correction H : Nat) (depth : d ≤ 200000) (degree : D ≤ 2 ^ 25)
    (demand : A ≤ H) (external : L ≤ 3 * H) (extra : correction ≤ H) :
    let n := A + 2 * D * L
    max L ((2 * d + 1) * (4 * n + correction) + n) ≤ growth * H := by
  let n := A + 2 * D * L
  have residual : n ≤ 2 ^ 28 * H := by
    calc
      _ ≤ H + (2 * 2 ^ 25) * (3 * H) := Nat.add_le_add demand
        (Nat.mul_le_mul (Nat.mul_le_mul_left _ degree) external)
      _ = (1 + 2 * 2 ^ 25 * 3) * H := by simp only [Nat.add_mul, Nat.one_mul, Nat.mul_assoc]
      _ ≤ _ := Nat.mul_le_mul_right _ (by decide)
  have correctionBound : 4 * n + correction ≤ (4 * 2 ^ 28 + 1) * H := by
    simp only [Nat.add_mul, Nat.one_mul, Nat.mul_assoc]
    exact Nat.add_le_add (Nat.mul_le_mul_left _ residual) extra
  have pairDegree : 2 * d + 1 ≤ 2 ^ 19 :=
    Nat.le_trans (show 2 * d + 1 ≤ 2 * 200000 + 1 by omega) (by decide)
  apply Nat.max_le_of_le_of_le
  · exact Nat.le_trans external (Nat.mul_le_mul_right _ (by decide))
  · calc
      _ ≤ 2 ^ 19 * ((4 * 2 ^ 28 + 1) * H) + 2 ^ 28 * H :=
        Nat.add_le_add (Nat.mul_le_mul pairDegree correctionBound) residual
      _ = (2 ^ 19 * (4 * 2 ^ 28 + 1) + 2 ^ 28) * H := by simp only [Nat.add_mul, Nat.mul_assoc]
      _ ≤ _ := Nat.mul_le_mul_right _ (by decide)

theorem step_budget (B k d D A old : Nat) (base : 2 ≤ B) (power : 200000 ≤ B ^ 12)
    (depth : d ≤ 200000) (degree : D ≤ 2 ^ 25) (area : B ^ (2 * k + 16) ≤ A)
    (oldBound : old ≤ growth ^ k * (2 ^ (d + 1) * A)) :
    extensionCap d A D (externalCap d B old (unitCap B k)) B (B ^ k) ≤ growth ^ (k + 1) * A := by
  let H := growth ^ k * A
  have demand : A ≤ H := Nat.le_mul_of_pos_left _ (Nat.pow_pos (by decide))
  obtain ⟨externalUnit, internalUnit⟩ := unit_terms B k d A base power depth area
  have external : externalCap d B old (unitCap B k) ≤ 3 * H := by
    have divided : old / 2 ^ d ≤ 2 * H := divided_budget d k A old oldBound
    have correction := Nat.le_trans externalUnit demand
    unfold externalCap
    omega
  have height := step_envelope d A D _ _ H depth degree demand external (Nat.le_trans internalUnit demand)
  have growthNext : growth * H = growth ^ (k + 1) * A := by rw [Nat.pow_succ]; dsimp only [H]; ac_rfl
  rw [← growthNext]
  exact height

theorem prime_flow_budget (B d k A : Nat) (base : 2 ≤ B) (power : 200000 ≤ B ^ 12)
    (depth : d ≤ 200000) (stages : k ≤ 79) (area : B ^ (2 * k + 16) ≤ A) :
    primeFlowCap d B k A ≤ growth ^ k * A := by
  induction k generalizing A with
  | zero => simp [primeFlowCap]
  | succ k ih =>
    have previous : k ≤ 79 := by omega
    have prevArea : B ^ (2 * k + 16) ≤ A :=
      Nat.le_trans (Nat.pow_le_pow_right (by omega) (by omega)) area
    have wide : A ≤ 2 ^ (d + 1) * A := Nat.le_mul_of_pos_left _ (Nat.pow_pos (by decide))
    have budget := ih (2 ^ (d + 1) * A) previous (Nat.le_trans prevArea wide)
    exact step_budget B k d (k * (2 * d + 1)) A _ base power depth (degree_before d k depth previous) prevArea budget

theorem final_flow_budget (B d k lastDepth A : Nat) (base : 2 ≤ B) (power : 200000 ≤ B ^ 12)
    (depth : d ≤ 200000) (last : lastDepth ≤ 200000) (stages : k ≤ 79) (area : B ^ (2 * k + 16) ≤ A) :
    finalFlowCap d k lastDepth A B ≤ growth ^ (k + 1) * A := by
  have wide : A ≤ 2 ^ (lastDepth + 1) * A := Nat.le_mul_of_pos_left _ (Nat.pow_pos (by decide))
  have budget := prime_flow_budget B d k (2 ^ (lastDepth + 1) * A) base power depth stages (Nat.le_trans area wide)
  exact step_budget B k lastDepth (k * (2 * d + 1)) A _ base power last (degree_before d k depth stages) area budget

/-- The bounded product flow with a squared common multiple at every edge
and a demand threshold that depends on the actual number of prime stages. -/
theorem exists_product_flow_flexible {d k lastDepth B : Nat} (f : FactorList d B)
    (last : PrimePoint d k → FactorList lastDepth B) (A : Nat) (base : 2 ≤ B) (power : 200000 ≤ B ^ 12)
    (depth : d ≤ 200000) (lastDepthBound : lastDepth ≤ 200000) (stages : k ≤ 79) (area : B ^ (2 * k + 16) ≤ A)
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
  obtain ⟨flow, balance, transferUnits, transferBounds, _⟩ := exists_product_flow f last A demand units bounds zero
  refine ⟨flow, balance, ?_, fun e => Nat.le_trans (transferBounds e)
    (final_flow_budget B d k lastDepth A base power depth lastDepthBound stages area),
    final_degree_budget d k lastDepth depth lastDepthBound stages⟩
  intro e
  obtain ⟨w, square⟩ := final_unit_common f last e
  exact ⟨w, square, square ▸ transferUnits e⟩

#print axioms unit_terms
#print axioms step_budget
#print axioms prime_flow_budget
#print axioms final_flow_budget
#print axioms exists_product_flow_flexible

end ScaleFlexibleCap
