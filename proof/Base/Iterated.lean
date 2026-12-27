import Diagonal

namespace ScaleIterated

open ScaleCube ScaleExchange ScalePairFlow ScaleFiberBalance ScaleNetwork ScaleDiagonal

/-- A list indexed by `Point d` has `2^(d+1)` entries, paired by the last bit. -/
structure FactorList (d B : Nat) where
  value : Vertex d → Bool → Nat
  positive : ∀ v a, 0 < value v a
  bounded : ∀ v a, value v a ≤ B
  pair : ∀ v, BezoutPair (value v false : Int) (value v true : Int)

def FactorList.integers {d B : Nat} (f : FactorList d B) : FiberField d := fun v a => f.value v a

private theorem FactorList.intPos {d B : Nat} (f : FactorList d B) (v : Vertex d) (a : Bool) :
    0 < f.integers v a := by exact Int.ofNat_lt.mpr (f.positive v a)

private theorem FactorList.intBound {d B : Nat} (f : FactorList d B) (v : Vertex d) (a : Bool) :
    (f.integers v a).natAbs ≤ B := by simpa [FactorList.integers] using f.bounded v a

abbrev PrimePoint (d : Nat) : Nat → Type
  | 0 => Unit
  | k + 1 => LiftVertex (PrimePoint d k) d

abbrev PrimeEdge (d : Nat) : Nat → Type
  | 0 => Empty
  | k + 1 => DiagonalEdge (PrimePoint d k) (PrimeEdge d k) d

instance primeDecEq (d : Nat) (k : Nat) : DecidableEq (PrimePoint d k) :=
  match k with
  | 0 => inferInstanceAs (DecidableEq Unit)
  | k + 1 =>
    letI : DecidableEq (PrimePoint d k) := primeDecEq d k
    inferInstanceAs (DecidableEq (PrimePoint d k × Point d))

def primeGraph (d : Nat) : (k : Nat) → Graph (PrimePoint d k) (PrimeEdge d k)
  | 0 =>
    { src := fun e => nomatch e
      dst := fun e => nomatch e
      noLoop := fun e => nomatch e
      incident := fun _ => []
      incident_nodup := fun _ => List.nodup_nil
      incident_iff := fun _ e => nomatch e }
  | k + 1 => diagonalGraph (primeGraph d k) d

def scale {d B : Nat} (f : FactorList d B) : (k : Nat) → PrimePoint d k → Nat
  | 0, _ => 1
  | k + 1, (x, v, a) => scale f k x * f.value v a

/-- Sum without constructing an enumeration of the product. -/
def primeSum (d : Nat) : (k : Nat) → (PrimePoint d k → Int) → Int
  | 0, demand => demand ()
  | k + 1, demand => primeSum d k (fun x => whole d (fun v a => demand (x, v, a)))

/-- The old edge keeps its unit multiplied by a single shared factor square.
An internal edge uses the old vertex scale and both new factor squares. -/
def primeUnit {d B : Nat} (f : FactorList d B) : (k : Nat) → PrimeEdge d k → Nat
  | 0, e => nomatch e
  | k + 1, .inl (e, v, a) => primeUnit f k e * f.value v a ^ 2
  | k + 1, .inr (x, e) => scale f k x ^ 2 *
      (f.value (pairSource d e).1 (pairSource d e).2 ^ 2 * f.value (pairTarget d e).1 (pairTarget d e).2 ^ 2)

def unitCap (B : Nat) : Nat → Nat
  | 0 => 1
  | k + 1 => max (unitCap B k * B ^ 2) ((B ^ k) ^ 2 * (B ^ 2 * B ^ 2))

theorem scale_limits {d B : Nat} (f : FactorList d B) (k : Nat) (x : PrimePoint d k) :
    0 < scale f k x ∧ scale f k x ≤ B ^ k := by
  induction k with
  | zero => simp [scale]
  | succ k ih =>
    obtain ⟨x, v, a⟩ := x
    obtain ⟨hp, hb⟩ := ih x
    exact ⟨Nat.mul_pos hp (f.positive v a), by
      simpa only [scale, Nat.pow_succ] using Nat.mul_le_mul hb (f.bounded v a)⟩

theorem primeUnit_bound {d B : Nat} (f : FactorList d B) (k : Nat) (e : PrimeEdge d k) :
    primeUnit f k e ≤ unitCap B k := by
  induction k with
  | zero => nomatch e
  | succ k ih =>
    rcases e with ⟨e, v, a⟩ | ⟨x, e⟩
    · exact Nat.le_trans (Nat.mul_le_mul (ih e) (Nat.pow_le_pow_left (f.bounded v a) _)) (Nat.le_max_left ..)
    · exact Nat.le_trans (Nat.mul_le_mul (Nat.pow_le_pow_left (scale_limits f k x).2 _)
        (Nat.mul_le_mul (Nat.pow_le_pow_left (f.bounded _ _) _) (Nat.pow_le_pow_left (f.bounded _ _) _)))
        (Nat.le_max_right ..)

private theorem diagonal_unit_eq {d B : Nat} (f : FactorList d B) (k : Nat) (e : PrimeEdge d (k + 1)) :
    diagonalUnit d (scale f k) (primeUnit f k) f.integers e = (primeUnit f (k + 1) e : Int) := by
  rcases e with ⟨e, v, a⟩ | ⟨x, e⟩ <;>
    simp only [diagonalUnit, primeUnit, FactorList.integers, Int.natCast_mul, Int.natCast_pow]

/-- The stronger recursive edge unit is already a multiple of both squared endpoint scales. -/
theorem prime_endpoint_squares {d B : Nat} (f : FactorList d B) (k : Nat) (e : PrimeEdge d k) :
    (scale f k ((primeGraph d k).src e) : Int) ^ 2 ∣ (primeUnit f k e : Int) ∧
    (scale f k ((primeGraph d k).dst e) : Int) ^ 2 ∣ (primeUnit f k e : Int) := by
  induction k with
  | zero => nomatch e
  | succ k ih =>
    have unit : diagonalUnit d (scale f k) (primeUnit f k) f.integers e ∣ (primeUnit f (k + 1) e : Int) := by
      rw [diagonal_unit_eq] <;> exact ⟨1, by simp⟩
    have endpoints := diagonal_endpoint_squares (primeGraph d k) d (scale f k) (primeUnit f k) f.integers
      (fun b => (ih b).1) (fun b => (ih b).2) e (primeUnit f (k + 1) e) unit
    simpa only [primeGraph, diagonalGraph, scale, pointScale, FactorList.integers, Int.natCast_mul] using endpoints

theorem prime_degree (d k : Nat) (x : PrimePoint d k) :
    ((primeGraph d k).incident x).length = k * (2 * d + 1) := by
  induction k with
  | zero => simp [primeGraph]
  | succ k ih =>
    change ((diagonalGraph (primeGraph d k) d).incident x).length = (k + 1) * (2 * d + 1)
    rw [diagonal_degree, ih, Nat.add_mul, Nat.one_mul]

private theorem vertex_sum_dvd (d : Nat) (f : Vertex d → Int) (u : Int) (multiples : ∀ v, u ∣ f v) :
    u ∣ vertexSum d f := by
  induction d with
  | zero => exact multiples ()
  | succ d ih => exact Int.dvd_add (ih _ (fun v => multiples (false, v))) (ih _ (fun v => multiples (true, v)))

private theorem vertex_sum_bound (d : Nat) (f : Vertex d → Int) (A : Nat) (bounds : ∀ v, (f v).natAbs ≤ A) :
    (vertexSum d f).natAbs ≤ 2 ^ d * A := by
  induction d with
  | zero => simpa [vertexSum] using bounds ()
  | succ d ih =>
    have left := ih (fun v => f (false, v)) (fun v => bounds (false, v))
    have right := ih (fun v => f (true, v)) (fun v => bounds (true, v))
    rw [vertexSum]
    apply Nat.le_trans (Int.natAbs_add_le ..)
    rw [Nat.pow_succ, Nat.mul_comm (2 ^ d) 2, Nat.mul_assoc, Nat.two_mul]
    exact Nat.add_le_add left right

private theorem collapse_unit (d : Nat) (p : Nat) (factor charge : FiberField d)
    (units : ∀ v a, ((p : Int) * factor v a) ^ 2 ∣ charge v a) : (p : Int) ^ 2 ∣ whole d charge := by
  have individual (v : Vertex d) (a : Bool) : (p : Int) ^ 2 ∣ charge v a := by
    apply Int.dvd_trans ?_ (units v a)
    rw [Int.mul_pow]
    exact ⟨factor v a ^ 2, rfl⟩
  exact vertex_sum_dvd d _ _ (fun v => Int.dvd_add (individual v false) (individual v true))

private theorem collapse_bound (d A : Nat) (charge : FiberField d) (bounds : ∀ v a, (charge v a).natAbs ≤ A) :
    (whole d charge).natAbs ≤ 2 ^ (d + 1) * A := by
  have localBound (v : Vertex d) : (charge v false + charge v true).natAbs ≤ 2 * A := by
    rw [Nat.two_mul]
    exact Nat.le_trans (Int.natAbs_add_le ..) (Nat.add_le_add (bounds v false) (bounds v true))
  simpa only [whole, Nat.pow_succ, Nat.mul_assoc] using
    vertex_sum_bound d (fun v => charge v false + charge v true) (2 * A) localBound

def externalCap (d B oldFlowCap oldUnitCap : Nat) : Nat :=
  oldFlowCap / 2 ^ d + oldUnitCap * (1 + B ^ 12)

def extensionCap (d A D L B parentCap : Nat) : Nat :=
  let n := A + 2 * D * L
  max L ((2 * d + 1) * (4 * n + parentCap ^ 2 * (d + B ^ 12)) + n)

def primeFlowCap (d B : Nat) : Nat → Nat → Nat
  | 0, _ => 0
  | k + 1, A => extensionCap d A (k * (2 * d + 1))
      (externalCap d B (primeFlowCap d B k (2 ^ (d + 1) * A)) (unitCap B k)) B (B ^ k)

private theorem external_cap_bound (d B U amount oldUnitCap oldFlowCap : Nat)
    (unitBound : U ≤ oldUnitCap) (flowBound : amount ≤ oldFlowCap) :
    amount / 2 ^ d + U * (1 + B ^ 12) ≤ externalCap d B oldFlowCap oldUnitCap :=
  Nat.add_le_add (Nat.div_le_div_right flowBound) (Nat.mul_le_mul_right _ unitBound)

private theorem extension_bound {X E : Type} (d A D L B parentCap : Nat) (p : X → Nat)
    (scaleBound : ∀ x, p x ≤ parentCap) (e : LiftEdge X E d) :
    liftBound d A D L B p e ≤ extensionCap d A D L B parentCap := by
  rcases e with outer | ⟨x, inner⟩
  · exact Nat.le_max_left ..
  · let n := A + 2 * D * L
    let square := p x ^ 2
    let u := n / square
    have paid : square * u ≤ n := by
      simpa only [u, Nat.mul_comm] using Nat.div_mul_le_self n square
    have squareBound : square ≤ parentCap ^ 2 := Nat.pow_le_pow_left (scaleBound x) _
    calc
      _ = square * ((2 * d + 1) * (4 * u + d + B ^ 12) + u) := rfl
      _ = (2 * d + 1) * (4 * (square * u) + square * (d + B ^ 12)) + square * u := by
        simp only [Nat.mul_add]
        ac_rfl
      _ ≤ (2 * d + 1) * (4 * n + parentCap ^ 2 * (d + B ^ 12)) + n :=
        Nat.add_le_add (Nat.mul_le_mul_left _
          (Nat.add_le_add (Nat.mul_le_mul_left _ paid) (Nat.mul_le_mul_right _ squareBound))) paid
      _ ≤ _ := Nat.le_max_right ..

/-- All common-list stages, starting from the empty flow on the single
depth-zero point. The previous demand is obtained by summing the actual
fibers of the new demand. -/
theorem exists_prime_flow {d B : Nat} (f : FactorList d B) (k A : Nat) (demand : PrimePoint d k → Int)
    (units : ∀ x, (scale f k x : Int) ^ 2 ∣ demand x)
    (bounds : ∀ x, (demand x).natAbs ≤ A) (zero : primeSum d k demand = 0) :
    ∃ flow : PrimeEdge d k → Int,
      (∀ x, ScaleNetwork.divergence (primeGraph d k) flow x = demand x) ∧
      (∀ e, (primeUnit f k e : Int) ∣ flow e) ∧
      (∀ e, (flow e).natAbs ≤ primeFlowCap d B k A) := by
  induction k generalizing A with
  | zero =>
    refine ⟨(fun e => nomatch e), ?_, (fun e => nomatch e), (fun e => nomatch e)⟩
    rintro ⟨⟩
    exact zero.symm
  | succ k ih =>
    let subDemand (x : PrimePoint d k) : FiberField d := fun v a => demand (x, v, a)
    let collapsed (x : PrimePoint d k) := whole d (subDemand x)
    have collapseUnits (x : PrimePoint d k) : (scale f k x : Int) ^ 2 ∣ collapsed x :=
      collapse_unit d (scale f k x) f.integers (subDemand x) (by
        intro v a
        simpa only [subDemand, scale, FactorList.integers, Int.natCast_mul] using units (x, v, a))
    have collapseBounds (x : PrimePoint d k) : (collapsed x).natAbs ≤ 2 ^ (d + 1) * A :=
      collapse_bound d A (subDemand x) (fun v a => bounds (x, v, a))
    obtain ⟨oldFlow, oldBalance, oldUnits, oldBounds⟩ :=
      ih (2 ^ (d + 1) * A) collapsed collapseUnits collapseBounds zero
    let L := externalCap d B (primeFlowCap d B k (2 ^ (d + 1) * A)) (unitCap B k)
    have oldEdgeBound (e : PrimeEdge d k) : (oldFlow e).natAbs / 2 ^ d + primeUnit f k e * (1 + B ^ 12) ≤ L :=
      external_cap_bound d B _ _ _ _ (primeUnit_bound f k e) (oldBounds e)
    obtain ⟨flow, balance, transferUnits, transferBounds, _, _⟩ :=
      exists_balanced_diagonal (primeGraph d k) d A (k * (2 * d + 1)) L B (scale f k) (primeUnit f k)
        f.integers subDemand oldFlow (fun x => (scale_limits f k x).1) (fun x => Nat.le_of_eq (prime_degree d k x))
        f.pair f.intPos f.intBound (by
          intro x v a
          simpa only [subDemand, pointScale, FactorList.integers, scale, Int.natCast_mul] using units (x, v, a))
        (fun x v a => bounds (x, v, a)) (fun e => (prime_endpoint_squares f k e).1)
        (fun e => (prime_endpoint_squares f k e).2) oldUnits oldEdgeBound oldBalance
    refine ⟨flow, ?_, ?_, ?_⟩
    · rintro ⟨x, v, a⟩
      exact balance x v a
    · intro e
      simpa only [diagonal_unit_eq] using transferUnits e
    · intro e
      exact Nat.le_trans (transferBounds e) (extension_bound d A _ L B _ (scale f k)
        (fun x => (scale_limits f k x).2) (embed e))

def finalGraph (d k lastDepth : Nat) := liftGraph (primeGraph d k) lastDepth

def finalScale {d k lastDepth B : Nat} (f : FactorList d B) (last : PrimePoint d k → FactorList lastDepth B)
    (point : LiftVertex (PrimePoint d k) lastDepth) : Nat := scale f k point.1 * (last point.1).value point.2.1 point.2.2

def finalUnit {d k lastDepth B : Nat} (f : FactorList d B) (last : PrimePoint d k → FactorList lastDepth B) :=
  liftUnit (primeGraph d k) lastDepth (scale f k) (primeUnit f k) (fun x => (last x).integers)

def finalFlowCap (d k lastDepth A B : Nat) : Nat :=
  extensionCap lastDepth A (k * (2 * d + 1))
    (externalCap lastDepth B (primeFlowCap d B k (2 ^ (lastDepth + 1) * A)) (unitCap B k)) B (B ^ k)

theorem final_degree (d k lastDepth : Nat) (point : LiftVertex (PrimePoint d k) lastDepth) :
    ((finalGraph d k lastDepth).incident point).length = 2 * (k * (2 * d + 1)) + (2 * lastDepth + 1) := by
  change (liftIncident (primeGraph d k) lastDepth point).length = _
  rw [lift_degree, prime_degree]

theorem final_endpoint_squares {d k lastDepth B : Nat} (f : FactorList d B)
    (last : PrimePoint d k → FactorList lastDepth B) (e : LiftEdge (PrimePoint d k) (PrimeEdge d k) lastDepth)
    (amount : Int) (multiple : finalUnit f last e ∣ amount) :
    (finalScale f last ((finalGraph d k lastDepth).src e) : Int) ^ 2 ∣ amount ∧
    (finalScale f last ((finalGraph d k lastDepth).dst e) : Int) ^ 2 ∣ amount := by
  rcases e with ⟨e, v, a, b⟩ | ⟨x, e⟩
  · have previous := prime_endpoint_squares f k e
    have result := ScaleEdgeLift.cross_index_endpoint_divisibility previous.1 previous.2 multiple
    simpa only [finalGraph, liftGraph, liftSrc, liftDst, finalScale, Int.natCast_mul, FactorList.integers] using result
  · let left := (last x).integers (pairSource lastDepth e).1 (pairSource lastDepth e).2
    let right := (last x).integers (pairTarget lastDepth e).1 (pairTarget lastDepth e).2
    have strong : (scale f k x : Int) ^ 2 * (left ^ 2 * right ^ 2) ∣ amount := by
      simpa only [finalUnit, liftUnit, Int.natCast_pow] using multiple
    have endpoints : ((scale f k x : Int) * left) ^ 2 ∣ amount ∧
        ((scale f k x : Int) * right) ^ 2 ∣ amount := by
      rw [Int.mul_pow, Int.mul_pow]
      exact ⟨Int.dvd_trans ⟨right ^ 2, by ac_rfl⟩ strong, Int.dvd_trans ⟨left ^ 2, by ac_rfl⟩ strong⟩
    simpa only [finalGraph, liftGraph, liftSrc, liftDst, finalScale, Int.natCast_mul, left, right, FactorList.integers] using endpoints

/-- After any number of common-list stages, use one vertex-dependent list.
The assumed zero sum is for the final demand only. -/
theorem exists_product_flow {d k lastDepth B : Nat} (f : FactorList d B)
    (last : PrimePoint d k → FactorList lastDepth B) (A : Nat)
    (demand : LiftVertex (PrimePoint d k) lastDepth → Int)
    (units : ∀ x, (finalScale f last x : Int) ^ 2 ∣ demand x)
    (bounds : ∀ x, (demand x).natAbs ≤ A)
    (zero : primeSum d k (fun x => whole lastDepth (fun v a => demand (x, v, a))) = 0) :
    ∃ flow : LiftEdge (PrimePoint d k) (PrimeEdge d k) lastDepth → Int,
      (∀ x, ScaleNetwork.divergence (finalGraph d k lastDepth) flow x = demand x) ∧
      (∀ e, finalUnit f last e ∣ flow e) ∧
      (∀ e, (flow e).natAbs ≤ finalFlowCap d k lastDepth A B) ∧
      (∀ x, ((finalGraph d k lastDepth).incident x).length ≤ 2 * (k * (2 * d + 1)) + 2 * lastDepth + 1) := by
  let subDemand (x : PrimePoint d k) : FiberField lastDepth := fun v a => demand (x, v, a)
  let collapsed (x : PrimePoint d k) := whole lastDepth (subDemand x)
  have collapseUnits (x : PrimePoint d k) : (scale f k x : Int) ^ 2 ∣ collapsed x :=
    collapse_unit lastDepth (scale f k x) (last x).integers (subDemand x) (by
      intro v a
      simpa only [subDemand, finalScale, FactorList.integers, Int.natCast_mul] using units (x, v, a))
  have collapseBounds (x : PrimePoint d k) : (collapsed x).natAbs ≤ 2 ^ (lastDepth + 1) * A :=
    collapse_bound lastDepth A (subDemand x) (fun v a => bounds (x, v, a))
  obtain ⟨oldFlow, oldBalance, oldUnits, oldBounds⟩ :=
    exists_prime_flow f k (2 ^ (lastDepth + 1) * A) collapsed collapseUnits collapseBounds zero
  let L := externalCap lastDepth B (primeFlowCap d B k (2 ^ (lastDepth + 1) * A)) (unitCap B k)
  have oldEdgeBound (e : PrimeEdge d k) : (oldFlow e).natAbs / 2 ^ lastDepth + primeUnit f k e * (1 + B ^ 12) ≤ L :=
    external_cap_bound lastDepth B _ _ _ _ (primeUnit_bound f k e) (oldBounds e)
  obtain ⟨flow, balance, transferUnits, transferBounds, _, degree⟩ :=
    exists_balanced_lift (primeGraph d k) lastDepth A (k * (2 * d + 1)) L B (scale f k) (primeUnit f k)
      (fun x => (last x).integers) subDemand oldFlow (fun x => (scale_limits f k x).1)
      (fun x => Nat.le_of_eq (prime_degree d k x)) (fun x => (last x).pair)
      (fun x => (last x).intPos) (fun x => (last x).intBound)
      (by intro x v a; simpa only [subDemand, finalScale, FactorList.integers, Int.natCast_mul] using units (x, v, a))
      (fun x v a => bounds (x, v, a)) (fun e => (prime_endpoint_squares f k e).1)
      (fun e => (prime_endpoint_squares f k e).2) oldUnits oldEdgeBound oldBalance
  exact ⟨flow, balance, transferUnits, fun e => Nat.le_trans (transferBounds e)
    (extension_bound lastDepth A _ L B _ (scale f k) (fun x => (scale_limits f k x).2) e), degree⟩

#print axioms scale_limits
#print axioms primeUnit_bound
#print axioms prime_endpoint_squares
#print axioms prime_degree
#print axioms exists_prime_flow
#print axioms final_degree
#print axioms final_endpoint_squares
#print axioms exists_product_flow

end ScaleIterated
