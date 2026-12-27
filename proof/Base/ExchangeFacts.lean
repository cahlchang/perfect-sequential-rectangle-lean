import Std

namespace ScaleExchange

private theorem scaledLabel_sub_dvd (p label scale : Int) (residue : p ∣ scale - 1) :
    p ∣ label * scale - label := by
  obtain ⟨k, hk⟩ := residue
  refine ⟨label * k, ?_⟩
  calc
    _ = label * (scale - 1) := by rw [Int.mul_sub, Int.mul_one]
    _ = p * (label * k) := by rw [hk]; ac_rfl

/-- Labels with distinct residues stay distinct under multipliers equal to one
modulo the same modulus. A nonzero label also determines its multiplier. -/
theorem scaledLabels_injective (p j0 j1 t0 t1 : Int)
    (nonzero : j0 ≠ 0) (distinct : j0 ≠ j1 → ¬ p ∣ j0 - j1)
    (scale0 : p ∣ t0 - 1) (scale1 : p ∣ t1 - 1)
    (collision : j0 * t0 = j1 * t1) : j0 = j1 ∧ t0 = t1 := by
  obtain ⟨k0, hk0⟩ := scaledLabel_sub_dvd p j0 t0 scale0
  obtain ⟨k1, hk1⟩ := scaledLabel_sub_dvd p j1 t1 scale1
  have sameResidue : p ∣ j0 - j1 := by
    refine ⟨k1 - k0, ?_⟩
    rw [Int.mul_sub, ← hk1, ← hk0, collision]
    omega
  have sameLabel : j0 = j1 := by
    by_cases equal : j0 = j1
    · exact equal
    · exact False.elim (distinct equal sameResidue)
  refine ⟨sameLabel, ?_⟩
  subst j1
  have zero : j0 * (t0 - t1) = 0 := by rw [Int.mul_sub, collision, Int.sub_self]
  rcases Int.mul_eq_zero.mp zero with leftZero | rightZero
  · exact False.elim (nonzero leftZero)
  · omega

structure BezoutPair (left right : Int) where
  leftCoeff : Int
  rightCoeff : Int
  eq_one : left * leftCoeff + right * rightCoeff = 1

private theorem cube_sum (s t : Int) :
    s ^ 2 * (s + 3 * t) + t ^ 2 * (t + 3 * s) = (s + t) ^ 3 := by
  simp only [Int.pow_succ, Int.pow_zero, Int.one_mul, Int.mul_add, Int.add_mul]
  simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
  simp only [← Int.mul_assoc]
  simp only [Int.mul_comm _ (3 : Int)]
  omega

/-- Cubing a Bézout identity gives an identity for the squared moduli. -/
def squareBezout {a b : Int} (pair : BezoutPair a b) : BezoutPair (a ^ 2) (b ^ 2) where
  leftCoeff := pair.leftCoeff ^ 2 * (a * pair.leftCoeff + 3 * (b * pair.rightCoeff))
  rightCoeff := pair.rightCoeff ^ 2 * (b * pair.rightCoeff + 3 * (a * pair.leftCoeff))
  eq_one := by
    let s := a * pair.leftCoeff
    let t := b * pair.rightCoeff
    change a ^ 2 * (pair.leftCoeff ^ 2 * (s + 3 * t)) +
      b ^ 2 * (pair.rightCoeff ^ 2 * (t + 3 * s)) = 1
    have hsquare : a ^ 2 * pair.leftCoeff ^ 2 = s ^ 2 := by
      dsimp only [s]
      simp only [Int.pow_succ, Int.pow_zero, Int.one_mul]
      ac_rfl
    have tsquare : b ^ 2 * pair.rightCoeff ^ 2 = t ^ 2 := by
      dsimp only [t]
      simp only [Int.pow_succ, Int.pow_zero, Int.one_mul]
      ac_rfl
    have total : s + t = 1 := pair.eq_one
    rw [← Int.mul_assoc (a ^ 2), ← Int.mul_assoc (b ^ 2), hsquare, tsquare, cube_sum, total]
    decide

/-- Independent identities for the two pairs give an identity for the four
cross products. There is no coprimality assumption across pairs. -/
theorem fourUnitIdentity {u0 u1 v0 v1 : Int}
    (u : BezoutPair u0 u1) (v : BezoutPair v0 v1) :
    (u0 * v0) * (u.leftCoeff * v.leftCoeff) +
      (u0 * v1) * (u.leftCoeff * v.rightCoeff) +
      (u1 * v0) * (u.rightCoeff * v.leftCoeff) +
      (u1 * v1) * (u.rightCoeff * v.rightCoeff) = 1 := by
  calc
    _ = (u0 * u.leftCoeff + u1 * u.rightCoeff) *
        (v0 * v.leftCoeff + v1 * v.rightCoeff) := by
      simp only [Int.mul_add, Int.add_mul]
      ac_rfl
    _ = 1 := by rw [u.eq_one, v.eq_one]; rfl

private theorem splitFourMultiples {u0 u1 v0 v1 : Int}
    (u : BezoutPair u0 u1) (v : BezoutPair v0 v1) (x : Int) :
    x = (u0 * v0) * (x * (u.leftCoeff * v.leftCoeff)) +
      (u0 * v1) * (x * (u.leftCoeff * v.rightCoeff)) +
      (u1 * v0) * (x * (u.rightCoeff * v.leftCoeff)) +
      (u1 * v1) * (x * (u.rightCoeff * v.rightCoeff)) := by
  calc
    x = x * ((u0 * v0) * (u.leftCoeff * v.leftCoeff) +
        (u0 * v1) * (u.leftCoeff * v.rightCoeff) +
        (u1 * v0) * (u.rightCoeff * v.leftCoeff) +
        (u1 * v1) * (u.rightCoeff * v.rightCoeff)) := by
      rw [fourUnitIdentity u v, Int.mul_one]
    _ = _ := by simp only [Int.mul_add]; ac_rfl

/-- Split an integer transfer into the four allowed squared edge units. -/
theorem splitFourSquareMultiples {a0 a1 b0 b1 : Int}
    (a : BezoutPair (a0 ^ 2) (a1 ^ 2)) (b : BezoutPair (b0 ^ 2) (b1 ^ 2)) (x : Int) :
    ∃ c00 c01 c10 c11 : Int,
      x = (a0 ^ 2 * b0 ^ 2) * c00 + (a0 ^ 2 * b1 ^ 2) * c01 +
        (a1 ^ 2 * b0 ^ 2) * c10 + (a1 ^ 2 * b1 ^ 2) * c11 := by
  exact ⟨x * (a.leftCoeff * b.leftCoeff), x * (a.leftCoeff * b.rightCoeff),
    x * (a.rightCoeff * b.leftCoeff), x * (a.rightCoeff * b.rightCoeff),
    splitFourMultiples a b x⟩

theorem product_dvd_of_dvd_of_dvd {u v x : Int} (pair : BezoutPair u v)
    (left : u ∣ x) (right : v ∣ x) : u * v ∣ x := by
  obtain ⟨k, hk⟩ := left
  obtain ⟨l, hl⟩ := right
  have leftTerm : (u * pair.leftCoeff) * x = (u * v) * (pair.leftCoeff * l) := by
    rw [hl]
    ac_rfl
  have rightTerm : (v * pair.rightCoeff) * x = (u * v) * (pair.rightCoeff * k) := by
    rw [hk]
    ac_rfl
  refine ⟨pair.leftCoeff * l + pair.rightCoeff * k, ?_⟩
  calc
    x = (u * pair.leftCoeff + v * pair.rightCoeff) * x := by rw [pair.eq_one, Int.one_mul]
    _ = _ := by rw [Int.add_mul, leftTerm, rightTerm, Int.mul_add]

/-- Opposite residuals can be cleared by a single transfer on the internal edge. -/
theorem opposingResiduals_squareProduct_dvd {a b x y : Int}
    (pair : BezoutPair (a ^ 2) (b ^ 2)) (ha : a ^ 2 ∣ x) (hb : b ^ 2 ∣ y)
    (zero : x + y = 0) : (a ^ 2 * b ^ 2) ∣ x ∧ (a ^ 2 * b ^ 2) ∣ y := by
  obtain ⟨k, hk⟩ := hb
  have hb' : b ^ 2 ∣ x := by
    refine ⟨-k, ?_⟩
    rw [Int.mul_neg, ← hk]
    omega
  have hprod := product_dvd_of_dvd_of_dvd pair ha hb'
  refine ⟨hprod, ?_⟩
  obtain ⟨j, hj⟩ := hprod
  refine ⟨-j, ?_⟩
  rw [Int.mul_neg, ← hj]
  omega

/-- A positive pair's coefficients can be chosen with magnitudes bounded by
the opposite modulus. -/
theorem boundedBezout {u v : Int} (pair : BezoutPair u v) (uPos : 0 < u) (vPos : 0 < v) :
    ∃ p : BezoutPair u v,
      p.leftCoeff.natAbs ≤ v.natAbs ∧ p.rightCoeff.natAbs ≤ u.natAbs := by
  let l := pair.leftCoeff % v
  let q := pair.leftCoeff / v
  let r := pair.rightCoeff + u * q
  have decomp : l + v * q = pair.leftCoeff := Int.emod_add_mul_ediv _ _
  have identity : u * l + v * r = 1 := by
    calc
      _ = u * (l + v * q) + v * pair.rightCoeff := by
        dsimp only [r]
        simp only [Int.mul_add]
        ac_rfl
      _ = 1 := by rw [decomp, pair.eq_one]
  have lNonneg : 0 ≤ l := Int.emod_nonneg _ (by omega)
  have lLt : l < v := Int.emod_lt_of_pos _ vPos
  have ulNonneg : 0 ≤ u * l := Int.mul_nonneg (by omega) lNonneg
  have ulLt : u * l < u * v := Int.mul_lt_mul_of_pos_left lLt uPos
  have uvPos : 0 < u * v := Int.mul_pos uPos vPos
  have rLo : -u ≤ r := by
    by_cases h : -u ≤ r
    · exact h
    · have hlt : r < -u := by omega
      have multiplied := Int.mul_lt_mul_of_pos_right hlt vPos
      rw [Int.neg_mul, Int.mul_comm r v] at multiplied
      omega
  have rHi : r ≤ u := by
    by_cases h : r ≤ u
    · exact h
    · have hlt : u < r := by omega
      have multiplied := Int.mul_lt_mul_of_pos_right hlt vPos
      rw [Int.mul_comm r v] at multiplied
      omega
  refine ⟨⟨l, r, identity⟩, ?_, ?_⟩
  · change l.natAbs ≤ v.natAbs
    have absL := Int.natAbs_of_nonneg lNonneg
    have absV := Int.natAbs_of_nonneg (show 0 ≤ v by omega)
    omega
  · change r.natAbs ≤ u.natAbs
    have absU := Int.natAbs_of_nonneg (show 0 ≤ u by omega)
    by_cases h : 0 ≤ r
    · have absR := Int.natAbs_of_nonneg h
      omega
    · have absR := Int.natAbs_of_nonneg (show 0 ≤ -r by omega)
      rw [Int.natAbs_neg] at absR
      omega

private theorem splitFourMultiples_bounded {u0 u1 v0 v1 : Int}
    (u : BezoutPair u0 u1) (v : BezoutPair v0 v1) (x : Int) (U C : Nat)
    (positive : 0 < u0 * v0)
    (units : (u0 * v0).natAbs ≤ U ∧ (u0 * v1).natAbs ≤ U ∧
      (u1 * v0).natAbs ≤ U ∧ (u1 * v1).natAbs ≤ U)
    (coefficients : u.leftCoeff.natAbs ≤ C ∧ u.rightCoeff.natAbs ≤ C ∧
      v.leftCoeff.natAbs ≤ C ∧ v.rightCoeff.natAbs ≤ C) :
    ∃ x00 x01 x10 x11 : Int, x = x00 + x01 + x10 + x11 ∧
      (u0 * v0) ∣ x00 ∧ (u0 * v1) ∣ x01 ∧ (u1 * v0) ∣ x10 ∧ (u1 * v1) ∣ x11 ∧
      x00.natAbs ≤ x.natAbs + U * (U * (C * C)) ∧
      (x00 - (u0 * v0) * x.tdiv (u0 * v0)).natAbs ≤ U * (U * (C * C)) ∧
      x01.natAbs ≤ U * (U * (C * C)) ∧ x10.natAbs ≤ U * (U * (C * C)) ∧
      x11.natAbs ≤ U * (U * (C * C)) := by
  obtain ⟨um00, um01, um10, um11⟩ := units
  obtain ⟨uc0, uc1, vc0, vc1⟩ := coefficients
  let m := u0 * v0
  let q := x.tdiv m
  let r := x.tmod m
  have decomp : r + m * q = x := Int.tmod_add_mul_tdiv _ _
  have mAbsPos : 0 < m.natAbs := by
    have h := Int.natAbs_of_nonneg (show 0 ≤ m by exact Int.le_of_lt positive)
    change 0 < m at positive
    omega
  have remBound : r.natAbs ≤ U := by
    change (x.tmod m).natAbs ≤ U
    rw [Int.natAbs_tmod]
    exact Nat.le_trans (Nat.le_of_lt (Nat.mod_lt _ mAbsPos)) um00
  have baseBound : (m * q).natAbs ≤ x.natAbs := by
    change (m * x.tdiv m).natAbs ≤ x.natAbs
    rw [Int.natAbs_mul, Int.natAbs_tdiv, Nat.mul_comm]
    exact Nat.div_mul_le_self _ _
  have correctionBound {unit c d : Int} (hu : unit.natAbs ≤ U)
      (hc : c.natAbs ≤ C) (hd : d.natAbs ≤ C) :
      (unit * (r * (c * d))).natAbs ≤ U * (U * (C * C)) := by
    simp only [Int.natAbs_mul]
    exact Nat.mul_le_mul hu (Nat.mul_le_mul remBound (Nat.mul_le_mul hc hd))
  let x00 := m * (q + r * (u.leftCoeff * v.leftCoeff))
  let x01 := (u0 * v1) * (r * (u.leftCoeff * v.rightCoeff))
  let x10 := (u1 * v0) * (r * (u.rightCoeff * v.leftCoeff))
  let x11 := (u1 * v1) * (r * (u.rightCoeff * v.rightCoeff))
  have sumCorrection := splitFourMultiples u v r
  change r = m * (r * (u.leftCoeff * v.leftCoeff)) + x01 + x10 + x11 at sumCorrection
  have x00Eq : x00 = m * q + m * (r * (u.leftCoeff * v.leftCoeff)) := Int.mul_add _ _ _
  refine ⟨x00, x01, x10, x11, ?_, ⟨_, rfl⟩, ⟨_, rfl⟩, ⟨_, rfl⟩, ⟨_, rfl⟩,
    ?_, ?_, correctionBound um01 uc0 vc1, correctionBound um10 uc1 vc0,
    correctionBound um11 uc1 vc1⟩
  · rw [x00Eq]
    omega
  · rw [x00Eq]
    exact Nat.le_trans (Int.natAbs_add_le _ _)
      (Nat.add_le_add baseBound (correctionBound um00 uc0 vc0))
  · change (x00 - m * q).natAbs ≤ _
    have delta : x00 - m * q = m * (r * (u.leftCoeff * v.leftCoeff)) := by
      rw [x00Eq]
      omega
    rw [delta]
    exact correctionBound um00 uc0 vc0

/-- With positive moduli of magnitude at most `B`, rounding toward zero and
correcting gives a base transfer of magnitude at most `|x|` and four
corrections of magnitude at most `B ^ 12` each. In FLOW §2 take `B = 2 * Y`. -/
theorem splitFourSquareMultiples_bounded {a0 a1 b0 b1 : Int}
    (a : BezoutPair a0 a1) (b : BezoutPair b0 b1) (x : Int) (B : Nat)
    (positive : 0 < a0 ∧ 0 < a1 ∧ 0 < b0 ∧ 0 < b1)
    (bounds : a0.natAbs ≤ B ∧ a1.natAbs ≤ B ∧ b0.natAbs ≤ B ∧ b1.natAbs ≤ B) :
    ∃ x00 x01 x10 x11 : Int, x = x00 + x01 + x10 + x11 ∧
      (a0 ^ 2 * b0 ^ 2) ∣ x00 ∧ (a0 ^ 2 * b1 ^ 2) ∣ x01 ∧
      (a1 ^ 2 * b0 ^ 2) ∣ x10 ∧ (a1 ^ 2 * b1 ^ 2) ∣ x11 ∧
      x00.natAbs ≤ x.natAbs + B ^ 12 ∧
      (x00 - (a0 ^ 2 * b0 ^ 2) * x.tdiv (a0 ^ 2 * b0 ^ 2)).natAbs ≤ B ^ 12 ∧
      x01.natAbs ≤ B ^ 12 ∧ x10.natAbs ≤ B ^ 12 ∧ x11.natAbs ≤ B ^ 12 := by
  obtain ⟨pa0, pa1, pb0, pb1⟩ := positive
  obtain ⟨ba0, ba1, bb0, bb1⟩ := bounds
  obtain ⟨a', ca0, ca1⟩ := boundedBezout (squareBezout a) (Int.pow_pos pa0) (Int.pow_pos pa1)
  obtain ⟨b', cb0, cb1⟩ := boundedBezout (squareBezout b) (Int.pow_pos pb0) (Int.pow_pos pb1)
  have sq {z : Int} (hz : z.natAbs ≤ B) : (z ^ 2).natAbs ≤ B ^ 2 := by
    rw [Int.natAbs_pow]
    exact Nat.pow_le_pow_left hz _
  have edge {s t : Int} (hs : s.natAbs ≤ B) (ht : t.natAbs ≤ B) :
      (s ^ 2 * t ^ 2).natAbs ≤ B ^ 4 := by
    rw [Int.natAbs_mul, show 4 = 2 + 2 by rfl, Nat.pow_add]
    exact Nat.mul_le_mul (sq hs) (sq ht)
  have rounded := splitFourMultiples_bounded a' b' x (B ^ 4) (B ^ 2)
    (Int.mul_pos (Int.pow_pos pa0) (Int.pow_pos pb0))
    ⟨edge ba0 bb0, edge ba0 bb1, edge ba1 bb0, edge ba1 bb1⟩
    ⟨Nat.le_trans ca0 (sq ba1), Nat.le_trans ca1 (sq ba0),
      Nat.le_trans cb0 (sq bb1), Nat.le_trans cb1 (sq bb0)⟩
  simpa only [← Nat.pow_add] using rounded

#print axioms scaledLabels_injective
#print axioms squareBezout
#print axioms fourUnitIdentity
#print axioms splitFourSquareMultiples
#print axioms product_dvd_of_dvd_of_dvd
#print axioms opposingResiduals_squareProduct_dvd
#print axioms boundedBezout
#print axioms splitFourSquareMultiples_bounded

end ScaleExchange
