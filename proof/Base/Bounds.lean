import Std

namespace ScaleBounds

/-- Keep large powers folded while comparing their exponents. -/
@[irreducible] def power (base exponent : Nat) : Nat := base ^ exponent

theorem power_eq (base exponent : Nat) : power base exponent = base ^ exponent := by
  unfold power
  rfl

private theorem power_one (base : Nat) : power base 1 = base := by
  rw [power_eq, Nat.pow_one]

private theorem power_succ (base e : Nat) : power base (e + 1) = power base e * base := by
  rw [power_eq base (e + 1), power_eq base e, Nat.pow_succ]

private theorem power_pos {base e : Nat} (positive : 0 < base) : 0 < power base e := by
  rw [power_eq]
  exact Nat.pow_pos positive

private theorem power_le {base a b : Nat} (positive : 0 < base) (exponents : a ≤ b) :
    power base a ≤ power base b := by
  rw [power_eq base a, power_eq base b]
  exact Nat.pow_le_pow_right positive exponents

private theorem power_mul (base a b : Nat) : power base (a * b) = power (power base a) b := by
  rw [power_eq base (a * b), power_eq (power base a) b, power_eq base a, Nat.pow_mul]

private theorem pow_join (base a b total : Nat) (sum : total = a + b) :
    power base total = power base a * power base b := by
  rw [power_eq base total, power_eq base a, power_eq base b, sum, Nat.pow_add]

private theorem binary_power_le {a b K : Nat} (definition : K = 2 ^ b) (exponents : a ≤ b) :
    power 2 a ≤ K := by
  rw [power_eq 2 a]
  calc
    _ ≤ 2 ^ b := Nat.pow_le_pow_right (by decide) exponents
    _ = K := definition.symm

private theorem binary_power_lt {a b K : Nat} (definition : K = 2 ^ b) (exponents : a < b) :
    power 2 a < K := by
  rw [power_eq 2 a]
  calc
    _ < 2 ^ b := Nat.pow_lt_pow_right (by decide) exponents
    _ = K := definition.symm

/-- The chosen constants are parameters tied to their defining power
expressions. No proof evaluates either of their values. -/
theorem K_ge_32 {ell K : Nat} (ellEq : ell = 2 ^ 100) (hK : K = 2 ^ ell) : 32 ≤ K := by
  calc
    32 = power 2 5 := by rw [power_eq]
    _ ≤ K := binary_power_le hK (by rw [ellEq]; decide)

theorem q_pos (K q : Nat) (hq : q = 2 ^ K) : 0 < q := by
  calc
    0 < 2 ^ K := Nat.pow_pos (by decide)
    _ = q := hq.symm

theorem two_pow_billion_times_thousand_lt_K {ell K : Nat} (ellEq : ell = 2 ^ 100)
    (hK : K = 2 ^ ell) : power 2 (10 ^ 9 * 1000) < K :=
  binary_power_lt (a := 10 ^ 9 * 1000) hK (by rw [ellEq]; decide)

private theorem large_exponent_lt_K {ell K : Nat}
    (ellEq : ell = 2 ^ 100) (definition : K = 2 ^ ell) :
    ell * (10 ^ 12 * 1000) < K := by
  calc
    _ ≤ ell * power 2 50 := Nat.mul_le_mul_left _ (by rw [power_eq]; decide)
    _ = power 2 150 := by
      rw [ellEq, pow_join 2 100 50 150 (by decide), power_eq 2 100]
    _ < K := binary_power_lt definition (by rw [ellEq]; decide)

private theorem scale_power_lt {ell K q e : Nat}
    (hK : K = 2 ^ ell) (hq : q = 2 ^ K) (small : ell * e < K) : power K e < q := by
  calc
    _ = power (2 ^ ell) e := congrArg (fun base => power base e) hK
    _ = power (power 2 ell) e := congrArg (fun base => power base e) (power_eq 2 ell).symm
    _ = power 2 (ell * e) := (power_mul 2 ell e).symm
    _ < q := binary_power_lt hq small

theorem K_pow_trillion_times_thousand_lt_q {ell K q : Nat}
    (ellEq : ell = 2 ^ 100) (hK : K = 2 ^ ell) (hq : q = 2 ^ K) :
    power K (10 ^ 12 * 1000) < q :=
  scale_power_lt (e := 10 ^ 12 * 1000) hK hq (large_exponent_lt_K ellEq hK)

/-- One extra power of `q` dominates the indicated powers of `K`. -/
theorem separated_powers {ell K q : Nat} (a b e : Nat) (ellEq : ell = 2 ^ 100)
    (hK : K = 2 ^ ell) (hq : q = 2 ^ K)
    (higher : a < b) (small : e ≤ 10 ^ 12) :
    power K e * power q a < power q b := by
  have Kpos : 0 < K := Nat.lt_of_lt_of_le (by decide) (K_ge_32 ellEq hK)
  have qpos := q_pos K q hq
  have exponentBound : e ≤ 10 ^ 12 * 1000 := Nat.le_trans small (by decide)
  have Kle : power K e ≤ power K (10 ^ 12 * 1000) := power_le Kpos exponentBound
  have Kpow := Nat.lt_of_le_of_lt Kle (K_pow_trillion_times_thousand_lt_q ellEq hK hq)
  calc
    _ < q * power q a := Nat.mul_lt_mul_of_pos_right Kpow (power_pos qpos)
    _ = power q (a + 1) := by rw [power_succ, Nat.mul_comm]
    _ ≤ _ := power_le qpos (Nat.succ_le_of_lt higher)

theorem separated_powers_nat {ell K q : Nat} (a b e : Nat) (ellEq : ell = 2 ^ 100)
    (hK : K = 2 ^ ell) (hq : q = 2 ^ K) (higher : a < b) (small : e ≤ 10 ^ 12) :
    K ^ e * q ^ a < q ^ b := by
  simpa only [power_eq] using separated_powers a b e ellEq hK hq higher small

/-- Twice the extra board area lies below the lower bound for freed area,
after clearing its denominator. -/
theorem boardExtra_lt_half_freed_lower {ell K q : Nat}
    (ellEq : ell = 2 ^ 100) (hK : K = 2 ^ ell) (hq : q = 2 ^ K) :
    2 * (power K 301 * power q 57162) * power K 500 < power q 57163 := by
  calc
    _ = 2 * (power K 801 * power q 57162) := by
      rw [pow_join K 301 500 801 (by decide)]
      ac_rfl
    _ ≤ K * (power K 801 * power q 57162) :=
      Nat.mul_le_mul_right _ (Nat.le_trans (by decide) (K_ge_32 ellEq hK))
    _ = power K 802 * power q 57162 := by
      rw [pow_join K 801 1 802 (by decide), power_one]
      ac_rfl
    _ < _ := separated_powers (K := K) (q := q) 57162 57163 802 ellEq hK hq (by decide) (by decide)

private theorem sum_le_twice {a b limit : Nat} (ha : a ≤ limit) (hb : b ≤ limit) :
    a + b ≤ 2 * limit := by omega

/-- The shelf margin `(W + H) * (D + G)` also lies below half the freed-area
lower bound, using the four stated upper bounds from FINITE. -/
theorem shelfMargin_lt_half_freed_lower {ell K q : Nat} (W H D G : Nat)
    (ellEq : ell = 2 ^ 100) (hK : K = 2 ^ ell) (hq : q = 2 ^ K)
    (wBound : W ≤ 4 * power q 30000) (hBound : H ≤ 4 * power q 30000)
    (dBound : D ≤ power K 21 * power q 23800) (gBound : G ≤ power K 3 * power q 19400) :
    2 * ((W + H) * (D + G)) * power K 500 < power q 57163 := by
  have Kpos : 0 < K := Nat.lt_of_lt_of_le (by decide) (K_ge_32 ellEq hK)
  have qpos := q_pos K q hq
  have widthSum : W + H ≤ 8 * power q 30000 := by
    calc
      _ ≤ 2 * (4 * power q 30000) := sum_le_twice wBound hBound
      _ = _ := (Nat.mul_assoc 2 4 (power q 30000)).symm
  have gBound' : G ≤ power K 21 * power q 23800 := Nat.le_trans gBound
    (Nat.mul_le_mul (power_le Kpos (by decide)) (power_le qpos (by decide)))
  have depthSum : D + G ≤ 2 * (power K 21 * power q 23800) := sum_le_twice dBound gBound'
  have marginBound : (W + H) * (D + G) ≤ 16 * (power K 21 * power q 53800) := by
    calc
      _ ≤ (8 * power q 30000) * (2 * (power K 21 * power q 23800)) :=
        Nat.mul_le_mul widthSum depthSum
      _ = 16 * (power K 21 * power q 53800) := by
        rw [pow_join q 30000 23800 53800 (by decide)]
        change (8 * power q 30000) * (2 * (power K 21 * power q 23800)) =
          (8 * 2) * (power K 21 * (power q 30000 * power q 23800))
        ac_rfl
  calc
    _ ≤ 2 * (16 * (power K 21 * power q 53800)) * power K 500 :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ marginBound)
    _ = 32 * (power K 521 * power q 53800) := by
      rw [pow_join K 21 500 521 (by decide)]
      change 2 * (16 * (power K 21 * power q 53800)) * power K 500 =
        (2 * 16) * ((power K 21 * power K 500) * power q 53800)
      ac_rfl
    _ ≤ K * (power K 521 * power q 53800) := Nat.mul_le_mul_right _ (K_ge_32 ellEq hK)
    _ = power K 522 * power q 53800 := by
      rw [pow_join K 521 1 522 (by decide), power_one]
      ac_rfl
    _ < _ := separated_powers (K := K) (q := q) 53800 57163 522 ellEq hK hq (by decide) (by decide)

/-- Required swap slots lie below the available lower bound, with its
denominator cleared. -/
theorem requiredSlots_lt_available_lower {ell K q : Nat}
    (ellEq : ell = 2 ^ 100) (hK : K = 2 ^ ell) (hq : q = 2 ^ K) :
    (power K 24000 * power q 3) * K < power q 4 := by
  calc
    _ = power K 24001 * power q 3 := by
      rw [pow_join K 24000 1 24001 (by decide), power_one]
      ac_rfl
    _ < _ := separated_powers (K := K) (q := q) 3 4 24001 ellEq hK hq (by decide) (by decide)

/-- Additive form of the shelf margin inequality. The original dimensions
are `w + D` and `h + D + G`; the usable rectangle is `w * h`. -/
theorem shelfArea_with_margin (w h D G : Nat) :
    (w + D) * (h + D + G) ≤ w * h + ((w + D) + (h + D + G)) * (D + G) := by
  simp only [Nat.mul_add, Nat.mul_comm]
  omega

theorem shelfArea_sufficient (W H D G S : Nat)
    (width : D ≤ W) (height : D + G ≤ H)
    (budget : S + (W + H) * (D + G) ≤ W * H) :
    S ≤ (H - G - D) * (W - D) := by
  have widthEq : W - D + D = W := by omega
  have heightEq : H - G - D + D + G = H := by omega
  have area := shelfArea_with_margin (W - D) (H - G - D) D G
  rw [widthEq, heightEq] at area
  rw [Nat.mul_comm (H - G - D) (W - D)]
  omega

theorem shelfArea_sufficient_of_halves (W H D G S F extra : Nat)
    (width : D ≤ W) (height : D + G ≤ H)
    (area : S + F ≤ W * H + extra)
    (extraSmall : 2 * extra ≤ F) (marginSmall : 2 * ((W + H) * (D + G)) ≤ F) :
    S ≤ (H - G - D) * (W - D) := by
  apply shelfArea_sufficient W H D G S width height
  omega

#print axioms power_eq
#print axioms K_ge_32
#print axioms q_pos
#print axioms two_pow_billion_times_thousand_lt_K
#print axioms K_pow_trillion_times_thousand_lt_q
#print axioms separated_powers
#print axioms separated_powers_nat
#print axioms boardExtra_lt_half_freed_lower
#print axioms shelfMargin_lt_half_freed_lower
#print axioms requiredSlots_lt_available_lower
#print axioms shelfArea_with_margin
#print axioms shelfArea_sufficient
#print axioms shelfArea_sufficient_of_halves

end ScaleBounds
