import BandValuation

namespace PSR.Band

open ScaleFingerprint

def powerCount (p n : Nat) : Nat → Nat
  | 0 => 0
  | k+1 => powerCount p n k + if p^(k+1) ∣ n then 1 else 0

theorem powerCount_eq {p n : Nat} (hp : 2 ≤ p) (hn : 0 < n) (k : Nat) :
    powerCount p n k = min k (valuation p n) := by
  induction k with
  | zero => simp [powerCount]
  | succ k ih =>
    rw [powerCount, ih]
    by_cases h : k+1 ≤ valuation p n
    · rw [ite_eq_left ((power_dvd_iff_le_valuation hp hn _).2 h),
        Nat.min_eq_left h, Nat.min_eq_left (by omega)]
    · rw [ite_eq_right (fun dvd => h ((power_dvd_iff_le_valuation hp hn _).1 dvd)),
        Nat.min_eq_right (by omega), Nat.min_eq_right (by omega)]
      omega

def floorCount (p n : Nat) : Nat → Nat
  | 0 => 0
  | k+1 => floorCount p n k + n / p^(k+1)

theorem floorCount_zero (p k : Nat) : floorCount p 0 k = 0 := by
  induction k with
  | zero => rfl
  | succ k ih => simp [floorCount, ih]

theorem floorCount_step (p n k : Nat) :
    floorCount p (n+1) k = floorCount p n k + powerCount p (n+1) k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [floorCount, floorCount, powerCount, ih, Nat.succ_div]
    omega

theorem factorial_valuation {p n k : Nat} (hp : Prime p) (h : n < p^(k+1)) :
    valuation p (factorial n) = floorCount p n k := by
  induction n with
  | zero => rw [factorial, valuation_one hp.1, floorCount_zero]
  | succ n ih =>
    rw [factorial_succ, valuation_mul hp (factorial_pos n) (Nat.succ_pos n), ih (by omega),
      floorCount_step, powerCount_eq hp.1 (Nat.succ_pos n)]
    have le : valuation p (n+1) ≤ k := by
      by_cases v : k+1 ≤ valuation p (n+1)
      · have dvd := (power_dvd_iff_le_valuation hp.1 (Nat.succ_pos n) (k+1)).2 v
        have bound := Nat.le_of_dvd (Nat.succ_pos n) dvd
        omega
      · omega
    rw [Nat.min_eq_right le]

def carry (p n : Nat) : Nat → Nat
  | 0 => 0
  | k+1 => carry p n k + if p^(k+1) ≤ n % p^(k+1) + n % p^(k+1) then 1 else 0

theorem floorCount_double {p : Nat} (hp : 0 < p) (n k : Nat) :
    floorCount p (n+n) k = 2*floorCount p n k + carry p n k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [floorCount, floorCount, carry, ih, Nat.add_div (Nat.pow_pos hp)]
    omega

theorem choose_valuation {p a b k : Nat} (hp : Prime p) (h : a+b < p^(k+1)) :
    valuation p (choose a b) + (floorCount p a k + floorCount p b k) =
      floorCount p (a+b) k := by
  have f := congrArg (valuation p) (choose_factorial a b)
  rw [valuation_mul hp (choose_pos a b) (Nat.mul_pos (factorial_pos a) (factorial_pos b)),
    valuation_mul hp (factorial_pos a) (factorial_pos b), factorial_valuation hp (by omega : a < p^(k+1)),
    factorial_valuation hp (by omega : b < p^(k+1)), factorial_valuation hp h] at f
  exact f

theorem central_valuation {p n k : Nat} (hp : Prime p) (h : n+n < p^(k+1)) :
    valuation p (choose n n) = carry p n k := by
  have f := choose_valuation hp h
  rw [floorCount_double (prime_pos hp)] at f
  omega

theorem carry_le (p n k : Nat) : carry p n k ≤ k := by
  induction k with
  | zero => exact Nat.le_refl 0
  | succ k ih =>
    rw [carry]
    split <;> omega

theorem central_power_le {p n : Nat} (hp : Prime p) (hn : 0 < n) :
    p^(valuation p (choose n n)) ≤ n+n := by
  let v := valuation p (choose n n)
  change p^v ≤ n+n
  by_cases hv : v = 0
  · simp [hv]
    omega
  · apply Classical.byContradiction
    intro notLe
    have e : v-1+1=v := by omega
    have h : n+n < p^(v-1+1) := by rw [e]; omega
    have eq := central_valuation hp h
    change v = carry p n (v-1) at eq
    have le := carry_le p n (v-1)
    omega

theorem central_large {p n : Nat} (hp : Prime p) (h : n+n < p^2) :
    valuation p (choose n n) ≤ 1 := by
  rw [central_valuation (k:=1) hp h]
  exact carry_le p n 1

theorem central_too_large {p n : Nat} (hp : Prime p) (h : n+n < p) :
    valuation p (choose n n) = 0 := by
  rw [central_valuation (k:=0) hp (by simpa using h)]
  rfl

theorem central_gap {p n : Nat} (hp : Prime p) (large : n+n < p^2)
    (lo : 2*n/3 < p) (hi : p ≤ n) : valuation p (choose n n) = 0 := by
  have nb : 2*n < 3*p := by omega
  have a : n/p=1 := Nat.div_eq_of_lt_le (by omega) (by omega)
  have b : (n+n)/p=2 := Nat.div_eq_of_lt_le (by omega) (by omega)
  have f := choose_valuation (k:=1) hp large
  simp only [floorCount, Nat.zero_add, Nat.pow_one, a, b] at f
  omega

end PSR.Band
