import BandPrimorial

namespace PSR.Band

open ScaleFingerprint

theorem central_upper {n s : Nat} (hn : 0 < n) (cut : n+n < (s+1)^2) :
    choose n n ≤ (n+n)^s * 2^(2*((n+n)/3)) * (n+n)^(primesBetween n (n+n)).length := by
  let small := (primesBetween 0 s).map (fun p => p^(valuation p (choose n n)))
  let middle := primesBetween 0 ((n+n)/3)
  let outer := primesBetween n (n+n)
  have sh : 0 < small.prod := List.prod_pos_iff_forall_pos_nat.mpr (by
    intro v hv
    obtain ⟨p, mem, eq⟩ := List.mem_map.mp hv
    rw [← eq]
    exact Nat.pow_pos (prime_pos (mem_primesBetween.mp mem).1))
  have mh : 0 < middle.prod := prod_pos_primesBetween _ _
  have oh : 0 < outer.prod := prod_pos_primesBetween _ _
  have targetPos := Nat.mul_pos (Nat.mul_pos sh mh) oh
  have dvd : choose n n ∣ small.prod * middle.prod * outer.prod := by
    apply dvd_of_valuation_le (choose_pos n n) targetPos
    intro p hp
    apply (power_dvd_iff_le_valuation hp.1 targetPos _).mp
    by_cases smallP : p ≤ s
    · have mem : p ∈ primesBetween 0 s := mem_primesBetween.mpr ⟨hp, prime_pos hp, smallP⟩
      have weighted : p^(valuation p (choose n n)) ∈ small := List.mem_map.mpr ⟨p, mem, rfl⟩
      exact Nat.dvd_mul_right_of_dvd (Nat.dvd_mul_right_of_dvd (mem_dvd_prod weighted) _) _
    · have large : n+n < p^2 :=
        Nat.lt_of_lt_of_le cut (Nat.pow_le_pow_left (by omega) 2)
      have v := central_large hp large
      by_cases midP : p ≤ (n+n)/3
      · have mem : p ∈ middle := mem_primesBetween.mpr ⟨hp, prime_pos hp, midP⟩
        have dv : p ∣ small.prod * middle.prod * outer.prod :=
          Nat.dvd_mul_right_of_dvd (Nat.dvd_mul_left_of_dvd (mem_dvd_prod mem) _) _
        exact Nat.dvd_trans (Nat.pow_dvd_pow p v) (by simpa using dv)
      · by_cases lo : p ≤ n
        · rw [central_gap hp large (by omega) lo, Nat.pow_zero]
          exact Nat.one_dvd _
        · by_cases hi : p ≤ n+n
          · have mem : p ∈ outer := mem_primesBetween.mpr ⟨hp, by omega, hi⟩
            have dv : p ∣ small.prod * middle.prod * outer.prod :=
              Nat.dvd_mul_left_of_dvd (mem_dvd_prod mem) _
            exact Nat.dvd_trans (Nat.pow_dvd_pow p v) (by simpa using dv)
          · rw [central_too_large hp (by omega : n+n < p), Nat.pow_zero]
            exact Nat.one_dvd _
  have smallBound : small.prod ≤ (n+n)^s := by
    apply Nat.le_trans (prod_le_power (b:=n+n) ?_)
    · exact Nat.pow_le_pow_right (by omega) (by simpa [small] using length_primesBetween 0 s)
    · intro v hv
      obtain ⟨p, mem, eq⟩ := List.mem_map.mp hv
      rw [← eq]
      exact central_power_le (mem_primesBetween.mp mem).1 hn
  have outerBound : outer.prod ≤ (n+n)^outer.length :=
    prod_le_power (fun _ mem => (mem_primesBetween.mp mem).2.2)
  exact Nat.le_trans (Nat.le_of_dvd targetPos dvd)
    (Nat.mul_le_mul (Nat.mul_le_mul smallBound (primorial_le _)) outerBound)

theorem dyadic_band_count {k loss : Nat} (hk : 4 ≤ k) (hl : 2 ≤ loss)
    (hlk : loss ≤ 2*k) (budget : 2*k+1 ≤ 2^(loss-2))
    (errorBudget : 2*k+1 ≤ 2^(k-4)) :
    2^(2*k-loss) ≤ (primesBetween (2^(2*k)) (2^(2*k)+2^(2*k))).length := by
  let n : Nat := 2^(2*k)
  let s : Nat := 2^(k+1)
  let q : Nat := 2^(2*k-2)
  let a : Nat := 2^(2*k-3)
  let r := (primesBetween n (n+n)).length
  change 2^(2*k-loss) ≤ r
  have nPos : 0 < n := Nat.pow_pos (by decide)
  have nDouble : n+n = 2^(2*k+1) := by
    change 2^(2*k)+2^(2*k)=_
    rw [Nat.pow_succ]
    omega
  have cut : n+n < (s+1)^2 := by
    have pos : 0 < s := Nat.pow_pos (by decide)
    have s2 : s^2 = 2^(2*k+2) := by
      change (2^(k+1))^2=_
      rw [← Nat.pow_mul, show (k+1)*2=2*k+2 by omega]
    have s2gt : n+n < s^2 := by
      rw [s2, nDouble]
      exact (Nat.pow_lt_pow_iff_right (by decide : 1 < (2 : Nat))).2 (by omega)
    exact Nat.lt_of_lt_of_le s2gt (Nat.pow_le_pow_left (by omega) 2)
  have lower : 2^(7*(q-1)) ≤ choose n n := central_dyadic (by omega)
  have upper : choose n n ≤ 2^((2*k+1)*s + 2*((n+n)/3) + (2*k+1)*r) := by
    have h := central_upper (s:=s) nPos cut
    change choose n n ≤ (n+n)^s * 2^(2*((n+n)/3)) * (n+n)^r at h
    rw [nDouble]
    rwa [nDouble, ← Nat.pow_mul, ← Nat.pow_mul, ← Nat.pow_add, ← Nat.pow_add] at h
  have fixedError : (2*k+1)*s ≤ a := by
    apply Nat.le_trans (Nat.mul_le_mul_right s errorBudget)
    change 2^(k-4)*2^(k+1) ≤ 2^(2*k-3)
    rw [← Nat.pow_add, show k-4+(k+1)=2*k-3 by omega]
    exact Nat.le_refl _
  have nq : n = 4*q := by
    change 2^(2*k)=2^2 * 2^(2*k-2)
    rw [← Nat.pow_add, show 2+(2*k-2)=2*k by omega]
  have qa : q = 2*a := by
    change 2^(2*k-2)=2^1*2^(2*k-3)
    rw [← Nat.pow_add, show 1+(2*k-3)=2*k-2 by omega]
  have amin : 32 ≤ a :=
    Nat.pow_le_pow_right (n:=2) (by decide) (show 5 ≤ 2*k-3 from by omega)
  apply Classical.byContradiction
  intro bad
  have rLe : r ≤ 2^(2*k-loss) := by omega
  have target : (2*k+1)*r ≤ q := by
    apply Nat.le_trans (Nat.mul_le_mul budget rLe)
    change 2^(loss-2)*2^(2*k-loss) ≤ 2^(2*k-2)
    rw [← Nat.pow_add, show loss-2+(2*k-loss)=2*k-2 by omega]
    exact Nat.le_refl _
  have expLe := (Nat.pow_le_pow_iff_right (by decide : 1 < (2 : Nat))).mp
    (Nat.le_trans lower upper)
  omega

theorem dyadic_band_exists {k loss : Nat} (hk : 4 ≤ k) (hl : 2 ≤ loss)
    (hlk : loss ≤ 2*k) (budget : 2*k+1 ≤ 2^(loss-2))
    (errorBudget : 2*k+1 ≤ 2^(k-4)) :
    ∃ ps : List Nat, ps.Nodup ∧ 2^(2*k-loss) ≤ ps.length ∧
      ∀ p ∈ ps, Prime p ∧ 2^(2*k) < p ∧ p ≤ 2*2^(2*k) := by
  let n : Nat := 2^(2*k)
  have h := dyadic_band_count hk hl hlk budget errorBudget
  refine ⟨primesBetween n (n+n), nodup_primesBetween n (n+n), h, ?_⟩
  intro p hp
  have ⟨hp, lo, hi⟩ := mem_primesBetween.mp hp
  exact ⟨hp, lo, by change p ≤ 2*n; omega⟩

set_option exponentiation.threshold 60000 in
set_option maxRecDepth 8192 in
theorem band50000 :
    ∃ ps : List Nat, ps.Nodup ∧ 2^49982 ≤ ps.length ∧
      ∀ p ∈ ps, ScaleFingerprint.Prime p ∧ 2^50000 < p ∧ p ≤ 2*2^50000 := by
  have budget : 2*25000+1 ≤ 2^(18-2) := by decide
  have step := @Nat.pow_le_pow_right 2 (by decide) (18-2) (25000-4) (by decide)
  have err := Nat.le_trans budget step
  have raw := @dyadic_band_exists 25000 18 (by decide) (by decide) (by decide) budget err
  exact raw

set_option exponentiation.threshold 20000 in
set_option maxRecDepth 8192 in
theorem band16000 :
    ∃ ps : List Nat, ps.Nodup ∧ 2^15984 ≤ ps.length ∧
      ∀ p ∈ ps, ScaleFingerprint.Prime p ∧ 2^16000 < p ∧ p ≤ 2*2^16000 := by
  have budget : 2*8000+1 ≤ 2^(16-2) := by decide
  have step := @Nat.pow_le_pow_right 2 (by decide) (16-2) (8000-4) (by decide)
  have err := Nat.le_trans budget step
  have raw := @dyadic_band_exists 8000 16 (by decide) (by decide) (by decide) budget err
  exact raw

#print axioms band50000
#print axioms band16000

end PSR.Band
