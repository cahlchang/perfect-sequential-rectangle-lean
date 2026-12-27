import BandSupply

namespace PSR.Band

open ScaleFingerprint

def forbidden (js : List Nat) : List Nat :=
  js ++ js.flatMap (fun a => js.map (fun b => max 1 (a-b)))

theorem length_difference (as bs : List Nat) :
    (as.flatMap fun a => bs.map (fun b => max 1 (a-b))).length = as.length * bs.length := by
  induction as with
  | nil => simp
  | cons a as ih =>
    rw [List.flatMap_cons, List.length_append, List.length_map, List.length_cons,
      ih, Nat.add_mul, Nat.one_mul]
    omega

theorem forbidden_length {js : List Nat} {k : Nat} (h : js.length ≤ 2^k) :
    (forbidden js).length ≤ 2^(2*k+1) := by
  rw [forbidden, List.length_append, length_difference]
  have h₁ := Nat.le_trans h (Nat.pow_le_pow_right (by decide) (show k ≤ 2*k by omega))
  have h₂ := Nat.mul_le_mul h h
  rw [← Nat.pow_add, show k+k=2*k by omega] at h₂
  rw [Nat.pow_succ]
  omega

theorem forbidden_bounds {js : List Nat} {d : Nat}
    (pos : ∀ j ∈ js, 0 < j) (bound : ∀ j ∈ js, j ≤ 2^d) :
    ∀ j ∈ forbidden js, 0 < j ∧ j ≤ 2^d := by
  intro j mem
  rcases List.mem_append.mp mem with hj | hj
  · exact ⟨pos j hj, bound j hj⟩
  · obtain ⟨a, ha, h⟩ := List.mem_flatMap.mp hj
    obtain ⟨b, _, eq⟩ := List.mem_map.mp h
    rw [← eq]
    have cap := bound a ha
    have sub := Nat.sub_le a b
    have one : 1 ≤ 2^d := Nat.pow_pos (by decide)
    omega

theorem power_le_prod_of_le {ps : List Nat} {b : Nat} (h : ∀ p ∈ ps, b ≤ p) :
    b^ps.length ≤ ps.prod := by
  induction ps with
  | nil => exact Nat.le_refl 1
  | cons p ps ih =>
    rw [List.length_cons, List.prod_cons, Nat.pow_succ']
    exact Nat.mul_le_mul (h p List.mem_cons_self)
      (ih fun q hq => h q (List.mem_cons_of_mem p hq))

theorem choose_avoiding_prime {ps xs : List Nat} {lo cap : Nat}
    (nodup : ps.Nodup) (primes : ∀ p ∈ ps, Prime p ∧ 2^lo ≤ p)
    (pos : ∀ x ∈ xs, 0 < x) (upper : xs.prod ≤ 2^cap)
    (gap : cap < lo * ps.length) :
    ∃ p ∈ ps, ¬ p ∣ xs.prod := by
  apply Classical.byContradiction
  intro no
  have dvs : ps.prod ∣ xs.prod := by
    apply prod_dvd_of_distinct_primes nodup
    intro p hp
    refine ⟨(primes p hp).1, ?_⟩
    apply Classical.byContradiction
    exact fun h => no ⟨p, hp, h⟩
  have tooSmall := Nat.le_trans (Nat.le_of_dvd (List.prod_pos_iff_forall_pos_nat.mpr pos) dvs) upper
  have lower := power_le_prod_of_le (fun p hp => (primes p hp).2)
  rw [← Nat.pow_mul] at lower
  have exp := (Nat.pow_le_pow_iff_right (by decide : 1 < (2 : Nat))).mp (Nat.le_trans lower tooSmall)
  omega

theorem forbidden_product {js : List Nat} {d k : Nat} (h : js.length ≤ 2^k)
    (pos : ∀ j ∈ js, 0 < j) (bound : ∀ j ∈ js, j ≤ 2^d) :
    (forbidden js).prod ≤ 2^(d*2^(2*k+1)) := by
  have upper := prod_le_power (fun j hj => (forbidden_bounds pos bound j hj).2)
  rw [← Nat.pow_mul] at upper
  exact Nat.le_trans upper (Nat.pow_le_pow_right (by decide)
    (Nat.mul_le_mul_left d (forbidden_length h)))

theorem capacity_gap {d k r lo : Nat} (hd : d ≤ 2^r) (hl : 0 < lo) (e : r+k < lo) :
    d*2^k < lo*2^lo := by
  calc
    d*2^k ≤ 2^r*2^k := Nat.mul_le_mul_right _ hd
    _ = 2^(r+k) := (Nat.pow_add ..).symm
    _ < 2^lo := (Nat.pow_lt_pow_iff_right (by decide : 1 < (2 : Nat))).mpr e
    _ ≤ lo*2^lo := Nat.le_mul_of_pos_left _ hl

theorem avoidance_on_labels {js : List Nat} {p : Nat} (fresh : ¬ p ∣ (forbidden js).prod) :
    (∀ j ∈ js, ¬ p ∣ j) ∧
    (∀ a ∈ js, ∀ b ∈ js, b < a → ¬ p ∣ a-b) := by
  have clear (x : Nat) (hx : x ∈ forbidden js) : ¬ p ∣ x :=
    fun h => fresh (Nat.dvd_trans h (mem_dvd_prod hx))
  refine ⟨fun j hj => clear j (List.mem_append_left _ hj), ?_⟩
  intro a ha b hb lt
  apply clear
  apply List.mem_append_right
  apply List.mem_flatMap.mpr
  refine ⟨a, ha, List.mem_map.mpr ⟨b, hb, ?_⟩⟩
  have eq : max 1 (a-b) = a-b := by omega
  exact eq

theorem choose_label_prime_aux {js ps : List Nat} {k d lo hi count : Nat}
    (pos : ∀ j ∈ js, 0 < j) (bound : ∀ j ∈ js, j ≤ 2^d) (len : js.length ≤ 2^k)
    (psNodup : ps.Nodup) (many : 2^count ≤ ps.length)
    (band : ∀ p ∈ ps, Prime p ∧ 2^lo < p ∧ p ≤ hi)
    (gap : d*2^(2*k+1) < lo*2^count) :
    ∃ p, Prime p ∧ 2^lo < p ∧ p ≤ hi ∧
      (∀ j ∈ js, ¬ p ∣ j) ∧ (∀ a ∈ js, ∀ b ∈ js, b < a → ¬ p ∣ a-b) := by
  have upper := forbidden_product len pos bound
  have gap' := Nat.lt_of_lt_of_le gap (Nat.mul_le_mul_left lo many)
  obtain ⟨p, hp, fresh⟩ := choose_avoiding_prime psNodup
    (fun p hp => ⟨(band p hp).1, Nat.le_of_lt (band p hp).2.1⟩)
    (fun j hj => (forbidden_bounds pos bound j hj).1) upper gap'
  have ⟨prime, lo, hi⟩ := band p hp
  exact ⟨p, prime, lo, hi, avoidance_on_labels fresh⟩

set_option exponentiation.threshold 20000 in
theorem label_gap {lo : Nat} (h : 15984 ≤ lo) :
    395001*2^(2*7520+1) < lo*2^15984 := by
  have v := capacity_gap (d:=395001) (k:=2*7520+1) (r:=19) (lo:=15984)
    (by decide) (by decide) (by decide)
  exact Nat.lt_of_lt_of_le v (Nat.mul_le_mul_right _ h)

set_option exponentiation.threshold 20000 in
set_option maxRecDepth 8192 in
theorem choose_label_prime {js : List Nat} (pos : ∀ j ∈ js, 0 < j)
    (bound : ∀ j ∈ js, j ≤ 2^395001) (len : js.length ≤ 2^7520) :
    ∃ p, Prime p ∧ 2^16000 < p ∧ p ≤ 2*2^16000 ∧
      (∀ j ∈ js, ¬ p ∣ j) ∧ (∀ a ∈ js, ∀ b ∈ js, b < a → ¬ p ∣ a-b) := by
  obtain ⟨ps, unique, many, band⟩ := band16000
  exact @choose_label_prime_aux js ps 7520 395001 16000 (2*2^16000) 15984
    pos bound len unique many band (label_gap (by decide))

end PSR.Band
