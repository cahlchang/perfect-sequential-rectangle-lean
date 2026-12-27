import Stock

namespace PSR

open ScaleStock

private theorem binary_places (d r : Nat) (bound : r < 2 ^ d) :
    ∃ places : List Nat, places.length ≤ d ∧ (∀ j ∈ places, j < d) ∧
      (places.map fun j => 2 ^ j).sum = r := by
  induction d generalizing r with
  | zero =>
    have hr : r = 0 := by simpa using bound
    subst r
    exact ⟨[], by simp⟩
  | succ d ih =>
    by_cases low : r < 2 ^ d
    · obtain ⟨places, count, range, total⟩ := ih r low
      exact ⟨places, by omega, fun j hj => Nat.lt_succ_of_lt (range j hj), total⟩
    · have rest : r - 2 ^ d < 2 ^ d := by
        rw [Nat.pow_succ] at bound
        omega
      obtain ⟨places, count, range, total⟩ := ih (r - 2 ^ d) rest
      refine ⟨d :: places, by simpa using count, ?_, ?_⟩
      · intro j hj
        rcases List.mem_cons.mp hj with rfl | hj
        · omega
        · exact Nat.lt_succ_of_lt (range j hj)
      · simp only [List.map_cons, List.sum_cons, total]
        omega

private theorem sum_lengths_of_places (m : Nat) (places : List Nat) :
    (places.map fun j => m + 2 ^ j).sum =
      places.length * m + (places.map fun j => 2 ^ j).sum := by
  induction places with
  | nil => simp
  | cons j places ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, ih, Nat.add_mul, Nat.one_mul]
    omega

/-- Any length above the threshold splits into allowed lengths, including at level zero. -/
theorem lengths_exist (d a : Nat) (lo : d * 2 ^ d ≤ a) :
    ∃ l : List Nat, l.sum = a ∧ ∀ x ∈ l, Allowed d x := by
  let m := 2 ^ d
  let count := a / m
  let rest := a % m
  have mPos : 0 < m := Nat.two_pow_pos d
  have dLeCount : d ≤ count := (Nat.le_div_iff_mul_le mPos).mpr lo
  obtain ⟨places, bitCount, bitRange, bitSum⟩ := binary_places d rest (Nat.mod_lt a mPos)
  let plain := List.replicate (count - places.length) m
  let raised := places.map fun j => m + 2 ^ j
  refine ⟨plain ++ raised, ?_, ?_⟩
  · change (plain ++ raised).sum = a
    rw [List.sum_append_nat]
    unfold plain raised
    rw [List.sum_replicate_nat, sum_lengths_of_places, bitSum]
    have countEq : count - places.length + places.length = count := by omega
    calc
      _ = (count - places.length + places.length) * m + rest := by
        rw [Nat.add_mul, Nat.add_assoc]
      _ = a := by rw [countEq]; exact Nat.div_add_mod' a m
  · intro x hx
    rcases List.mem_append.mp hx with hx | hx
    · exact Or.inl (List.mem_replicate.mp hx).2
    · obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hx
      exact Or.inr ⟨j, bitRange j hj, rfl⟩

private theorem allowed_lower_bound {d x : Nat} (allowed : Allowed d x) : 2 ^ d ≤ x := by
  rcases allowed with rfl | ⟨j, _, rfl⟩
  · exact Nat.le_refl _
  · exact Nat.le_add_right _ _

private theorem parts_area_lower_bound (d : Nat) (l : List Dimensions)
    (allowed : ∀ r ∈ l, Allowed d r.1 ∧ Allowed d r.2) :
    l.length * (2 ^ d) ^ 2 ≤ area l := by
  induction l with
  | nil => simp [area]
  | cons r l ih =>
    obtain ⟨w, h⟩ := allowed r List.mem_cons_self
    have head : (2 ^ d) ^ 2 ≤ r.1 * r.2 := by
      rw [Nat.pow_succ, Nat.pow_one]
      exact Nat.mul_le_mul (allowed_lower_bound w) (allowed_lower_bound h)
    have tail : l.length * (2 ^ d) ^ 2 ≤ area l :=
      ih fun r hr => allowed r (List.mem_cons_of_mem _ hr)
    simpa only [area, List.map_cons, List.sum_cons, List.length_cons,
      Nat.add_mul, Nat.one_mul, Nat.add_comm] using Nat.add_le_add head tail

/-- A bound on the combined area in units of the smallest allowed area bounds the count. -/
theorem parts_length_bound {d p : Nat} {l : List Dimensions}
    (allowed : ∀ r ∈ l, Allowed d r.1 ∧ Allowed d r.2)
    (bound : area l ≤ p * (2 ^ d) ^ 2) : l.length ≤ p :=
  Nat.le_of_mul_le_mul_right (Nat.le_trans (parts_area_lower_bound d l allowed) bound)
    (Nat.pow_pos (Nat.two_pow_pos d))

/-- The two signs of every exchange type fit in the available grid of fixed-region slots. -/
theorem exchange_slots_bound_of_estimate (d a b : Nat)
    (positiveLevel : 1 ≤ d) (estimate : b * (3600 * d ^ 5) ≤ a - b) :
    4 * d * (d + 1) * ((32 * d + 16) * ((3 * a) * (3 * b) * d ^ 2)) ≤
      ((3 * a - 3 * b) / 3) * ((3 * a) / 3) := by
  have successor : d + 1 ≤ 2 * d := by omega
  have moves : 32 * d + 16 ≤ 48 * d := by omega
  calc
    4 * d * (d + 1) * ((32 * d + 16) * ((3 * a) * (3 * b) * d ^ 2)) =
        (4 * (d + 1) * (32 * d + 16)) * ((3 * a) * (3 * b) * d ^ 3) := by
      simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul]
      ac_rfl
    _ ≤ (4 * (2 * d) * (48 * d)) * ((3 * a) * (3 * b) * d ^ 3) :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul (Nat.mul_le_mul_left 4 successor) moves)
    _ = 384 * ((3 * a) * (3 * b) * d ^ 5) := by
      change _ = (4 * 2 * 48) * ((3 * a) * (3 * b) * d ^ 5)
      simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul]
      ac_rfl
    _ ≤ 400 * ((3 * a) * (3 * b) * d ^ 5) := Nat.mul_le_mul_right _ (by decide)
    _ = (b * (3600 * d ^ 5)) * a := by
      change _ = (b * ((400 * 3 * 3) * d ^ 5)) * a
      ac_rfl
    _ ≤ (a - b) * a := Nat.mul_le_mul_right _ estimate
    _ = ((3 * a - 3 * b) / 3) * ((3 * a) / 3) := by
      rw [← Nat.mul_sub_left_distrib, Nat.mul_div_cancel_left _ (by decide),
        Nat.mul_div_cancel_left _ (by decide)]

private theorem mul_le_pow_gap (base low gap high coefficient : Nat)
    (splitExponent : low + gap = high) (small : coefficient ≤ base ^ gap - 1) :
    base ^ low * coefficient ≤ base ^ high - base ^ low := by
  calc
    _ ≤ base ^ low * (base ^ gap - 1) := Nat.mul_le_mul_left _ small
    _ = _ := by rw [Nat.mul_sub_left_distrib, Nat.mul_one, ← Nat.pow_add, splitExponent]

private theorem exchange_slots_bound_of_exponents (d low gap high : Nat)
    (positiveLevel : 1 ≤ d) (splitExponent : low + gap = high) (small : 3600 * d ^ 5 ≤ 2 ^ gap - 1) :
    let A : Nat := 3 * 2 ^ high
    let B : Nat := 3 * 2 ^ low
    4 * d * (d + 1) * ((32 * d + 16) * (A * B * d ^ 2)) ≤
      ((A - B) / 3) * (A / 3) :=
  exchange_slots_bound_of_estimate d (2 ^ high) (2 ^ low) positiveLevel
    (mul_le_pow_gap 2 low gap high (3600 * d ^ 5) splitExponent small)

theorem exchange_slots_bound (d : Nat) (lo : 188000 ≤ d) (hi : d ≤ 395000) :
    let A : Nat := 3 * 2 ^ 3600
    let B : Nat := 3 * 2 ^ 3450
    4 * d * (d + 1) * ((32 * d + 16) * (A * B * d ^ 2)) ≤
      ((A - B) / 3) * (A / 3) := by
  have small : 3600 * d ^ 5 ≤ 2 ^ 150 - 1 :=
    Nat.le_trans (Nat.mul_le_mul_left 3600 (Nat.pow_le_pow_left hi 5)) (by decide)
  exact exchange_slots_bound_of_exponents d 3450 150 3600 (by omega) (by decide) small

#print axioms lengths_exist
#print axioms parts_length_bound
#print axioms exchange_slots_bound_of_estimate
#print axioms exchange_slots_bound

end PSR
