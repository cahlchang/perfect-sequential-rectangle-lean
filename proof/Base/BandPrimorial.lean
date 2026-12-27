import BandFactorial

namespace PSR.Band

open ScaleFingerprint
open Classical

noncomputable def primesBetween (lo : Nat) : Nat → List Nat
  | 0 => []
  | hi+1 =>
    if lo < hi+1 ∧ Prime (hi+1) then (hi+1) :: primesBetween lo hi else primesBetween lo hi

theorem primesBetween_succ (lo hi : Nat) :
    primesBetween lo (hi+1) =
      if lo < hi+1 ∧ Prime (hi+1) then (hi+1) :: primesBetween lo hi else primesBetween lo hi := by
  rw [primesBetween]

theorem mem_primesBetween {lo hi p : Nat} :
    p ∈ primesBetween lo hi ↔ Prime p ∧ lo < p ∧ p ≤ hi := by
  induction hi with
  | zero => simp [primesBetween]; omega
  | succ hi ih =>
    rw [primesBetween]
    by_cases h : lo < hi+1 ∧ Prime (hi+1)
    · rw [ite_eq_left h, List.mem_cons, ih]
      constructor
      · intro mem
        rcases mem with eq | mem
        · subst p
          exact ⟨h.2, h.1, Nat.le_refl _⟩
        · exact ⟨mem.1, mem.2.1, by omega⟩
      · intro hp
        by_cases eq : p=hi+1
        · exact Or.inl eq
        · exact Or.inr ⟨hp.1, hp.2.1, by omega⟩
    · rw [ite_eq_right h, ih]
      constructor
      · intro hp
        exact ⟨hp.1, hp.2.1, by omega⟩
      · intro hp
        have ne : p ≠ hi+1 := fun eq => h ⟨eq ▸ hp.2.1, eq ▸ hp.1⟩
        exact ⟨hp.1, hp.2.1, by omega⟩

theorem nodup_primesBetween (lo hi : Nat) : (primesBetween lo hi).Nodup := by
  induction hi with
  | zero => exact List.nodup_nil
  | succ hi ih =>
    rw [primesBetween]
    split
    · rw [List.nodup_cons]
      refine ⟨?_, ih⟩
      intro h
      have le := (mem_primesBetween.mp h).2.2
      omega
    · exact ih

theorem length_primesBetween (lo hi : Nat) : (primesBetween lo hi).length ≤ hi := by
  induction hi with
  | zero => exact Nat.le_refl 0
  | succ hi ih =>
    rw [primesBetween]
    split
    · exact Nat.succ_le_succ ih
    · omega

theorem empty_primesBetween {lo hi : Nat} (h : hi ≤ lo) : primesBetween lo hi = [] := by
  induction hi with
  | zero => rfl
  | succ hi ih =>
    rw [primesBetween, ite_eq_right (by intro e; omega : ¬ (lo < hi+1 ∧ Prime (hi+1)))]
    exact ih (by omega)

theorem split_primesBetween {lo mid hi : Nat} (le : lo ≤ mid) (h : mid ≤ hi) :
    primesBetween lo hi = primesBetween mid hi ++ primesBetween lo mid
      := by
  induction hi with
    | zero =>
      have eq : mid=0 := by omega
      subst mid
      simp [primesBetween]
    | succ hi ih =>
      by_cases eq : mid=hi+1
      · subst mid
        rw [empty_primesBetween (Nat.le_refl _)]
        rfl
      · have old := ih (by omega)
        have e : (lo < hi+1 ∧ Prime (hi+1)) ↔ (mid < hi+1 ∧ Prime (hi+1)) := by
          constructor <;> intro f <;> exact ⟨by omega, f.2⟩
        rw [primesBetween_succ lo hi, primesBetween_succ mid hi]
        by_cases f : mid < hi+1 ∧ Prime (hi+1)
        · rw [ite_eq_left f, ite_eq_left (e.mpr f), old]
          rfl
        · rw [ite_eq_right f, ite_eq_right (fun g => f (e.mp g)), old]

theorem prod_pos_primesBetween (lo hi : Nat) : 0 < (primesBetween lo hi).prod :=
  List.prod_pos_iff_forall_pos_nat.mpr fun _ mem => prime_pos (mem_primesBetween.mp mem).1

theorem mem_dvd_prod {p : Nat} {xs : List Nat} (h : p ∈ xs) : p ∣ xs.prod := by
  induction xs with
  | nil => simp at h
  | cons x xs ih =>
    rw [List.prod_cons]
    rcases List.mem_cons.mp h with eq | mem
    · rw [eq]
      exact Nat.dvd_mul_right _ _
    · exact Nat.dvd_mul_left_of_dvd (ih mem) _

theorem prod_dvd_of_distinct_primes {xs : List Nat} (nd : xs.Nodup) {n : Nat}
    (hs : ∀ p ∈ xs, Prime p ∧ p ∣ n) : xs.prod ∣ n := by
  induction xs generalizing n with
  | nil => exact Nat.one_dvd n
  | cons p xs ih =>
    obtain ⟨hp, hpDv⟩ := hs p List.mem_cons_self
    obtain ⟨k, eq⟩ := hpDv
    rw [List.prod_cons, eq]
    apply Nat.mul_dvd_mul_left
    apply ih (List.nodup_cons.mp nd).2
    intro q mem
    have ⟨hq, hqDv⟩ := hs q (List.mem_cons_of_mem p mem)
    rw [eq] at hqDv
    refine ⟨hq, ?_⟩
    rcases prime_dvd_mul hq hqDv with dv | dv
    · exact False.elim ((List.nodup_cons.mp nd).1 (prime_eq_of_dvd hq hp dv ▸ mem))
    · exact dv

theorem prod_le_power {xs : List Nat} {b : Nat} (hs : ∀ x ∈ xs, x ≤ b) :
    xs.prod ≤ b^xs.length := by
  induction xs with
  | nil => exact Nat.le_refl 1
  | cons x xs ih =>
    rw [List.length_cons, List.prod_cons, Nat.pow_succ']
    exact Nat.mul_le_mul (hs x List.mem_cons_self) (ih fun y mem => hs y (List.mem_cons_of_mem x mem))

theorem factorial_dvd_of_le {p n : Nat} (hp : 0 < p) (hle : p ≤ n) :
    p ∣ factorial n := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [factorial_succ]
    by_cases e : p=n+1
    · rw [e]
      exact Nat.dvd_mul_left _ _
    · exact Nat.dvd_mul_right_of_dvd (ih (by omega)) _

theorem prime_not_dvd_factorial {p n : Nat} (hp : Prime p) (h : n < p) :
    ¬ p ∣ factorial n := by
  induction n with
  | zero =>
    intro hd
    have le := Nat.le_of_dvd (factorial_pos 0) hd
    have two := hp.1
    change p ≤ 1 at le
    omega
  | succ n ih =>
    rw [factorial_succ]
    intro hd
    rcases prime_dvd_mul hp hd with hd | hd
    · exact ih (by omega) hd
    · have le := Nat.le_of_dvd (Nat.succ_pos n) hd
      omega

theorem odd_choose_prime {a p : Nat} (hp : Prime p) (lo : a+1 < p) (hi : p ≤ 2*a+1) :
    p ∣ choose a (a+1) := by
  have h := factorial_dvd_of_le (prime_pos hp) (n:=a+(a+1)) (by omega)
  rw [← choose_factorial] at h
  rcases prime_dvd_mul hp h with hd | hd
  · exact hd
  · rcases prime_dvd_mul hp hd with hd | hd
    · exact False.elim (prime_not_dvd_factorial hp (by omega : a < p) hd)
    · exact False.elim (prime_not_dvd_factorial hp lo hd)

theorem primorial_le (n : Nat) : (primesBetween 0 n).prod ≤ 2^(2*n) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases h : n ≤ 2
    · have noOne : ¬ Prime 1 := fun h => by have h := h.1; omega
      by_cases e : n=0
      · simp [e, primesBetween]
      by_cases f : n=1
      · simp [f, primesBetween, noOne]
      have g : n=2 := by omega
      have two : Prime 2 := ⟨by decide, fun d l u => False.elim (by omega)⟩
      rw [g]
      simp [primesBetween, two, noOne]
    · let a := n/2
      by_cases ev : n%2=0
      · have eq : n=2*a := by dsimp [a]; omega
        have notPrime : ¬ Prime n := by
          intro hp
          exact hp.2 2 (by omega) (by decide) ⟨a, eq⟩
        have s : n-1+1=n := by omega
        have step : primesBetween 0 n = primesBetween 0 (n-1) := by
          conv => lhs; rw [← s, primesBetween, ite_eq_right (fun g => notPrime (s ▸ g.2))]
        rw [step]
        exact Nat.le_trans (ih (n-1) (by omega))
          (Nat.pow_le_pow_right (by decide) (by omega))
      · have eq : n=2*a+1 := by dsimp [a]; omega
        have split := split_primesBetween (lo:=0) (mid:=a+1) (hi:=n) (by omega) (by omega)
        rw [split, List.prod_append_nat]
        have hd : (primesBetween (a+1) n).prod ∣ choose a (a+1) := by
          apply prod_dvd_of_distinct_primes (nodup_primesBetween _ _)
          intro p mem
          obtain ⟨hp, lo, hi⟩ := mem_primesBetween.mp mem
          exact ⟨hp, odd_choose_prime hp lo (by omega)⟩
        have top := Nat.le_of_dvd (choose_pos a (a+1)) hd
        have upper := choose_bound a (a+1) (by omega)
        rw [show a+(a+1)-1=2*a by omega] at upper
        have bound := Nat.mul_le_mul (Nat.le_trans top upper) (ih (a+1) (by omega))
        rw [← Nat.pow_add, show 2*a+2*(a+1)=2*n by omega] at bound
        exact bound

end PSR.Band
