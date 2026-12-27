import Outer
import BandScalesList
import BandScalesPrime

namespace PSR.Band

open PSR.Example ScaleFingerprint

structure Scales (js : LabelList) where
  P : Nat
  ts : List Nat
  prime : Prime P
  lo : 2^16000 < P
  hi : P ≤ 2^16001
  avoids : ∀ j ∈ stages.flatMap js, ¬ P ∣ j
  usable : SafeScales n ts (stages.flatMap js) (P : Int)
  mem : ∀ t, t ∈ ts ↔ (2^1600000 ≤ t ∧ t ≤ 2^1600032 ∧ t % P = 1)
  size : ts.length < 2^1584033
  nonempty : ts ≠ []
  small : ∀ t ∈ ts, ∀ j ∈ stages.flatMap js, j*t < 2^1995033

theorem scale_room {e f b P : Nat} (hi : P ≤ 2^f) (space : f+1 ≤ e) (hb : 0 < b) :
    2^e + P + 1 ≤ 2^(e+b) := by
  have fPos : 0 < (2 : Nat)^f := Nat.pow_pos (by decide)
  have extra : P+1 ≤ 2^(f+1) := by rw [Nat.pow_succ]; omega
  have tRoom := Nat.le_trans extra (Nat.pow_le_pow_right (by decide) space)
  have doubled : 2^e+P+1 ≤ 2^(e+1) := by rw [Nat.pow_succ]; omega
  exact Nat.le_trans doubled (Nat.pow_le_pow_right (by decide) (by omega))

theorem scale_product_lt {j t a b : Nat} (hj : j < 2^a) (ht : t ≤ 2^b) :
    j*t < 2^(a+b) := by
  rw [Nat.pow_add]
  exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_left j ht)
    (Nat.mul_lt_mul_of_pos_right hj (Nat.pow_pos (by decide)))

theorem count_covers_power {e k : Nat} (h : e ≤ k+k) :
    2^e ≤ count (2^k) := by
  calc
    2^e ≤ 2^(k+k) := Nat.pow_le_pow_right (by decide) h
    _ = 2^k*2^k := Nat.pow_add ..
    _ ≤ count (2^k) := Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_left _ (by decide : 0 < 3))

set_option exponentiation.threshold 2500000 in
set_option maxRecDepth 8192 in
theorem scales {js : LabelList} (ex : Examples js) : Nonempty (Scales js) := by
  obtain ⟨_, pos, len, cap, _⟩ := ex
  obtain ⟨P, hp, lo, hi, avoid, diffs⟩ := choose_label_prime pos
    (fun j mem => Nat.le_of_lt (cap j mem)) (Nat.le_of_lt len)
  have hiP : P ≤ 2^16001 := by
    rw [show (16001 : Nat)=16000+1 by decide, Nat.pow_succ, Nat.mul_comm]
    exact hi
  let ts := scaleList (2^1600000) (2^1600032) P
  have positive : 0 < P := prime_pos hp
  have two : 1 < P := hp.1
  have mem : ∀ t, t ∈ ts ↔ (2^1600000 ≤ t ∧ t ≤ 2^1600032 ∧ t % P = 1) :=
    fun _ => scaleList_mem two (Nat.pow_pos (by decide))
  have small : ∀ t ∈ ts, ∀ j ∈ stages.flatMap js, j*t < 2^1995033 := by
    intro t mt j mj
    exact @scale_product_lt j t 395001 1600032 (cap j mj) ((mem t).mp mt).2.1
  have nCovers : 2^1995033 ≤ n := by
    unfold n multiplier
    exact @count_covers_power 1995033 (999999+1) (by decide)
  have safe : SafeScales n ts (stages.flatMap js) (P : Int) :=
    ⟨scaleList_nodup _ _ positive,
      (fun t h => Nat.lt_of_lt_of_le (Nat.pow_pos (by decide)) ((mem t).mp h).1),
      (fun t h => scale_congruent ((mem t).mp h).2.2),
      separate_of_natural_differences diffs,
      (fun t mt j mj => Nat.le_trans (Nat.le_of_lt (small t mt j mj)) nCovers)⟩
  have size := @scaleList_length_dyadic (2^1600000) 16000 1584032 P
    (Nat.le_of_lt lo) (by decide)
  have room := @scale_room 1600000 16001 32 P hiP (by decide) (by decide)
  have nonempty : ts ≠ [] := scaleList_nonempty two room
  exact ⟨⟨P, ts, hp, lo, hiP, avoid, safe, mem, size, nonempty, small⟩⟩

#print axioms scales

end PSR.Band
