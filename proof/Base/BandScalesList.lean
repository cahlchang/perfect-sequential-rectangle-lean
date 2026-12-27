import Std

namespace PSR.Band

def scaleList (T U P : Nat) : List Nat :=
  ((List.range ((U-1)/P+1)).map (fun k => k*P+1)).filter (fun t => decide (T ≤ t))

theorem scaleList_mem {T U P t : Nat} (hP : 1 < P) (hU : 0 < U) :
    t ∈ scaleList T U P ↔ T ≤ t ∧ t ≤ U ∧ t % P = 1 := by
  have pos : 0 < P := by omega
  rw [scaleList, List.mem_filter, decide_eq_true_eq]
  constructor
  · rintro ⟨hm, ht⟩
    obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hm
    have lt := List.mem_range.mp hk
    have le := (Nat.le_div_iff_mul_le pos).mp (show k ≤ (U-1)/P from by omega)
    exact ⟨ht, by omega, by rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hP]⟩
  · rintro ⟨lo, hi, rem⟩
    have eq : t/P*P+1=t := by
      calc
        _ = 1+P*(t/P) := by ac_rfl
        _ = t := by rw [← rem, Nat.mod_add_div]
    have le := (Nat.le_div_iff_mul_le pos).2 (show t/P*P ≤ U-1 from by omega)
    exact ⟨List.mem_map.mpr ⟨t/P, List.mem_range.mpr (by omega), eq⟩, lo⟩

theorem scaleList_nodup (T U : Nat) {P : Nat} (hP : 0 < P) : (scaleList T U P).Nodup := by
  apply List.Nodup.sublist List.filter_sublist
  change ((List.range ((U-1)/P+1)).map (fun k => k*P+1)).Nodup
  rw [List.nodup_iff_pairwise_ne, List.pairwise_map]
  apply List.Pairwise.imp _ List.nodup_range
  intro a b ne eq
  exact ne (Nat.eq_of_mul_eq_mul_right hP (Nat.add_right_cancel eq))

theorem scaleList_length (T U P : Nat) : (scaleList T U P).length ≤ (U-1)/P+1 := by
  have le := List.length_filter_le (fun t => decide (T ≤ t))
    ((List.range ((U-1)/P+1)).map (fun k => k*P+1))
  simpa [scaleList] using le

theorem scaleList_length_dyadic (T a b : Nat) {P : Nat} (hP : 2^a ≤ P) (hb : 0 < b) :
    (scaleList T (2^(a+b)) P).length < 2^(b+1) := by
  have h := scaleList_length T (2^(a+b)) P
  have apos : 0 < (2 : Nat)^a := Nat.pow_pos (by decide)
  have le := Nat.div_le_div (Nat.sub_le (2^(a+b)) 1) hP (Nat.ne_of_gt apos)
  have eq : (2^(a+b))/(2^a) = 2^b := by
    rw [Nat.pow_add, Nat.mul_div_cancel_left (2^b) apos]
  rw [eq] at le
  have bPow : 1 < (2 : Nat)^b :=
    (Nat.pow_lt_pow_iff_right (by decide : 1 < (2 : Nat))).2 (show 0 < b from hb)
  rw [Nat.pow_succ]
  omega

theorem scaleList_nonempty {T U P : Nat} (hP : 1 < P) (bound : T+P+1 ≤ U) :
    scaleList T U P ≠ [] := by
  let t := (T/P+1)*P+1
  have h := Nat.mod_add_div T P
  have m := Nat.mod_lt T (show 0 < P from by omega)
  have eq : T%P+T/P*P=T := by simpa only [Nat.mul_comm P] using h
  have tEq : t=T/P*P+P+1 := by simp [t, Nat.add_mul]
  have lo : T ≤ t := by omega
  have hi : t ≤ U := by omega
  have rem : t%P=1 := by
    change ((T/P+1)*P+1)%P=1
    rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hP]
  have mem := (scaleList_mem hP (by omega : 0 < U)).mpr ⟨lo, hi, rem⟩
  intro emp
  rw [emp] at mem
  exact List.not_mem_nil mem

theorem scale_congruent {P t : Nat} (r : t % P = 1) : (P : Int) ∣ (t : Int)-1 := by
  have h := Nat.mod_add_div t P
  rw [r] at h
  change (P : Int) ∣ (t : Int)-((1 : Nat) : Int)
  rw [← Int.ofNat_sub (show 1 ≤ t from by omega), Int.natCast_dvd_natCast]
  exact ⟨t/P, by omega⟩

theorem separate_of_natural_differences {P : Nat} {js : List Nat}
    (hDiff : ∀ a ∈ js, ∀ b ∈ js, b < a → ¬ P ∣ a-b) :
    ∀ a ∈ js, ∀ b ∈ js, a ≠ b → ¬ (P : Int) ∣ (a : Int)-(b : Int) := by
  intro a ha b hb ne dvd
  by_cases h : b < a
  · apply hDiff a ha b hb h
    apply Int.natCast_dvd_natCast.mp
    rwa [Int.ofNat_sub (Nat.le_of_lt h)]
  · have h' : a < b := by omega
    apply hDiff b hb a ha h'
    apply Int.natCast_dvd_natCast.mp
    rw [Int.ofNat_sub (Nat.le_of_lt h')]
    have flip := Int.dvd_sub (Int.dvd_zero (P : Int)) dvd
    rwa [show (0 : Int)-((a : Int)-(b : Int)) = (b : Int)-(a : Int) by omega] at flip

end PSR.Band
