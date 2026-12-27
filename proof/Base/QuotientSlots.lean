import Dyadic

namespace PSR.Charges

def Align (y t x b : Nat) (up : Bool) :=
  ∃ u : Nat, if up then t*x = y*u+b else t*x+b = y*u

theorem forward {y t z x a b q r : Nat} {up : Bool}
    (f : Align y t x b up) (g : Align y z x a (!up)) (e : a = r+b*q) :
    Align y (t*q+z) x r (!up) := by
  obtain ⟨u,h⟩ := f
  obtain ⟨v,k⟩ := g
  refine ⟨u*q+v,?_⟩
  rw [Nat.add_mul,Nat.mul_add,show t*q*x = t*x*q by ac_rfl]
  cases up <;> simp only [Bool.not_false,Bool.not_true,Bool.false_eq_true,ite_false,ite_true] at *
  · rw [← Nat.mul_assoc y u q,← h,Nat.add_mul]
    omega
  · rw [h,Nat.add_mul,Nat.mul_assoc]
    omega

variable {y t x b c u : Nat} {up : Bool}

theorem divisor (h : Align y t x b up) : Nat.gcd t y ∣ b := by
  obtain ⟨k,eq⟩ := h
  have a : Nat.gcd t y ∣ t*x := Nat.dvd_trans (Nat.gcd_dvd_left _ _) (Nat.dvd_mul_right ..)
  have d : Nat.gcd t y ∣ y*k := Nat.dvd_trans (Nat.gcd_dvd_right _ _) (Nat.dvd_mul_right ..)
  cases up
  · change t*x+b = y*k at eq
    exact (show y*k-t*x = b by omega) ▸ Nat.dvd_sub d a
  · change t*x = y*k+b at eq
    exact (show t*x-y*k = b by omega) ▸ Nat.dvd_sub a d

theorem periodic (h : Align y t x b up) (k : Align y t u b up) :
    y ∣ t*(x-u) := by
  obtain ⟨m,p⟩ := h
  obtain ⟨n,q⟩ := k
  have d : y ∣ y*m-y*n := Nat.dvd_sub (Nat.dvd_mul_right ..) (Nat.dvd_mul_right ..)
  rw [Nat.mul_sub]
  have e : t*x-t*u = y*m-y*n := by cases up <;> simp at p q <;> omega
  exact e.symm ▸ d

def index (y t x b : Nat) := b - Nat.gcd t y + x / (y / Nat.gcd t y)

theorem slot_bounds (h : Align y t x b up) (lt : x < y) (p : 0 < b) :
    b - Nat.gcd t y ≤ index y t x b ∧ index y t x b < b := by
  have g := Nat.gcd_dvd_right t y
  have pos : 0 < y := by omega
  have gpos := Nat.pos_of_dvd_of_pos g pos
  have whole := Nat.mul_div_cancel' g
  have z : 0 < y / Nat.gcd t y := Nat.pos_of_mul_pos_left (whole.symm ▸ pos)
  have le := Nat.le_of_dvd p (divisor h)
  have v := (Nat.div_lt_iff_lt_mul z).mpr (show x < Nat.gcd t y*(y/Nat.gcd t y) by rwa [whole])
  exact ⟨Nat.le_add_right _ _, Nat.lt_of_lt_of_eq (Nat.add_lt_add_left v _) (Nat.sub_add_cancel le)⟩

theorem within {m : Nat} (pos : 0 < m) (eq : x/m = u/m) (dv : m ∣ x-u) : x ≤ u := by
  have lo := Nat.mul_div_le u m
  have z := Nat.mod_add_div x m
  have v := Nat.mod_lt x pos
  rw [eq] at z
  by_cases p : 0 < x-u
  · have := Nat.le_of_dvd p dv;omega
  · omega

theorem slots_unique (h : Align y t x b up) (k : Align y t u c up)
    (lt : x < y) (lu : u < y) (pb : 0 < b) (pc : 0 < c)
    (eq : index y t x b = index y t u c) : x = u := by
  have hb := slot_bounds h lt pb
  have hc := slot_bounds k lu pc
  have bc := Nat.dvd_sub (divisor h) (divisor k)
  have cb := Nat.dvd_sub (divisor k) (divisor h)
  have same : b=c := by
    rcases Nat.lt_trichotomy b c with l|l|l
    · have := Nat.le_of_dvd (show 0 < c-b by omega) cb;omega
    · exact l
    · have := Nat.le_of_dvd (show 0 < b-c by omega) bc;omega
  subst c
  unfold index at eq
  have div := Nat.add_left_cancel eq
  have gy := Nat.gcd_dvd_right t y
  have gt := Nat.gcd_dvd_left t y
  have pos : 0 < y := by omega
  have gpos := Nat.pos_of_dvd_of_pos gy pos
  have z : 0 < y / Nat.gcd t y := Nat.pos_of_mul_pos_left ((Nat.mul_div_cancel' gy).symm ▸ pos)
  have shrink (a : Nat) (d : y ∣ t*a) : y / Nat.gcd t y ∣ a := by
    have co := (Nat.coprime_div_gcd_div_gcd gpos).symm
    apply co.dvd_of_dvd_mul_left
    apply Nat.dvd_of_mul_dvd_mul_left gpos
    rw [← Nat.mul_assoc (Nat.gcd t y) _ a,Nat.mul_div_cancel' gy,Nat.mul_div_cancel' gt]
    exact d
  exact Nat.le_antisymm (within z div (shrink _ (periodic h k)))
    (within z div.symm (shrink _ (periodic k h)))

#print axioms forward
#print axioms divisor
#print axioms periodic
#print axioms slot_bounds
#print axioms slots_unique
end PSR.Charges
