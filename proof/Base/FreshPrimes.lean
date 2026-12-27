import CommonMultiple
import ShortDivision

namespace PSR.Fresh
open ScaleFingerprint Example EndRows Routes
set_option exponentiation.threshold 400000
set_option maxRecDepth 2304

theorem size_product {xs : List Nat} (s : Small xs) :
    0 < xs.prod ∧ xs.prod ≤ 2^(395001 * xs.length) := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have first := s x List.mem_cons_self
    obtain ⟨p,b⟩ := ih (fun k hk => s _ (List.mem_cons_of_mem _ hk))
    rw [List.prod_cons,List.length_cons,Nat.mul_succ,Nat.pow_add,Nat.mul_comm x]
    exact ⟨Nat.mul_pos p first.1,Nat.mul_le_mul b (Nat.le_of_lt first.2)⟩

theorem mem_divides {s : Nat} {xs : List Nat} (h : s ∈ xs) : s ∣ xs.prod := by
  induction xs with
  | nil => simp at h
  | cons x xs ih =>
    rw [List.prod_cons]
    rcases List.mem_cons.mp h with rfl|mem
    · exact Nat.dvd_mul_right ..
    · exact Nat.dvd_trans (ih mem) (Nat.dvd_mul_left ..)

def Free (xs : List Nat) (q : Nat) :=
  Prime q ∧ q ≤ 2^7601 ∧ ∀ x ∈ xs, ¬q ∣ x

theorem reserve {xs : List Nat} (s : Small xs) (n : xs.length < 2^7520)
    {W : Nat} (p : 0 < W) (bound : W ≤ 2^200000) :
    ∃ q, Free xs q ∧ ¬q ∣ W := by
  obtain ⟨pos,sm⟩ := size_product s
  have z := Nat.mul_le_mul sm bound
  rw [← Nat.pow_add] at z
  have gap : (395001*xs.length+200000)*7601 < 2^7599 :=
    Nat.lt_of_le_of_lt (Nat.mul_le_mul_right 7601 (Nat.add_le_add
      (Nat.mul_le_mul_left 395001 (Nat.le_of_lt n)) (Nat.le_refl 200000))) (by decide +kernel)
  obtain ⟨q,pr,le,avoid⟩ := unused (k:=7601) (j:=2^7599)
    (Nat.mul_pos pos p) z (by decide +kernel) gap
  refine ⟨q,⟨pr,le,?_⟩,fun dv => avoid (Nat.dvd_trans dv (Nat.dvd_mul_left ..))⟩
  exact fun _ hx dv => avoid (Nat.dvd_trans (Nat.dvd_trans dv (mem_divides hx))
    (Nat.dvd_mul_right ..))

theorem extend {xs : List Nat} {q : Nat} (f : Free xs q)
    {L W : Nat} (pos : 0 < W) (bound : W ≤ 2^L) :
    0 < q*W ∧ q*W ≤ 2^(7601+L) := by
  have pq := f.1.1
  rw [Nat.pow_add]
  exact ⟨Nat.mul_pos (by omega) pos,Nat.mul_le_mul f.2.1 bound⟩

theorem three {xs : List Nat} (s : Small xs) (n : xs.length < 2^7520)
    {W : Nat} (p : 0 < W) (bound : W ≤ 2^162300) :
    ∃ q r t, Free xs q ∧ Free xs r ∧ Free xs t ∧
      Nat.Coprime q W ∧ Nat.Coprime r (q*W) ∧ Nat.Coprime t (r*(q*W)) ∧
      0 < t*(r*(q*W)) ∧ 64*(t*(r*(q*W))) ≤ 2^188000 := by
  obtain ⟨q,fq,a⟩ := reserve s n p (Nat.le_trans bound
    (Nat.pow_le_pow_right (n:=2) (by decide) (show 162300 ≤ 200000 by decide)))
  obtain ⟨x,y⟩ := extend fq p bound
  obtain ⟨r,fr,b⟩ := reserve s n x (Nat.le_trans y
    (Nat.pow_le_pow_right (n:=2) (by decide) (show 7601+162300 ≤ 200000 by decide)))
  obtain ⟨u,v⟩ := extend fr x y
  obtain ⟨t,ft,c⟩ := reserve s n u (Nat.le_trans v
    (Nat.pow_le_pow_right (n:=2) (by decide) (show 7601+(7601+162300) ≤ 200000 by decide)))
  obtain ⟨i,j⟩ := extend ft u v
  refine ⟨q,r,t,fq,fr,ft,coprime_of_free fq.1 a,coprime_of_free fr.1 b,
    coprime_of_free ft.1 c,i,?_⟩
  have h := Nat.mul_le_mul_left (2^6) j
  rw [← Nat.pow_add] at h
  exact Nat.le_trans h (Nat.pow_le_pow_right (n:=2) (by decide)
    (show 6+(7601+(7601+(7601+162300))) ≤ 188000 by decide))

#print axioms size_product
#print axioms mem_divides
#print axioms reserve
#print axioms three
end PSR.Fresh
