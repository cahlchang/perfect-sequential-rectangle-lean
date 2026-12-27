import TerminalWord

namespace PSR.Fresh
open ScaleFingerprint

/-- Product of n consecutive integers beginning at a. -/
def ladder (a : Nat) : Nat → Nat
  | 0 => 1
  | n+1 => a*ladder (a+1) n

theorem last (a j : Nat) : ladder a (j+1) = ladder a j * (a+j) := by
  induction j generalizing a with
  | zero => simp [ladder]
  | succ j ih =>
    rw [ladder,ih,show a+1+j=a+(j+1) by omega,← Nat.mul_assoc]
    rfl

theorem pos {a : Nat} (ha : 0 < a) (j : Nat) : 0 < ladder a j := by
  induction j generalizing a with
  | zero => exact Nat.zero_lt_one
  | succ j ih => exact Nat.mul_pos ha (ih (a:=a+1) (by omega))

/-- Finite differences of X/a are integers. After clearing denominators,
the step takes the difference of the two adjacent quotients. -/
theorem difference {N X : Nat} (all : ∀ i, 0 < i → i ≤ N → i ∣ X)
    (j a : Nat) (ha : 0 < a) (bound : a+j ≤ N) :
    ladder a (j+1) ∣ X*ladder 1 j := by
  induction j generalizing a with
  | zero => simpa [ladder] using all a ha bound
  | succ j ih =>
    obtain ⟨b,h⟩ := ih a ha (by omega)
    obtain ⟨c,k⟩ := ih (a+1) (by omega) (by omega)
    have e : (X*ladder 1 j)*(a+j+1) = ladder a (j+2)*b := by
      rw [h,last a (j+1),show a+(j+1)=a+j+1 by omega]
      ac_rfl
    have f : (X*ladder 1 j)*a = ladder a (j+2)*c := by
      rw [k]
      change ladder (a+1) (j+1)*c*a = a*ladder (a+1) (j+1)*c
      ac_rfl
    refine ⟨b-c,?_⟩
    rw [Nat.mul_sub,← e,← f,← Nat.mul_sub,last 1 j,← Nat.mul_assoc,
      show a+j+1-a=1+j by omega]

theorem growth {j a b : Nat} (h : 2*b+j ≤ a+1) : 2^j * ladder b j ≤ ladder a j := by
  induction j generalizing a b with
  | zero => simp [ladder]
  | succ j ih =>
    rw [Nat.pow_succ,last b j,last a j]
    have hi := ih (a:=a) (b:=b) (by omega)
    have tail : 2*(b+j) ≤ a+j := by omega
    rw [show 2^j*2*(ladder b j*(b+j)) = (2^j*ladder b j)*(2*(b+j)) by ac_rfl]
    exact Nat.mul_le_mul hi tail

theorem multiple_lower {N X j : Nat} (hx : 0 < X) (fit : j+1+j ≤ N)
    (all : ∀ i, 0 < i → i ≤ N → i ∣ X) : 2^j ≤ X := by
  have dvd := difference all j (j+1) (by omega) fit
  have upper := Nat.le_of_dvd (Nat.mul_pos hx (pos Nat.zero_lt_one j)) dvd
  rw [last] at upper
  have lower := growth (a:=j+1) (b:=1) (j:=j) (by omega)
  have extra := Nat.le_mul_of_pos_right (ladder (j+1) j) (show 0 < j+1+j by omega)
  exact Nat.le_of_mul_le_mul_right (Nat.le_trans lower (Nat.le_trans extra upper))
    (pos Nat.zero_lt_one _)

theorem factor {n : Nat} (two : 2 ≤ n) : ∃ p, Prime p ∧ p ∣ n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases pr : Prime n
    · exact ⟨n,pr,Nat.dvd_refl _⟩
    have ex : ∃ d < n, 2 ≤ d ∧ d ∣ n := by
      apply Classical.byContradiction
      intro bad
      exact pr ⟨two,fun d h u t => bad ⟨d,h,u,t⟩⟩
    obtain ⟨d,lt,lo,dv⟩ := ex
    obtain ⟨p,h,v⟩ := ih d lt lo
    exact ⟨p,h,Nat.dvd_trans v dv⟩

theorem common {N X : Nat} (all : ∀ p, Prime p → p ≤ N → p ∣ X)
    (k i : Nat) (hi : 0 < i) (le : i ≤ N) (size : i ≤ 2^k) : i ∣ X^k := by
  induction k generalizing i with
  | zero =>
    rw [Nat.pow_zero] at size
    rw [show i=1 by omega]
    exact Nat.one_dvd _
  | succ k ih =>
    by_cases small : i = 1
    · subst i;exact Nat.one_dvd _
    obtain ⟨p,prime,dv⟩ := factor (n:=i) (by omega)
    have v := all p prime (Nat.le_trans (Nat.le_of_dvd hi dv) le)
    obtain ⟨r,rfl⟩ := dv
    have two := prime.1
    have a := Nat.mul_le_mul_right r two
    rw [Nat.pow_succ] at size
    have b := ih r (Nat.pos_of_mul_pos_left hi) (by omega) (by omega)
    rw [Nat.pow_succ,Nat.mul_comm (X^k)]
    exact Nat.mul_dvd_mul v b

/-- A coarse upper bound on the least new prime suffices. -/
theorem unused {X L k j : Nat} (hx : 0 < X) (small : X ≤ 2^L)
    (fit : j+1+j ≤ 2^k) (gap : L*k < j) : ∃ p, Prime p ∧ p ≤ 2^k ∧ ¬p ∣ X := by
  apply Classical.byContradiction
  intro bad
  have all (p : Nat) (prime : Prime p) (le : p ≤ 2^k) : p ∣ X :=
    Classical.byContradiction (fun h => bad ⟨p,prime,le,h⟩)
  have lower := multiple_lower (Nat.pow_pos (n:=k) hx) fit
    (fun i hi le => common all k i hi le le)
  have upper := Nat.pow_le_pow_left small k
  rw [← Nat.pow_mul] at upper
  have lt := Nat.pow_lt_pow_right (a:=2) (by decide) gap
  exact Nat.not_le_of_gt lt (Nat.le_trans lower upper)

#print axioms difference
#print axioms growth
#print axioms multiple_lower
#print axioms factor
#print axioms common
#print axioms unused
end PSR.Fresh
