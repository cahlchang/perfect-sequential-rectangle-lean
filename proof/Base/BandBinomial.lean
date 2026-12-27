import Std

namespace PSR.Band

def factorial : Nat → Nat
  | 0 => 1
  | n+1 => factorial n * (n+1)

theorem factorial_succ (n : Nat) : factorial (n+1) = factorial n*(n+1) := rfl

theorem factorial_pos (n : Nat) : 0 < factorial n := by
  induction n with
  | zero => decide
  | succ n ih => exact Nat.mul_pos ih (Nat.succ_pos _)

def choose : Nat → Nat → Nat
  | 0, _ => 1
  | _, 0 => 1
  | a+1, b+1 => choose a (b+1) + choose (a+1) b
termination_by a b => a+b

theorem choose_zero_right (a : Nat) : choose a 0 = 1 := by
  cases a <;> simp [choose]

theorem choose_pos (a b : Nat) : 0 < choose a b := by
  induction a generalizing b with
  | zero => simp [choose]
  | succ a ih =>
    induction b with
    | zero => simp [choose]
    | succ b jh =>
      rw [choose]
      have h := ih (b+1)
      omega

theorem choose_factorial (a b : Nat) :
    choose a b * (factorial a * factorial b) = factorial (a+b) := by
  induction a generalizing b with
  | zero => simp [choose, factorial]
  | succ a ih =>
    induction b with
    | zero => simp [choose, factorial]
    | succ b jh =>
      calc
        choose (a+1) (b+1) * (factorial (a+1) * factorial (b+1))
            = ((choose a (b+1) * (factorial a * factorial (b+1))) * (a+1)) +
              ((choose (a+1) b * (factorial (a+1) * factorial b)) * (b+1)) := by
                rw [choose, Nat.add_mul]
                congr 1
                · rw [factorial_succ a]
                  ac_rfl
                · rw [factorial_succ b]
                  ac_rfl
        _ = factorial ((a+b)+1) * (a+1) + factorial ((a+b)+1) * (b+1) := by
              rw [ih, jh, show a+(b+1)=a+b+1 by omega,
                show a+1+b=a+b+1 by omega]
        _ = factorial ((a+1)+(b+1)) := by
              rw [← Nat.mul_add, show a+1+(b+1)=(a+b+1)+1 by omega]
              rfl

theorem choose_bound (a b : Nat) (h : 0 < a+b) : choose a b ≤ 2^(a+b-1) := by
  induction a generalizing b with
  | zero => simp [choose, Nat.one_le_pow]
  | succ a ih =>
    induction b with
    | zero => simp [choose, Nat.one_le_pow]
    | succ b jh =>
      rw [choose, show a+1+(b+1)-1=a+b+1 by omega, Nat.pow_succ]
      have h₁ := ih (b+1) (by omega)
      have h₂ := jh (by omega)
      rw [show a+(b+1)-1=a+b by omega] at h₁
      rw [show a+1+b-1=a+b by omega] at h₂
      omega

theorem central_step (n : Nat) :
    (n+1) * choose (n+1) (n+1) = (4*n+2) * choose n n := by
  have f := choose_factorial (n+1) (n+1)
  have e := choose_factorial n n
  rw [show n+1+(n+1)=(n+n+1)+1 by omega, factorial_succ (n+n+1),
    factorial_succ (n+n), ← e, factorial_succ n] at f
  have cancel : 0 < factorial n * factorial n * (n+1) :=
    Nat.mul_pos (Nat.mul_pos (factorial_pos n) (factorial_pos n)) (Nat.succ_pos _)
  apply Nat.eq_of_mul_eq_mul_right cancel
  calc
    ((n+1) * choose (n+1) (n+1)) * (factorial n * factorial n * (n+1))
      = choose (n+1) (n+1) * ((factorial n * (n+1)) * (factorial n * (n+1))) := by ac_rfl
    _ = ((choose n n * (factorial n * factorial n)) * (n+n+1)) * (n+n+1+1) := by
          simpa only [factorial_succ n] using f
    _ = (4*n+2) * choose n n * (factorial n * factorial n * (n+1)) := by
          rw [show n+n+1+1=2*(n+1) by omega,
            show 4*n+2=(n+n+1)*2 by omega]
          ac_rfl

theorem central_grows {n : Nat} (hn : 3 ≤ n) :
    7 * choose n n ≤ 2 * choose (n+1) (n+1) := by
  have step := central_step n
  apply Nat.le_of_mul_le_mul_left _ (Nat.succ_pos n)
  calc
    (n+1) * (7*choose n n) = (7*(n+1))*choose n n := by ac_rfl
    _ ≤ (2*(4*n+2))*choose n n := Nat.mul_le_mul_right _ (by omega)
    _ = (n+1)*(2*choose (n+1) (n+1)) := by
      rw [Nat.mul_assoc, ← step]
      ac_rfl

theorem central_four {n : Nat} (hn : 3 ≤ n) :
    128 * choose n n ≤ choose (n+4) (n+4) := by
  have h₀ := central_grows hn
  have h₁ := central_grows (n:=n+1) (by omega)
  have h₂ := central_grows (n:=n+2) (by omega)
  have h₃ := central_grows (n:=n+3) (by omega)
  rw [show n+1+1=n+2 by omega] at h₁
  rw [show n+2+1=n+3 by omega] at h₂
  rw [show n+3+1=n+4 by omega] at h₃
  omega

theorem central_lower (q : Nat) : 2^(7*q) ≤ choose (4*q+3) (4*q+3) := by
  induction q with
  | zero => exact choose_pos 3 3
  | succ q ih =>
    rw [show 7*(q+1)=7*q+7 by omega, Nat.pow_add,
      show 4*(q+1)+3=(4*q+3)+4 by omega, Nat.mul_comm]
    exact Nat.le_trans (Nat.mul_le_mul_left 128 ih) (central_four (by omega))

theorem central_dyadic {e : Nat} (h : 2 ≤ e) :
    2^(7*(2^(e-2)-1)) ≤ choose (2^e) (2^e) := by
  let q := 2^(e-2)-1
  have eq : 4*q+4=2^e := by
    have hpos : 0 < 2^(e-2) := Nat.pow_pos (by decide)
    have he : 2^e = 4*2^(e-2) := by
      rw [← Nat.pow_add (m:=2) (n:=e-2) (a:=2)]
      congr 1
      omega
    omega
  rw [← eq]
  have step := central_grows (n:=4*q+3) (by omega)
  have cmp : 4*q+3+1=4*q+4 := by omega
  rw [cmp] at step
  exact Nat.le_trans (central_lower q) (by omega)

end PSR.Band
