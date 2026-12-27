import RouteTrees

namespace PSR.Charges
def span (a n : Nat) (f : Nat → Nat) := ((List.range' (a+1) n).map f).sum
def cost (n : Nat) (f : Nat → Nat) := span 0 n f

theorem concat (a n m : Nat) (f : Nat → Nat) :
    span a (n+m) f = span a n f + span (a+n) m f := by
  unfold span
  rw [← List.range'_append_1,List.map_append,List.sum_append,
    show a+1+n=a+n+1 by omega]

theorem linear (a n c : Nat) (f : Nat → Nat) :
    span a n (fun t => c*f t) = c*span a n f := by
  induction n with
  | zero => simp [span]
  | succ n ih =>
    rw [concat,concat a n 1 f,ih,Nat.mul_add]
    simp [span,List.range']

theorem mono {n m : Nat} (h : n ≤ m) (f : Nat → Nat) : cost n f ≤ cost m f := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le h
  unfold cost
  rw [concat]
  exact Nat.le_add_right _ _

theorem block {B : Nat} {f : Nat → Nat} (h : ∀ t, t*f t ≤ B)
    {D : Nat} (pos : 0 < D) (j : Nat) :
    j * span (j*D) D f ≤ B := by
  have aux (n : Nat) : j*D * span (j*D) n f ≤ n*B := by
    induction n with
    | zero => simp [span]
    | succ n ih =>
      rw [concat,Nat.mul_add,Nat.succ_mul]
      apply Nat.add_le_add ih
      have le : j*D ≤ j*D+n+1 := by omega
      have ht := Nat.le_trans (Nat.mul_le_mul_right (f (j*D+n+1)) le) (h _)
      simpa [span,List.range'] using ht
  apply Nat.le_of_mul_le_mul_left _ pos
  rw [← Nat.mul_assoc,Nat.mul_comm D j]
  exact aux D

theorem quarter_bound {B : Nat} {f : Nat → Nat} (h : ∀ t, t*f t ≤ B)
    {D : Nat} (pos : 0 < D) : 5 * span (4*D) (4*D) f ≤ 4*B := by
  have a := block h pos 4
  have b := block h pos 5
  have c := block h pos 6
  have d := block h pos 7
  have e := concat (4*D) D (D+(D+D)) f
  rw [show D+(D+(D+D)) = 4*D by omega] at e
  rw [e,show 4*D+D=5*D by omega,concat (5*D),show 5*D+D=6*D by omega,
    concat (6*D),show 6*D+D=7*D by omega]
  omega

/-- Four equal blocks per doubling. This requires no real logarithm. -/
theorem dyadic {B : Nat} {f : Nat → Nat} (h : ∀ t, t*f t ≤ B) (k : Nat) :
    5 * cost (2^(k+2)) f ≤ (4*(k+2)+5)*B := by
  induction k with
  | zero =>
    have h1 := h 1
    have h2 := h 2
    have h3 := h 3
    have h4 := h 4
    change 5*(f 1+(f 2+(f 3+(f 4+0)))) ≤ 13*B
    omega
  | succ k ih =>
    have pos : 0 < 2^k := Nat.pow_pos (by decide)
    have b := quarter_bound h pos
    rw [show 4*2^k = 2^(k+2) by rw [Nat.pow_add,Nat.mul_comm]] at b
    unfold cost at *
    rw [show 2^(k+1+2) = 2^(k+2)+2^(k+2) by rw [Nat.pow_succ];omega,concat,Nat.zero_add]
    rw [show 4*(k+1+2)+5 = (4*(k+2)+5)+4 by omega,Nat.add_mul]
    omega

theorem estimate {B : Nat} {f : Nat → Nat} (h : ∀ t, t*f t ≤ B)
    {k n : Nat} (two : 2 ≤ k) (le : n ≤ 2^k) :
    5 * cost n f ≤ (4*k+5)*B := by
  have z := dyadic h (k-2)
  rw [Nat.sub_add_cancel two] at z
  exact Nat.le_trans (Nat.mul_le_mul_left 5 (mono le f)) z

def buckets (y J : Nat) := cost y (fun t => cost J (fun j => y / (t*j)))

theorem double_bound {y k l J : Nat} (hy : y ≤ 2^k) (hk : 2 ≤ k)
    (hj : J ≤ 2^l) (hl : 2 ≤ l) :
    25 * buckets y J ≤ (4*k+5)*((4*l+5)*y) := by
  let f := fun t : Nat => cost J (fun j => y / (t*j))
  have inner (t : Nat) : t*(5*f t) ≤ (4*l+5)*y := by
    have h (j : Nat) : j*(t*(y/(t*j))) ≤ y := by
      rw [Nat.mul_left_comm,← Nat.mul_assoc]
      exact Nat.mul_div_le _ _
    have a := estimate h hl hj
    unfold cost at a
    rw [linear] at a
    rw [Nat.mul_left_comm]
    exact a
  have outer := estimate inner hk hy
  unfold cost at outer
  rw [linear,← Nat.mul_assoc] at outer
  exact outer

#print axioms quarter_bound
#print axioms dyadic
#print axioms double_bound
end PSR.Charges
