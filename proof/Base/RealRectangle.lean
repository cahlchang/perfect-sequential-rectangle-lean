import Continuum
import FullTrace

namespace PSR
open Example ScaleGrid RealCut
set_option exponentiation.threshold 2000000

private theorem double_height (j : Nat) :
    2 * height (2^(j+1)) = 2^(j+1) * (2*count (2^(j+1)) + 1) := by
  unfold height
  apply Nat.mul_div_cancel'
  have e : 2 ∣ 2^(j+1) := by
    rw [Nat.pow_succ]
    exact Nat.dvd_mul_left _ _
  exact Nat.dvd_trans e (Nat.dvd_mul_right _ _)

/-- A self-contained statement using real points represented by Dedekind
cuts. Every endpoint is constructed by embedding an integer into this line. -/
theorem rectangle_on_reals :
    ∃ m n W H : Nat,
      m = 2^1000000 ∧ n = 3*m*m ∧ W = m*(n+1) ∧ 2*H = m*(2*n+1) ∧
      2 ≤ n ∧ 0 < H ∧ H < W ∧ 6*(W*H) = n*(n+1)*(2*n+1) ∧
    ∃ x y : Nat → Int,
      Placed.ExchangeTrace (fun k => (x k,y k)) ∧
      (∀ k, 1 ≤ k ∧ k ≤ n →
        0 ≤ x k ∧ x k + (k:Int) ≤ W ∧ 0 ≤ y k ∧ y k + (k:Int) ≤ H) ∧
      (∀ i j, (1 ≤ i ∧ i ≤ n) → (1 ≤ j ∧ j ≤ n) → i ≠ j →
        x i + (i:Int) ≤ x j ∨ x j + (j:Int) ≤ x i ∨
        y i + (i:Int) ≤ y j ∨ y j + (j:Int) ≤ y i) ∧
      ∀ u v : RealCut,
        ((endpoint 0 ≤ u ∧ u ≤ endpoint W ∧ endpoint 0 ≤ v ∧ v ≤ endpoint H) ↔
          ∃ k, (1 ≤ k ∧ k ≤ n) ∧
            endpoint (x k) ≤ u ∧ u ≤ endpoint (x k + k) ∧
            endpoint (y k) ≤ v ∧ v ≤ endpoint (y k + k)) ∧
        (∀ i j, (1 ≤ i ∧ i ≤ n) → (1 ≤ j ∧ j ≤ n) → i ≠ j →
          ¬ ((endpoint (x i) < u ∧ u < endpoint (x i + i) ∧
              endpoint (y i) < v ∧ v < endpoint (y i + i)) ∧
             (endpoint (x j) < u ∧ u < endpoint (x j + j) ∧
              endpoint (y j) < v ∧ v < endpoint (y j + j)))) := by
  obtain ⟨many,hp,nonsquare,area,p,trace,inside,_,all⟩ := perfect_sequential_rectangle_with_exchange
  exact ⟨multiplier,n,w,h,rfl,rfl,rfl,double_height 999999,many,hp,nonsquare,
    (congrArg (fun a => 6*a) area).trans (six_mul_squareSum _),
    fun i => (p i).1,fun i => (p i).2,trace,inside.1,inside.2,all RealCut axis⟩

#print axioms rectangle_on_reals
#check rectangle_on_reals
end PSR
