import Prize

/- Exact type demanded of the frozen theorem. The replay additionally checks
   the two closed types for structural identity in the kernel environment. -/
namespace PSR
open Example ScaleGrid RealCut
set_option exponentiation.threshold 2000000

theorem auditSignature :
    ∃ m n W H : Nat,
      m = 2^1000000 ∧ n = 3*m*m ∧ W = m*(n+1) ∧ 2*H = m*(2*n+1) ∧
      2 ≤ n ∧ 0 < H ∧ H < W ∧ 6*(W*H) = n*(n+1)*(2*n+1) ∧
    ∃ x y : Nat → Int,
      Placed.EffectiveTrace (fun k => (x k,y k)) ∧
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
              endpoint (y j) < v ∧ v < endpoint (y j + j)))) :=
  rectangle_with_effective_transfers

end PSR

set_option pp.proofs false
#check @PSR.rectangle_with_effective_transfers
#check @Independent.prize
#print axioms PSR.rectangle_with_effective_transfers
#print axioms Independent.prize
#print axioms PSR.auditSignature
