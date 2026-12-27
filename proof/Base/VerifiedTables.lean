import WholeA
import WholeB
import WholeC

namespace PSR.Fixed
open Data Example
set_option maxRecDepth 16000
set_option maxHeartbeats 6000000
set_option exponentiation.threshold 200000

theorem coprime : Nat.Coprime amountA amountB ∧ Nat.Coprime amountA amountC ∧
    Nat.Coprime amountB amountC := by
  unfold Nat.Coprime
  decide +kernel

theorem productOK : 0 < amountA*amountB*amountC ∧ amountA*amountB*amountC ≤ 2^162300 := by
  obtain ⟨a,ha⟩ := amountA_bound
  obtain ⟨b,hb⟩ := amountB_bound
  obtain ⟨c,hc⟩ := amountC_bound
  refine ⟨Nat.mul_pos (Nat.mul_pos a b) c,?_⟩
  have h := Nat.mul_le_mul (Nat.mul_le_mul ha hb) hc
  rw [← Nat.pow_add,← Nat.pow_add] at h
  exact h

def stock : Fresh.FixedTables where
  A := amountA
  B := amountB
  C := amountC
  P := pools rows
  marks := symbols
  ab := coprime.1
  ac := coprime.2.1
  bc := coprime.2.2
  pos := productOK.1
  size := productOK.2
  first := tablesA
  second := tablesB
  third := tablesC

theorem interior : InternalTask := Fresh.inside stock

theorem assemble (shelves : ShelfData) : FullRectangle n w h :=
  Fresh.rectangle_of_fixed_tables stock shelves

#print axioms coprime
#print axioms productOK
#print axioms stock
#print axioms interior
#print axioms assemble
#check interior
#check assemble
end PSR.Fixed
