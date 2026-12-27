import TableSupply

namespace PSR.Fixed
open ScaleFingerprint Routes Euclidean Fresh

set_option maxRecDepth 4096
set_option maxHeartbeats 1600000

/-- A single screen for all nontrivial factors below 900. No assumption on
how it was obtained is needed. -/
def screen : Nat := 39169714497218269431095130947561967435960269058312086297124216378468556401875673289422977602743393018989252206069946262429068548750377847406362785661230847712883579282943383335594105218408472162260618301649599660338380871739304422828302182366939708610198584427426892521757483148943645233594796791296895074253280745956118906986594589785240514227036841641736224221103083496110

theorem screen_spec : ∀ d < 900, 2 ≤ d → ¬ Nat.Coprime d screen := by
  have h : (List.range 900).all (fun d => decide (d < 2 ∨ Nat.gcd d screen ≠ 1)) = true := by
    decide +kernel
  intro d hd lo
  have z := List.all_eq_true.mp h d (List.mem_range.mpr hd)
  exact (of_decide_eq_true z).resolve_left (by omega)

def eligible (p : Nat) : Bool := (524288 < p && p < 786433 && Nat.gcd p screen == 1)

theorem eligible_ok {p : Nat} (h : eligible p = true) : Routes.Large p ∧ p < 2^20 := by
  simp only [eligible,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at h
  obtain ⟨⟨lo,hi⟩,eq⟩ := h
  have pass (m : Nat) (lo' : 2 ≤ m) (d : m ∣ p) : 900 ≤ m := by
    apply Nat.le_of_not_lt
    intro lt
    exact screen_spec m lt lo' (reduce_coprime (q:=screen) (Nat.Coprime.symm eq) d).symm
  refine ⟨⟨⟨by omega,?_⟩,lo⟩,by omega⟩
  intro m lt lower dv
  have ge := pass _ lower dv
  obtain ⟨k,e⟩ := dv
  have ge' : 2 ≤ k := by
    rcases Nat.eq_zero_or_pos k with z|nz
    · rw [z,Nat.mul_zero] at e;omega
    by_cases u : k=1
    · rw [u,Nat.mul_one] at e;omega
    omega
  have v := pass k ge' ⟨m,e.trans (Nat.mul_comm _ _)⟩
  have := Nat.mul_le_mul ge v
  omega

/-- Exhausted fuel rejects a cut. The geometrical cut itself is always
checked against the unbounded Euclidean recursion. -/
def quotients : Nat → Nat → Nat → Nat
  | 0, _, _ => 100
  | k+1, a, b => if b == 0 then 0 else a / b + quotients k b (a%b)

theorem quotients_ok (k a b : Nat) (h : quotients k a b < 100) :
    (run a b).length = quotients k a b := by
  induction k generalizing a b with
  | zero => simp [quotients] at h
  | succ k ih =>
    rw [quotients] at h ⊢
    by_cases z : b=0
    · subst b;rw [run];simp
    · have f : (b == 0) = false := by simp [z]
      simp only [f,Bool.false_eq_true,ite_false] at h ⊢
      have small := Nat.lt_of_le_of_lt (Nat.le_add_left (quotients k b (a%b)) (a/b)) h
      rw [run,dite_eq_right z,List.length_append,List.length_replicate,ih b (a%b) small]

abbrev Pair := Nat × Nat
def ordinaryOK (z : Pair) :=
  let p := z.1
  let a := z.2
  let b := p-a
  eligible p && 0 < a && a < b && b < 524288 && quotients 36 b a ≤ 44

structure ValidCut (p a : Nat) : Prop where
  large : Routes.Large p
  upper : p < 2^20
  positive : 0 < a
  ordered : a < p-a
  size : p-a < 524288
  cost : (children a (p-a)).length ≤ 90

theorem ordinary_verified {z : Pair} (h : ordinaryOK z = true) : ValidCut z.1 z.2 := by
  rcases z with ⟨p,a⟩
  simp only [ordinaryOK,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨test,pos⟩,lt⟩,sz⟩,bound⟩ := h
  obtain ⟨x,y⟩ := eligible_ok test
  refine ⟨x,y,pos,lt,sz,?_⟩
  change (children a (p-a)).length ≤ 90
  simp only [children,List.length_cons,List.length_append]
  rw [quotients_ok 36 _ _ (by omega)]
  omega

theorem ValidCut.ordinary {p a : Nat} (valid : ValidCut p a) : Ordinary p :=
  ⟨a,p-a,by have := valid.ordered;omega,valid.positive,valid.ordered,valid.size,valid.cost⟩

theorem reject : eligible 632103 = false ∧ ordinaryOK (527789,0) = false ∧
    ordinaryOK (527789,400000) = false ∧ ordinaryOK (527789,100000) = false ∧
    ordinaryOK (527789,201597) = true := by decide +kernel

#print axioms screen_spec
#print axioms eligible_ok
#print axioms quotients_ok
#print axioms ordinary_verified
#print axioms reject
end PSR.Fixed
