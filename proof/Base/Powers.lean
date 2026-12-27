import TopFlow

namespace PSR

abbrev E := powTwo

theorem e_eq (a : Nat) : E a = 2^a := powTwo_eq a
theorem emul (a b : Nat) : E a * E b = E (a+b) := by rw [e_eq,e_eq,e_eq,Nat.pow_add]
theorem epow (a b : Nat) : E a ^ b = E (a*b) := by rw [e_eq,e_eq,Nat.pow_mul]
theorem epos (a : Nat) : 0 < E a := by rw [e_eq];exact Nat.two_pow_pos _
theorem eone (a : Nat) : 1 ≤ E a := epos _
theorem ele {a b : Nat} (h : a ≤ b) : E a ≤ E b := by
  rw [e_eq,e_eq];exact Nat.pow_le_pow_right (by decide) h
theorem elt {a b : Nat} (h : a < b) : E a < E b := by
  rw [e_eq,e_eq];exact Nat.pow_lt_pow_right (by decide) h
theorem twiceE (a : Nat) : 2 * E a = E (a+1) := by
  rw [e_eq,e_eq,Nat.pow_succ,Nat.mul_comm]
theorem etwice (a : Nat) : E a * 2 = E (a+1) := by rw [Nat.mul_comm,twiceE]
theorem eadd (a : Nat) : E a + E a = E (a+1) := by rw [← Nat.two_mul,twiceE]

theorem eplus {x y a : Nat} (hx : x ≤ E a) (hy : y ≤ E a) : x+y ≤ E (a+1) := by
  rw [← eadd];exact Nat.add_le_add hx hy

theorem emono {x y a b : Nat} (hx : x ≤ E a) (hy : y ≤ E b) : x*y ≤ E (a+b) :=
  Nat.le_trans (Nat.mul_le_mul hx hy) (Nat.le_of_eq (emul ..))
theorem ebelow {x y a b : Nat} (hx : E a ≤ x) (hy : E b ≤ y) : E (a+b) ≤ x*y :=
  Nat.le_trans (Nat.le_of_eq (emul ..).symm) (Nat.mul_le_mul hx hy)
theorem esq {x a : Nat} (hx : x ≤ E a) : x^2 ≤ E (a+a) := by
  rw [Nat.pow_two];exact emono hx hx
theorem esqLo {x a : Nat} (hx : E a ≤ x) : E (a+a) ≤ x^2 := by
  rw [Nat.pow_two];exact ebelow hx hx

theorem eprod {xs : List Nat} {a : Nat} (h : ∀ x ∈ xs, x ≤ E a) :
    xs.prod ≤ E (a*xs.length) := by
  induction xs with
  | nil => exact eone _
  | cons x xs ih =>
    rw [List.prod_cons,List.length_cons,Nat.mul_succ,Nat.mul_comm x]
    exact emono (ih (fun y hy => h _ (.tail _ hy))) (h x List.mem_cons_self)

theorem eprodLo {xs : List Nat} {a : Nat} (h : ∀ x ∈ xs, E a ≤ x) :
    E (a*xs.length) ≤ xs.prod := by
  induction xs with
  | nil => simp [e_eq]
  | cons x xs ih =>
    rw [List.prod_cons,List.length_cons,Nat.mul_succ,Nat.mul_comm x]
    exact ebelow (ih (fun y hy => h _ (.tail _ hy))) (h x List.mem_cons_self)

theorem length_lower {i : Nat} (hi : 188000 ≤ i) : E 188017 ≤ L i := by
  unfold L
  rw [← e_eq]
  exact ebelow (a:=17) (by rw [e_eq];omega) (ele hi)

theorem length_upper {i : Nat} (hi : i ≤ 395000) : L i ≤ E 395019 := by
  unfold L
  rw [← e_eq]
  exact emono (a:=19) (by rw [e_eq];omega) (ele hi)

theorem length_le {i j : Nat} (h : i ≤ j) : L i ≤ L j :=
  Nat.mul_le_mul h (Nat.pow_le_pow_right (by decide) h)

#print axioms emul
#print axioms length_lower
end PSR
