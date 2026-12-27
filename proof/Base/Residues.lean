import Cuts

namespace PSR.Residues

theorem near_average (y m p q : Nat) (co : Nat.Coprime p q)
    (pos : 0 < p*q) (room : p*q ≤ m) :
    ∃ x : Nat, x ≤ m ∧ m < x+p*q ∧ q ∣ x ∧ (p : Int) ∣ (y : Int)-x := by
  let M := p*q
  let u := (Nat.extendedGcd p q).coeffA
  let v := (Nat.extendedGcd p q).coeffB
  let res := (q : Int)*v*y
  have cop := Nat.extendedGcd_bezout p q
  rw [show Nat.gcd p q = 1 from co] at cop
  have common : (y : Int) = p*(u*y) + res := by
    calc
      _ = (1 : Nat)*(y : Int) := by simp
      _ = _ := by rw [cop,Int.add_mul,Int.mul_assoc (p : Int)]
  let a : Int := m - res
  let rem := a % (M : Int)
  have hm : 0 < (M : Int) := by exact_mod_cast pos
  have lr : 0 ≤ rem := Int.emod_nonneg _ (by omega)
  have ur : rem < (M : Int) := Int.emod_lt_of_pos _ hm
  let x := ((m : Int)-rem).toNat
  have max : M ≤ m := room
  have eq : (x : Int) = (m : Int)-rem := Int.toNat_of_nonneg (by omega)
  have d : (M : Int) ∣ (x : Int) - res := by
    have ee : (x : Int) - res = a-rem := by unfold a; omega
    rw [ee]
    exact Int.dvd_self_sub_emod
  have byQ : (q : Int) ∣ (x : Int) := by
    have qr : (q : Int) ∣ res := ⟨v*y, Int.mul_assoc ..⟩
    have dq : (q : Int) ∣ (M : Int) := by exact_mod_cast (Nat.dvd_mul_left q p)
    simpa using Int.dvd_add (Int.dvd_trans dq d) qr
  have byP : (p : Int) ∣ (y : Int)-x := by
    have dp : (p : Int) ∣ (M : Int) := by exact_mod_cast (Nat.dvd_mul_right p q)
    have pr : (p : Int) ∣ (y : Int)-res := ⟨u*y,by omega⟩
    have e : (y : Int)-x = (y-res)-(x-res) := by omega
    rw [e]
    exact Int.dvd_sub pr (Int.dvd_trans dp d)
  refine ⟨x,by omega,?_,?_,byP⟩
  · change m < x+M;omega
  · exact_mod_cast byQ

/-- The whole product is a common period. These fields state only the
factorization of that period and coprimality, not solvability of a cut. -/
def Period (ps : List Nat) (M : Nat) :=
  ∀ p ∈ ps, ∃ q, M = p*q ∧ Nat.Coprime p q ∧ ∀ r ∈ ps, r ≠ p → r ∣ q

def Suitable (x : Nat → Nat) (ps : List Nat) (y m M : Nat) :=
  ∀ p ∈ ps, x p ≤ m ∧ m < x p+M ∧ (p : Int) ∣ (y : Int)-x p ∧
    ∀ r ∈ ps, r ≠ p → r ∣ x p

theorem pick {ps : List Nat} {M m : Nat} (period : Period ps M)
    (pos : 0 < M) (room : M ≤ m) (y : Nat) :
    ∃ x, Suitable x ps y m M := by
  have each (p : Nat) : ∃ v, p ∈ ps → v ≤ m ∧ m < v+M ∧
      (p : Int) ∣ (y : Int)-v ∧ ∀ r ∈ ps, r ≠ p → r ∣ v := by
    by_cases mem : p ∈ ps
    · obtain ⟨q,eq,co,other⟩ := period p mem
      subst M
      obtain ⟨v,a,b,c,d⟩ := near_average y m p q co pos room
      exact ⟨v,fun _ => ⟨a,b,d,fun r hr ne => Nat.dvd_trans (other _ hr ne) c⟩⟩
    · exact ⟨0,fun h => (mem h).elim⟩
  exact ⟨fun p => Classical.choose (each p),fun p => Classical.choose_spec (each p)⟩

theorem bounds {ps : List Nat} {x : Nat → Nat} {m M : Nat}
    (ok : ∀ p ∈ ps, x p ≤ m ∧ m < x p+M) :
    (ps.map x).sum ≤ ps.length*m ∧ ps.length*m ≤ (ps.map x).sum + ps.length*(M-1) := by
  induction ps with
  | nil => simp
  | cons p ps ih =>
    have a := ok p List.mem_cons_self
    have b := ih (fun r hr => ok _ (List.mem_cons_of_mem _ hr))
    rw [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul,Nat.succ_mul]
    omega

theorem divisible_sum {x : Nat → Nat} {ps : List Nat} {p : Nat} (h : ∀ r ∈ ps, p ∣ x r) :
    p ∣ (ps.map x).sum := by
  induction ps with
  | nil => simp
  | cons b bs ih =>
    rw [List.map_cons,List.sum_cons]
    exact Nat.dvd_add (h _ List.mem_cons_self) (ih (fun r hr => h _ (List.mem_cons_of_mem _ hr)))

theorem last_part {ps : List Nat} {x : Nat → Nat} {y : Nat} (nd : ps.Nodup)
    (self : ∀ p ∈ ps, (p : Int) ∣ (y : Int)-x p)
    (other : ∀ p ∈ ps, ∀ r ∈ ps, r ≠ p → r ∣ x p) (p : Nat) (hp : p ∈ ps)
    (enough : (ps.map x).sum ≤ y) : p ∣ y-(ps.map x).sum := by
  have all : p ∣ ((ps.erase p).map x).sum := divisible_sum (by
    intro r hr
    obtain ⟨ne,mem⟩ := nd.mem_erase_iff.mp hr
    exact other _ mem _ hp (Ne.symm ne))
  have total : (ps.map x).sum = x p + ((ps.erase p).map x).sum := by
    have perm := (List.perm_cons_erase hp).map x
    have aux {a b : List Nat} (q : a.Perm b) : a.sum = b.sum := by
      induction q with
      | nil => rfl
      | cons _ _ ih => rw [List.sum_cons,List.sum_cons,ih]
      | swap => simp only [List.sum_cons];omega
      | trans _ _ h g => exact h.trans g
    exact aux perm
  have div : (p : Int) ∣ (((ps.erase p).map x).sum : Int) := by exact_mod_cast all
  have cast : (p : Int) ∣ ((y-(ps.map x).sum : Nat) : Int) := by
    have e : ((y-(ps.map x).sum : Nat) : Int) =
      ((y : Int)-x p) - ((ps.erase p).map x).sum := by omega
    rw [e]
    exact Int.dvd_sub (self p hp) div
  exact_mod_cast cast

#print axioms near_average
#print axioms last_part
end PSR.Residues
