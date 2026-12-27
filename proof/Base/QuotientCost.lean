import QuotientSlots

namespace PSR.Charges
open Example Euclidean EndRows
set_option maxHeartbeats 1300000

abbrev Ticket := Nat × Nat × Bool × Nat

def Valid (y J x : Nat) (e : Ticket) : Prop :=
  0 < e.1 ∧ e.1 ≤ y ∧ 0 < e.2.1 ∧ e.2.1 ≤ J ∧
  e.2.2.2 < y/(e.1*e.2.1) ∧
  ∃ b, 0 < b ∧ Align y e.1 x b e.2.2.1 ∧ e.2.2.2 = index y e.1 x b

theorem only_one {y J x u : Nat} {e : Ticket} (hx : x < y) (hu : u < y)
    (a : Valid y J x e) (b : Valid y J u e) : x = u := by
  obtain ⟨_,_,_,_,_,_,p,h,r⟩ := a
  obtain ⟨_,_,_,_,_,c,q,k,s⟩ := b
  exact slots_unique h k hx hu p q (r.symm.trans s)

def tickets (y J x t b q : Nat) (up : Bool) : List Ticket :=
  (List.range' 1 (min J q)).map (fun j => (t,j,up,index y t x b))

theorem valid_batch {y J x t a b : Nat} {up : Bool}
    (pt : 0 < t) (pb : 0 < b) (lt : x < y) (bound : t*a ≤ y)
    (eq : Align y t x b up) {e : Ticket} (he : e ∈ tickets y J x t b (a/b) up) :
    Valid y J x e ∧ e.1=t ∧ e.2.2.1=up := by
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp he
  obtain ⟨u,h,rfl⟩ := List.mem_range'.mp hj
  let j := 1+1*u
  have pj : 0 < j := by unfold j;omega
  have low : j ≤ a/b := by unfold j;omega
  have tj := Nat.mul_pos pt pj
  have ab := (Nat.le_div_iff_mul_le pb).mp low
  have top : b ≤ y/(t*j) := by
    apply (Nat.le_div_iff_mul_le tj).mpr
    rw [show b*(t*j)=t*(j*b) by ac_rfl]
    exact Nat.le_trans (Nat.mul_le_mul_left _ ab) bound
  have le : t ≤ y := Nat.le_trans (Nat.le_mul_of_pos_right _ pj)
    (Nat.le_trans (Nat.le_mul_of_pos_left _ pb) ((Nat.le_div_iff_mul_le tj).mp top))
  exact ⟨⟨pt,le,pj,by change j ≤ J;unfold j;omega,
    Nat.lt_of_lt_of_le (slot_bounds eq lt pb).2 top,b,pb,eq,rfl⟩,rfl,rfl⟩

/-- Every unit up to J of every quotient gets its own ticket. Equal t is
possible only at the initial step and the sign then changes. -/
theorem charge (y J x : Nat) (lt : x < y) (b a t z : Nat) (up : Bool)
    (le : b ≤ a) (pt : 0 < t) (eq : y = t*a+z*b)
    (u : Align y t x b up) (v : Align y z x a (!up)) :
    ∃ es : List Ticket, es.Nodup ∧ min J (run a b).length ≤ es.length ∧
      ∀ e ∈ es, Valid y J x e ∧ t ≤ e.1 ∧ (t=e.1 → 0 < z → e.2.2.1=up) := by
  induction b using Nat.strongRecOn generalizing a t z up with
  | ind b ih =>
    by_cases zero : b=0
    · subst b
      exact ⟨[],List.nodup_nil,by rw [run];simp,by simp⟩
    have pb := Nat.pos_of_ne_zero zero
    have next := Nat.mod_lt a pb
    have rec_eq := (Nat.mod_add_div a b).symm
    have pq : 1 ≤ a/b := (Nat.le_div_iff_mul_le pb).mpr (by simpa using le)
    have step := Nat.le_mul_of_pos_right t pq
    have pos : 0 < t*(a/b)+z := by omega
    have ee : y = (t*(a/b)+z)*b+t*(a%b) := by
      calc
        _ = t*((a%b)+b*(a/b))+z*b := by rw [Nat.mod_add_div];exact eq
        _ = _ := by rw [Nat.mul_add,Nat.add_mul];ac_rfl
    have cur := forward u v rec_eq
    obtain ⟨xs,nd,len,valid⟩ := ih (a%b) next b (t*(a/b)+z) t (!up)
      (Nat.le_of_lt next) pos ee cur (by rwa [Bool.not_not])
    let ys := tickets y J x t b (a/b) up
    have good : ∀ e ∈ ys, Valid y J x e ∧ e.1=t ∧ e.2.2.1=up :=
      fun _ h => valid_batch pt pb lt (by omega) u h
    refine ⟨ys++xs,?_,?_,?_⟩
    · rw [List.nodup_append]
      refine ⟨?_,nd,?_⟩
      · exact injective_map _ (range_unique ..) (fun i j h => congrArg (fun e : Ticket => e.2.1) h)
      · rintro s hs _ hx rfl
        obtain ⟨_,e,f⟩ := good _ hs
        obtain ⟨_,lower,sign⟩ := valid _ hx
        have opposite := sign (by omega) pt
        rw [f] at opposite
        cases up <;> contradiction
    · rw [run,dite_eq_right zero,List.length_append,List.length_replicate,List.length_append]
      have size : ys.length = min J (a/b) := by simp [ys,tickets]
      omega
    · intro e he
      rcases List.mem_append.mp he with left|right
      · obtain ⟨p,k,u⟩ := good e left
        exact ⟨p,by omega,fun _ _ => u⟩
      · obtain ⟨p,k,_⟩ := valid e right
        exact ⟨p,by omega,by intro _ _;omega⟩

theorem billed {x y : Nat} (lt : x < y) (J : Nat) :
    ∃ es : List Ticket, es.Nodup ∧ min J (run y x).length ≤ es.length ∧
      ∀ e ∈ es, Valid y J x e := by
  obtain ⟨es,nd,len,ok⟩ := charge y J x lt x y 1 0 true (Nat.le_of_lt lt)
    Nat.zero_lt_one (by simp) ⟨0,by simp⟩ ⟨1,by simp⟩
  exact ⟨es,nd,len,fun e he => (ok e he).1⟩

#print axioms only_one
#print axioms valid_batch
#print axioms charge
#print axioms billed
end PSR.Charges
