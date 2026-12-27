import PrimeSteps

namespace PSR.Routes
open EndRows Markers Words ScaleFingerprint Identity

variable {a b D d r : Nat} {js : List Job}

theorem enlarge_end (test : Test a b D js) (pos : 0 < d) (dvd : r*D ∣ d) :
    Test a b d js ∧ ∀ j ∈ js, r ∣ d / width j := by
  have factors (j : Job) (hj : j ∈ js) : ∃ k, d = width j * (r*k) := by
    obtain ⟨u,hu⟩ := (unpack (List.all_eq_true.mp test.valid _ hj)).2.2.1
    obtain ⟨v,hv⟩ := dvd
    exact ⟨u*v,by rw [hv,hu];ac_rfl⟩
  refine ⟨⟨test.prime,test.big,pos,test.raw,test.bound,List.all_eq_true.mpr ?_,test.clean⟩,?_⟩
  · intro j hj
    obtain ⟨p,q,_,no⟩ := unpack (List.all_eq_true.mp test.valid _ hj)
    obtain ⟨k,e⟩ := factors j hj
    exact decide_eq_true ⟨p,q,⟨r*k,e⟩,no⟩
  · intro j hj
    obtain ⟨k,e⟩ := factors j hj
    have w := (width_info j).1.1
    exact ⟨k,by rw [e,Nat.mul_div_cancel_left _ (by omega)]⟩

theorem end_size (test : Test a b d js) (reserved : ∀ j ∈ js, r ∣ d / width j)
    {s : Nat} (hs : s ∈ (branch (a+b) d js).emit 0) :
    0 < s ∧ s ≤ (a+b)*d ∧ r ∣ s := by
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hs
  obtain ⟨j,hj,u,hu,rfl⟩ := ends_in hx
  have ok := List.all_eq_true.mp test.valid _ hj
  obtain ⟨e,pos⟩ := scaling ok test.pos
  obtain ⟨p,q⟩ := side_info hu
  have t := (unpack ok).2.1
  have h := test.big
  change 0 < u*scale d j ∧ u*scale d j ≤ (a+b)*d ∧ r ∣ u*scale d j
  refine ⟨Nat.mul_pos p pos,Nat.le_trans (Nat.mul_le_mul_right _ (Nat.le_of_lt q)) ?_,?_⟩
  · rw [e]
    exact Nat.mul_le_mul_right _ (by omega)
  · obtain ⟨k,e'⟩ := reserved j hj
    exact ⟨u*(j.1*k),by unfold scale;rw [e'];ac_rfl⟩

theorem end_other (test : Test a b d js) {s : Nat}
    (hs : s ∈ (branch (a+b) d js).emit 0)
    {B : List Nat} (other : Other (a+b) B) : Trace B ((a+b)*d) s 0 := by
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hs
  have ok : Pool (fun _ => B) (a+b) := by
    intro _ _ q hq
    obtain ⟨⟨p,g⟩,u⟩ := other q hq
    exact ⟨p,g,u⟩
  exact read_bit (terminal_local test hx)
    (terminal_exposes test hx ok (i:=0) (by decide))

theorem end_self (test : Test a b d js) {s : Nat}
    (hs : s ∈ (branch (a+b) d js).emit 0) : Trace [a+b] ((a+b)*d) s 1 := by
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hs
  have rel := (terminal_local test hx).ratio
  obtain ⟨j,hj,t,ht,rfl⟩ := ends_in hx
  have ok := List.all_eq_true.mp test.valid _ hj
  have w := (width_info j).1.1
  refine ⟨j.1*t,width j,a+b,Nat.mul_pos (unpack ok).1 (side_info ht).1,
    by omega,?_,Or.inr ⟨rfl,List.mem_singleton_self _⟩,?_⟩
  · intro q hq
    obtain rfl := List.mem_singleton.mp hq
    exact ⟨skip test.prime test.big ok ht,skip_width test.big j⟩
  · change (a+b)*d*(1*(j.1*t)) = t*scale d j*((a+b)*width j) at rel
    rw [Nat.one_mul,Nat.mul_comm (a+b) (width j)] at rel
    exact rel

/-- One arithmetic certificate per possible incoming slot. -/
def EndTable (slots M : Nat) (U : Nat → Prop) :=
  ∃ f, Names slots U f ∧ ∀ i < slots, ∃ a b D js,
    Test a b D js ∧ f i = a+b ∧ (a+b)*D ∣ M

theorem end_library {slots M : Nat} {U : Nat → Prop} (tables : EndTable slots M U)
    (P : Nat → List Nat) : Library 0 slots M P U := by
  obtain ⟨f,names,table⟩ := tables
  intro v _
  refine ⟨f,names,?_⟩
  intro i hi R r pos dvd
  obtain ⟨a,b,D,js,raw,eq,use⟩ := table i hi
  obtain ⟨d,p,rfl,div⟩ := choose_scale pos dvd use
  obtain ⟨test,res⟩ := enlarge_end raw p div
  refine ⟨(branch (a+b) d js).emit 0,(terminal_cut test).sound,terminal_distinct test,?_,
    fun _ hs => end_size test res hs,fun _ _ _ hj => (Nat.not_lt_zero _ hj).elim,?_,?_⟩
  · change ((js.flatMap (leaves (a+b) d)).map Leaf.value).length ≤ _
    rw [List.length_map,total]
    exact Nat.mul_le_mul_right 27 test.bound
  · intro _ hs k hk
    by_cases e : k = i
    · subst k
      rw [ite_eq_left rfl,eq]
      exact end_self test hs
    · rw [ite_eq_right e]
      apply end_other test hs
      intro q hq
      obtain rfl := List.mem_singleton.mp hq
      exact ⟨(names.valid k hk).1,eq ▸ names.separate k hk i hi e⟩
  · intro _ hs B outside
    apply end_other test hs
    intro q hq
    obtain ⟨large,absent⟩ := outside q hq
    exact ⟨large,fun bad => absent (by rw [bad,←eq];exact (names.valid i hi).2)⟩

#print axioms enlarge_end
#print axioms end_size
#print axioms end_other
#print axioms end_self
#print axioms end_library
end PSR.Routes
