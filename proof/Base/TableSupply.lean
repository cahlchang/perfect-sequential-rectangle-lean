import FreshPrimes

namespace PSR.Fresh
open Words Example Routes Residues

/-- Independent of d, the used lengths, word choices and all output lists. -/
structure FixedTables where
  A : Nat
  B : Nat
  C : Nat
  P : Nat → List Nat
  marks : Marks P
  ab : Nat.Coprime A B
  ac : Nat.Coprime A C
  bc : Nat.Coprime B C
  pos : 0 < A*B*C
  size : A*B*C ≤ 2^162300
  first : ∃ U, Tables 30 1 A P U
  second : ∃ U, Tables 30 1 B P U
  third : ∃ U, Tables 30 1 C P U

theorem reduce_coprime {q x y : Nat} (co : Nat.Coprime q y) (d : x ∣ y) : Nat.Coprime q x := by
  have e := Nat.dvd_gcd (Nat.gcd_dvd_left q x) (Nat.dvd_trans (Nat.gcd_dvd_right q x) d)
  rw [show Nat.gcd q y = 1 from co] at e
  exact Nat.eq_one_of_dvd_one e

theorem diff {q a b : Nat} (p : 2 ≤ q) (co : Nat.Coprime (q*a) b) : q*a ≠ b := by
  intro h
  subst b
  have v := (Nat.coprime_self _).mp co
  have e : q ∣ 1 := v ▸ Nat.dvd_mul_right q a
  have := Nat.eq_one_of_dvd_one e
  omega

theorem triple {a b c : Nat} (ab : Nat.Coprime a b) (ac : Nat.Coprime a c)
    (bc : Nat.Coprime b c) : CoprimeList [a,b,c] := by
  intro x hx y hy ne
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx hy
  rcases hx with rfl|rfl|rfl <;> rcases hy with rfl|rfl|rfl <;>
    first | exact ab | exact ab.symm | exact ac | exact ac.symm |
      exact bc | exact bc.symm | exact (ne rfl).elim

theorem packs (stock : FixedTables) : Packs := by
  rcases stock with ⟨a,b,c,P,marks,ab,ac,bc,pos,sm,⟨u,sa⟩,⟨v,sb⟩,⟨w,sc⟩⟩
  intro xs _ small count
  obtain ⟨q,r,t,fq,fr,ft,cq,cr,ct,pr,lo⟩ := three small count pos sm
  have da : a ∣ a*b*c := ⟨b*c,by ac_rfl⟩
  have db : b ∣ a*b*c := ⟨a*c,by ac_rfl⟩
  have dc : c ∣ a*b*c := Nat.dvd_mul_left ..
  have qd : a*b*c ∣ q*(a*b*c) := Nat.dvd_mul_left ..
  have rd : q*(a*b*c) ∣ r*(q*(a*b*c)) := Nat.dvd_mul_left ..
  have qc := reduce_coprime cq dc
  have qb := reduce_coprime cq db
  have ra := reduce_coprime cr (Nat.dvd_trans da qd)
  have rc := reduce_coprime cr (Nat.dvd_trans dc qd)
  have rq := reduce_coprime cr (Nat.dvd_mul_right ..)
  have ta := reduce_coprime ct (Nat.dvd_trans (Nat.dvd_trans da qd) rd)
  have tb := reduce_coprime ct (Nat.dvd_trans (Nat.dvd_trans db qd) rd)
  have tq := reduce_coprime ct (Nat.dvd_trans (Nat.dvd_mul_right ..) rd)
  have tr := reduce_coprime ct (Nat.dvd_mul_right ..)
  have h : Nat.Coprime (q*a) (r*b) :=
    (rq.symm.mul_right qb).mul_left (ra.symm.mul_right ab)
  have i : Nat.Coprime (q*a) (t*c) :=
    (tq.symm.mul_right qc).mul_left (ta.symm.mul_right ac)
  have j : Nat.Coprime (r*b) (t*c) :=
    (tr.symm.mul_right rc).mul_left (tb.symm.mul_right bc)
  have nd : [q*a,r*b,t*c].Nodup := by
    simp [diff fq.1.1 h,diff fq.1.1 i,diff fr.1.1 j]
  have e : [q*a,r*b,t*c].prod = t*(r*(q*(a*b*c))) := by
    simp only [List.prod_cons,List.prod_nil,Nat.mul_one]
    ac_rfl
  refine ⟨⟨q*a,r*b,t*c,P,marks,nd,triple h i j,by rwa [e],by rwa [e],?_⟩⟩
  intro m hm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl|rfl|rfl
  · exact ⟨q,a,u,rfl,fq.2.2,sa⟩
  · exact ⟨r,b,v,rfl,fr.2.2,sb⟩
  · exact ⟨t,c,w,rfl,ft.2.2,sc⟩

theorem inside (stock : FixedTables) : InternalTask :=
  inside_of_prepare (from_packs Charges.coarse (packs stock))

theorem rectangle_of_fixed_tables (stock : FixedTables) (plans : ShelfData) :
    FullRectangle n w h := Charges.rectangle_of_supply (packs stock) plans

#print axioms reduce_coprime
#print axioms diff
#print axioms triple
#print axioms packs
#print axioms inside
#print axioms rectangle_of_fixed_tables
#check inside
#check rectangle_of_fixed_tables
end PSR.Fresh
