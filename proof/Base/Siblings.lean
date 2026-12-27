import EndLayer

namespace PSR.Routes
open EndRows Markers Words

variable {l slots M v r d : Nat} {P : Nat → List Nat} {V : Nat → Prop} {f : Nat → Nat}

def Short (t : Nat) := 0 < t ∧ t < 524288

/-- If two children have the same size, the proof still distinguishes them
by the next active marker. All intervening skipped steps leave it intact. -/
theorem different {i j t u s : Nat} {xs ys : List Nat}
    (names : Names slots V f) (hi : i < slots) (diff : i ≠ j)
    (pd : 0 < d) (ht : Short t) (hu : Short u)
    (x : Output l slots P V v f i (t*d) r xs)
    (y : Output l slots P V v f j (u*d) r ys)
    (hx : s ∈ xs) (hy : s ∈ ys) : False := by
  have g := (names.valid i hi).1
  have family := singleton _ g
  have nd : [f i].Nodup := by simp
  have z := (x.sizes s hx).1
  have a := account family nd (Nat.mul_pos ht.1 pd) z (x.head s hx i hi)
  have b := account family nd (Nat.mul_pos hu.1 pd) z (y.head s hy i hi)
  have clear (k : Nat) (h : Short k) : weight [f i] k = 0 := by
    apply weight_free family h.1
    intro p hp
    obtain rfl := List.mem_singleton.mp hp
    exact cannot_dvd g.2 h.1 h.2
  rw [ite_eq_left rfl,weight_mul family ht.1 pd,clear t ht] at a
  rw [ite_eq_right diff,weight_mul family hu.1 pd,clear u hu] at b
  omega

structure Forest (l slots : Nat) (P : Nat → List Nat) (V : Nat → Prop) (v : Nat)
    (f : Nat → Nat) (d r start : Nat) (ts zs : List Nat) : Prop where
  lay : Refines (ts.map fun t => sq (t*d)) (zs.map sq)
  nd : zs.Nodup
  budgeted : zs.length ≤ ts.length * budget l
  origin : ∀ s ∈ zs, ∃ i t xs, start ≤ i ∧ i < slots ∧ t ∈ ts ∧ Short t ∧
    Output l slots P V v f i (t*d) r xs ∧ s ∈ xs

theorem forest (names : Names slots V f) (src : Source l slots M P V v f)
    (pd : 0 < d) (dvd : r*M ∣ d) (ts : List Nat) (start : Nat)
    (fit : start+ts.length ≤ slots) (tiny : ∀ t ∈ ts, Short t) :
    ∃ zs, Forest l slots P V v f d r start ts zs := by
  induction ts generalizing start with
  | nil => exact ⟨[],Refines.refl [],List.nodup_nil,by simp,by simp⟩
  | cons t ts ih =>
    rw [List.length_cons] at fit
    have h := tiny t List.mem_cons_self
    have hi : start < slots := by omega
    have use : r*M ∣ t*d := by
      obtain ⟨z,e⟩ := dvd
      exact ⟨t*z,by rw [e];ac_rfl⟩
    obtain ⟨xs,x⟩ := src _ hi _ r (Nat.mul_pos h.1 pd) use
    obtain ⟨ys,y⟩ := ih (start+1) (by omega) (fun k hk => tiny k (List.mem_cons_of_mem _ hk))
    refine ⟨xs++ys,?_,?_,?_,?_⟩
    · rw [List.map_cons,List.map_append]
      exact x.cut.append y.lay
    · rw [List.nodup_append]
      refine ⟨x.nd,y.nd,?_⟩
      rintro s hx _ hy rfl
      obtain ⟨i,u,us,lo,_,_,hu,a,b⟩ := y.origin s hy
      exact different names hi (by omega) pd h hu x a hx b
    · rw [List.length_append,List.length_cons,Nat.succ_mul,Nat.add_comm]
      exact Nat.add_le_add y.budgeted x.bound
    · intro s hs
      rcases List.mem_append.mp hs with hx|hy
      · exact ⟨_,_,_,Nat.le_refl _,hi,List.mem_cons_self,h,x,hx⟩
      · obtain ⟨i,u,us,lo,le,mem,hu,a,b⟩ := y.origin _ hy
        exact ⟨i,u,us,by omega,le,List.mem_cons_of_mem _ mem,hu,a,b⟩

#print axioms different
#print axioms forest
end PSR.Routes
