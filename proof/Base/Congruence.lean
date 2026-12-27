import Residues
import Rules

namespace PSR.Residues

def CoprimeList (ps : List Nat) := ∀ p ∈ ps, ∀ q ∈ ps, q ≠ p → Nat.Coprime p q

theorem coprime_all {p : Nat} {ps : List Nat} (h : ∀ r ∈ ps, Nat.Coprime p r) :
    Nat.Coprime p ps.prod := by
  induction ps with
  | nil => simp
  | cons b bs ih =>
    rw [List.prod_cons]
    exact (h b List.mem_cons_self).mul_right (ih (fun x hx => h x (List.mem_cons_of_mem _ hx)))

theorem product_period {ps : List Nat} (nd : ps.Nodup) (co : CoprimeList ps) :
    Period ps ps.prod := by
  intro p hp
  refine ⟨(ps.erase p).prod, ?_,coprime_all ?_,?_⟩
  · exact (List.perm_cons_erase hp).prod_nat
  · intro r hr
    obtain ⟨ne,h⟩ := nd.mem_erase_iff.mp hr
    exact co p hp r h ne
  · intro r hr ne
    have h := nd.mem_erase_iff.mpr ⟨ne,hr⟩
    exact ⟨_,(List.perm_cons_erase h).prod_nat⟩

theorem product_divides {ps : List Nat} {v : Nat} (nd : ps.Nodup) (co : CoprimeList ps)
    (each : ∀ p ∈ ps, p ∣ v) : ps.prod ∣ v := by
  induction ps with
  | nil => simp
  | cons p ps ih =>
    obtain ⟨a,b⟩ := List.nodup_cons.mp nd
    have clean : Nat.Coprime p ps.prod := coprime_all (fun r hr =>
      co _ List.mem_cons_self r (List.mem_cons_of_mem _ hr) (fun h => a (h ▸ hr)))
    rw [List.prod_cons]
    apply clean.mul_dvd_of_dvd_of_dvd (each _ List.mem_cons_self)
    exact ih b (fun r hr s hs => co r (List.mem_cons_of_mem _ hr) s (List.mem_cons_of_mem _ hs))
      (fun x hx => each x (List.mem_cons_of_mem _ hx))

structure Cut (ps : List Nat) (M y : Nat) (x : Nat → Nat) : Prop where
  exactSum : (ps.map x).sum = y
  lower : ∀ p ∈ ps, y/ps.length < x p + M
  upper : ∀ p ∈ ps, x p ≤ y/ps.length + (ps.length-1)*M
  divides : ∀ p ∈ ps, ∀ q ∈ ps, q ≠ p → q ∣ x p

theorem whole {ps : List Nat} {z M y : Nat}
    (nd : (ps++[z]).Nodup) (period : Period (ps++[z]) M)
    (pos : 0 < M) (room : M ≤ y / (ps++[z]).length) :
    ∃ x, Cut (ps++[z]) M y x := by
  let m := y / (ps++[z]).length
  obtain ⟨x,hx⟩ := pick period pos room y
  have first := fun p (hp : p ∈ ps) => hx p (List.mem_append.mpr (.inl hp))
  have n := List.nodup_append.mp nd
  have ne := fun p (hp : p ∈ ps) => n.2.2 p hp z List.mem_cons_self
  let r := y - (ps.map x).sum
  let out (p : Nat) := if p=z then r else x p
  have same (p : Nat) (hp : p ∈ ps) : out p = x p := ite_eq_right (ne p hp)
  have back : out z = r := ite_eq_left rfl
  obtain ⟨u,v⟩ := bounds (ps:=ps) (x:=x) (m:=m) (M:=M)
    (fun p h => ⟨(first p h).1,(first p h).2.1⟩)
  have len : (ps++[z]).length = ps.length+1 := by simp
  have l : 0 < (ps++[z]).length := by omega
  have dec := Nat.div_add_mod y (ps++[z]).length
  have rest := Nat.mod_lt y l
  change (ps++[z]).length * m + y % (ps++[z]).length = y at dec
  rw [len,Nat.succ_mul] at dec
  rw [len] at rest
  have more : (ps.map x).sum ≤ y := by omega
  have bottom : m ≤ r := by unfold r;omega
  have diff : ps.length*M = ps.length*(M-1)+ps.length := by
    rw [← Nat.mul_succ,show (M-1).succ = M by omega]
  have top : r ≤ m+ps.length*M := by unfold r;omega
  refine ⟨out,?_,?_,?_,?_⟩
  · rw [List.map_append,List.map_congr_left same,List.sum_append,List.map_singleton,
      List.sum_singleton,back]
    exact Nat.add_sub_of_le more
  · intro p hp
    change m < out p + M
    rcases List.mem_append.mp hp with h|h
    · rw [same _ h]; exact (first p h).2.1
    · obtain rfl := List.mem_singleton.mp h
      rw [back];omega
  · intro p hp
    change out p ≤ m + ((ps++[z]).length-1)*M
    rw [len,Nat.add_sub_cancel]
    rcases List.mem_append.mp hp with h|h
    · rw [same _ h]
      exact Nat.le_trans (first p h).1 (Nat.le_add_right ..)
    · obtain rfl := List.mem_singleton.mp h; rw [back]; exact top
  · intro p hp q hq nq
    rcases List.mem_append.mp hp with h|h
    · rw [same _ h]
      exact (first p h).2.2.2 _ hq nq
    · obtain rfl := List.mem_singleton.mp h
      rw [back]
      have mem : q ∈ ps := (List.mem_append.mp hq).resolve_right
        (fun eq => nq (List.mem_singleton.mp eq))
      exact last_part n.1 (fun i hi => (first i hi).2.2.1)
        (fun i hi j hj => (first i hi).2.2.2 j (List.mem_append.mpr (.inl hj))) q mem more

/-- Any list of remaining moduli, excluding the two cut indices, works. -/
theorem shared {ps keep : List Nat} {M w h p q : Nat} {x y : Nat → Nat}
    (hx : Cut ps M w x) (hy : Cut ps M h y) (a : p ∈ ps) (b : q ∈ ps)
    (nd : keep.Nodup) (co : CoprimeList ps) (sub : ∀ r ∈ keep, r ∈ ps ∧ r ≠ p ∧ r ≠ q) :
    keep.prod ∣ x p ∧ keep.prod ∣ y q := by
  have good : CoprimeList keep := fun r hr s hs => co _ (sub r hr).1 _ (sub s hs).1
  exact ⟨product_divides nd good (fun r hr => hx.divides _ a _ (sub r hr).1 (sub r hr).2.1),
    product_divides nd good (fun r hr => hy.divides _ b _ (sub r hr).1 (sub r hr).2.2)⟩

theorem rectangle {ps : List Nat} {z w h : Nat} (nd : (ps++[z]).Nodup)
    (co : CoprimeList (ps++[z])) (pos : 0 < (ps++[z]).prod)
    (rw' : (ps++[z]).prod ≤ w/(ps++[z]).length)
    (rh : (ps++[z]).prod ≤ h/(ps++[z]).length) :
    ∃ x y, Cut (ps++[z]) (ps++[z]).prod w x ∧ Cut (ps++[z]) (ps++[z]).prod h y ∧
      Cuts [(w,h)] (cart ((ps++[z]).map x) ((ps++[z]).map y)) := by
  obtain ⟨x,hx⟩ := whole nd (product_period nd co) pos rw'
  obtain ⟨y,hy⟩ := whole nd (product_period nd co) pos rh
  refine ⟨x,y,hx,hy,?_⟩
  have t := Cuts.grid ((ps++[z]).map x) ((ps++[z]).map y)
  rw [hx.exactSum,hy.exactSum] at t
  exact t

#print axioms whole
#print axioms shared
#print axioms rectangle
end PSR.Residues
