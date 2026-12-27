import PrimeWindows

namespace PSR.Spread
open Residues

theorem last_member {α : Type} (xs : List α) (h : 0 < xs.length) :
    ∃ ys z, xs = ys++[z] := by
  induction xs with
  | nil => simp at h
  | cons x xs ih =>
    by_cases e : xs=[]
    · exact ⟨[],x,by simp [e]⟩
    · obtain ⟨ys,z,rfl⟩ := ih (List.length_pos_iff.mpr e)
      exact ⟨x::ys,z,rfl⟩

theorem cart_member {ps : List Nat} {x y : Nat → Nat} {r : Dim}
    (h : r ∈ cart (ps.map x) (ps.map y)) :
    ∃ p ∈ ps, ∃ q ∈ ps, r = (x p,y q) := by
  obtain ⟨a,ha,mem⟩ := List.mem_flatMap.mp h
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp ha
  obtain ⟨b,hb,rfl⟩ := List.mem_map.mp mem
  obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hb
  exact ⟨p,hp,q,hq,rfl⟩

def Slice (n b : Nat) (ps : List Nat) (r : Dim) : Prop :=
  b ≤ r.1 ∧ b ≤ r.2 ∧ ∃ w : Word, w.Sublist ps ∧ w.length = n ∧ w.prod ∣ r.1 ∧ w.prod ∣ r.2

theorem split_axis {y b : Nat} {ps : List Nat} {x : Nat → Nat}
    (h : Cut ps ps.prod y x) (room : ps.prod+b ≤ y/ps.length) :
    ∀ p ∈ ps, b ≤ x p := by
  intro p hp
  have := h.lower p hp
  omega

theorem panel {ps : List Nat} {n b : Nat} {r : Dim}
    (len : ps.length = n+2) (nd : ps.Nodup) (co : CoprimeList ps)
    (band : ∀ p ∈ ps, Band p) (size : E (50001*(n+2)) ≤ b)
    (x : (n+2)*(2*b) ≤ r.1) (y : (n+2)*(2*b) ≤ r.2) :
    ∃ xs, Cuts [r] xs ∧ ∀ u ∈ xs, Slice n b ps u := by
  have bound : ps.prod ≤ b := by
    have h := eprod (a:=50001) (fun p hp => (band p hp).2)
    rw [len] at h
    exact Nat.le_trans h size
  have pos := Nat.lt_of_lt_of_le (epos _)
    (eprodLo (a:=50000) (fun p hp => (band p hp).1))
  have space (c : Nat) (h : (n+2)*(2*b) ≤ c) : ps.prod+b ≤ c/ps.length := by
    rw [len,Nat.le_div_iff_mul_le (by omega : 0 < n+2),Nat.mul_comm]
    apply Nat.le_trans _ h
    exact Nat.mul_le_mul_left _ (by omega)
  have sx := space _ x
  have sy := space _ y
  obtain ⟨zs,t,e⟩ := last_member ps (by omega)
  subst ps
  obtain ⟨f,g,hf,hg,c⟩ := rectangle nd co pos
    (Nat.le_trans (Nat.le_add_right ..) sx) (Nat.le_trans (Nat.le_add_right ..) sy)
  refine ⟨_,c,?_⟩
  intro u hu
  obtain ⟨p,hp,q,hq,rfl⟩ := cart_member hu
  obtain ⟨w,sub,count,exclude⟩ := remove_pair nd n len p q
  exact ⟨split_axis hf sx _ hp,split_axis hg sy _ hq,w,sub,count,
    shared hf hg hp hq (sub.nodup nd) co exclude⟩

theorem splice {P : Dim → Prop} {xs : List Dim}
    (h : ∀ x ∈ xs, ∃ ys, Cuts [x] ys ∧ ∀ y ∈ ys, P y) :
    ∃ ys, Cuts xs ys ∧ ∀ y ∈ ys, P y := by
  induction xs with
  | nil => exact ⟨[],.order (.refl _),by simp⟩
  | cons r rs ih =>
    obtain ⟨a,c,u⟩ := h _ List.mem_cons_self
    obtain ⟨b,d,v⟩ := ih (fun y hy => h _ (.tail _ hy))
    exact ⟨a++b,c.join d,fun y hy => (List.mem_append.mp hy).elim (u y) (v y)⟩

#print axioms panel
#print axioms splice
end PSR.Spread
