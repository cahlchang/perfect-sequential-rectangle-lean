import Terminal
import Schedule

namespace PSR.Identity
open Catalogue Markers Words Example

/-- An occurrence in one fixed word. The denominator u multiplies exactly the
markers used, including the final one. Unused stages contribute no factor. -/
structure Leaf where
  u : Nat
  row : Entry
  child : Nat
  side : Nat
  value : Nat

def key (x : Leaf) := (x.u, x.row.1, x.child*x.side)
def num (ancestor : Nat → Nat) (x : Leaf) := ancestor x.u * (x.child*x.side)

structure Local (R : Nat) (ancestor : Nat → Nat) (x : Leaf) : Prop where
  used : 0 < x.u
  parent : 0 < ancestor x.u
  row : x.row ∈ catalogue
  piece : x.side ∈ sides x.row.2
  free : ¬ x.row.1 ∣ x.child
  ratio : R * num ancestor x = x.value * (x.u*x.row.1)

def Compatible (ancestor : Nat → Nat) (x y : Leaf) :=
  Nat.Coprime x.u (num ancestor x * y.row.1)

theorem recover_marker {R : Nat} {a : Nat → Nat} {x y : Leaf}
    (pos : 0 < R) (u : Local R a x) (v : Local R a y)
    (clean : Compatible a x y) (e : x.value = y.value) : x.u ∣ y.u := by
  have product : num a x * (y.u * y.row.1) = num a y * (x.u * x.row.1) := by
    apply Nat.eq_of_mul_eq_mul_left pos
    rw [← Nat.mul_assoc R (num a x),← Nat.mul_assoc R (num a y),u.ratio,v.ratio,e]
    ac_rfl
  have divides : x.u ∣ y.u * (num a x * y.row.1) := by
    refine ⟨num a y * x.row.1, ?_⟩
    calc
      _ = num a x * (y.u * y.row.1) := by ac_rfl
      _ = _ := product
      _ = _ := by ac_rfl
  exact Nat.Coprime.dvd_of_dvd_mul_right clean divides

theorem recover_key {R : Nat} {a : Nat → Nat} {x y : Leaf}
    (pos : 0 < R) (u : Local R a x) (v : Local R a y)
    (clean : Compatible a x y) (other : Compatible a y x)
    (e : x.value = y.value) : key x = key y := by
  have eu := Nat.dvd_antisymm (recover_marker pos u v clean e)
    (recover_marker pos v u other e.symm)
  have cross : x.child*x.side*y.row.1 = y.child*y.side*x.row.1 := by
    apply Nat.eq_of_mul_eq_mul_left (Nat.mul_pos pos u.parent)
    calc
      _ = R * num a x * y.row.1 := by unfold num;ac_rfl
      _ = x.value*(x.u*x.row.1)*y.row.1 := by rw [u.ratio]
      _ = y.value*(y.u*y.row.1)*x.row.1 := by rw [eu,e];ac_rfl
      _ = R * num a y * x.row.1 := by rw [v.ratio]
      _ = _ := by unfold num;rw [eu];ac_rfl
  obtain ⟨w,p⟩ := recover_row u.row v.row u.piece u.free cross
  unfold key
  rw [eu,w,p]

theorem distinct {R : Nat} {a : Nat → Nat} {xs : List Leaf} (pos : 0 < R)
    (good : ∀ x ∈ xs, Local R a x) (clean : ∀ x ∈ xs, ∀ y ∈ xs, Compatible a x y)
    (unique : (xs.map key).Nodup) : (xs.map Leaf.value).Nodup := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨no,rest⟩ := List.nodup_cons.mp unique
    refine List.nodup_cons.mpr ⟨?_,ih (fun z hz => good _ (List.mem_cons_of_mem _ hz))
      (fun z hz b hb => clean _ (List.mem_cons_of_mem _ hz) _ (List.mem_cons_of_mem _ hb)) rest⟩
    intro ha
    obtain ⟨y,hy,e⟩ := List.mem_map.mp ha
    have h := List.mem_cons_of_mem x hy
    exact no (List.mem_map.mpr ⟨y,hy,recover_key pos (good y h) (good x List.mem_cons_self)
      (clean _ h _ List.mem_cons_self) (clean _ List.mem_cons_self _ h) e⟩)

def Exposes (P : List Nat) (a : Nat → Nat) (x : Leaf) (b : Nat) :=
  0 < num a x ∧ ∃ z m : Nat, 0 < z ∧ x.u = z*m ∧
    (∀ p ∈ P, ¬p ∣ num a x ∧ ¬p ∣ z*x.row.1) ∧
    ((b = 0 ∧ m = 1) ∨ (b = 1 ∧ m ∈ P))

theorem read_bit {R b : Nat} {a : Nat → Nat} {x : Leaf} {P : List Nat}
    (localOK : Local R a x) (h : Exposes P a x b) : Trace P R x.value b := by
  obtain ⟨pn,z,m,ph,e,free,flag⟩ := h
  have prime := (primes.2 _ (List.mem_map.mpr ⟨_,localOK.row,rfl⟩)).1
  refine ⟨num a x,z*x.row.1,m,pn,Nat.mul_pos ph (by have := prime.1;omega),free,flag,?_⟩
  rw [localOK.ratio,e]
  ac_rfl

#print axioms recover_key
#print axioms distinct
#print axioms read_bit
end PSR.Identity
