import Refinement
import Reserve

namespace PSR

open ScaleGrid ScaleStock

def orient (vertical : Bool) (fixed len : Nat) : Dim :=
  if vertical then (fixed,len) else (len,fixed)

theorem zero_strip (v : Bool) (w : Nat) : Refines [orient v w 0] [] := by
  apply Refines.one
  refine ⟨[], List.Perm.refl _, ?_⟩
  intro x y
  cases v <;> simp [orient, box, frame, sumAt, cellAt] <;> omega

theorem horizontal (h a b : Nat) : Refines [(a+b,h)] [(a,h),(b,h)] := by
  let r : Rect := ⟨a, (a+b : Nat),0,h, by omega, by omega⟩
  apply Refines.one
  refine ⟨[frame a h, r], ?_, ?_⟩
  · have he : extent r = (b,h) := by simp [extent,r]; omega
    simp [he]
  · intro x y
    simp only [sumAt, Int.add_zero]
    unfold cellAt
    split <;> split <;> split <;> first | rfl | (simp only [box,frame,r] at *; omega)

theorem vertical (w a b : Nat) : Refines [(w,a+b)] [(w,a),(w,b)] := by
  let r : Rect := ⟨0,w,a,(a+b : Nat),by omega,by omega⟩
  apply Refines.one
  refine ⟨[frame w a, r], ?_, ?_⟩
  · have he : extent r = (w,b) := by simp [extent,r]; omega
    simp [he]
  · intro x y
    simp only [sumAt, Int.add_zero]
    unfold cellAt
    split <;> split <;> split <;> first | rfl | (simp only [box,frame,r] at *; omega)

theorem cut_two (v : Bool) (w a b : Nat) :
    Refines [orient v w (a+b)] [orient v w a,orient v w b] := by
  cases v
  · exact horizontal _ _ _
  · exact vertical _ _ _

theorem cut_strips (v : Bool) (w : Nat) (cuts : List Nat) :
    Refines [orient v w cuts.sum] (strips v w cuts) := by
  induction cuts with
  | nil => exact zero_strip _ _
  | cons s ss ih =>
    rw [List.sum_cons]
    exact (cut_two v w s ss.sum).trans (ih.left [orient v w s])

theorem strip_partition {v : Bool} {w h : Nat} {pieces : List Dimensions}
    (ok : StripPartition v w h pieces) : Refines [orient v w h] pieces := by
  obtain ⟨cuts,rfl,rfl⟩ := ok
  exact cut_strips _ _ _

def cart (xs ys : List Nat) : List Dim :=
  xs.flatMap (fun w => ys.map fun h => (w,h))

theorem cut_cart (xs ys : List Nat) : Refines [(xs.sum,ys.sum)] (cart xs ys) := by
  have first : Refines [(xs.sum,ys.sum)] (xs.map fun w => (w,ys.sum)) :=
    cut_strips false ys.sum xs
  apply first.trans
  exact Refines.split (g := fun w => ys.map fun h => (w,h)) (fun w _ => cut_strips true w ys)

theorem cart_area (xs ys : List Nat) : area (cart xs ys) = xs.sum * ys.sum := by
  induction xs with
  | nil => simp [cart,area]
  | cons w xs ih =>
    change area (strips true w ys ++ cart xs ys) = _
    have one := StripPartition.area_eq (vertical := true) (fixed := w) (moving := ys.sum)
      (pieces := strips true w ys) ⟨ys,rfl,rfl⟩
    unfold area at *
    rw [List.map_append,List.sum_append,ih,one,List.sum_cons,Nat.add_mul]

theorem cart_allowed {d : Nat} {xs ys : List Nat} (ax : ∀ u ∈ xs, Allowed d u)
    (ay : ∀ v ∈ ys, Allowed d v) :
    ∀ r ∈ cart xs ys, Allowed d r.1 ∧ Allowed d r.2 := by
  intro r hr
  obtain ⟨x,hx,hy⟩ := List.mem_flatMap.mp hr
  obtain ⟨y,member,rfl⟩ := List.mem_map.mp hy
  exact ⟨ax x hx, ay y member⟩

def chunk {d : Nat} (m : Move d) : Dim :=
  orient m.vertical (indexedLength d m.fixed) ((2^d + 2^m.level.val) + (2^d + 2^m.level.val))

theorem either_cut {d : Nat} (m : Move d) :
    Refines [chunk m] m.positiveParts ∧ Refines [chunk m] m.negativeParts := by
  have spec := m.split_spec
  exact ⟨strip_partition spec.1, strip_partition spec.2.1⟩

open ScaleReserve

def supports (d capacity : Nat) := (reserve d capacity).flatten.map chunk

theorem supports_initial (d capacity : Nat) :
    Refines (supports d capacity) (initialParts d capacity) :=
  Refines.split (fun m _ => (either_cut m).2)

theorem supports_final {d capacity : Nat} {rows : List (List (Slot d))}
    (hp : rows.map (List.map Prod.fst) = reserve d capacity) :
    Refines (supports d capacity) (finalParts rows) := by
  have flat : rows.flatten.map Prod.fst = (reserve d capacity).flatten := by
    rw [List.map_flatten, hp]
  unfold supports finalParts
  rw [← flat, List.map_map]
  apply Refines.split
  intro slot _
  simp only [Function.comp_apply,slotParts]
  split
  · exact (either_cut _).1
  · exact (either_cut _).2

/-- The fixed slots and any allowable replacement carry the original multiset of
pieces. This implication works inside any frame, with any untouched remainder. -/
theorem real_exchange {d p : Nat} {first second : List Dim}
    (a : ∀ r ∈ first, Allowed d r.1 ∧ Allowed d r.2)
    (b : ∀ r ∈ second, Allowed d r.1 ∧ Allowed d r.2)
    (ha : first.length ≤ p) (hb : second.length ≤ p) (areaEq : area first = area second) :
    let cap := (32*d+16)*p
    Refines (supports d cap ++ second) (initialParts d cap ++ first) := by
  obtain ⟨rows, hp, _, _, _, perm, _⟩ := reserve_exchange d p first second a b ha hb areaEq
  exact ((supports_final hp).right _).trans (Refines.perm perm)

#print axioms cut_cart
#print axioms real_exchange
end PSR
