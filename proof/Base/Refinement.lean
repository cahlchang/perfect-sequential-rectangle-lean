import Packing

namespace PSR

open ScaleGrid

abbrev Dim := Nat × Nat

def extent (r : Rect) : Dim :=
  ((r.right - r.left).toNat, (r.top - r.bottom).toNat)

def box (d : Dim) : Rect := frame d.1 d.2
def sq (n : Nat) : Dim := (n, n)
def zoom (t : Nat) (d : Dim) : Dim := (d.1 * t, d.2 * t)

@[simp] theorem extent_frame (w h : Nat) : extent (frame w h) = (w,h) := by
  simp [extent, frame]

@[simp] theorem extent_box (d : Dim) : extent (box d) = d := by
  simp [box]

@[simp] theorem extent_square (p : Int × Int) (s : Nat) : extent (square p s) = sq s := by
  simp [extent, square, sq] <;> omega

theorem extent_x (r : Rect) : ((extent r).1 : Int) = r.right - r.left := by
  exact Int.toNat_of_nonneg (Int.sub_nonneg.mpr r.left_le_right)

theorem extent_y (r : Rect) : ((extent r).2 : Int) = r.top - r.bottom := by
  exact Int.toNat_of_nonneg (Int.sub_nonneg.mpr r.bottom_le_top)

theorem add_chunks (f : Rect → Int) (l r : List Rect) :
    sumAt f (l ++ r) = sumAt f l + sumAt f r := by
  induction l with
  | nil => simp [sumAt]
  | cons _ _ ih => simp [sumAt, ih, Int.add_assoc]

theorem sumAt_perm (f : Rect → Int) {a b : List Rect} (p : a.Perm b) :
    sumAt f a = sumAt f b := by
  induction p with
  | nil => rfl
  | cons _ _ ih => simp [sumAt, ih]
  | swap => simp only [sumAt]; omega
  | trans _ _ h k => exact h.trans k

/-- A dissection carries multiplicities even when consecutive slots have the same shape. -/
def Fills (r : Rect) (sh : List Dim) : Prop :=
  ∃ rs : List Rect, (rs.map extent).Perm sh ∧ exact r rs

theorem Fills.perm {r : Rect} {a b : List Dim} (h : Fills r a) (p : a.Perm b) : Fills r b := by
  obtain ⟨t, ht, cov⟩ := h
  exact ⟨t, ht.trans p, cov⟩

theorem fills_self (r : Rect) : Fills r [extent r] :=
  ⟨[r], List.Perm.refl _, fun _ _ => by simp [sumAt]⟩

theorem fills_box (d : Dim) : Fills (box d) [d] := by simpa using fills_self (box d)

theorem pull_one {rs : List Rect} {d : Dim} {ds : List Dim} (p : (rs.map extent).Perm (d :: ds)) :
    ∃ r rest, rs.Perm (r :: rest) ∧ extent r = d ∧ (rest.map extent).Perm ds := by
  obtain ⟨r, mem, h⟩ := List.mem_map.mp (p.mem_iff.mpr List.mem_cons_self)
  obtain ⟨a, b, e⟩ := List.append_of_mem mem
  have first : rs.Perm (r :: (a ++ b)) := by rw [e]; exact List.perm_middle
  refine ⟨r, a ++ b, first, h, ?_⟩
  have step := (first.map extent).symm.trans p
  rw [List.map_cons, h] at step
  exact step.cons_inv

/-- Replace one rectangle in any surrounding tiling. The rest stay in their old positions. -/
theorem Fills.replace {r : Rect} {d : Dim} {ds pieces : List Dim}
    (h : Fills r (d :: ds)) (cut : ∀ a, extent a = d → Fills a pieces) :
    Fills r (pieces ++ ds) := by
  obtain ⟨rs, p, cov⟩ := h
  obtain ⟨a, rest, q, size, pr⟩ := pull_one p
  obtain ⟨ts, pt, ct⟩ := cut a size
  refine ⟨ts ++ rest, by rw [List.map_append]; exact pt.append pr, ?_⟩
  intro x y
  have ht := cov x y
  rw [sumAt_perm _ q, sumAt] at ht
  rw [add_chunks, ct x y]
  exact ht

def relocate (t : Nat) (x y : Int) (r : Rect) : Rect where
  left := r.left * t + x
  right := r.right * t + x
  bottom := r.bottom * t + y
  top := r.top * t + y
  left_le_right := Int.add_le_add_right (Int.mul_le_mul_of_nonneg_right r.left_le_right (by omega)) _
  bottom_le_top := Int.add_le_add_right (Int.mul_le_mul_of_nonneg_right r.bottom_le_top (by omega)) _

theorem extent_relocate (t : Nat) (x y : Int) (r : Rect) :
    extent (relocate t x y r) = zoom t (extent r) := by
  apply Prod.ext
  · have h := extent_x (relocate t x y r)
    have e : ((zoom t (extent r)).1 : Int) = (r.right - r.left) * (t : Int) := by
      simp only [zoom, Int.natCast_mul, extent_x]
    apply Int.ofNat_inj.mp
    rw [h, e, Int.sub_mul]
    simp only [relocate]
    omega
  · have h := extent_y (relocate t x y r)
    have e : ((zoom t (extent r)).2 : Int) = (r.top - r.bottom) * (t : Int) := by
      simp only [zoom, Int.natCast_mul, extent_y]
    apply Int.ofNat_inj.mp
    rw [h, e, Int.sub_mul]
    simp only [relocate]
    omega

theorem cell_relocate {t : Nat} (h : 0 < t) (x y : Int) (r : Rect) (u v : Int) :
    cellAt (relocate t x y r) u v = cellAt r ((u-x) / t) ((v-y) / t) := by
  have ht : 0 < (t : Int) := by omega
  unfold cellAt
  split <;> split <;> first | rfl | (simp only [relocate, Int.le_ediv_iff_mul_le ht, Int.ediv_lt_iff_lt_mul ht] at *; omega)

theorem Fills.relocate {r : Rect} {a : List Dim} (p : Fills r a)
    {t : Nat} (ht : 0 < t) (x y : Int) :
    Fills (PSR.relocate t x y r) (a.map (zoom t)) := by
  obtain ⟨rs, perm, cov⟩ := p
  refine ⟨rs.map (PSR.relocate t x y), ?_, ?_⟩
  · simpa [List.map_map, Function.comp_def, extent_relocate] using perm.map (zoom t)
  intro u v
  rw [cell_relocate ht, ← cov]
  clear perm cov
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [List.map_cons, sumAt, cell_relocate ht, ih]

theorem relocate_box (t : Nat) (r : Rect) (d : Dim) (e : extent r = zoom t d) :
    relocate t r.left r.bottom (box d) = r := by
  have x := extent_x r
  have y := extent_y r
  rw [e] at x y
  cases r
  simp only [zoom, Int.natCast_mul] at x y
  simp only [relocate, box, frame, Int.zero_mul, Int.zero_add, Rect.mk.injEq]
  simp only [true_and]
  omega

/-- A trace on actual coordinates. Permuting occurrences does not move a rectangle.
A cutting step must be an exact dissection of that very input rectangle. -/
inductive OnSite : List Rect → List Rect → Prop
  | order {rs ts : List Rect} (h : rs.Perm ts) : OnSite rs ts
  | cut {r : Rect} {ts : List Rect} (h : exact r ts) : OnSite [r] ts
  | join {rs ts us vs : List Rect} (p : OnSite rs ts) (q : OnSite us vs) :
      OnSite (rs ++ us) (ts ++ vs)
  | follow {rs ts us : List Rect} (p : OnSite rs ts) (q : OnSite ts us) : OnSite rs us

theorem OnSite.counts {rs ts : List Rect} (p : OnSite rs ts) (x y : Int) :
    sumAt (fun r => cellAt r x y) rs = sumAt (fun r => cellAt r x y) ts := by
  induction p with
  | order h => exact sumAt_perm _ h
  | cut h => simpa only [sumAt,Int.add_zero] using (h x y).symm
  | join _ _ a b => rw [add_chunks,add_chunks,a,b]
  | follow _ _ a b => exact a.trans b

theorem OnSite.covers {rs ts : List Rect} (p : OnSite rs ts) {r : Rect}
    (cov : exact r rs) : exact r ts :=
  fun x y => (p.counts x y).symm.trans (cov x y)

theorem pull_list {rs : List Rect} {a b : List Dim}
    (p : (rs.map extent).Perm (a++b)) :
    ∃ xs ys, rs.Perm (xs++ys) ∧ xs.map extent = a ∧ (ys.map extent).Perm b := by
  induction a generalizing rs with
  | nil => exact ⟨[],rs,List.Perm.refl _,rfl,p⟩
  | cons d ds ih =>
    obtain ⟨r,rest,perm,e,h⟩ := pull_one p
    obtain ⟨xs,ys,q,x,y⟩ := ih h
    exact ⟨r::xs,ys,perm.trans (q.cons _),by rw [List.map_cons,e,x],y⟩

/-- A formal substitution consists solely of local dissection, permutation,
juxtaposition and composition. In particular the rest of a layout can be fixed. -/
inductive Refines : List Dim → List Dim → Prop
  | perm {a b : List Dim} (p : a.Perm b) : Refines a b
  | one {d : Dim} {l : List Dim} (p : Fills (box d) l) : Refines [d] l
  | append {a b c d : List Dim} (p : Refines a b) (q : Refines c d) :
      Refines (a ++ c) (b ++ d)
  | trans {a b c : List Dim} (p : Refines a b) (q : Refines b c) : Refines a c

theorem Refines.refl (a : List Dim) : Refines a a := Refines.perm (List.Perm.refl _)

theorem Refines.right {a b : List Dim} (p : Refines a b) (s : List Dim) :
    Refines (a ++ s) (b ++ s) := p.append (.refl _)

theorem Refines.left {a b : List Dim} (p : Refines a b) (s : List Dim) :
    Refines (s ++ a) (s ++ b) := (Refines.refl s).append p

theorem Refines.scaled {a b : List Dim} (p : Refines a b) {k : Nat} (pos : 0 < k) :
    Refines (a.map (zoom k)) (b.map (zoom k)) := by
  induction p with
  | perm h => exact .perm (h.map _)
  | @one d l h =>
    have pack := h.relocate pos 0 0
    have e : relocate k 0 0 (box d) = box (zoom k d) :=
      relocate_box k (box (zoom k d)) d (extent_box _)
    rw [e] at pack
    exact .one pack
  | append _ _ f g => rw [List.map_append,List.map_append];exact .append f g
  | trans _ _ f g => exact .trans f g

/-- Realize the cut at the given coordinates. No new placement of the inputs
is permitted. Lists retain multiplicity, even for identical dimensions. -/
theorem Refines.onSite {a b : List Dim} (p : Refines a b)
    {rs : List Rect} (h : (rs.map extent).Perm a) :
    ∃ ts, (ts.map extent).Perm b ∧ OnSite rs ts := by
  induction p generalizing rs with
  | perm q => exact ⟨rs,h.trans q,.order (.refl _)⟩
  | @one d l f =>
    obtain ⟨r,rest,perm,e,empty⟩ := pull_one h
    have z := empty.length_eq
    rw [List.length_map,List.length_nil] at z
    rw [List.eq_nil_of_length_eq_zero z] at perm
    have iden : zoom 1 = id := by funext u;simp [zoom]
    have cut := f.relocate (by decide : 0 < 1) r.left r.bottom
    have eq : extent r = zoom 1 d := by rw [iden,e];rfl
    rw [relocate_box _ _ _ eq,iden,List.map_id] at cut
    obtain ⟨ts,sizes,cover⟩ := cut
    exact ⟨ts,sizes,.follow (.order perm) (.cut cover)⟩
  | append _ _ f g =>
    obtain ⟨us,vs,perm,a,b⟩ := pull_list h
    obtain ⟨xs,hx,l⟩ := f (List.Perm.of_eq a)
    obtain ⟨ys,hy,r⟩ := g b
    exact ⟨xs++ys,by rw [List.map_append];exact hx.append hy,
      .follow (.order perm) (.join l r)⟩
  | trans _ _ f g =>
    obtain ⟨xs,hx,l⟩ := f h
    obtain ⟨ys,hy,r⟩ := g hx
    exact ⟨ys,hy,.follow l r⟩

theorem Refines.run {a b : List Dim} (p : Refines a b) {r : Rect} (h : Fills r a) : Fills r b := by
  obtain ⟨rs,e,c⟩ := h
  obtain ⟨ts,d,s⟩ := p.onSite e
  exact ⟨ts,d,s.covers c⟩

/-- The unstrengthened interface, as a consequence. -/
theorem Refines.compatible {a b : List Dim} (p : Refines a b) :
    ∀ (t : Nat), 0 < t → ∀ (r : Rect) (tail : List Dim),
      Fills r (a.map (zoom t) ++ tail) → Fills r (b.map (zoom t) ++ tail) :=
  fun _ ht _ _ h => ((p.scaled ht).right _).run h

theorem Refines.each {α : Type} {l : List α} {f g : α → List Dim}
    (p : ∀ x ∈ l, Refines (f x) (g x)) : Refines (l.flatMap f) (l.flatMap g) := by
  induction l with
  | nil => exact Refines.refl _
  | cons x xs ih =>
    simp only [List.flatMap_cons]
    exact (p x List.mem_cons_self).append (ih fun y hy => p y (List.mem_cons_of_mem _ hy))

theorem Refines.split {α : Type} {l : List α} {f : α → Dim} {g : α → List Dim}
    (p : ∀ x ∈ l, Refines [f x] (g x)) : Refines (l.map f) (l.flatMap g) := by
  induction l with
  | nil => exact Refines.refl _
  | cons x xs ih =>
    simp only [List.map_cons, List.flatMap_cons]
    exact (p x List.mem_cons_self).append (ih fun y hy => p y (List.mem_cons_of_mem _ hy))

#print axioms OnSite.counts
#print axioms Refines.onSite
#print axioms Refines.compatible
#print axioms Refines.run
end PSR
