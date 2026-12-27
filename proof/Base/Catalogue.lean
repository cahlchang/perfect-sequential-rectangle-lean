import Target

namespace PSR.Catalogue
open ScaleGrid

abbrev Tile := Nat × Nat × Nat
abbrev Point := Nat × Nat
def rect (r : Tile) := square (r.1,r.2.1) r.2.2
def sides (rs : List Tile) := rs.map fun r => r.2.2
def plus (r : Tile) : List Point := [(r.1,r.2.1),(r.1+r.2.2,r.2.1+r.2.2)]
def minus (r : Tile) : List Point := [(r.1,r.2.1+r.2.2),(r.1+r.2.2,r.2.1)]
def evalPt (x y : Int) (p : Point) := pointCorner p.1 p.2 x y
def tally (x y : Int) (ps : List Point) := (ps.map (evalPt x y)).sum

theorem tally_perm (x y : Int) {ps qs : List Point} (h : ps.Perm qs) :
    tally x y ps = tally x y qs := by
  unfold tally
  induction h with
  | nil => rfl
  | cons _ _ ih => simp only [List.map_cons,List.sum_cons,ih]
  | swap => simp only [List.map_cons,List.sum_cons]; omega
  | trans _ _ h k => exact h.trans k

theorem corners (r : Tile) (x y : Int) : cornerAt (rect r) x y =
    tally x y (plus r) - tally x y (minus r) := by
  rw [cornerAt_eq_signed_points]
  simp [tally, plus, minus, evalPt, rect, square]
  <;> omega

theorem tile_sum (rs : List Tile) (x y : Int) :
    sumAt (fun r => cornerAt r x y) (rs.map rect) =
      tally x y (rs.flatMap plus) - tally x y (rs.flatMap minus) := by
  induction rs with
  | nil => simp [tally,sumAt]
  | cons r rs ih =>
    simp only [List.map_cons, sumAt, corners, ih, List.flatMap_cons, tally,
      List.map_append, List.sum_append]
    omega

def ordered (x y : Point) := decide (x.1 < y.1 ∨ (x.1 = y.1 ∧ x.2 ≤ y.2))
def place (a : Point) : List Point → List Point
  | [] => [a]
  | b :: bs => if ordered a b then a :: b :: bs else b :: place a bs

def sort : List Point → List Point
  | [] => []
  | x :: xs => place x (sort xs)

theorem place_perm (a : Point) (l : List Point) : (place a l).Perm (a :: l) := by
  induction l with
  | nil => exact List.Perm.refl _
  | cons b bs ih =>
    rw [place]
    split
    · exact List.Perm.refl _
    · exact (ih.cons b).trans (.swap _ _ _)

theorem sort_perm (l : List Point) : (sort l).Perm l := by
  induction l with
  | nil => exact List.Perm.refl _
  | cons a as ih => exact (place_perm a (sort as)).trans (ih.cons a)

def consistent (w : Nat) (rs : List Tile) : Prop :=
  sort (rs.flatMap plus ++ minus (0,0,w)) =
  sort (rs.flatMap minus ++ plus (0,0,w))

theorem as_cut (w : Nat) (rs : List Tile) (check : consistent w rs) :
    Refines [sq w] ((sides rs).map sq) := by
  apply Refines.one
  refine ⟨rs.map rect, ?_, ?_⟩
  · simp [rect, sides, List.map_map, Function.comp_def]
  apply coversExactly_of_cornerCounts_eq
  intro x y
  have left := sort_perm (rs.flatMap plus ++ minus (0,0,w))
  have right := sort_perm (rs.flatMap minus ++ plus (0,0,w))
  unfold consistent at check
  rw [check] at left
  have h := tally_perm x y (left.symm.trans right)
  have border : box (sq w) = rect (0,0,w) := by simp [box,sq,frame,rect,square]
  rw [tile_sum,border,corners]
  simp only [tally, List.map_append,List.sum_append] at h ⊢
  omega

def Checked (w : Nat) (rs : List Tile) : Prop :=
  (sides rs).length = 27 ∧ (sides rs).Nodup ∧
  (∀ s ∈ sides rs, 0 < s ∧ s < w) ∧ Refines [sq w] ((sides rs).map sq)

theorem of_test (w : Nat) (rs : List Tile)
    (n : (sides rs).length = 27) (d : (sides rs).Nodup)
    (b : ∀ s ∈ sides rs, 0 < s ∧ s < w) (v : consistent w rs) :
    Checked w rs := ⟨n, d, b, as_cut w rs v⟩

#print axioms as_cut
end PSR.Catalogue
