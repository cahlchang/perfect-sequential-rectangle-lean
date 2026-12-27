import CellTransfer
import PositiveSites
import Shifted

namespace PSR.Placed
open ScaleGrid ScaleStock CellTransfer Transfer Example

/-- Each traffic term counts actual unit cells, at their original coordinates.
Both directions cannot count the same cell. -/
def Measured (q : Receipt) :=
  traffic w h q.west q.second - traffic w h q.east q.first = q.request.z ∧
  ∀ x y : Int,
    let f := hits q.west x y * hits q.second x y
    let b := hits q.east x y * hits q.first x y
    (f = 0 ∨ f = 1) ∧ (b = 0 ∨ b = 1) ∧ (f = 0 ∨ b = 0)

def Passed (q : Receipt) :=
  ∃ (x y : Int) (r : Rect) (_ : r ∈ q.west) (s : Rect) (_ : s ∈ q.second),
    0 ≤ x ∧ x < (w:Int) ∧ 0 ≤ y ∧ y < (h:Int) ∧
    cellAt r x y = 1 ∧ cellAt s x y = 1

/-- Count both directions, with multiplicity, across the entire list of
requests. This definition does not discard equal requests or locations. -/
def movements (x y : Int) : List Receipt → Int
  | [] => 0
  | q :: qs => hits q.west x y * hits q.second x y +
    hits q.east x y * hits q.first x y + movements x y qs

private theorem bounded_movements (qs : List Receipt) (x y : Int)
    (cap : ∀ q ∈ qs, hits q.before x y ≤ 1) :
    0 ≤ movements x y qs ∧ movements x y qs ≤ hits (qs.flatMap Receipt.before) x y := by
  induction qs with
  | nil => exact ⟨Int.le_refl _,Int.le_refl _⟩
  | cons q qs ih =>
    obtain ⟨lp,lt⟩ := ih (fun q m => cap q (.tail _ m))
    have u : hits (q.first ++ q.second) x y ≤ 1 :=
      Int.le_trans (Int.le_of_eq (q.identical_cells x y).symm) (cap _ List.mem_cons_self)
    rw [total_append] at u
    have le (a b : List Rect) (small : hits b x y ≤ 1) :
        hits a x y * hits b x y ≤ hits a x y := by
      have hi := Int.mul_le_mul_of_nonneg_left small (nonneg a x y)
      rwa [Int.mul_one] at hi
    have n := nonneg q.first x y
    have f := nonneg q.second x y
    rw [movements,List.flatMap_cons,total_append,Receipt.before,total_append]
    exact ⟨Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg (nonneg ..) f)
      (Int.mul_nonneg (nonneg ..) n)) lp,Int.add_le_add
        (Int.add_le_add (le _ _ (by omega)) (le _ _ (by omega))) lt⟩

private theorem cell_le {α : Type} {xs : List α} (fn : α → List Rect) {a : α} (m : a ∈ xs)
    (x y : Int) : hits (fn a) x y ≤ hits (xs.flatMap fn) x y := by
  induction xs with
  | nil => simp at m
  | cons b xs ih =>
    rw [List.flatMap_cons,total_append]
    rcases List.mem_cons.mp m with rfl|tail
    · exact Int.le_add_of_nonneg_right (nonneg ..)
    · exact Int.le_trans (ih tail) (Int.le_add_of_nonneg_left (nonneg ..))

variable {js : LabelList} {p : Plan js}

namespace WorkSite
variable (v : WorkSite p) (q : Receipt)

theorem cap (hq : q ∈ v.qs) (x y : Int) : hits q.before x y ≤ 1 := by
  have le := cell_le Receipt.before hq x y
  have t : hits v.start x y ≤ 1 :=
    Int.le_trans (Int.le_of_eq (v.start_ok.1 x y)) (cell_le_one _ _ _)
  rw [start,total_append,total_append] at t
  have a := nonneg v.loose x y
  have b := nonneg v.keep x y
  omega

/-- At any integer cell, at most one transfer in the entire construction
can use it. This includes opposite directions and repeated requests. -/
theorem once (x y : Int) :
    0 ≤ movements x y v.qs ∧ movements x y v.qs ≤ cellAt (frame w h) x y := by
  obtain ⟨lo,hi⟩ := bounded_movements v.qs x y (fun q m => v.cap q m x y)
  have cov : hits v.start x y = cellAt (frame w h) x y := v.start_ok.1 x y
  rw [start,total_append,total_append] at cov
  have a := nonneg v.loose x y
  have b := nonneg v.keep x y
  exact ⟨lo,by omega⟩

theorem before_inside (hq : q ∈ v.qs) : ∀ r ∈ q.west, inside r (frame w h) := by
  intro r hr
  have m : r ∈ q.before := List.mem_append.mpr (.inl hr)
  have mem : r ∈ v.start := List.mem_append.mpr (.inr (List.mem_append.mpr
    (.inr (List.mem_flatMap.mpr ⟨q,hq,m⟩))))
  exact v.start_ok.2.1 r mem (before_pos q r m)

theorem after_inside (hq : q ∈ v.qs) : ∀ r ∈ q.first, inside r (frame w h) := by
  intro r hr
  have m : r ∈ q.after := List.mem_append.mpr (.inl hr)
  have mem : r ∈ v.loose ++ v.result := List.mem_append.mpr (.inr (List.mem_append.mpr
    (.inr (List.mem_flatMap.mpr ⟨q,hq,m⟩))))
  exact v.finish_ok.2.1 r mem (v.outputs_positive q hq r m)

theorem measured (hq : q ∈ v.qs) : Measured q := by
  constructor
  · have e := signed (v.before_inside q hq) (v.after_inside q hq) (v.cap q hq) q.localCut
    rw [e,q.sub]
    omega
  · intro x y
    have le : hits (q.west++q.east) x y ≤ 1 := v.cap q hq x y
    have eq : hits (q.west++q.east) x y = hits (q.first++q.second) x y :=
      q.localCut.counts x y
    rw [total_append] at le
    rw [total_append,total_append] at eq
    exact (local_balance (nonneg ..) (nonneg ..) (nonneg ..) (nonneg ..) le eq).2

theorem passes (hq : q ∈ v.qs) (shift : Moved q) : Passed q := by
  have positive : 0 < traffic w h q.west q.second := by
    have e := (v.measured q hq).1
    have hp := shift.2.2.1
    have nr := traffic_nonneg w h q.east q.first
    omega
  obtain ⟨x,y,r,a,s,b,l,u⟩ := crossed positive
  have d := v.before_inside q hq r a
  change 0 ≤ r.left ∧ r.right ≤ (w:Int) ∧ 0 ≤ r.bottom ∧ r.top ≤ (h:Int) at d
  have cover := cell_eq_one.mp l
  exact ⟨x,y,r,a,s,b,by omega,by omega,by omega,by omega,l,u⟩

#print axioms once
#print axioms measured
#print axioms passes
end WorkSite
end PSR.Placed
