import Effective

namespace Independent

/-- A real number is a nonempty proper lower set of rationals with no largest member. -/
structure Cut where
  lower : Rat → Prop
  nonempty : ∃ q, lower q
  proper : ∃ q, ¬ lower q
  downward : ∀ {p q : Rat}, p ≤ q → lower q → lower p
  noLargest : ∀ {p : Rat}, lower p → ∃ q, lower q ∧ p < q

instance : LE Cut := ⟨fun a b => ∀ q, a.lower q → b.lower q⟩

instance : LT Cut := ⟨fun a b => a ≤ b ∧ ¬ b ≤ a⟩

private theorem rationalBetween {p q : Rat} (ordered : p < q) :
    ∃ r : Rat, r < q ∧ p < r := by
  have positive : 0 < (1 : Rat) + 1 := by
    have castPositive := Rat.natCast_pos.mpr (show 0 < 1 + 1 by decide)
    rw [Rat.natCast_add] at castPositive
    exact castPositive
  refine ⟨(p + q) / (1 + 1), (Rat.div_lt_iff positive).mpr ?_,
    (Rat.lt_div_iff positive).mpr ?_⟩
  · rw [Rat.mul_add, Rat.mul_one]
    exact Rat.add_lt_add_right.mpr ordered
  · rw [Rat.mul_add, Rat.mul_one]
    exact Rat.add_lt_add_left.mpr ordered

def ofInt (z : Int) : Cut where
  lower q := q < (z : Rat)
  nonempty := ⟨((z - 1 : Int) : Rat), Rat.intCast_lt_intCast.mpr (by omega)⟩
  proper := ⟨(z : Rat), Rat.lt_irrefl⟩
  downward := fun earlier below =>
    Rat.not_le.mp (fun reverse => Rat.not_le.mpr below (Rat.le_trans reverse earlier))
  noLargest := rationalBetween

structure Point where
  x : Cut
  y : Cut

structure GridPoint where
  x : Int
  y : Int

def closedRectangle (lower upper : GridPoint) (p : Point) : Prop :=
  ofInt lower.x ≤ p.x ∧ p.x ≤ ofInt upper.x ∧
  ofInt lower.y ≤ p.y ∧ p.y ≤ ofInt upper.y

def squareUpper (corner : GridPoint) (side : Nat) : GridPoint :=
  ⟨corner.x + (side : Int), corner.y + (side : Int)⟩

def closedSquare (corner : GridPoint) (side : Nat) (p : Point) : Prop :=
  closedRectangle corner (squareUpper corner side) p

def interiorSquare (corner : GridPoint) (side : Nat) (p : Point) : Prop :=
  ofInt corner.x < p.x ∧ p.x < ofInt (squareUpper corner side).x ∧
  ofInt corner.y < p.y ∧ p.y < ofInt (squareUpper corner side).y

def Fits (width height : Nat) (corner : GridPoint) (side : Nat) : Prop :=
  0 ≤ corner.x ∧ (squareUpper corner side).x ≤ (width : Int) ∧
  0 ≤ corner.y ∧ (squareUpper corner side).y ≤ (height : Int)

abbrev SideLength (n : Nat) := {k : Nat // 1 ≤ k ∧ k ≤ n}

private def toSource (a : Cut) : PSR.RealCut where
  lower := a.lower
  inhabited := a.nonempty
  proper := a.proper
  downward := a.downward
  rounded := a.noLargest

private theorem sourceInterior (corner : GridPoint) (side : Nat) (p : Point)
    (inside : interiorSquare corner side p) :
    PSR.RealCut.endpoint corner.x < toSource p.x ∧
    toSource p.x < PSR.RealCut.endpoint (squareUpper corner side).x ∧
    PSR.RealCut.endpoint corner.y < toSource p.y ∧
    toSource p.y < PSR.RealCut.endpoint (squareUpper corner side).y := by
  obtain ⟨left, right, bottom, top⟩ := inside
  exact ⟨left.2, right.2, bottom.2, top.2⟩

/-- An integer rectangle of unequal sides is tiled by one square of each side length from 1 to n. -/
theorem prize :
    ∃ (n width height : Nat) (corner : SideLength n → GridPoint),
      2 ≤ n ∧ 0 < height ∧ height < width ∧
      (∀ k, Fits width height (corner k) k.val) ∧
      (∀ p : Point,
        closedRectangle ⟨0, 0⟩ ⟨(width : Int), (height : Int)⟩ p ↔
        ∃ k, closedSquare (corner k) k.val p) ∧
      (∀ (i j : SideLength n) (p : Point), i ≠ j →
        ¬ (interiorSquare (corner i) i.val p ∧ interiorSquare (corner j) j.val p)) := by
  obtain ⟨_, n, width, height, _, _, _, _, many, positive, nonsquare, _,
    x, y, _, fits, _, geometry⟩ := PSR.rectangle_with_effective_transfers
  let corner (k : SideLength n) : GridPoint := ⟨x k.val, y k.val⟩
  refine ⟨n, width, height, corner, many, positive, nonsquare, ?_, ?_, ?_⟩
  · intro k
    exact fits k.val k.property
  · intro p
    have cover := (geometry (toSource p.x) (toSource p.y)).1
    constructor
    · intro inside
      obtain ⟨k, range, tile⟩ := cover.mp inside
      exact ⟨⟨k, range⟩, tile⟩
    · rintro ⟨k, tile⟩
      exact cover.mpr ⟨k.val, k.property, tile⟩
  · intro i j p different overlap
    have distinct : i.val ≠ j.val := fun equal => different (Subtype.ext equal)
    exact (geometry (toSource p.x) (toSource p.y)).2
      i.val j.val i.property j.property distinct
      ⟨sourceInterior (corner i) i.val p overlap.1,
       sourceInterior (corner j) j.val p overlap.2⟩

end Independent
