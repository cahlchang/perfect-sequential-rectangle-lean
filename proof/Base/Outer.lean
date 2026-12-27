import Sites
import Shelves
import Schedule
import Boundary

namespace PSR
open ScaleStock Transfer Shelves

/-- Numerical and order hypotheses for enlarged boards, before layout. -/
structure Margin (W H G D : Nat) (boards : List Dim) : Prop where
  roomX : D < W
  roomY : D + G ≤ H
  low : G ≤ D
  descending : Desc boards
  enough : Wide G boards
  boundX : ∀ b ∈ boards, b.1+G ≤ D
  boundY : Below G D boards
  slack : ∃ F extra, cost G boards + F ≤ W*H + extra ∧
    2*extra ≤ F ∧ 2*((W+H)*(D+G)) ≤ F

theorem shelf_exists {W H G D : Nat} {boards : List Dim} (m : Margin W H G D boards) :
    ∃ gaps, Wide G gaps ∧ area boards + area gaps = W*H ∧ Refines [(W,H)] (boards++gaps) := by
  obtain ⟨F,extra,p,q,r⟩ := m.slack
  have budget := ScaleBounds.shelfArea_sufficient_of_halves W H D G (cost G boards)
    F extra (Nat.le_of_lt m.roomX) m.roomY p q r
  obtain ⟨gaps,ok,c⟩ := fill m.roomX m.low m.roomY m.descending m.enough m.boundX m.boundY budget
  exact ⟨gaps,ok,by rw [← add_areas];exact (c.run (fills_box _)).area_eq,c⟩

namespace Example

def gapScale := 1000*33*(2^33)*topT*topL

def inputs (ts : List Nat) (js : LabelList) :=
  (ordinary n (saved ts (stages.flatMap js))).map sq

def Examples (js : LabelList) : Prop :=
  (stages.flatMap js).Nodup ∧ (∀ j ∈ stages.flatMap js, 0 < j) ∧
  (stages.flatMap js).length < 2^7520 ∧
  (∀ j ∈ stages.flatMap js, j < 2^395001) ∧
  (∀ d ∈ stages, ((js d).map fun k => k*k).sum = (wide*L d)^2)

/-- The upstream placement owes a board inventory with an area bound, not
a packing of these boards into the target rectangle. 'holes' includes the
internal gaps of boards. 'sites' lists the places allocated to the stock. -/
structure Inventory where
  p : Int
  ts : List Nat
  D : Nat
  boards : List Dim
  holes : List Dim
  sites : List Dim

def InventoryOK (js : LabelList) (v : Inventory) :=
  SafeScales n v.ts (stages.flatMap js) v.p ∧ v.ts ≠ [] ∧
  Margin w h gapScale v.D v.boards ∧
  Refines v.boards (inputs v.ts js ++ (v.sites ++ v.holes))

/-- No demand or arrangement of individual stock squares is presumed here.
Only pre-transfer geometry and the ledger of transfers enter this predicate. -/
def CanAllocate (v : Inventory) :=
  ∀ gaps, Wide gapScale gaps → area v.boards + area gaps = w*h →
    ∃ a es, Balanced (keys stages v.ts) a es ∧
      Refines (v.sites ++ v.holes ++ gaps) (initial (keys stages v.ts) a es)

def BoardTask : Prop :=
  ∀ js, Examples js → ∃ v, InventoryOK js v ∧ CanAllocate v

theorem outer_of_boards (boards : BoardTask) : ExternalTask := by
  intro js unique pos length bound sum
  obtain ⟨v,⟨safe,_,m,cut⟩,allocate⟩ := boards js ⟨unique,pos,length,bound,sum⟩
  obtain ⟨gaps,good,eq,base⟩ := shelf_exists m
  obtain ⟨a,es,paid,change⟩ := allocate gaps good eq
  have nd := unique_keys (ds:=stages) (range_unique ..) safe.unique
  obtain ⟨jobs,ok,setup⟩ := final_rooms nd paid safe.positive
  refine ⟨v.p,v.ts,jobs,safe,ok,base.trans ((cut.right gaps).trans ?_)⟩
  rw [List.append_assoc]
  exact (change.trans setup).left _

/-- Conditional closing theorem. The two hypotheses are separate existence
problems. Neither is supplied as a hidden field or as a new axiom. -/
theorem from_construction (piece : Words.PrepareTask) (boards : BoardTask) :
    FullRectangle n w h :=
  closed_equivalence.mpr (reduce (Words.inside_of_prepare piece) (outer_of_boards boards))

#print axioms shelf_exists
#print axioms outer_of_boards
#print axioms from_construction
#check from_construction
end Example
end PSR
