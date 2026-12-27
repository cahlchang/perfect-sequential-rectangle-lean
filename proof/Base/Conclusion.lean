import Inventory
import Rules
import Supply

namespace PSR.Example
open ScaleStock Transfer Shelves

/-- A list of dimensions for the primary boards and internal holes. -/
structure Plan (js : LabelList) where
  p : Int
  ts : List Nat
  D : Nat
  boards : List Board
  holes : List Dim
  sites : List Dim
  usable : SafeScales n ts (stages.flatMap js) p
  nonempty : ts ≠ []
  margin : Margin w h gapScale D (boards.map Board.size)
  inventory : (boards.flatMap Board.contents).Perm (inputs ts js ++ (sites ++ holes))

/-- A plan must cover every actual shelf-gap list of the given area, without
knowing coordinates or signs of the top-level integer flow in advance. -/
def BeforeFlow {js : LabelList} (v : Plan js) :=
  ∀ gaps, Wide gapScale gaps → area (v.boards.map Board.size) + area gaps = w*h →
    ∃ (m : Demand) (a : Account) (carry : List Request) (s : Banks m (keys stages v.ts) a carry),
      Cuts (v.sites ++ v.holes ++ gaps)
        (initial (keys stages v.ts) a carry ++ s.edges.flatMap (fun e => (s.bank e).bays))

def GlobalData : Prop := ∀ js, Examples js → ∃ v : Plan js, BeforeFlow v

theorem make_boards (data : GlobalData) : BoardData := by
  intro js info
  obtain ⟨v,prepare⟩ := data js info
  refine ⟨v.p,v.ts,v.D,v.boards,v.holes,v.sites,v.usable,v.nonempty,v.margin,v.inventory,?_⟩
  intro gaps good eq
  obtain ⟨m,a,carry,s,cuts⟩ := prepare gaps good eq
  obtain ⟨es,ok,h⟩ := distribute m s
  refine ⟨a,es,ok,?_⟩
  rw [h]
  exact cuts.sound

/-- The end-to-end implication. The two input propositions are not discharged. -/
theorem conditional_rectangle (inner : LocalData) (outer : GlobalData) :
    FullRectangle n w h :=
  from_construction (prepare_of_data inner) (board_of_data (make_boards outer))

#print axioms make_boards
#print axioms conditional_rectangle
#check conditional_rectangle
end PSR.Example
