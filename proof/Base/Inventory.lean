import Outer
import Mixed
import Uniform
import SmallBoard

namespace PSR.Example
open ScaleStock Transfer

/-- A board is specified by its numerical data. A single small board is
enclosed by four rectangles whose short sides are at least the gap scale. -/
inductive Board where
  | plain (r : Dim)
  | small (x y g : Nat) (hx : x ≤ g) (hy : y ≤ g)
  | mixed (p : Mixed.Pattern) (s : Nat) (good : Mixed.BlockBounds p s)
  | regular (k first step tau : Nat) (pos : 0 < k) (odd : k % 2 = 1)
      (budget : k^3*step ≤ tau)

def Board.size : Board → Dim
  | .plain r => r
  | .small _ _ g _ _ => sq (3*g)
  | .mixed p _ _ => Mixed.boardDims p
  | .regular k first _ tau _ _ _ => Uniform.boardDim k first tau

def Board.contents : Board → List Dim
  | .plain r => [r]
  | .small x y g _ _ => (x,y)::marginHoles x y g
  | .mixed _ _ good => (Mixed.blockPieces good).map extent
  | .regular k first step tau pos _ h =>
    Uniform.squareDims k first step ++ Uniform.collarDims k first step tau pos h

theorem Board.realize (b : Board) : Refines [b.size] b.contents := by
  cases b with
  | plain => exact Refines.refl _
  | small x y g hx hy => exact small_board hx hy
  | mixed p s h => exact Mixed.block_refines h
  | regular k first step tau pos odd h => exact Uniform.block_refines k first step tau pos odd h

theorem board_cut (bs : List Board) : Refines (bs.map Board.size) (bs.flatMap Board.contents) :=
  Refines.split (fun b _ => b.realize)

/-- For this input the only link to the arrangement of the ordinary squares
is an equality of lists up to permutation, with multiplicities. -/
def BoardData : Prop :=
  ∀ js, Examples js → ∃ (p : Int) (ts : List Nat) (D : Nat)
    (bs : List Board) (holes sites : List Dim),
      SafeScales n ts (stages.flatMap js) p ∧ ts ≠ [] ∧
      Margin w h gapScale D (bs.map Board.size) ∧
      (bs.flatMap Board.contents).Perm (inputs ts js ++ (sites ++ holes)) ∧
      CanAllocate ⟨p,ts,D,bs.map Board.size,holes,sites⟩

theorem board_of_data (b : BoardData) : BoardTask := by
  intro js ok
  obtain ⟨p,ts,D,bs,holes,sites,safe,ne,m,perm,alloc⟩ := b js ok
  exact ⟨_,⟨safe,ne,m,(board_cut bs).trans (Refines.perm perm)⟩,alloc⟩

#print axioms Board.realize
#print axioms board_of_data
end PSR.Example
