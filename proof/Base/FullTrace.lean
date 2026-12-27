import EndToEnd
import FinalRectangle

namespace PSR
open ScaleGrid Example Placed

/-- A single certificate. Every occupied shelf, transfer, and final square
belongs to the same construction. -/
theorem perfect_sequential_rectangle_with_exchange :
    2 ≤ n ∧ 0 < h ∧ h < w ∧ w*h = squareSum n ∧
    ∃ pos : Nat → Int × Int, ExchangeTrace pos ∧
      Fits n w h pos ∧ exact (frame w h) (tiles n pos) ∧
      ∀ (X : Type) [LE X] (a : Axis X) (x y : X),
        (a.closed (frame w h) x y ↔
          ∃ k, (1 ≤ k ∧ k ≤ n) ∧ a.closed (square (pos k) k) x y) ∧
        ∀ k j, (1 ≤ k ∧ k ≤ n) → (1 ≤ j ∧ j ≤ n) → k ≠ j →
          ¬ (a.interior (square (pos k) k) x y ∧ a.interior (square (pos j) j) x y) := by
  obtain ⟨pos,trace,cover⟩ := from_inside Fixed.interior
  obtain ⟨count,hp,large⟩ := nondegenerate
  have fits := fits_of_exact cover
  refine ⟨count,hp,large,frame_area,pos,trace,fits,cover,?_⟩
  intro X _ a x y
  exact ⟨a.closed_union (Nat.lt_trans hp large) hp cover x y,
    fun k j hk hj ne => a.disjoint (fits.2 k j hk hj ne) x y⟩

theorem rectangle_via_exchange : FullRectangle n w h := by
  obtain ⟨c,d,e,f,p,_,g,i,j⟩ := perfect_sequential_rectangle_with_exchange
  exact ⟨c,d,e,f,p,g,i,j⟩

#print axioms perfect_sequential_rectangle_with_exchange
#print axioms rectangle_via_exchange
#check perfect_sequential_rectangle_with_exchange
end PSR
