import Refinement

namespace PSR
open ScaleGrid

def marginHoles (x y g : Nat) : List Dim :=
  [(g+x,g),(3*g-(g+x),g+y),(3*g-g,3*g-(g+y)),(g,3*g-g)]

theorem safe_margins {x y g : Nat} (hx : x ≤ g) (hy : y ≤ g)
    (b : Dim) (hb : b ∈ marginHoles x y g) : g ≤ b.1 ∧ g ≤ b.2 := by
  simp [marginHoles] at hb
  rcases hb with rfl|rfl|rfl|rfl <;> dsimp <;> omega

/-- A centered small board has four large gaps even for a side of length 1.
Corner cancellation includes shared boundaries; no narrow strip is required. -/
theorem small_board {x y g : Nat} (hx : x ≤ g) (hy : y ≤ g) :
    Refines [sq (3*g)] ((x,y)::marginHoles x y g) := by
  let mid : Rect := ⟨g,↑(g+x : Nat),g,↑(g+y : Nat),by omega,by omega⟩
  let south : Rect := frame (g+x) g
  let east : Rect := ⟨↑(g+x : Nat),↑(3*g : Nat),0,↑(g+y : Nat),by omega,by omega⟩
  let north : Rect := ⟨g,↑(3*g : Nat),↑(g+y : Nat),↑(3*g : Nat),by omega,by omega⟩
  let west : Rect := ⟨0,g,g,↑(3*g : Nat),by omega,by omega⟩
  apply Refines.one
  refine ⟨[mid,south,east,north,west], ?_, ?_⟩
  · have a : extent mid = (x,y) := by simp [extent,mid];try omega
    have b : extent south = (g+x,g) := extent_frame _ _
    have c : extent east = (3*g-(g+x),g+y) := by simp [extent,east];try omega
    have d : extent north = (3*g-g,3*g-(g+y)) := by simp [extent,north];try omega
    have e : extent west = (g,3*g-g) := by simp [extent,west];try omega
    simp only [List.map_cons,List.map_nil,a,b,c,d,e,marginHoles]
    exact List.Perm.refl _
  · apply coversExactly_of_cornerCounts_eq
    intro i j
    simp only [sumAt,cornerAt_eq_signed_points,mid,south,east,north,west,box,sq,frame]
    omega

#print axioms small_board
#print axioms safe_margins
end PSR
