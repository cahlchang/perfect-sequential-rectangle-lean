import StaggeredWalls
import Refinement

namespace PSR.Uniform

open ScaleGrid ScaleCollar ScaleStaggered ScaleStaggeredBoard ScaleStaggeredWalls

def boardDim (k first tau : Nat) : Dim := sq (k * first + 16 * tau)

theorem box_eq_frame (k first tau : Nat) :
    box (boardDim k first tau) = squareFrame k first tau := by
  have width : ((k * first + 16 * tau : Nat) : Int) = boardWidth k first tau := by
    simp [boardWidth, Int.natCast_add, Int.natCast_mul]
  simp [box, boardDim, sq, frame, squareFrame, width]

def grid (k first step tau : Nat) (positive : 0 < k) (budget : k ^ 3 * step ≤ tau) :
    Grid (k + 1) (k + 1) :=
  board k first step positive (squareFrame k first tau) (8 * (tau : Int)) (8 * (tau : Int))
    (square_wall_bounds k first step tau budget)

def middle {k : Nat} (i : Fin k) : Fin (k + 2) := ⟨i.val + 1, by have h := i.isLt; omega⟩

private theorem padded_range (k : Nat) :
    List.finRange (k + 2) = 0 :: (List.finRange k).map middle ++ [Fin.last (k + 1)] := by
  rw [List.finRange_succ_last (n := k + 1), List.finRange_succ (n := k)]
  simp only [List.map_cons, List.map_map, List.cons_append]
  rfl

def innerPoints (k : Nat) : List (Fin k × Fin k) :=
  (List.finRange k).flatMap fun c => (List.finRange k).map fun a => (a, c)

def innerRects {k : Nat} (g : Grid (k + 1) (k + 1)) : List Rect :=
  (innerPoints k).map fun z => g.cell (middle z.1) (middle z.2)

/-- Each wall row includes its two corners, and each interior row contributes its two ends. -/
def collarRects {k : Nat} (g : Grid (k + 1) (k + 1)) : List Rect :=
  (List.finRange (k + 2)).map (fun i => g.cell i 0) ++
  (List.finRange (k + 2)).map (fun i => g.cell i (Fin.last (k + 1))) ++
  (List.finRange k).flatMap (fun c => [g.cell 0 (middle c), g.cell (Fin.last (k + 1)) (middle c)])

private theorem strips_split {α β : Type} (rows : List α) (left right : α → β) (core : α → List β) :
    (rows.flatMap fun c => left c :: (core c ++ [right c])).Perm
      (rows.flatMap core ++ rows.flatMap fun c => [left c, right c]) := by
  induction rows with
  | nil => exact List.Perm.refl _
  | cons c rows ih =>
    simp only [List.flatMap_cons]
    have row : (left c :: (core c ++ [right c])).Perm (core c ++ [left c, right c]) :=
      List.perm_middle.symm
    exact (row.append ih).trans (by
      simpa only [List.append_assoc] using
        (List.perm_append_comm_assoc [left c, right c] (rows.flatMap core)
          (rows.flatMap fun j => [left j, right j])).append_left (core c))

theorem cells_split {k : Nat} (g : Grid (k + 1) (k + 1)) :
    g.cells.Perm (innerRects g ++ collarRects g) := by
  let row (j : Fin (k + 2)) := (List.finRange (k + 2)).map fun i => g.cell i j
  let inner (c : Fin k) := (List.finRange k).map fun a => g.cell (middle a) (middle c)
  let rim (c : Fin k) := [g.cell 0 (middle c), g.cell (Fin.last (k + 1)) (middle c)]
  have row_split (c : Fin k) : row (middle c) = g.cell 0 (middle c) ::
      (inner c ++ [g.cell (Fin.last (k + 1)) (middle c)]) := by
    unfold row inner
    rw [padded_range]
    simp [List.map_map, Function.comp_def]
  have inside : innerRects g = (List.finRange k).flatMap inner := by
    simp [innerRects, innerPoints, inner, List.map_flatMap, List.map_map, Function.comp_def]
  change ((List.finRange (k + 2)).flatMap row).Perm
    (innerRects g ++ (row 0 ++ row (Fin.last (k + 1)) ++ (List.finRange k).flatMap rim))
  conv => lhs; rw [padded_range]
  simp only [List.cons_append, List.flatMap_cons, List.flatMap_append, List.flatMap_map,
    List.flatMap_nil, List.append_nil]
  simp only [row_split, inside]
  have split := strips_split (List.finRange k) (fun c => g.cell 0 (middle c))
    (fun c => g.cell (Fin.last (k + 1)) (middle c)) inner
  refine ((split.append_right (row (Fin.last (k + 1)))).append_left (row 0)).trans ?_
  simp only [List.append_assoc]
  exact (List.perm_append_comm_assoc (row 0) ((List.finRange k).flatMap inner)
    (((List.finRange k).flatMap rim) ++ row (Fin.last (k + 1)))).trans
      (by simpa only [List.append_assoc] using
        (List.perm_append_comm (l₁ := (List.finRange k).flatMap rim)
          (l₂ := row (Fin.last (k + 1)))).append_left
            ((List.finRange k).flatMap inner ++ row 0))

private theorem finRange_nodup (n : Nat) : (List.finRange n).Nodup := by
  apply List.nodup_iff_eq_of_getElem_eq.mpr
  intro i j hi hj equal
  simpa using congrArg Fin.val equal

private theorem innerPoints_nodup (k : Nat) : (innerPoints k).Nodup := by
  unfold innerPoints
  rw [List.nodup_iff_pairwise_ne, List.pairwise_flatMap]
  constructor
  · intro c _
    exact (finRange_nodup k).map _ fun a b different eq => different (congrArg Prod.fst eq)
  · exact (finRange_nodup k).imp (by
      intro c d different x hx y hy eq
      obtain ⟨a, _, rfl⟩ := List.mem_map.mp hx
      obtain ⟨b, _, rfl⟩ := List.mem_map.mp hy
      exact different (congrArg Prod.snd eq))

theorem ranks_cover (k : Nat) (odd : k % 2 = 1) :
    ((innerPoints k).map (rank k)).Perm (List.finRange (k * k)) := by
  have bij := rank_bijective k odd
  have nodup : ((innerPoints k).map (rank k)).Nodup :=
    (innerPoints_nodup k).map _ fun a b different eq => different (bij.1 a b eq)
  apply (List.perm_ext_iff_of_nodup nodup (finRange_nodup (k * k))).mpr
  intro i
  constructor
  · intro _
    exact List.mem_finRange i
  · intro _
    obtain ⟨z, depth⟩ := bij.2 i
    apply List.mem_map.mpr
    refine ⟨z, ?_, depth⟩
    exact List.mem_flatMap.mpr ⟨z.2, List.mem_finRange _, List.mem_map.mpr
      ⟨z.1, List.mem_finRange _, by cases z; rfl⟩⟩

def squareDims (k first step : Nat) : List Dim :=
  (List.finRange (k * k)).map fun i => sq (first + step * i.val)

theorem inner_extent (k first step tau : Nat) (positive : 0 < k) (budget : k ^ 3 * step ≤ tau)
    (a c : Fin k) :
    extent ((grid k first step tau positive budget).cell (middle a) (middle c)) =
      sq (first + step * (rank k (a, c)).val) := by
  let r := (grid k first step tau positive budget).cell (middle a) (middle c)
  have h := inner_cell_dimensions k first step positive (squareFrame k first tau)
    (8 * (tau : Int)) (8 * (tau : Int)) (square_wall_bounds k first step tau budget) a c a.isLt c.isLt
  change r.right - r.left = side k first step a c ∧ r.top - r.bottom = side k first step a c at h
  have sideCast : side k first step a c = ((first + step * (rank k (a, c)).val : Nat) : Int) := by
    simp [side, rank, Int.natCast_add, Int.natCast_mul]
  apply Prod.ext
  · exact Int.ofNat_inj.mp ((extent_x r).trans (h.1.trans sideCast))
  · exact Int.ofNat_inj.mp ((extent_y r).trans (h.2.trans sideCast))

theorem inner_dims_perm (k first step tau : Nat) (positive : 0 < k) (odd : k % 2 = 1)
    (budget : k ^ 3 * step ≤ tau) :
    ((innerRects (grid k first step tau positive budget)).map extent).Perm (squareDims k first step) := by
  have ranks := (ranks_cover k odd).map (fun i => sq (first + step * i.val))
  simpa [innerRects, squareDims, List.map_map, Function.comp_def, inner_extent] using ranks

def collarDims (k first step tau : Nat) (positive : 0 < k) (budget : k ^ 3 * step ≤ tau) : List Dim :=
  (collarRects (grid k first step tau positive budget)).map extent

theorem block_exact (k first step tau : Nat) (positive : 0 < k) (budget : k ^ 3 * step ≤ tau) :
    exact (box (boardDim k first tau)) (grid k first step tau positive budget).cells := by
  rw [box_eq_frame]
  exact square_board_covers k first step tau positive budget

theorem block_refines (k first step tau : Nat) (positive : 0 < k) (odd : k % 2 = 1)
    (budget : k ^ 3 * step ≤ tau) :
    Refines [boardDim k first tau] (squareDims k first step ++ collarDims k first step tau positive budget) := by
  apply Refines.one
  refine ⟨(grid k first step tau positive budget).cells, ?_, block_exact k first step tau positive budget⟩
  have split := (cells_split (grid k first step tau positive budget)).map extent
  rw [List.map_append] at split
  exact split.trans ((inner_dims_perm k first step tau positive odd budget).append_right _)

theorem collar_count {k : Nat} (g : Grid (k + 1) (k + 1)) :
    (collarRects g).length = 4 * k + 4 := by
  have twos (l : List (Fin k)) : (l.map (fun _ => (2 : Nat))).sum = 2*l.length := by
    induction l with
    | nil => rfl
    | cons a as ih => rw [List.map_cons,List.sum_cons,ih,List.length_cons,Nat.mul_succ,Nat.add_comm]
  simp [collarRects, List.length_flatMap, twos]
  omega

/-- The wall-normal width is controlled by tau, and the tangential width by the first side. -/
def AxisBounds (k first tau i : Nat) (span : Int) : Prop :=
  if i = 0 ∨ i = k + 1 then 6 * (tau : Int) ≤ span ∧ span ≤ 10 * (tau : Int)
  else (first : Int) ≤ span ∧ span ≤ 2 * (first : Int)

private theorem padded_axis_bounds (k first tau : Nat) (positive : 0 < k) (cut : Nat → Nat → Int)
    (ends : ∀ c < k, EndMargins k first tau (cut c))
    (inside : ∀ a c, a < k → c < k → (first : Int) ≤ cut c (a + 1) - cut c a ∧
      cut c (a + 1) - cut c a ≤ 2 * (first : Int))
    (i j : Nat) (hi : i < k + 2) :
    AxisBounds k first tau i
      (paddedCut k 0 (boardWidth k first tau) cut (i + 1) j -
        paddedCut k 0 (boardWidth k first tau) cut i j) := by
  have lineBound : innerLine k j < k :=
    Nat.lt_of_le_of_lt (Nat.min_le_right ..) (by omega)
  have wall := ends (innerLine k j) lineBound
  unfold EndMargins at wall
  by_cases firstIndex : i = 0
  · subst i
    have ne : 1 ≠ k + 2 := by omega
    simpa [AxisBounds, paddedCut, ne] using And.intro wall.1 wall.2.1
  · by_cases lastIndex : i = k + 1
    · subst i
      have ne : k + 1 ≠ k + 2 := by omega
      simpa [AxisBounds, paddedCut, ne] using wall.2.2
    · have inner := inside (i - 1) (innerLine k j) (by omega) lineBound
      have iHigh : i ≠ k + 2 := by omega
      have iNextHigh : i + 1 ≠ k + 2 := by omega
      have prev : i - 1 + 1 = i := by omega
      simpa [AxisBounds, paddedCut, firstIndex, lastIndex, iHigh, iNextHigh, prev] using inner

private theorem side_range (k first step tau : Nat) (positive : 0 < k) (budget : k ^ 3 * step ≤ tau)
    (small : tau ≤ first) {a c : Nat} (ha : a < k) (hc : c < k) :
    (first : Int) ≤ side k first step a c ∧ side k first step a c ≤ 2 * (first : Int) := by
  have error := side_error first step ha hc
  have h : k ^ 2 * step ≤ first :=
    Nat.le_trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right positive (by decide : 2 ≤ 3)))
      (Nat.le_trans budget small)
  change 0 ≤ side k first step a c - (first : Int) ∧
    side k first step a c - (first : Int) ≤ ((k ^ 2 * step : Nat) : Int) at error
  omega

theorem grid_spans (k first step tau : Nat) (positive : 0 < k) (budget : k ^ 3 * step ≤ tau)
    (small : tau ≤ first) (i j : Fin (k + 2)) :
    let dims := extent ((grid k first step tau positive budget).cell i j)
    AxisBounds k first tau i.val (dims.1 : Int) ∧ AxisBounds k first tau j.val (dims.2 : Int) := by
  dsimp only
  rw [extent_x, extent_y]
  have hspan (a c : Nat) (ha : a < k) (hc : c < k) :
      (first : Int) ≤ rowCut k first step (rowStart k first step (8 * (tau : Int))) c (a + 1) -
        rowCut k first step (rowStart k first step (8 * (tau : Int))) c a ∧
      rowCut k first step (rowStart k first step (8 * (tau : Int))) c (a + 1) -
        rowCut k first step (rowStart k first step (8 * (tau : Int))) c a ≤ 2 * (first : Int) := by
    have h := side_range k first step tau positive budget small ha hc
    simp only [rowCut]
    omega
  have vspan (c a : Nat) (hc : c < k) (ha : a < k) :
      (first : Int) ≤ columnCut k first step (columnStart k first step (8 * (tau : Int))) a (c + 1) -
        columnCut k first step (columnStart k first step (8 * (tau : Int))) a c ∧
      columnCut k first step (columnStart k first step (8 * (tau : Int))) a (c + 1) -
        columnCut k first step (columnStart k first step (8 * (tau : Int))) a c ≤ 2 * (first : Int) := by
    have h := side_range k first step tau positive budget small ha hc
    simp only [columnCut]
    omega
  exact ⟨padded_axis_bounds k first tau positive _ (fun c hc => row_end_margins first step tau hc budget)
      hspan i.val j.val i.isLt,
    padded_axis_bounds k first tau positive _ (fun a ha => column_end_margins first step tau ha budget)
      vspan j.val i.val j.isLt⟩

private theorem collar_member {k : Nat} {g : Grid (k + 1) (k + 1)} {r : Rect}
    (seen : r ∈ collarRects g) : ∃ i j, r = g.cell i j := by
  unfold collarRects at seen
  rcases List.mem_append.mp seen with rows | sides
  · rcases List.mem_append.mp rows with bottom | top
    · obtain ⟨i, _, hit⟩ := List.mem_map.mp bottom
      exact ⟨i, 0, hit.symm⟩
    · obtain ⟨i, _, hit⟩ := List.mem_map.mp top
      exact ⟨i, Fin.last (k + 1), hit.symm⟩
  · obtain ⟨c, _, hit⟩ := List.mem_flatMap.mp sides
    rcases List.mem_cons.mp hit with left | right
    · exact ⟨0, middle c, left⟩
    · exact ⟨Fin.last (k + 1), middle c, List.mem_singleton.mp right⟩

theorem collar_dim_range (k first step tau low high : Nat)
    (positive : 0 < k) (budget : k ^ 3 * step ≤ tau) (small : tau ≤ first)
    (lowWall : low ≤ 6 * tau) (lowSide : low ≤ first)
    (highWall : 10 * tau ≤ high) (highSide : 2 * first ≤ high)
    (d : Dim) (member : d ∈ collarDims k first step tau positive budget) :
    low ≤ d.1 ∧ d.1 ≤ high ∧ low ≤ d.2 ∧ d.2 ≤ high := by
  obtain ⟨r, rim, rfl⟩ := List.mem_map.mp member
  obtain ⟨i, j, rfl⟩ := collar_member rim
  obtain ⟨spanX, spanY⟩ := grid_spans k first step tau positive budget small i j
  unfold AxisBounds at spanX spanY
  split at spanX <;> split at spanY <;> omega

theorem collar_above_gap (k first step G : Nat) (positive : 0 < k) (large : G ≤ first)
    (budget : k ^ 3 * step ≤ min first G) (d : Dim)
    (member : d ∈ collarDims k first step (min first G) positive budget) :
    G ≤ d.1 ∧ G ≤ d.2 := by
  have same : min first G = G := Nat.min_eq_right large
  have bounds := collar_dim_range k first step (min first G) G (10 * first) positive budget
    (Nat.min_le_left ..) (by omega) large (by omega) (by omega) d member
  exact ⟨bounds.1, bounds.2.2.1⟩

theorem collar_small_stage (k first step G stage nextStage : Nat) (positive : 0 < k)
    (small : first < G) (fromStage : stage ≤ first) (belowNext : first < nextStage)
    (factor : nextStage ≤ 3 * stage) (budget : k ^ 3 * step ≤ min first G) (d : Dim)
    (member : d ∈ collarDims k first step (min first G) positive budget) :
    stage ≤ d.1 ∧ d.1 ≤ 30 * stage ∧ stage ≤ d.2 ∧ d.2 ≤ 30 * stage := by
  have same : min first G = first := Nat.min_eq_left (by omega)
  exact collar_dim_range k first step (min first G) stage (30 * stage) positive budget
    (Nat.min_le_left ..) (by omega) fromStage (by omega) (by omega) d member

theorem board_above_gap (k first tau s G : Nat) (small : s ≤ first) (large : G < k * s) :
    G < (boardDim k first tau).1 ∧ G < (boardDim k first tau).2 := by
  have h := Nat.mul_le_mul_left k small
  change G < k * first + 16 * tau ∧ G < k * first + 16 * tau
  omega

#print axioms cells_split
#print axioms ranks_cover
#print axioms inner_extent
#print axioms inner_dims_perm
#print axioms block_exact
#print axioms block_refines
#print axioms collar_count
#print axioms grid_spans
#print axioms collar_above_gap
#print axioms collar_small_stage
#print axioms board_above_gap

end PSR.Uniform
