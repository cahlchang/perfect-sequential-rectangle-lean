import Boundary

namespace PSR

open ScaleGrid

def ProperCover (w h : Nat) (rs : List Rect) : Prop :=
  exact (frame w h) rs ∧
    (∀ r ∈ rs, r.left < r.right ∧ r.bottom < r.top → inside r (frame w h)) ∧
    (∀ (X : Type) [LE X] (a : Axis X),
      List.Pairwise (fun r b => ∀ x y, ¬ (a.interior r x y ∧ a.interior b x y)) rs) ∧
    (∀ (X : Type) [LE X] (a : Axis X) (x y : X),
      a.closed (frame w h) x y ↔
        ∃ r ∈ rs, r.left < r.right ∧ r.bottom < r.top ∧ a.closed r x y)

private theorem sum_cells_nonneg (rs : List Rect) (x y : Int) :
    0 ≤ sumAt (fun r => cellAt r x y) rs := by
  induction rs with
  | nil => exact Int.le_refl 0
  | cons r rs ih => exact Int.add_nonneg (cell_nonneg r x y) ih

private theorem cell_le_sum {rs : List Rect} {r : Rect} (mem : r ∈ rs) (x y : Int) :
    cellAt r x y ≤ sumAt (fun b => cellAt b x y) rs := by
  induction rs with
  | nil => simp at mem
  | cons b rs ih =>
    rw [sumAt]
    rcases List.mem_cons.mp mem with rfl | h
    · have rest := sum_cells_nonneg rs x y
      omega
    · have head := cell_nonneg b x y
      have rest := ih h
      omega

private theorem positive_rect_inside {w h : Nat} {rs : List Rect}
    (cov : exact (frame w h) rs) {r : Rect} (mem : r ∈ rs)
    (pos : r.left < r.right ∧ r.bottom < r.top) : inside r (frame w h) := by
  have insideCell (x y : Int) (hit : cellAt r x y = 1) : cellAt (frame w h) x y = 1 := by
    have low := cell_le_sum mem x y
    rw [cov x y, hit] at low
    have high := cell_le_one (frame w h) x y
    omega
  have lower := cell_eq_one.mp (insideCell r.left r.bottom (cell_eq_one.mpr (by omega)))
  have upper := cell_eq_one.mp
    (insideCell (r.right-1) (r.top-1) (cell_eq_one.mpr (by omega)))
  exact ⟨lower.1, by omega, lower.2.2.1, by omega⟩

private theorem positive_of_axis_interior {X : Type} [LE X] (a : Axis X)
    {r : Rect} {x y : X} (hz : a.interior r x y) :
    r.left < r.right ∧ r.bottom < r.top := by
  have lx := (a.compare x (a.ofInt r.left)).resolve_left hz.1
  have ly := (a.compare y (a.ofInt r.bottom)).resolve_left hz.2.2.1
  constructor
  · apply Classical.byContradiction
    intro notPositive
    exact hz.2.1 (a.chain (a.embed.mpr (by omega)) lx)
  · apply Classical.byContradiction
    intro notPositive
    exact hz.2.2.2 (a.chain (a.embed.mpr (by omega)) ly)

private theorem shared_cell_of_not_apart {r b : Rect}
    (rp : r.left < r.right ∧ r.bottom < r.top)
    (bp : b.left < b.right ∧ b.bottom < b.top) (no : ¬ apart r b) :
    ∃ x y : Int, cellAt r x y = 1 ∧ cellAt b x y = 1 := by
  unfold apart at no
  let x := max r.left b.left
  let y := max r.bottom b.bottom
  have xb : r.left ≤ x ∧ b.left ≤ x ∧ x < r.right ∧ x < b.right := by
    dsimp [x]
    omega
  have yb : r.bottom ≤ y ∧ b.bottom ≤ y ∧ y < r.top ∧ y < b.top := by
    dsimp [y]
    omega
  exact ⟨x, y, cell_eq_one.mpr ⟨xb.1, xb.2.2.1, yb.1, yb.2.2.1⟩,
    cell_eq_one.mpr ⟨xb.2.1, xb.2.2.2, yb.2.1, yb.2.2.2⟩⟩

private theorem pairwise_of_cell_cap {X : Type} [LE X] (a : Axis X) (rs : List Rect)
    (cap : ∀ x y, sumAt (fun r => cellAt r x y) rs ≤ 1) :
    List.Pairwise (fun r b => ∀ x y, ¬ (a.interior r x y ∧ a.interior b x y)) rs := by
  induction rs with
  | nil => exact List.Pairwise.nil
  | cons r rs ih =>
    apply List.pairwise_cons.mpr
    constructor
    · intro b mem u v overlap
      have rp := positive_of_axis_interior a overlap.1
      have bp := positive_of_axis_interior a overlap.2
      have no : ¬ apart r b := fun sep => a.disjoint sep u v overlap
      obtain ⟨x,y,hitR,hitB⟩ := shared_cell_of_not_apart rp bp no
      have low := cell_le_sum mem x y
      have one := cap x y
      rw [sumAt,hitR] at one
      omega
    · apply ih
      intro x y
      have one := cap x y
      have zero := cell_nonneg r x y
      rw [sumAt] at one
      omega

private theorem exact_cover_closed {X : Type} [LE X] (a : Axis X)
    {w h : Nat} {rs : List Rect} (wp : 0 < w) (hp : 0 < h)
    (cov : exact (frame w h) rs) (x y : X) :
    a.closed (frame w h) x y ↔
      ∃ r ∈ rs, r.left < r.right ∧ r.bottom < r.top ∧ a.closed r x y := by
  constructor
  · intro z
    obtain ⟨i,il,ih,ix,xi⟩ := a.closed_cell w wp x z.1 z.2.1
    obtain ⟨j,jl,jh,jy,yj⟩ := a.closed_cell h hp y z.2.2.1 z.2.2.2
    have hitFrame : cellAt (frame w h) i j = 1 := cell_eq_one.mpr ⟨il,ih,jl,jh⟩
    obtain ⟨r,mem,hit⟩ := Axis.find_tile (x:=i) (y:=j) (rs:=rs) (by rw [cov,hitFrame]; decide)
    obtain ⟨l,r',b,t⟩ := cell_eq_one.mp hit
    exact ⟨r, mem, by omega, by omega,
      a.chain (a.embed.mpr l) ix, a.chain xi (a.embed.mpr (by omega)),
      a.chain (a.embed.mpr b) jy, a.chain yj (a.embed.mpr (by omega))⟩
  · rintro ⟨r,mem,rp,bp,z⟩
    exact a.closed_mono (positive_rect_inside cov mem ⟨rp,bp⟩) z

theorem proper_cover {w h : Nat} {rs : List Rect} (wp : 0 < w) (hp : 0 < h)
    (cov : exact (frame w h) rs) : ProperCover w h rs := by
  refine ⟨cov, fun _ mem pos => positive_rect_inside cov mem pos, ?_, ?_⟩
  · intro X _ a
    apply pairwise_of_cell_cap a
    intro x y
    rw [cov x y]
    exact cell_le_one (frame w h) x y
  · intro X _ a x y
    exact exact_cover_closed a wp hp cov x y

#print axioms proper_cover

end PSR
