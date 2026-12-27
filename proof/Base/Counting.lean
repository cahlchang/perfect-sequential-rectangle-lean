import Packing

namespace PSR

open ScaleGrid

private theorem cell_eq_zero_of_ne_one {r : Rect} {x y : Int} (h : cellAt r x y ≠ 1) :
    cellAt r x y = 0 := by
  have low := cell_nonneg r x y
  have high := cell_le_one r x y
  omega

private theorem cells_nonnegative (rs : List Rect) (x y : Int) :
    0 ≤ sumAt (fun r => cellAt r x y) rs := by
  induction rs with
  | nil => simp [sumAt]
  | cons a rs ih => exact Int.add_nonneg (cell_nonneg a x y) ih

private theorem cell_le_list_cells {rs : List Rect} {r : Rect} (member : r ∈ rs) (x y : Int) :
    cellAt r x y ≤ sumAt (fun a => cellAt a x y) rs := by
  induction rs with
  | nil => simp at member
  | cons a rs ih =>
    simp only [sumAt]
    rcases List.mem_cons.mp member with rfl | tail
    · have nonnegative := cells_nonnegative rs x y
      omega
    · have nonnegative := cell_nonneg a x y
      have bound := ih tail
      omega

private theorem no_common_cell {a b : Rect} {x y : Int}
    (separate : apart a b) (ha : cellAt a x y = 1) (hb : cellAt b x y = 1) : False := by
  have ha := cell_eq_one.mp ha
  have hb := cell_eq_one.mp hb
  unfold apart at separate
  omega

private theorem sizes_nodup (n : Nat) : (sizes n).Nodup := by
  induction n with
  | zero => simp [sizes]
  | succ n ih =>
    rw [sizes_succ, List.nodup_append]
    refine ⟨ih, by simp, ?_⟩
    intro s hs t ht
    have hs := mem_sizes.mp hs
    have ht : t = n + 1 := by simpa using ht
    omega

private theorem cells_eq_zero_of_all (p : Nat → Int × Int) (ss : List Nat) (x y : Int)
    (zeros : ∀ s ∈ ss, cellAt (square (p s) s) x y = 0) :
    sumAt (fun r => cellAt r x y) (ss.map fun s => square (p s) s) = 0 := by
  induction ss with
  | nil => rfl
  | cons a ss ih =>
    simp only [List.map_cons, sumAt, zeros a (List.mem_cons_self), Int.zero_add]
    exact ih fun s hs => zeros s (List.mem_cons_of_mem a hs)

private theorem cells_le_one_of_disjoint (p : Nat → Int × Int) (ss : List Nat) (x y : Int)
    (nodup : ss.Nodup)
    (disjoint : ∀ s ∈ ss, ∀ t ∈ ss, s ≠ t → apart (square (p s) s) (square (p t) t)) :
    sumAt (fun r => cellAt r x y) (ss.map fun s => square (p s) s) ≤ 1 := by
  induction ss with
  | nil => simp [sumAt]
  | cons a ss ih =>
    obtain ⟨fresh, tail⟩ := List.nodup_cons.mp nodup
    simp only [List.map_cons, sumAt]
    by_cases ha : cellAt (square (p a) a) x y = 1
    · have zeros (s : Nat) (hs : s ∈ ss) : cellAt (square (p s) s) x y = 0 := by
        apply cell_eq_zero_of_ne_one
        intro hit
        have hne : a ≠ s := fun heq => fresh (heq.symm ▸ hs)
        exact no_common_cell
          (disjoint a List.mem_cons_self s (List.mem_cons_of_mem a hs) hne) ha hit
      simp [ha, cells_eq_zero_of_all p ss x y zeros]
    · rw [cell_eq_zero_of_ne_one ha, Int.zero_add]
      exact ih tail fun s hs t ht hst =>
        disjoint s (List.mem_cons_of_mem a hs) t (List.mem_cons_of_mem a ht) hst

private theorem hits_frame_of_inside {r : Rect} {w h : Nat} {x y : Int}
    (contained : inside r (frame w h)) (hits : cellAt r x y = 1) :
    cellAt (frame w h) x y = 1 := by
  have hitBounds := cell_eq_one.mp hits
  apply cell_eq_one.mpr
  unfold inside at contained
  omega

private theorem cells_le_frame {n w h : Nat} {p : Nat → Int × Int}
    (fits : Fits n w h p) (x y : Int) :
    sumAt (fun r => cellAt r x y) (tiles n p) ≤ cellAt (frame w h) x y := by
  by_cases covered : cellAt (frame w h) x y = 1
  · rw [covered]
    exact cells_le_one_of_disjoint p (sizes n) x y (sizes_nodup n) fun s hs t ht hst =>
      fits.2 s t (mem_sizes.mp hs) (mem_sizes.mp ht) hst
  · have zeros (s : Nat) (hs : s ∈ sizes n) : cellAt (square (p s) s) x y = 0 := by
      apply cell_eq_zero_of_ne_one
      intro hits
      exact covered (hits_frame_of_inside (fits.1 s (mem_sizes.mp hs)) hits)
    rw [cell_eq_zero_of_ne_one covered]
    change sumAt (fun r => cellAt r x y)
      ((sizes n).map fun s => square (p s) s) ≤ 0
    rw [cells_eq_zero_of_all p (sizes n) x y zeros]
    exact Int.le_refl 0

private theorem prefix_zero (origin : Int) (n : Nat) :
    prefixSum (fun _ => 0) origin n = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [prefixSum, ih]

private theorem prefix_add (f g : Int → Int) (origin : Int) (n : Nat) :
    prefixSum (fun x => f x + g x) origin n =
      prefixSum f origin n + prefixSum g origin n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [prefixSum, ih]
    omega

private theorem prefix_sub (f g : Int → Int) (origin : Int) (n : Nat) :
    prefixSum (fun x => f x - g x) origin n =
      prefixSum f origin n - prefixSum g origin n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [prefixSum, ih]
    omega

private theorem prefix_mul_right (f : Int → Int) (a origin : Int) (n : Nat) :
    prefixSum (fun x => f x * a) origin n = prefixSum f origin n * a := by
  induction n with
  | zero => simp [prefixSum]
  | succ n ih => simp [prefixSum, ih, Int.add_mul]

private def ramp (x : Int) : Int := if 0 ≤ x then x else 0

private theorem ramp_step (lo x : Int) :
    ramp (x + 1 - lo) - ramp (x - lo) = if lo ≤ x then 1 else 0 := by
  unfold ramp
  split <;> split <;> split <;> omega

private theorem prefix_count_from (lo origin : Int) (n : Nat) :
    prefixSum (fun x => if lo ≤ x then 1 else 0) origin n =
      ramp (origin + (n : Int) - lo) - ramp (origin - lo) := by
  induction n with
  | zero => simp [prefixSum]
  | succ n ih =>
    rw [prefixSum, ih]
    have step := ramp_step lo (origin + (n : Int))
    have next : origin + ((n + 1 : Nat) : Int) = origin + (n : Int) + 1 := by omega
    rw [next]
    omega

/-- A finite interval contains exactly its length in integer cells. -/
private theorem prefix_interval_count (lo hi origin : Int) (n : Nat)
    (start : origin ≤ lo) (ordered : lo ≤ hi) (finish : hi ≤ origin + (n : Int)) :
    prefixSum (fun x => if lo ≤ x ∧ x < hi then 1 else 0) origin n = hi - lo := by
  have diff (x : Int) : (if lo ≤ x ∧ x < hi then (1 : Int) else 0) =
      (if lo ≤ x then 1 else 0) - (if hi ≤ x then 1 else 0) := by
    split <;> split <;> split <;> omega
  rw [funext diff, prefix_sub, prefix_count_from, prefix_count_from]
  unfold ramp
  split <;> split <;> split <;> split <;> omega

/-- The number of cells of a contained rectangle is its area. -/
private theorem boxSum_cellAt_of_inside (r : Rect) (w h : Nat)
    (contained : inside r (frame w h)) :
    boxSum (cellAt r) 0 0 w h = (r.right - r.left) * (r.top - r.bottom) := by
  change 0 ≤ r.left ∧ r.right ≤ (w : Int) ∧ 0 ≤ r.bottom ∧ r.top ≤ (h : Int) at contained
  rcases contained with ⟨left, right, bottom, top⟩
  have rows (x : Int) : prefixSum (cellAt r x) 0 h =
      (if r.left ≤ x ∧ x < r.right then 1 else 0) * (r.top - r.bottom) := by
    change prefixSum (fun y =>
      if r.left ≤ x ∧ x < r.right ∧ r.bottom ≤ y ∧ y < r.top then 1 else 0) 0 h = _
    by_cases hx : r.left ≤ x ∧ x < r.right
    · simp only [hx.1, hx.2, true_and, ite_true, Int.one_mul]
      exact prefix_interval_count r.bottom r.top 0 h bottom r.bottom_le_top (by simpa using top)
    · have zeros (y : Int) : ¬ (r.left ≤ x ∧ x < r.right ∧ r.bottom ≤ y ∧ y < r.top) :=
        fun hit => hx ⟨hit.1, hit.2.1⟩
      simp only [zeros, hx, ite_false, Int.zero_mul, prefix_zero]
  simp only [boxSum, rows, prefix_mul_right]
  rw [prefix_interval_count r.left r.right 0 w left r.left_le_right (by simpa using right)]

private theorem boxSum_frame_area (w h : Nat) :
    boxSum (cellAt (frame w h)) 0 0 w h = (w : Int) * (h : Int) := by
  rw [boxSum_cellAt_of_inside (frame w h) w h (by simp [inside])]
  simp [frame]

private theorem boxSum_add (f g : Int → Int → Int) (originX originY : Int) (w h : Nat) :
    boxSum (fun x y => f x y + g x y) originX originY w h =
      boxSum f originX originY w h + boxSum g originX originY w h := by
  simp only [boxSum, prefix_add]

private theorem boxSum_sub (f g : Int → Int → Int) (originX originY : Int) (w h : Nat) :
    boxSum (fun x y => f x y - g x y) originX originY w h =
      boxSum f originX originY w h - boxSum g originX originY w h := by
  simp only [boxSum, prefix_sub]

private theorem boxSum_cells (rs : List Rect) (w h : Nat) :
    boxSum (fun x y => sumAt (fun r => cellAt r x y) rs) 0 0 w h =
      sumAt (fun r => boxSum (cellAt r) 0 0 w h) rs := by
  induction rs with
  | nil => simp [sumAt, boxSum, prefix_zero]
  | cons a rs ih => simp only [sumAt, boxSum_add, ih]

private theorem sumAt_append (f : Rect → Int) (a b : List Rect) :
    sumAt f (a ++ b) = sumAt f a + sumAt f b := by
  induction a with
  | nil => simp [sumAt]
  | cons r a ih => simp [sumAt, ih, Int.add_assoc]

private theorem tile_area_total (p : Nat → Int × Int) (n w h : Nat)
    (contained : ∀ s, 1 ≤ s ∧ s ≤ n → inside (square (p s) s) (frame w h)) :
    boxSum (fun x y => sumAt (fun r => cellAt r x y) (tiles n p)) 0 0 w h =
      (squareSum n : Int) := by
  rw [boxSum_cells]
  induction n with
  | zero => simp [tiles, sizes, sumAt, squareSum]
  | succ n ih =>
    have last : inside (square (p (n + 1)) (n + 1)) (frame w h) :=
      contained (n + 1) (by omega)
    have prev := ih fun s hs => contained s (by omega)
    have splitTiles : tiles (n + 1) p = tiles n p ++ [square (p (n + 1)) (n + 1)] := by
      simp [tiles, sizes_succ]
    rw [splitTiles, sumAt_append, prev]
    simp only [sumAt, Int.add_zero]
    rw [boxSum_cellAt_of_inside _ w h last]
    have side (v : Int) : v + ((n + 1 : Nat) : Int) - v = ((n + 1 : Nat) : Int) := by omega
    simp only [square]
    rw [side, side]
    simp only [squareSum, Int.natCast_add, Int.natCast_mul]

private theorem prefix_nonneg (f : Int → Int) (nonnegative : ∀ x, 0 ≤ f x)
    (origin : Int) (n : Nat) : 0 ≤ prefixSum f origin n := by
  induction n with
  | zero => simp [prefixSum]
  | succ n ih =>
    simp only [prefixSum]
    exact Int.add_nonneg ih (nonnegative _)

private theorem prefix_eq_zero_at (f : Int → Int) (nonnegative : ∀ x, 0 ≤ f x)
    (origin x : Int) (starts : origin ≤ x) (n : Nat) (ends : x < origin + (n : Int))
    (zero : prefixSum f origin n = 0) : f x = 0 := by
  induction n with
  | zero => omega
  | succ n ih =>
    simp only [prefixSum] at zero
    have front := prefix_nonneg f nonnegative origin n
    have last := nonnegative (origin + (n : Int))
    by_cases earlier : x < origin + (n : Int)
    · exact ih earlier (by omega)
    · have same : x = origin + (n : Int) := by omega
      rw [same]
      omega

private theorem boxSum_eq_zero_at (f : Int → Int → Int) (nonnegative : ∀ x y, 0 ≤ f x y)
    (w h : Nat) (zero : boxSum f 0 0 w h = 0) (x y : Int)
    (insideX : 0 ≤ x ∧ x < (w : Int)) (insideY : 0 ≤ y ∧ y < (h : Int)) :
    f x y = 0 := by
  have row : prefixSum (f x) 0 h = 0 :=
    prefix_eq_zero_at (fun u => prefixSum (f u) 0 h)
      (fun u => prefix_nonneg (f u) (nonnegative u) 0 h) 0 x insideX.1 w
      (by simpa using insideX.2) zero
  exact prefix_eq_zero_at (f x) (nonnegative x) 0 y insideY.1 h (by simpa using insideY.2) row

/-- A packing with the full area covers every integer cell with the frame's multiplicity. -/
theorem exact_of_fits_of_area {n w h : Nat} {p : Nat → Int × Int}
    (area : w * h = squareSum n) (fits : Fits n w h p) :
    exact (frame w h) (tiles n p) := by
  let deficit (x y : Int) : Int :=
    cellAt (frame w h) x y - sumAt (fun r => cellAt r x y) (tiles n p)
  have nonnegative (x y : Int) : 0 ≤ deficit x y := Int.sub_nonneg.mpr (cells_le_frame fits x y)
  have noDeficit : boxSum deficit 0 0 w h = 0 := by
    have areaInt := congrArg (fun k : Nat => (k : Int)) area
    unfold deficit
    rw [boxSum_sub, boxSum_frame_area, tile_area_total p n w h fits.1]
    simpa [Int.natCast_mul] using (Int.sub_eq_zero.mpr areaInt)
  intro x y
  by_cases covers : cellAt (frame w h) x y = 1
  · have bounds := cell_eq_one.mp covers
    change 0 ≤ x ∧ x < (w : Int) ∧ 0 ≤ y ∧ y < (h : Int) at bounds
    have hd := boxSum_eq_zero_at deficit nonnegative w h noDeficit x y
      ⟨bounds.1, bounds.2.1⟩ bounds.2.2
    exact (Int.sub_eq_zero.mp hd).symm
  · have outside := cell_eq_zero_of_ne_one covers
    have notOver := cells_le_frame fits x y
    have notUnder := cells_nonnegative (tiles n p) x y
    omega

private theorem inside_of_exact_of_positive {w h : Nat} {rs : List Rect} {r : Rect}
    (cov : exact (frame w h) rs) (member : r ∈ rs)
    (positiveWidth : r.left < r.right) (positiveHeight : r.bottom < r.top) :
    inside r (frame w h) := by
  have hitFrame (x y : Int) (hit : cellAt r x y = 1) : cellAt (frame w h) x y = 1 := by
    have lower := cell_le_list_cells member x y
    rw [cov x y, hit] at lower
    have upper := cell_le_one (frame w h) x y
    omega
  have lower := cell_eq_one.mp (hitFrame r.left r.bottom (cell_eq_one.mpr (by omega)))
  have upper := cell_eq_one.mp (hitFrame (r.right - 1) (r.top - 1) (cell_eq_one.mpr (by omega)))
  exact ⟨lower.1, by omega, lower.2.2.1, by omega⟩

private theorem boxSum_cellAt_of_exact {w h : Nat} {rs : List Rect} {r : Rect}
    (cov : exact (frame w h) rs) (member : r ∈ rs) :
    boxSum (cellAt r) 0 0 w h =
      (((r.right - r.left).toNat * (r.top - r.bottom).toNat : Nat) : Int) := by
  by_cases positive : r.left < r.right ∧ r.bottom < r.top
  · rw [boxSum_cellAt_of_inside r w h
      (inside_of_exact_of_positive cov member positive.1 positive.2), Int.natCast_mul]
    have width : ((r.right - r.left).toNat : Int) = r.right - r.left := by omega
    have height : ((r.top - r.bottom).toNat : Int) = r.top - r.bottom := by omega
    rw [width, height]
  · have hWidth := r.left_le_right
    have hHeight := r.bottom_le_top
    have zeros : cellAt r = (fun _ _ => 0) := by
      funext x y
      apply cell_eq_zero_of_ne_one
      intro hit
      have bounds := cell_eq_one.mp hit
      omega
    rw [zeros]
    have degenerate : r.right = r.left ∨ r.top = r.bottom := by omega
    rcases degenerate with width | height
    · simp [boxSum, prefix_zero, width]
    · simp [boxSum, prefix_zero, height]

private theorem sumAt_eq_nat_sum (f : Rect → Int) (g : Rect → Nat) (rs : List Rect)
    (pointwise : ∀ r ∈ rs, f r = (g r : Int)) :
    sumAt f rs = ((rs.map g).sum : Int) := by
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    simp only [sumAt, List.map_cons, List.sum_cons, Int.natCast_add]
    rw [pointwise r List.mem_cons_self, ih fun z hz => pointwise z (List.mem_cons_of_mem r hz)]

/-- An exact rectangle list has the frame's area, with degenerate members contributing zero. -/
theorem exact_area_list {w h : Nat} {rs : List Rect} (cov : exact (frame w h) rs) :
    (rs.map fun r => (r.right - r.left).toNat * (r.top - r.bottom).toNat).sum = w * h := by
  have counts := funext fun x => funext fun y => cov x y
  have total := boxSum_cells rs w h
  have allAreas := sumAt_eq_nat_sum (fun r => boxSum (cellAt r) 0 0 w h)
    (fun r => (r.right - r.left).toNat * (r.top - r.bottom).toNat) rs
    (fun _ member => boxSum_cellAt_of_exact cov member)
  rw [counts, boxSum_frame_area, allAreas] at total
  exact Int.ofNat_inj.mp (by simpa only [Int.natCast_mul] using total.symm)

/-- Exact coverage also forces equality of the total areas. -/
theorem area_of_exact {n w h : Nat} {p : Nat → Int × Int}
    (covers : exact (frame w h) (tiles n p)) : w * h = squareSum n := by
  have counts := funext fun x => funext fun y => covers x y
  have total := tile_area_total p n w h (fits_of_exact covers).1
  rw [counts, boxSum_frame_area] at total
  exact Int.ofNat_inj.mp (by simpa only [Int.natCast_mul] using total)

theorem exact_iff_fits {n w h : Nat} {p : Nat → Int × Int}
    (area : w * h = squareSum n) : exact (frame w h) (tiles n p) ↔ Fits n w h p :=
  ⟨fits_of_exact, exact_of_fits_of_area area⟩

theorem exact_iff_fits_and_area {n w h : Nat} {p : Nat → Int × Int} :
    exact (frame w h) (tiles n p) ↔ Fits n w h p ∧ w * h = squareSum n :=
  ⟨fun covers => ⟨fits_of_exact covers, area_of_exact covers⟩,
    fun packing => exact_of_fits_of_area packing.2 packing.1⟩

#print axioms exact_of_fits_of_area
#print axioms exact_area_list
#print axioms area_of_exact
#print axioms exact_iff_fits
#print axioms exact_iff_fits_and_area

end PSR
