import Refinement
import Counting

namespace PSR

open ScaleGrid

private theorem at_corner {r : Rect} {s : Nat} (size : extent r = sq s) :
    square (r.left, r.bottom) s = r := by
  have x := extent_x r
  have y := extent_y r
  rw [size] at x y
  cases r
  simp only [sq] at x y
  simp only [square, Rect.mk.injEq, true_and]
  omega

/-- Recover one coordinate per label, independently of the order of the pieces. -/
theorem coordinates {rs : List Rect} {ss : List Nat}
    (distinct : ss.Nodup) (rows : (rs.map extent).Perm (ss.map sq)) :
    ∃ p : Nat → Int × Int, rs.Perm (ss.map fun s => square (p s) s) := by
  induction ss generalizing rs with
  | nil =>
    have z := rows.length_eq
    simp only [List.length_map] at z
    have nil := List.eq_nil_of_length_eq_zero z
    exact ⟨fun _ => (0,0), by simp [nil]⟩
  | cons s ss ih =>
    rw [List.map_cons] at rows
    obtain ⟨r, rest, picked, extentR, tail⟩ := pull_one rows
    obtain ⟨absent, more⟩ := List.nodup_cons.mp distinct
    obtain ⟨q, perm⟩ := ih more tail
    let p : Nat → Int × Int := fun a => if a = s then (r.left,r.bottom) else q a
    have restEq : (ss.map fun a => square (p a) a) = (ss.map fun a => square (q a) a) := by
      apply List.map_congr_left
      intro a ha
      have ne : a ≠ s := fun e => absent (e ▸ ha)
      simp only [p, ite_eq_right ne]
    refine ⟨p, ?_⟩
    rw [List.map_cons, restEq, show square (p s) s = r from by simpa [p] using at_corner extentR]
    exact picked.trans (perm.cons r)

theorem sizes_distinct (n : Nat) : (sizes n).Nodup := by
  induction n with
  | zero => simp [sizes]
  | succ n ih =>
    rw [sizes_succ, (List.perm_append_singleton _ _).nodup_iff, List.nodup_cons]
    exact ⟨fun h => by have := mem_sizes.mp h; omega, ih⟩

theorem solution_of_fills {n w h : Nat} (p : Fills (frame w h) ((sizes n).map sq)) :
    Solution n w h := by
  obtain ⟨rs, snapshot, cov⟩ := p
  obtain ⟨pos, order⟩ := coordinates (sizes_distinct n) snapshot
  have valid : exact (frame w h) (tiles n pos) := by
    intro u v
    rw [tiles, ← sumAt_perm _ order]
    exact cov u v
  exact ⟨pos, fits_of_exact valid, valid⟩

theorem solution_iff_refinement (n w h : Nat) :
    Solution n w h ↔ Refines [(w,h)] ((sizes n).map sq) := by
  constructor
  · rintro ⟨p, _, cov⟩
    apply Refines.one
    exact ⟨tiles n p, by simp [tiles, List.map_map, Function.comp_def], cov⟩
  · intro ref
    exact solution_of_fills (ref.run (fills_box _))

theorem solution_iff_packing {n w h : Nat} (area : w*h = squareSum n) :
    Solution n w h ↔ ∃ p, Fits n w h p := by
  constructor
  · rintro ⟨p,hp,_⟩
    exact ⟨p,hp⟩
  · rintro ⟨p,hp⟩
    exact ⟨p,hp,exact_of_fits_of_area area hp⟩

namespace Example

def count (m : Nat) := 3 * m * m
def width (m : Nat) := m * (count m + 1)
def height (m : Nat) := m * (2 * count m + 1) / 2

/-- Section 1 of the manuscript. n is the number of squares. -/
def multiplier : Nat := 2 ^ (999999 + 1)
def n := count multiplier
def w := width multiplier
def h := height multiplier

/-- This is the target proposition, not a proof of it. -/
def MainClaim : Prop := Solution n w h

theorem scaled_area (r : Nat) :
    width (2*r) * height (2*r) = squareSum (count (2*r)) := scaleArea r

theorem even_power_area (k : Nat) :
    width (2^(k+1)) * height (2^(k+1)) = squareSum (count (2^(k+1))) := by
  rw [Nat.pow_succ, Nat.mul_comm (2^k) 2]
  exact scaled_area _

theorem frame_area : w*h = squareSum n := by
  unfold w h n multiplier
  exact even_power_area 999999

theorem dimensions {m : Nat} (hm : 2 ≤ m) :
    2 ≤ count m ∧ 0 < height m ∧ height m < width m := by
  have hc : 2 ≤ count m := by
    have := Nat.mul_le_mul (Nat.mul_le_mul_left 3 hm) hm
    unfold count
    omega
  have pos : 0 < m * count m := Nat.mul_pos (by omega) (by omega)
  have expand : m * (2 * count m + 1) = 2 * (m * count m) + m := by
    rw [Nat.mul_add, Nat.mul_one, ← Nat.mul_assoc, Nat.mul_comm m 2, Nat.mul_assoc]
  unfold width height
  rw [expand, Nat.mul_add m (count m) 1, Nat.mul_one]
  omega

theorem dimensions_power (k : Nat) :
    2 ≤ count (2^(k+1)) ∧ 0 < height (2^(k+1)) ∧ height (2^(k+1)) < width (2^(k+1)) :=
  dimensions (by rw [Nat.pow_succ]; have : 0 < 2^k := Nat.pow_pos (by decide); omega)

theorem nondegenerate : 2 ≤ n ∧ 0 < h ∧ h < w := by
  unfold n h w multiplier
  exact dimensions_power 999999

theorem packing_equivalence : MainClaim ↔ ∃ p, Fits n w h p := solution_iff_packing frame_area

theorem cut_equivalence : MainClaim ↔ Refines [(w,h)] ((sizes n).map sq) :=
  solution_iff_refinement n w h

end Example
#print axioms coordinates
#print axioms solution_iff_refinement
#print axioms Example.frame_area
#print axioms Example.nondegenerate
#print axioms Example.packing_equivalence
#print axioms Example.cut_equivalence

end PSR
