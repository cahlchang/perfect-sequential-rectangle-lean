import CoordinateFacts
import Flexible

namespace PSR.CellTransfer
open ScaleGrid ScaleStock

def hits (rs : List Rect) (x y : Int) := sumAt (fun r => cellAt r x y) rs

def traffic (W H : Nat) (a b : List Rect) :=
  boxSum (fun x y => hits a x y * hits b x y) 0 0 W H

theorem total_append (a b : List Rect) (x y : Int) :
    hits (a++b) x y = hits a x y + hits b x y := add_chunks ..

theorem nonneg (a : List Rect) (x y : Int) : 0 ≤ hits a x y := by
  induction a with
  | nil => exact Int.le_refl _
  | cons r a ih => exact Int.add_nonneg (cell_nonneg r x y) ih

private theorem prefix_zero (n : Nat) : prefixSum (fun _ => 0) 0 n = 0 := by
  induction n <;> simp_all [prefixSum]

private theorem prefix_add (f g : Int → Int) (n : Nat) :
    prefixSum (fun i => f i + g i) 0 n = prefixSum f 0 n + prefixSum g 0 n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [prefixSum,ih];omega

private theorem prefix_mul (f : Int → Int) (a : Int) (n : Nat) :
    prefixSum (fun i => f i * a) 0 n = prefixSum f 0 n * a := by
  induction n <;> simp_all [prefixSum,Int.add_mul]

private theorem prefix_pos (f : Int → Int) (n : Nat) (h : ∀ i, 0 ≤ f i) :
    0 ≤ prefixSum f 0 n := by
  induction n with
  | zero => exact Int.le_refl _
  | succ n ih => exact Int.add_nonneg ih (h _)

private theorem interval {u v : Int} (l : 0 ≤ u) (r : u ≤ v) (n : Nat) :
    prefixSum (fun x => if u ≤ x ∧ x < v then 1 else 0) 0 n =
      max 0 (min v (n:Int) - u) := by
  induction n with
  | zero => simp only [prefixSum];omega
  | succ n ih => rw [prefixSum,ih];split <;> omega

private theorem interval_length {u v : Int} {n : Nat} (l : 0 ≤ u) (r : u ≤ v) (b : v ≤ n) :
    prefixSum (fun x => if u ≤ x ∧ x < v then 1 else 0) 0 n = v-u := by
  rw [interval l r]
  omega

private theorem cells {W H : Nat} {r : Rect} (h : inside r (frame W H)) :
    boxSum (cellAt r) 0 0 W H = ((extent r).1 : Int)*(extent r).2 := by
  change 0 ≤ r.left ∧ r.right ≤ (W:Int) ∧ 0 ≤ r.bottom ∧ r.top ≤ (H:Int) at h
  obtain ⟨l,b,d,t⟩ := h
  have row (x : Int) : prefixSum (cellAt r x) 0 H =
      (if r.left ≤ x ∧ x < r.right then 1 else 0) * (r.top-r.bottom) := by
    change prefixSum (fun y =>
      if r.left ≤ x ∧ x < r.right ∧ r.bottom ≤ y ∧ y < r.top then 1 else 0) 0 H = _
    by_cases hx : r.left ≤ x ∧ x < r.right
    · simp only [hx.1,hx.2,true_and,ite_true,Int.one_mul]
      exact interval_length d r.bottom_le_top t
    · have no (y : Int) : ¬ (r.left ≤ x ∧ x < r.right ∧ r.bottom ≤ y ∧ y < r.top) :=
        fun a => hx ⟨a.1,a.2.1⟩
      simp only [no,hx,ite_false,prefix_zero,Int.zero_mul]
  simp only [boxSum,row,prefix_mul,extent_x,extent_y]
  rw [interval_length l r.left_le_right b]

private theorem add_grid (u v : Int → Int → Int) (W H : Nat) :
    boxSum (fun x y => u x y + v x y) 0 0 W H =
      boxSum u 0 0 W H + boxSum v 0 0 W H := by
  simp only [boxSum,prefix_add]

theorem volume {W H : Nat} {rs : List Rect} (bound : ∀ r ∈ rs, inside r (frame W H)) :
    boxSum (hits rs) 0 0 W H = (area (rs.map extent) : Int) := by
  induction rs with
  | nil =>
    change boxSum (fun _ _ => 0) 0 0 W H = 0
    simp only [boxSum,prefix_zero]
  | cons r rs ih =>
    change boxSum (fun x y => cellAt r x y + hits rs x y) 0 0 W H =
      (((extent r).1*(extent r).2 + area (rs.map extent) : Nat) : Int)
    rw [add_grid,cells (bound r List.mem_cons_self),ih (fun t h => bound _ (.tail _ h)),
      Int.natCast_add,Int.natCast_mul]

/-- The four counts belong to the original and the new allocation of the
same cell. The product of the two relevant indicators counts a crossing. -/
theorem local_balance {a b c d : Int} (l : 0 ≤ a) (r : 0 ≤ b) (f : 0 ≤ c) (s : 0 ≤ d)
    (cap : a+b ≤ 1) (eq : a+b = c+d) : a*d+c = b*c+a ∧ (a*d = 0 ∨ a*d = 1) ∧
      (b*c = 0 ∨ b*c = 1) ∧ (a*d = 0 ∨ b*c = 0) := by
  have choices (x y : Int) (u : 0 ≤ x) (v : 0 ≤ y) (w : x+y ≤ 1) :
      (x=0 ∧ y=0) ∨ (x=1 ∧ y=0) ∨ (x=0 ∧ y=1) := by omega
  have ab := choices a b l r cap
  have cd := choices c d f s (eq ▸ cap)
  rcases ab with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;>
    rcases cd with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;>
    first | decide | omega

variable {W H : Nat} {a b c d : List Rect}

theorem signed (l : ∀ r ∈ a, inside r (frame W H))
    (f : ∀ r ∈ c, inside r (frame W H))
    (cap : ∀ x y, hits (a++b) x y ≤ 1) (eq : OnSite (a++b) (c++d)) :
    traffic W H a d - traffic W H b c =
      (area (a.map extent) : Int) - area (c.map extent) := by
  have same : (fun x y => hits a x y * hits d x y + hits c x y) =
      (fun x y => hits b x y * hits c x y + hits a x y) := by
    funext x y
    have h := cap x y
    have e : hits (a++b) x y = hits (c++d) x y := eq.counts x y
    rw [total_append] at h
    rw [total_append,total_append] at e
    exact (local_balance (nonneg ..) (nonneg ..) (nonneg ..) (nonneg ..) h e).1
  have total := congrArg (fun g => boxSum g 0 0 W H) same
  rw [add_grid,add_grid,volume f,volume l] at total
  unfold traffic
  omega

theorem traffic_nonneg (W H : Nat) (a b : List Rect) : 0 ≤ traffic W H a b :=
  prefix_pos _ _ (fun _ => prefix_pos _ _ (fun _ => Int.mul_nonneg (nonneg ..) (nonneg ..)))

theorem crossed (positive : 0 < traffic W H a d) :
    ∃ (x y : Int) (r : Rect) (_ : r ∈ a) (s : Rect) (_ : s ∈ d),
      cellAt r x y = 1 ∧ cellAt s x y = 1 := by
  apply Classical.byContradiction
  intro none
  have no : (fun x y => hits a x y * hits d x y) = (fun _ _ => 0) := by
    funext x y
    by_cases l : hits a x y = 0
    · rw [l,Int.zero_mul]
    by_cases h : hits d x y = 0
    · rw [h,Int.mul_zero]
    obtain ⟨r,ir,m⟩ := Axis.find_tile (rs:=a) (x:=x) (y:=y) l
    obtain ⟨s,is,n⟩ := Axis.find_tile (rs:=d) (x:=x) (y:=y) h
    exact (none ⟨x,y,r,ir,s,is,m,n⟩).elim
  rw [traffic,no] at positive
  simp [boxSum,prefix_zero] at positive

#print axioms signed
#print axioms crossed
end PSR.CellTransfer
