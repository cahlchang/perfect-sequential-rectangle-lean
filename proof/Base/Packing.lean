import GridFacts

namespace PSR

open ScaleGrid

def frame (w h : Nat) : Rect where
  left := 0
  right := w
  bottom := 0
  top := h
  left_le_right := by omega
  bottom_le_top := by omega

def square (p : Int × Int) (s : Nat) : Rect where
  left := p.1
  right := p.1 + s
  bottom := p.2
  top := p.2 + s
  left_le_right := by omega
  bottom_le_top := by omega

def inside (a b : Rect) : Prop :=
  b.left ≤ a.left ∧ a.right ≤ b.right ∧ b.bottom ≤ a.bottom ∧ a.top ≤ b.top

def apart (a b : Rect) : Prop :=
  a.right ≤ b.left ∨ b.right ≤ a.left ∨ a.top ≤ b.bottom ∨ b.top ≤ a.bottom

def sizes (n : Nat) : List Nat := (List.range n).map Nat.succ

def tiles (n : Nat) (p : Nat → Int × Int) : List Rect :=
  (sizes n).map fun s => square (p s) s

def exact (r : Rect) (rs : List Rect) : Prop :=
  ∀ x y, sumAt (fun z => cellAt z x y) rs = cellAt r x y

def Fits (n w h : Nat) (p : Nat → Int × Int) : Prop :=
  (∀ s, 1 ≤ s ∧ s ≤ n → inside (square (p s) s) (frame w h)) ∧
  (∀ s t, 1 ≤ s ∧ s ≤ n → 1 ≤ t ∧ t ≤ n → s ≠ t →
    apart (square (p s) s) (square (p t) t))

def Solution (n w h : Nat) : Prop :=
  ∃ p : Nat → Int × Int, Fits n w h p ∧ exact (frame w h) (tiles n p)

theorem mem_sizes {s n : Nat} : s ∈ sizes n ↔ 1 ≤ s ∧ s ≤ n := by
  simp only [sizes, List.mem_map, List.mem_range]
  constructor
  · rintro ⟨i, hi, rfl⟩
    omega
  · intro hs
    exact ⟨s - 1, by omega, by omega⟩

theorem sizes_succ (n : Nat) : sizes (n + 1) = sizes n ++ [n + 1] := by
  simp [sizes, List.range_succ]

theorem cell_eq_one {r : Rect} {x y : Int} :
    cellAt r x y = 1 ↔ r.left ≤ x ∧ x < r.right ∧ r.bottom ≤ y ∧ y < r.top := by
  simp [cellAt]

theorem cell_nonneg (r : Rect) (x y : Int) : 0 ≤ cellAt r x y := by
  unfold cellAt
  split <;> omega

theorem cell_le_one (r : Rect) (x y : Int) : cellAt r x y ≤ 1 := by
  unfold cellAt
  split <;> omega

private theorem cells_nonneg (p : Nat → Int × Int) (ss : List Nat) (x y : Int) :
    0 ≤ sumAt (fun z => cellAt z x y) (ss.map fun s => square (p s) s) := by
  induction ss with
  | nil => simp [sumAt]
  | cons a ss ih =>
    simp only [List.map_cons, sumAt]
    have ha := cell_nonneg (square (p a) a) x y
    omega

private theorem cell_le_cells (p : Nat → Int × Int) {ss : List Nat} {s : Nat}
    (hs : s ∈ ss) (x y : Int) :
    cellAt (square (p s) s) x y ≤
      sumAt (fun z => cellAt z x y) (ss.map fun a => square (p a) a) := by
  induction ss with
  | nil => simp at hs
  | cons a ss ih =>
    simp only [List.map_cons, sumAt]
    rcases List.mem_cons.mp hs with rfl | hs
    · have hrest := cells_nonneg p ss x y
      omega
    · have hhead := cell_nonneg (square (p a) a) x y
      have hrest := ih hs
      omega

private theorem two_cells_le_cells (p : Nat → Int × Int) {ss : List Nat} {s t : Nat}
    (hs : s ∈ ss) (ht : t ∈ ss) (hst : s ≠ t) (x y : Int) :
    cellAt (square (p s) s) x y + cellAt (square (p t) t) x y ≤
      sumAt (fun z => cellAt z x y) (ss.map fun a => square (p a) a) := by
  induction ss with
  | nil => simp at hs
  | cons a ss ih =>
    simp only [List.map_cons, sumAt]
    rcases List.mem_cons.mp hs with hsa | hs <;> rcases List.mem_cons.mp ht with hta | ht
    · exact (hst (hsa.trans hta.symm)).elim
    · subst s
      have hrest := cell_le_cells p ht x y
      omega
    · subst t
      have hrest := cell_le_cells p hs x y
      omega
    · have hhead := cell_nonneg (square (p a) a) x y
      have hrest := ih hs ht
      omega

theorem fits_of_exact {n w h : Nat} {p : Nat → Int × Int}
    (covers : exact (frame w h) (tiles n p)) : Fits n w h p := by
  have includes {s : Nat} (hs : 1 ≤ s ∧ s ≤ n) {x y : Int}
      (hits : cellAt (square (p s) s) x y = 1) : cellAt (frame w h) x y = 1 := by
    have lower := cell_le_cells p (mem_sizes.mpr hs) x y
    change cellAt (square (p s) s) x y ≤ sumAt (fun z => cellAt z x y) (tiles n p) at lower
    rw [covers x y, hits] at lower
    have upper := cell_le_one (frame w h) x y
    omega
  constructor
  · intro s hs
    let a := square (p s) s
    have xPos : a.left < a.right := by
      change (p s).1 < (p s).1 + (s : Int)
      omega
    have yPos : a.bottom < a.top := by
      change (p s).2 < (p s).2 + (s : Int)
      omega
    have hitLower : cellAt a a.left a.bottom = 1 := cell_eq_one.mpr (by omega)
    have hitUpper : cellAt a (a.right - 1) (a.top - 1) = 1 := cell_eq_one.mpr (by omega)
    have lower := cell_eq_one.mp (includes hs hitLower)
    have upper := cell_eq_one.mp (includes hs hitUpper)
    show inside a (frame w h)
    exact ⟨lower.1, by omega, lower.2.2.1, by omega⟩
  · intro s t hs ht hst
    let a := square (p s) s
    let b := square (p t) t
    change apart a b
    apply Classical.byContradiction
    intro overlap
    unfold apart at overlap
    let x := if a.left ≤ b.left then b.left else a.left
    let y := if a.bottom ≤ b.bottom then b.bottom else a.bottom
    have xa : a.left < a.right := by
      change (p s).1 < (p s).1 + (s : Int)
      omega
    have xb : b.left < b.right := by
      change (p t).1 < (p t).1 + (t : Int)
      omega
    have ya : a.bottom < a.top := by
      change (p s).2 < (p s).2 + (s : Int)
      omega
    have yb : b.bottom < b.top := by
      change (p t).2 < (p t).2 + (t : Int)
      omega
    have xBounds : a.left ≤ x ∧ b.left ≤ x ∧ x < a.right ∧ x < b.right := by
      by_cases hleft : a.left ≤ b.left
      · rw [show x = b.left by simp [x, hleft]]
        omega
      · rw [show x = a.left by simp [x, hleft]]
        omega
    have yBounds : a.bottom ≤ y ∧ b.bottom ≤ y ∧ y < a.top ∧ y < b.top := by
      by_cases hbottom : a.bottom ≤ b.bottom
      · rw [show y = b.bottom by simp [y, hbottom]]
        omega
      · rw [show y = a.bottom by simp [y, hbottom]]
        omega
    have hitsA : cellAt a x y = 1 := cell_eq_one.mpr (by omega)
    have hitsB : cellAt b x y = 1 := cell_eq_one.mpr (by omega)
    have lower := two_cells_le_cells p (mem_sizes.mpr hs) (mem_sizes.mpr ht) hst x y
    change cellAt a x y + cellAt b x y ≤ sumAt (fun z => cellAt z x y) (tiles n p) at lower
    rw [covers x y, hitsA, hitsB] at lower
    have upper := cell_le_one (frame w h) x y
    omega

#print axioms fits_of_exact

end PSR
