import BandScales
import Powers

namespace PSR.Band

structure Series where
  start : Nat
  step : Nat
  count : Nat

def Series.vals (a : Series) : List Nat :=
  (List.range a.count).map fun j => a.start+j*a.step

def Series.shift (a : Series) (D : Nat) : Series :=
  ⟨a.start+D,a.step,a.count⟩

theorem Series.vals_shift (a : Series) (D : Nat) :
    (a.shift D).vals = a.vals.map (·+D) := by
  simp only [Series.vals, Series.shift, List.map_map]
  congr 1
  funext i
  change a.start+D+i*a.step = a.start+i*a.step+D
  omega

theorem Series.vals_nodup {a : Series} (h : 0 < a.step) : a.vals.Nodup := by
  rw [Series.vals, List.nodup_iff_pairwise_ne, List.pairwise_map]
  apply List.Pairwise.imp _ List.nodup_range
  intro i j ne eq
  exact ne (Nat.eq_of_mul_eq_mul_right h (Nat.add_left_cancel eq))

def live (as : List Series) : List Series :=
  as.filter fun a => decide (0 < a.count)

theorem live_flat (as : List Series) : (live as).flatMap Series.vals=as.flatMap Series.vals := by
  induction as with
  | nil => rfl
  | cons a as ih =>
    unfold live at ih
    by_cases p : 0 < a.count
    · simp [live, p, ih]
    · have zero : a.count=0 := by omega
      have empty : a.vals=[] := by simp [Series.vals,zero]
      simp [live, p, empty, ih]

theorem live_count {as : List Series} {a : Series} (h : a ∈ live as) : 0 < a.count :=
  of_decide_eq_true (List.mem_filter.mp h).2

theorem live_length (as : List Series) : (live as).length ≤ as.length :=
  List.length_filter_le _ _

def firstIndex (lo r m : Nat) : Nat :=
  lo/m + if r < lo%m then 1 else 0

def segment (lo hi r m : Nat) : Series :=
  let first := firstIndex lo r m*m+r
  ⟨first,m,if first ≤ hi then (hi-first)/m+1 else 0⟩

theorem firstIndex_bounds {lo r m : Nat} (hr : r < m) :
    lo ≤ firstIndex lo r m*m+r ∧ firstIndex lo r m*m+r < lo+m := by
  have pos : 0 < m := by omega
  have rem := Nat.mod_lt lo pos
  have eq : lo%m+lo/m*m=lo := by
    rw [Nat.mul_comm (lo/m) m]
    exact Nat.mod_add_div lo m
  unfold firstIndex
  split
  · rw [Nat.add_mul, Nat.one_mul]
    omega
  · rw [Nat.add_zero]
    omega

theorem segment_mem {lo hi r m x : Nat} (hr : r < m) :
    x ∈ (segment lo hi r m).vals ↔ lo ≤ x ∧ x ≤ hi ∧ x%m=r := by
  have pos : 0 < m := by omega
  let q := firstIndex lo r m
  let a := q*m+r
  have bounds : lo ≤ a ∧ a < lo+m := firstIndex_bounds hr
  change x ∈ ((List.range (if a ≤ hi then (hi-a)/m+1 else 0)).map
    (fun k => a+k*m)) ↔ _
  constructor
  · intro mem
    obtain ⟨k,hk,eq⟩ := List.mem_map.mp mem
    have lt := List.mem_range.mp hk
    have le : a ≤ hi := by
      by_cases le : a ≤ hi
      · exact le
      · rw [ite_eq_right le] at lt
        omega
    rw [ite_eq_left le] at lt
    have km := (Nat.le_div_iff_mul_le pos).mp (show k ≤ (hi-a)/m by omega)
    have form : x=(q+k)*m+r := by
      rw [← eq, Nat.add_mul]
      dsimp only [a]
      omega
    refine ⟨by omega,by omega,?_⟩
    rw [form, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hr]
  · rintro ⟨lower,upper,hrem⟩
    have form : x=x/m*m+r := by
      rw [← hrem, Nat.add_comm, Nat.mul_comm (x/m) m, Nat.mod_add_div]
    have leq : q ≤ x/m := by
      apply Classical.byContradiction
      intro h
      have atLeast := Nat.mul_le_mul_right m (show x/m+1 ≤ q by omega)
      rw [Nat.add_mul, Nat.one_mul] at atLeast
      dsimp only [a] at bounds
      omega
    let k := x/m-q
    have split : x/m=q+k := by dsimp [k]; omega
    have eq : a+k*m=x := by
      conv => rhs; rw [form,split,Nat.add_mul]
      dsimp only [a]
      omega
    have le : a≤hi := by omega
    have mulLe : k*m ≤ hi-a := by omega
    have divLe := (Nat.le_div_iff_mul_le pos).mpr mulLe
    apply List.mem_map.mpr
    refine ⟨k, List.mem_range.mpr ?_, eq⟩
    rw [ite_eq_left le]
    omega

theorem segment_mod_of_mem {lo hi r m x : Nat} (hr : r < m)
    (h : x ∈ (segment lo hi r m).vals) : x%m=r := (segment_mem hr).mp h |>.2.2

theorem length_flatMap_le {α β : Type} (xs : List α) (f : α → List β) {b : Nat}
    (h : ∀ x ∈ xs, (f x).length ≤ b) : (xs.flatMap f).length ≤ xs.length*b := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have head := h x List.mem_cons_self
    have tail := ih (fun y hy => h y (List.mem_cons_of_mem x hy))
    rw [List.flatMap_cons, List.length_append, List.length_cons, Nat.add_mul, Nat.one_mul]
    omega

theorem append_disjoint_nodup {as bs : List Nat} (ha : as.Nodup) (hb : bs.Nodup)
    (dif : ∀ x ∈ as, x ∉ bs) : (as++bs).Nodup := by
  apply List.nodup_append.mpr
  refine ⟨ha,hb,?_⟩
  intro x hx y hy eq
  subst y
  exact dif x hx hy

theorem add_map_nodup {as : List Nat} (nd : as.Nodup) (D : Nat) :
    (as.map (·+D)).Nodup := by
  rw [List.nodup_iff_pairwise_ne, List.pairwise_map]
  apply List.Pairwise.imp _ nd
  intro a b ne e
  exact ne (Nat.add_right_cancel e)

end PSR.Band
