import BandMixed
import BandSeries
import Zones

namespace PSR.Band

open PSR.Example ScaleStock

set_option exponentiation.threshold 2100000
set_option maxRecDepth 8192

abbrev G := gapScale
abbrev edgeLimit := E 2430010

structure BoardBatch (ins : List Dim) (extra units : Nat) where
  boards : List Board
  holes : List Dim
  contents : (boards.flatMap Board.contents).Perm (ins ++ holes)
  wide : Shelves.Wide G (boards.map Board.size)
  limits : ∀ b ∈ boards.map Board.size, b.1+G ≤ edgeLimit ∧ b.2+G ≤ edgeLimit
  cost : Shelves.cost G (boards.map Board.size) ≤ area ins + extra
  zones : Rim.Zones holes units

def BoardBatch.empty : BoardBatch [] 0 0 where
  boards := []
  holes := []
  contents := .refl _
  wide := by simp [Shelves.Wide]
  limits := by simp
  cost := Nat.le_refl 0
  zones := Rim.no_holes

private theorem one_wide {g : Nat} {d : Dim} (h : g ≤ d.1 ∧ g ≤ d.2) :
    Shelves.Wide g [d] := by simpa [Shelves.Wide] using h

private theorem one_limit {g D : Nat} {d : Dim} (h : d.1+g ≤ D ∧ d.2+g ≤ D) :
    ∀ r ∈ [d], r.1+g ≤ D ∧ r.2+g ≤ D := by simpa using h

private theorem one_cost (g : Nat) (d : Dim) :
    Shelves.cost g [d]=(d.1+g)*(d.2+g) := by simp [Shelves.cost]

def BoardBatch.one {ins holes : List Dim} {extra units : Nat} (b : Board)
    (contents : b.contents.Perm (ins++holes))
    (wide : G ≤ b.size.1 ∧ G ≤ b.size.2)
    (limits : b.size.1+G ≤ edgeLimit ∧ b.size.2+G ≤ edgeLimit)
    (cost : (b.size.1+G)*(b.size.2+G) ≤ area ins+extra)
    (zones : Rim.Zones holes units) : BoardBatch ins extra units where
  boards := [b]
  holes := holes
  contents := by
    change (b.contents++[]).Perm (ins++holes)
    rwa [List.append_nil]
  wide := one_wide wide
  limits := one_limit limits
  cost := by
    change Shelves.cost G [b.size] ≤ area ins+extra
    rwa [one_cost]
  zones := zones

def BoardBatch.join {xs ys : List Dim} {a b u v : Nat}
    (x : BoardBatch xs a u) (y : BoardBatch ys b v) :
    BoardBatch (xs++ys) (a+b) (u+v) where
  boards := x.boards ++ y.boards
  holes := x.holes ++ y.holes
  contents := by
    rw [List.flatMap_append]
    have base := x.contents.append y.contents
    have e := (List.perm_append_comm_assoc x.holes ys y.holes).append_left xs
    exact base.trans (by simpa only [List.append_assoc] using e)
  wide := by rw [List.map_append]; exact x.wide.append y.wide
  limits := by
    rw [List.map_append]
    intro d h
    exact (List.mem_append.mp h).elim (x.limits d) (y.limits d)
  cost := by
    rw [List.map_append,Shelves.cost_append,Transfer.add_areas]
    have a := x.cost
    have b := y.cost
    omega
  zones := x.zones.join y.zones

def BoardBatch.move {xs ys : List Dim} {a u : Nat} (x : BoardBatch xs a u)
    (p : xs.Perm ys) : BoardBatch ys a u where
  boards := x.boards
  holes := x.holes
  contents := x.contents.trans (p.append_right _)
  wide := x.wide
  limits := x.limits
  cost := by rw [← area_perm p]; exact x.cost
  zones := x.zones

def BoardBatch.more {xs : List Dim} {a b u v : Nat} (x : BoardBatch xs a u)
    (cost : a ≤ b) (units : u ≤ v) : BoardBatch xs b v where
  boards := x.boards
  holes := x.holes
  contents := x.contents
  wide := x.wide
  limits := x.limits
  cost := Nat.le_trans x.cost (Nat.add_le_add_left cost _)
  zones := x.zones.more units

theorem BoardBatch.many {α : Type} (xs : List α)
    (items : α → List Dim) (extra units : α → Nat)
    (each : ∀ x ∈ xs, Nonempty (BoardBatch (items x) (extra x) (units x))) :
    Nonempty (BoardBatch (xs.flatMap items) (xs.map extra).sum (xs.map units).sum) := by
  induction xs with
  | nil => exact ⟨BoardBatch.empty⟩
  | cons x xs ih =>
    obtain ⟨head⟩ := each x List.mem_cons_self
    obtain ⟨tail⟩ := ih (fun y hy => each y (List.mem_cons_of_mem x hy))
    exact ⟨head.join tail⟩

theorem area_sq_lower (xs : List Nat) {N : Nat} (lower : ∀ x ∈ xs, N ≤ x) :
    xs.length*N^2 ≤ area (xs.map sq) := by
  induction xs with
  | nil => simp [area]
  | cons x xs ih =>
    have head := Nat.pow_le_pow_left (lower x List.mem_cons_self) 2
    have tail := ih (fun y hy => lower y (List.mem_cons_of_mem x hy))
    change (xs.length+1)*N^2 ≤ x*x+area (xs.map sq)
    rw [Nat.pow_two x,Nat.pow_two N] at head
    rw [Nat.pow_two N] at tail
    rw [Nat.add_mul,Nat.one_mul,Nat.pow_two N]
    omega

theorem area_sq (x : Nat) : area [sq x] = x*x := by simp [area,sq]

theorem gap_positive : 0 < G := Nat.lt_of_lt_of_le (epos _) gapScale_lower

theorem gap_le_n : G ≤ n :=
  Nat.le_trans gapScale_upper (Nat.le_trans (ele (by decide)) n_large)

theorem n_upper : n ≤ E 2000002 := by
  have m : multiplier=E 1000000 := (e_eq 1000000).symm
  have c : 3 ≤ E 2 := by rw [e_eq]; decide
  unfold n count
  rw [m]
  exact emono (emono c (Nat.le_refl (E 1000000))) (Nat.le_refl (E 1000000))

def mixE : Nat := E 206000
def largeK : Nat := E 430000-1
def mixLen : Nat := mixE*(mixE+1)
def mixCore : Nat := mixE*(mixE-1)
def regLen : Nat := largeK^2

theorem mix_order : 2 ≤ mixE := by
  have e : 2=E 1 := (e_eq 1).symm
  rw [e]
  exact ele (by decide)

theorem mixLen_lower : E 412000 ≤ mixLen := by
  have h : E 206000 ≤ mixE+1 := Nat.le_succ _
  exact ebelow (Nat.le_refl (E 206000)) h

theorem mixLen_upper : mixLen ≤ E 412001 := by
  have h : mixE+1 ≤ E 206001 := eplus (Nat.le_refl (E 206000)) (eone 206000)
  exact emono (Nat.le_refl (E 206000)) h

theorem mixLen_pos : 0 < mixLen := Nat.lt_of_lt_of_le (epos _) mixLen_lower

theorem mix_split : mixCore+2*mixE=mixLen := by
  have p : mixE= (mixE-1)+1 := by have := mix_order; omega
  unfold mixCore mixLen
  conv => rhs; rw [Nat.mul_add,Nat.mul_one]
  have e := congrArg (mixE * ·) p
  rw [Nat.mul_add,Nat.mul_one] at e
  omega

theorem largeK_lower : E 429999 ≤ largeK := by
  have p := epos 429999
  change E 429999 ≤ E (429999+1)-1
  rw [← etwice 429999]
  omega

theorem largeK_upper : largeK ≤ E 430000 := Nat.sub_le ..

theorem largeK_pos : 0 < largeK := Nat.lt_of_lt_of_le (epos _) largeK_lower

theorem largeK_odd : largeK%2=1 := by
  unfold largeK
  rw [← etwice 429999]
  have := epos 429999
  omega

theorem regLen_lower : E 859998 ≤ regLen := esqLo largeK_lower
theorem regLen_upper : regLen ≤ E 860000 := esq largeK_upper
theorem regLen_pos : 0 < regLen := Nat.lt_of_lt_of_le (epos _) regLen_lower

theorem mix_margin : 100*mixE*s0 < G := by
  have a : 100 ≤ E 7 := by rw [e_eq]; decide
  have b : 100*mixE*s0 ≤ E 1994074 := emono (emono a (Nat.le_refl (E 206000))) s0_upper
  exact Nat.lt_of_lt_of_le (Nat.lt_of_le_of_lt b (elt (by decide))) gapScale_lower

theorem regular_budget {x t : Nat} (lo : s0 < x) (step : t ≤ 2^411002) :
    largeK^3*t ≤ min x G := by
  have step' : t ≤ E 411002 := by rw [e_eq]; exact step
  have a : largeK^3 ≤ E 1290000 := by
    exact Nat.le_trans (Nat.pow_le_pow_left largeK_upper 3) (Nat.le_of_eq (epow 430000 3))
  have b : largeK^3*t ≤ E 1701002 := emono a step'
  have c := Nat.le_trans b (Nat.le_trans (ele (show 1701002 ≤ 1788065 by decide)) s0_lower)
  exact Nat.le_min.mpr ⟨Nat.le_trans c (Nat.le_of_lt lo),Nat.le_trans c s0_le_gapScale⟩

theorem regular_wide : G < largeK*s0 := by
  have a : E 2218064 ≤ largeK*s0 := ebelow largeK_lower s0_lower
  exact Nat.lt_of_lt_of_le (Nat.lt_of_le_of_lt gapScale_upper (elt (by decide))) a

end PSR.Band
