import Zones

namespace PSR.Rim
open Transfer ScaleStock Band

def subtotal (a : Account) (t : Nat) (ds : List Nat) :=
  tally ds (fun i => area (a (t,i)))

def credit (act : List Nat) (t : Nat) := if t ∈ act then delta t else 0
def imbalance (act : List Nat) (a : Account) (t : Nat) : Int :=
  (subtotal a t stages : Int) - credit act t

theorem natural_sum {α : Type} (xs : List α) (f : α → Nat) :
    sumF xs (fun x => (f x : Int)) = (tally xs f : Int) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    change (f x : Int) + sumF xs _ = _
    rw [ih,tally.cons,Int.natCast_add]

theorem filtered {α : Type} (xs : List α) (f : α → Nat) (p : α → Bool) :
    tally xs (fun x => if p x then f x else 0) = tally (xs.filter p) f := by
  induction xs with
  | nil => rfl
  | cons x xs ih => cases e : p x <;> simp [e,ih]

theorem cost_row (ts : List Nat) (a : Account) :
    tally ts (fun t => subtotal a t stages) = area ((book ts).flatMap a) := by
  rw [cost_total]
  exact tally.swap ts stages (fun t i => area (a (t,i)))

theorem square_units {g : Key} {zs : List Dim} (ok : scaleJob g zs) :
    g.1^2 ∣ area zs := by
  induction zs with
  | nil => exact Nat.dvd_zero _
  | cons x xs ih =>
    have h := ok x List.mem_cons_self
    simp only [area,List.map_cons,List.sum_cons]
    rw [Nat.pow_two]
    apply Nat.dvd_add (Nat.mul_dvd_mul h.1 h.2.2.1)
    rw [← Nat.pow_two]
    exact ih (fun y hy => ok _ (.tail _ hy))

theorem subtotal_dvd {a : Account} (ok : ∀ k, scaleJob k (a k))
    (t : Nat) (ds : List Nat) : t^2 ∣ subtotal a t ds := by
  induction ds with
  | nil => exact Nat.dvd_zero _
  | cons d ds ih =>
    rw [subtotal,tally.cons]
    exact Nat.dvd_add (square_units (ok (t,d))) ih

theorem credit_dvd (act : List Nat) (t : Nat) : t^2 ∣ credit act t := by
  unfold credit
  split
  · rw [delta,at_top_min,Nat.mul_pow]
    exact Nat.dvd_trans (Nat.dvd_mul_right ..) (Nat.dvd_mul_left ..)
  · exact Nat.dvd_zero _

theorem residual_unit {a : Account} (ok : ∀ k, scaleJob k (a k))
    (act : List Nat) (t : Nat) : (t : Int)^2 ∣ imbalance act a t := by
  rw [← Int.natCast_pow]
  exact Int.dvd_sub (Int.natCast_dvd_natCast.mpr (subtotal_dvd ok t stages))
    (Int.natCast_dvd_natCast.mpr (credit_dvd act t))

theorem subtotal_size {a : Account} (sm : ∀ k, area (a k) ≤ allowance k.2)
    {ds : List Nat} (size : ds.length ≤ E 18) {j : Nat} (le : ∀ i ∈ ds, i ≤ j) (t : Nat) :
    subtotal a t ds ≤ E 5049 * base j^2 := by
  have b (i : Nat) (hi : i ∈ ds) : area (a (t,i)) ≤ E 5031 * base j^2 :=
    Nat.le_trans (sm (t,i)) (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (base_le (le i hi)) _))
  have c := Nat.le_trans (tally.cap b) (Nat.mul_le_mul_right _ size)
  rw [← Nat.mul_assoc,emul] at c
  exact c

theorem demand_size : topDemandLimit = E 5100 * base top^2 := by
  change flowLimit (topT*flowLength 395000) 5100 = _
  unfold flowLimit base top E
  rw [flowLength_eq,Nat.mul_comm (_^2)]

variable {js : LabelList} {s : Scales js} {v : ProductNet s} {a : Account} {rs : List Dim}

theorem sum_filter (ts xs : List Nat) :
    tally ts (credit (ts.filter (fun t => decide (t ∈ xs)))) =
      tally (ts.filter (fun t => decide (t ∈ xs))) delta := by
  rw [← filtered]
  apply tally.congr
  intro t ht
  simp [credit,ht]

theorem all_credits (v : ProductNet s) : tally s.ts (credit v.active) = v.saving :=
  sum_filter s.ts (v.vs.map v.t)

theorem conservation (r : Routed v rs a) :
    sumF s.ts (imbalance v.active a) = 0 := by
  unfold imbalance
  rw [sumMinus,natural_sum,natural_sum,cost_row,r.exactSum,all_credits,Int.sub_self]

theorem small_demand (r : Routed v rs a) {t : Nat} (ht : t ∈ s.ts) :
    (imbalance v.active a t).natAbs ≤ topDemandLimit := by
  have u := subtotal_size r.limited stages_size (j:=top) (fun _ hi => (stage_bounds hi).2) t
  have l : credit v.active t ≤ E 4766 * base top^2 := by
    unfold credit
    split
    · exact delta_high (s:=s) ht
    · exact Nat.zero_le _
  have x := Nat.le_trans u (Nat.mul_le_mul_right _ (ele (by decide : 5049 ≤ 5100)))
  have y := Nat.le_trans l (Nat.mul_le_mul_right _ (ele (by decide : 4766 ≤ 5100)))
  rw [demand_size,imbalance]
  omega

theorem inactive (r : Routed v rs a) {t : Nat} (h : t ∉ v.active) :
    imbalance v.active a t = 0 := by
  have e : subtotal a t stages = 0 := by
    rw [subtotal,← tally.zero stages]
    apply tally.congr
    intro i _
    have no : a (t,i) = [] := Classical.byContradiction (fun k => h (r.live (t,i) k))
    rw [no];rfl
  simp [imbalance,credit,e,h]

#print axioms residual_unit
#print axioms conservation
#print axioms small_demand
end PSR.Rim
