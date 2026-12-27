import Accounts

namespace PSR.Rim
open Transfer

variable {X : Type}

def fiber (xs : List X) (f : X → Nat) (t : Nat) :=
  xs.filter (fun x => decide (f x=t))

theorem in_fiber {xs : List X} {f : X → Nat} {t : Nat} {x : X} :
    x ∈ fiber xs f t ↔ x ∈ xs ∧ f x=t := by simp [fiber]

theorem align_sum (xs : List X) (f : X → Nat) (z : X → Int) {ts : List Nat}
    (nd : ts.Nodup) (into : ∀ x, f x ∈ ts) :
    sumF ts (fun t => sumF (fiber xs f t) z) = sumF xs z := by
  have one (t : Nat) : sumF (fiber xs f t) z =
      sumF xs (fun x => if f x=t then z x else 0) := by
    induction xs with
    | nil => rfl
    | cons x xs ih =>
      by_cases h : f x=t <;> simp [fiber,sumF,h] at ih ⊢ <;> exact ih
  simp only [one]
  rw [commute]
  apply sumEq
  intro x _
  rw [select_one ts nd,ite_eq_left (into x)]

noncomputable def liftFirst (xs : List X) (f : X → Nat) (z : Nat → Int) (x : X) : Int :=
  open Classical in
  if (fiber xs f (f x)).head? = some x then z (f x) else 0

theorem lift_either (xs : List X) (f : X → Nat) (z : Nat → Int) (x : X) :
    liftFirst xs f z x = z (f x) ∨ liftFirst xs f z x = 0 := by
  unfold liftFirst;split <;> simp

theorem lift_group {xs : List X} (nd : xs.Nodup) (f : X → Nat) (z : Nat → Int)
    (absent : ∀ t, t ∉ xs.map f → z t=0) (t : Nat) :
    sumF (fiber xs f t) (liftFirst xs f z) = z t := by
  classical
  have unique : (fiber xs f t).Nodup := List.filter_sublist.nodup nd
  cases e : fiber xs f t with
  | nil =>
    have missing : t ∉ xs.map f := by
      intro m
      obtain ⟨x,hx,rfl⟩ := List.mem_map.mp m
      have h : x ∈ fiber xs f (f x) := in_fiber.mpr ⟨hx,rfl⟩
      rw [e] at h
      simp at h
    exact (absent t missing).symm
  | cons x ys =>
    rw [e] at unique
    have h : sumF (x::ys) (liftFirst xs f z) =
        sumF (x::ys) (fun a => if x=a then z t else 0) := by
      apply sumEq
      intro a ha
      rw [← e] at ha
      have v := (in_fiber.mp ha).2
      unfold liftFirst
      rw [v,e]
      simp
    rw [h,select_one _ unique,ite_eq_left List.mem_cons_self]

theorem lift_total {xs : List X} {ts : List Nat} (nd : xs.Nodup)
    (unique : ts.Nodup) (f : X → Nat) (z : Nat → Int) (into : ∀ x, f x ∈ ts)
    (absent : ∀ t, t ∉ xs.map f → z t=0) :
    sumF xs (liftFirst xs f z) = sumF ts z := by
  rw [← align_sum xs f _ unique into]
  exact sumEq (fun t _ => lift_group nd f z absent t)

def groupAt (xs : List X) (f : X → Nat) (k : Key) :=
  if k.2=top then fiber xs f k.1 else []

theorem group_exact {xs : List X} (full : ∀ x, x ∈ xs) (f : X → Nat) (k : Key) (x : X) :
    x ∈ groupAt xs f k ↔ atTop (f x) = k := by
  obtain ⟨t,j⟩ := k
  by_cases hj : j=top
  · subst j;simp [groupAt,atTop,top,in_fiber,full]
  · simp [groupAt,hj,atTop,Ne.symm hj,top] at *

theorem group_unique {xs : List X} (nd : xs.Nodup) (f : X → Nat) (k : Key) :
    (groupAt xs f k).Nodup := by
  unfold groupAt;split
  · exact List.filter_sublist.nodup nd
  · exact List.nodup_nil

theorem group_size {xs : List X} {n : Nat} {f : X → Nat}
    (b : ∀ t, (fiber xs f t).length ≤ n) (k : Key) :
    (groupAt xs f k).length ≤ n := by
  unfold groupAt; split
  · exact b _
  · exact Nat.zero_le _

theorem group_sum {xs : List X} (nd : xs.Nodup) (f : X → Nat) (z : Nat → Int)
    (absent : ∀ t, t ∉ xs.map f → z t=0) (k : Key) :
    sumF (groupAt xs f k) (liftFirst xs f z) = if k.2=top then z k.1 else 0 := by
  unfold groupAt; split
  · exact lift_group nd f z absent _
  · rfl

#print axioms lift_total
#print axioms group_sum
end PSR.Rim
