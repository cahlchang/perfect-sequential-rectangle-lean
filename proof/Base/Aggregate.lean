import Std

namespace PSR
universe u v

def tally {α : Type u} (xs : List α) (f : α → Nat) := (xs.map f).sum

namespace tally
variable {α : Type u} {β : Type v} {xs ys : List α} {f g : α → Nat}
@[simp] theorem nil (f : α → Nat) : tally [] f = 0 := rfl
@[simp] theorem cons (x : α) (xs : List α) (f : α → Nat) :
    tally (x::xs) f = f x + tally xs f := by simp [tally]
@[simp] theorem append (xs ys : List α) (f : α → Nat) :
    tally (xs++ys) f = tally xs f + tally ys f := by simp [tally]

theorem congr (h : ∀ x ∈ xs, f x = g x) : tally xs f = tally xs g :=
  congrArg List.sum (List.map_congr_left h)

theorem perm (h : xs.Perm ys) (f : α → Nat) : tally xs f = tally ys f :=
  by
    induction h with
    | nil => rfl
    | cons _ _ ih => simp only [cons,ih]
    | swap => simp only [cons];ac_rfl
    | trans _ _ h k => exact h.trans k

theorem mono (h : ∀ x ∈ xs, f x ≤ g x) : tally xs f ≤ tally xs g := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons x xs ih =>
    rw [cons,cons]
    exact Nat.add_le_add (h x List.mem_cons_self) (ih (fun y hy => h _ (.tail _ hy)))

theorem plus (xs : List α) (f g : α → Nat) :
    tally xs (fun x => f x + g x) = tally xs f + tally xs g := by
  induction xs <;> simp only [cons,nil,Nat.zero_add, *]
  ac_rfl

theorem times (xs : List α) (f : α → Nat) (n : Nat) :
    tally xs (fun x => f x * n) = tally xs f * n := by
  induction xs <;> simp only [cons,nil,Nat.zero_mul,Nat.add_mul, *]

theorem scale (n : Nat) (xs : List α) (f : α → Nat) :
    tally xs (fun x => n * f x) = n * tally xs f := by
  induction xs <;> simp only [cons,nil,Nat.mul_zero,Nat.mul_add, *]

theorem const (xs : List α) (n : Nat) : tally xs (fun _ => n) = xs.length*n := by
  induction xs <;> simp only [cons,nil,List.length_nil,List.length_cons,
    Nat.zero_mul,Nat.succ_mul, *]
  exact Nat.add_comm ..

theorem zero (xs : List α) : tally xs (fun _ => 0) = 0 := by rw [const,Nat.mul_zero]
theorem cap {n : Nat} (h : ∀ x ∈ xs, f x ≤ n) : tally xs f ≤ xs.length*n :=
  Nat.le_trans (mono (g:=fun _ => n) h) (Nat.le_of_eq (const xs n))
theorem lower {n : Nat} (h : ∀ x ∈ xs, n ≤ f x) : xs.length*n ≤ tally xs f := by
  rw [← const]
  exact mono h

theorem each {a : α} (ha : a ∈ xs) (f : α → Nat) : f a ≤ tally xs f := by
  induction xs with
  | nil => simp at ha
  | cons x xs ih =>
    rw [cons]
    rcases List.mem_cons.mp ha with rfl|h
    · exact Nat.le_add_right ..
    · exact Nat.le_trans (ih h) (Nat.le_add_left ..)

theorem light {n : Nat} (ne : 0 < xs.length) (h : tally xs f ≤ xs.length*n) :
    ∃ x ∈ xs, f x ≤ n := by
  apply Classical.byContradiction
  intro no
  have more := lower (n:=n+1) (f:=f) (xs:=xs) (fun x hx =>
    Nat.lt_of_not_ge (fun le => no ⟨x,hx,le⟩))
  rw [Nat.mul_succ] at more
  omega

theorem map (xs : List α) (f : α → β) (g : β → Nat) :
    tally (xs.map f) g = tally xs (fun x => g (f x)) := by simp [tally,Function.comp_def]
theorem flat (xs : List α) (f : α → List β) (g : β → Nat) :
    tally (xs.flatMap f) g = tally xs (fun x => tally (f x) g) := by
  induction xs <;> simp only [List.flatMap_nil,List.flatMap_cons,append,cons,nil, *]
theorem swap (xs : List α) (bs : List β) (f : α → β → Nat) :
    tally xs (fun x => tally bs (f x)) = tally bs (fun y => tally xs (fun x => f x y)) := by
  induction xs with
  | nil => simp only [nil,zero]
  | cons x xs ih => simp only [cons,ih,plus]

theorem single [DecidableEq α] (nd : xs.Nodup) (x : α) (n : Nat) :
    tally xs (fun a => if x = a then n else 0) = if x ∈ xs then n else 0 := by
  induction xs with
  | nil => simp
  | cons y ys ih =>
    obtain ⟨hy,hu⟩ := List.nodup_cons.mp nd
    by_cases h : x=y
    · subst y; simp [ih hu,hy]
    · simp [ih hu,h]

theorem only [DecidableEq α] (nd : xs.Nodup) (x : α) (n : Nat) :
    tally xs (fun a => if x = a then n else 0) ≤ n := by
  rw [single nd]
  split <;> omega
end tally
end PSR
