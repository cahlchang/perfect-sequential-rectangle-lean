import Requests

namespace PSR.Transfer
open ScaleNetwork

variable {X E : Type}
def sumF {A : Type} (xs : List A) (f : A → Int) := (xs.map f).sum

theorem sumEq {A : Type} {xs : List A} {f g : A → Int}
    (e : ∀ x ∈ xs, f x = g x) : sumF xs f = sumF xs g := by
  unfold sumF
  rw [List.map_congr_left e]

theorem sumPlus {A : Type} (xs : List A) (f g : A → Int) :
    sumF xs (fun x => f x + g x) = sumF xs f + sumF xs g := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [sumF,List.map_cons,List.sum_cons] at *
    omega

theorem sumMinus {A : Type} (xs : List A) (f g : A → Int) :
    sumF xs (fun x => f x - g x) = sumF xs f - sumF xs g := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [sumF,List.map_cons,List.sum_cons] at *
    omega

theorem commute (xs : List X) (es : List E) (f : X → E → Int) :
    sumF xs (fun x => sumF es (f x)) = sumF es (fun e => sumF xs (fun x => f x e)) := by
  induction xs with
  | nil =>
    change 0 = sumF es (fun _ => 0)
    induction es with
    | nil => rfl
    | cons e es ih =>
      change 0 = (0 : Int) + sumF es (fun _ => 0)
      rw [Int.zero_add]; exact ih
  | cons x xs ih =>
    change sumF es (f x) + sumF xs (fun x => sumF es (f x)) =
      sumF es (fun e => f x e + sumF xs (fun x => f x e))
    rw [sumPlus,ih]

theorem sum_perm {A : Type} {xs ys : List A} (p : xs.Perm ys) (f : A → Int) :
    sumF xs f = sumF ys f := by
  unfold sumF
  induction p with
  | nil => rfl
  | cons _ _ ih => simp only [List.map_cons,List.sum_cons,ih]
  | swap => simp only [List.map_cons,List.sum_cons];omega
  | trans _ _ x y => exact x.trans y

theorem keep {A : Type} (xs : List A) (f : A → Int) (p : A → Bool)
    (h : ∀ x, p x = false → f x = 0) : sumF xs f = sumF (xs.filter p) f := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    unfold sumF at ih ⊢
    cases t : p x <;> simp [t,h,ih]

variable [DecidableEq X]

theorem select_one (xs : List X) (nd : xs.Nodup) (a : X) (v : Int) :
    sumF xs (fun x => if a=x then v else 0) = if a ∈ xs then v else 0 := by
  induction xs with
  | nil => simp [sumF]
  | cons x xs ih =>
    obtain ⟨no,ok⟩ := List.nodup_cons.mp nd
    change (if a=x then v else 0) + sumF xs (fun y => if a=y then v else 0) = _
    rw [ih ok]
    by_cases eq : a=x
    · subst x; simp [no]
    · simp [eq]

theorem on_incident (g : Graph X E) (es : List E) (nd : es.Nodup)
    (all : ∀ e, e ∈ es) (flow : E → Int) (x : X) :
    sumF es (incidence g flow x) = divergence g flow x := by
  let p := fun e => decide (g.src e = x ∨ g.dst e = x)
  have pe : (es.filter p).Perm (g.incident x) := by
    apply (List.perm_ext_iff_of_nodup (nd.sublist List.filter_sublist) (g.incident_nodup x)).mpr
    intro e
    simp only [List.mem_filter,all,true_and,p,decide_eq_true_eq,g.incident_iff]
  refine (keep es _ p ?_).trans (sum_perm pe _)
  intro e he
  simp [p] at he
  simp [incidence,he]

def charge (g f k : Key) (z : Int) : Int :=
  (if g=k then z else 0) - (if f=k then z else 0)

/-- Push divergence down along a many-to-one map. An edge whose endpoints
coincide after merging contributes zero. Multiplicities of parallel edges stay. -/
theorem merged (g : Graph X E) (tag : X → Key) (es : List E) (nd : es.Nodup)
    (all : ∀ e, e ∈ es) (flow : E → Int) (demand : X → Int)
    (bal : ∀ x, divergence g flow x = demand x)
    (k : Key) (fiber : List X) (once : fiber.Nodup) (correct : ∀ x, x ∈ fiber ↔ tag x = k) :
    sumF es (fun e => charge (tag (g.src e)) (tag (g.dst e)) k (flow e)) =
    sumF fiber demand := by
  have eq : sumF fiber demand = sumF fiber (fun x => sumF es (incidence g flow x)) := by
    apply sumEq
    intro x _
    exact ((on_incident g es nd all flow x).trans (bal x)).symm
  rw [eq,commute fiber es (incidence g flow)]
  apply sumEq
  intro e _
  unfold incidence charge
  rw [sumMinus, select_one fiber once, select_one fiber once]
  simp only [correct]

omit [DecidableEq X] in
theorem merged_degree (g : Graph X E) (fiber : List X)
    (degree : ∀ x, (g.incident x).length ≤ 2^26) (size : fiber.length ≤ 2^186) :
    (fiber.flatMap g.incident).length ≤ 2^212 := by
  have aux (l : List X) : (l.flatMap g.incident).length ≤ l.length*2^26 := by
    induction l with
    | nil => simp
    | cons x xs ih =>
      rw [List.flatMap_cons,List.length_append,List.length_cons,Nat.succ_mul,Nat.add_comm (xs.length*_)]
      exact Nat.add_le_add (degree _) ih
  exact Nat.le_trans (aux fiber)
    (Nat.le_trans (Nat.mul_le_mul_right _ size) (Nat.le_of_eq (Nat.pow_add 2 186 26).symm))

#print axioms merged
#print axioms merged_degree
end PSR.Transfer
