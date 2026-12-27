import CutCheck

namespace PSR.Fixed
open EndRows Euclidean Routes

def Regular (xs : List Nat) := ∀ p ∈ xs, Routes.Large p ∧ p < 2^20 ∧ Ordinary p

theorem read_ordinary {zs : List Pair} (h : zs.all ordinaryOK = true) :
    Regular (zs.map Prod.fst) := by
  intro p hp
  obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hp
  have k := ordinary_verified (List.all_eq_true.mp h _ hz)
  exact ⟨k.large,k.upper,k.ordinary⟩

def Terminal (D p : Nat) : Prop :=
  Routes.Large p ∧ p < 2^20 ∧ ∃ a b js, Test a b D js ∧ p = a+b

def Ends (D : Nat) (xs : List Nat) := ∀ p ∈ xs, Terminal D p

/-- The low three bits select the local row for the head child. -/
def applyRows (start : Fin 3) : List Nat → Nat → List Job
  | [], _ => []
  | t::ts, rows =>
    (t,⟨8*start.val + rows%8, by have := start.isLt;omega⟩)::applyRows start ts (rows/8)

theorem exact_sizes (start : Fin 3) (ts : List Nat) (r : Nat) :
    (applyRows start ts r).map Prod.fst = ts := by
  induction ts generalizing r with
  | nil => rfl
  | cons t ts ih => rw [applyRows,List.map_cons,ih]

def loop : Nat → Nat → Nat → List Nat
  | 0, _, _ => []
  | fuel+1, a, b => if b == 0 then [] else
      List.replicate (a/b) b ++ loop fuel b (a%b)

theorem loop_ok (k a b : Nat) (h : quotients k a b < 100) :
    loop k a b = run a b := by
  induction k generalizing a b with
  | zero => simp [quotients] at h
  | succ k ih =>
    rw [quotients] at h
    by_cases z : b=0
    · subst b;rw [run,loop];simp
    · have f : (b == 0) = false := by simp [z]
      simp only [f,Bool.false_eq_true,ite_false] at h
      have small := Nat.lt_of_le_of_lt (Nat.le_add_left (quotients k b (a%b)) (a/b)) h
      rw [loop,run,dite_eq_right z,ih b (a%b) small]
      simp [z]

abbrev EndRow := Nat × Nat × Nat
def endJobs (g : Fin 3) (e : EndRow) :=
  let a := e.2.1
  let b := e.1-a
  let core := loop 36 b a
  applyRows g (a::b::(core++core)) e.2.2

def checkLast (g : Fin 3) (D : Nat) (e : EndRow) :=
  let p := e.1
  let a := e.2.1
  let b := p-a
  let js := endJobs g e
  eligible p && 0 < a && a < b && b < 524288 && quotients 36 b a ≤ 79 &&
    0 < D && e.2.2 < 8^js.length && js.all (good D) && separated js

theorem last_valid {g : Fin 3} {D : Nat} {e : EndRow} (ok : checkLast g D e = true) :
    Terminal D e.1 := by
  obtain ⟨p,a,r⟩ := e
  simp only [checkLast,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨test,pa⟩,lt⟩,_⟩,short⟩,pd⟩,_⟩,goodJobs⟩,clean⟩ := ok
  obtain ⟨large,hi⟩ := eligible_ok test
  have eq : p=a+(p-a) := by omega
  let js := endJobs g (p,a,r)
  have sizes : js.map Prod.fst = children a (p-a) := by
    unfold js endJobs
    simp only [exact_sizes,children,loop_ok 36 (p-a) a (by omega)]
  have bound : js.length ≤ 160 := by
    have len := congrArg List.length sizes
    rw [List.length_map,children,List.length_cons,List.length_cons,List.length_append,
      quotients_ok 36 _ _ (by omega)] at len
    omega
  exact ⟨large,hi,a,p-a,js,⟨eq ▸ large.1,eq ▸ large.2,pd,sizes,bound,goodJobs,clean⟩,eq⟩

theorem check_all {g : Fin 3} {D : Nat} {zs : List EndRow}
    (h : zs.all (checkLast g D) = true) : Ends D (zs.map Prod.fst) := by
  intro p hp
  obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hp
  exact last_valid (List.all_eq_true.mp h _ hz)

theorem ends_append {d : Nat} {a b : List Nat} (u : Ends d a) (v : Ends d b) :
    Ends d (a++b) := fun p hp => (List.mem_append.mp hp).elim (u p) (v p)

#print axioms read_ordinary
#print axioms exact_sizes
#print axioms loop_ok
#print axioms last_valid
#print axioms check_all
end PSR.Fixed
