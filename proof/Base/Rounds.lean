import Blocks
import TableSupply

namespace PSR.Fixed
open Routes Fresh Words

structure Round where
  a : List Nat
  b : List Nat
  c : List Nat

def Round.pool (r : Round) := r.a ++ (r.b ++ r.c)
def pools : List Round → Nat → List Nat
  | [], _ => []
  | r::_, 0 => r.pool
  | _::rs, j+1 => pools rs j

def raw (rs : List Round) :=
  rs.flatMap Round.a ++ (rs.flatMap Round.b ++ rs.flatMap Round.c)

theorem weave (rs : List Round) : (rs.flatMap Round.pool).Perm (raw rs) := by
  induction rs with
  | nil => exact .nil
  | cons r rs ih =>
    rw [List.flatMap_cons]
    refine (ih.append_left r.pool).trans ?_
    simp only [Round.pool,raw,List.flatMap_cons,List.append_assoc]
    apply List.Perm.append_left
    have t := List.perm_append_comm_assoc (r.b++r.c)
      (rs.flatMap Round.a) (rs.flatMap Round.b ++ rs.flatMap Round.c)
    simp only [List.append_assoc] at t
    refine t.trans (List.Perm.append_left _ (List.Perm.append_left _ ?_))
    exact List.perm_append_comm_assoc _ _ _

def Fits (pick : Round → List Nat) : Prop :=
  ∀ r, (∀ p ∈ pick r, p ∈ r.pool) ∧ (r.pool.Nodup → (pick r).Nodup)

theorem fitA : Fits Round.a := fun _ =>
  ⟨fun _ h => List.mem_append.mpr (.inl h),fun nd => (List.nodup_append.mp nd).1⟩
theorem fitB : Fits Round.b := fun _ =>
  ⟨fun _ h => List.mem_append.mpr (.inr (List.mem_append.mpr (.inl h))),
   fun nd => (List.nodup_append.mp (List.nodup_append.mp nd).2.1).1⟩
theorem fitC : Fits Round.c := fun _ =>
  ⟨fun _ h => List.mem_append.mpr (.inr (List.mem_append.mpr (.inr h))),
   fun nd => (List.nodup_append.mp (List.nodup_append.mp nd).2.1).2.1⟩

def shape (pick : Round → List Nat) : Nat → List Round → Prop
  | s, [] => s = 90
  | s, r::rs => (pick r).length = s ∧ shape pick 90 rs

theorem in_pool {p j : Nat} {rs : List Round} (m : p ∈ pools rs j) :
    p ∈ rs.flatMap Round.pool := by
  induction rs generalizing j with
  | nil => simp [pools] at m
  | cons r rs ih =>
    rw [List.flatMap_cons,List.mem_append]
    cases j with
    | zero => exact Or.inl m
    | succ j => exact Or.inr (ih (j:=j) m)

theorem marks {rs : List Round} (good : Regular (rs.flatMap Round.pool))
    (nd : (rs.flatMap Round.pool).Nodup) : Marks (pools rs) := by
  refine ⟨fun i _ p hp => (good p (in_pool hp)).1.1,?_⟩
  intro i hi
  clear good hi
  induction rs generalizing i with
  | nil => simp [pools]
  | cons r rs ih =>
    rw [List.flatMap_cons,List.nodup_append] at nd
    cases i with
    | zero => exact nd.1
    | succ i => exact ih nd.2.1 i

def tag (ps : List Nat) (i : Nat) := if h : i < ps.length then ps[i] else 0
theorem tagging {ps : List Nat} {s : Nat} (size : ps.length = s)
    (nd : ps.Nodup) (big : ∀ p ∈ ps, Routes.Large p) :
    Names s (fun p => p ∈ ps) (tag ps) := by
  subst s
  constructor
  · intro i hi
    rw [tag,dite_eq_left hi]
    exact ⟨big _ (List.getElem_mem hi),List.getElem_mem hi⟩
  · intro i hi j hj ne eq
    rw [tag,dite_eq_left hi,tag,dite_eq_left hj] at eq
    exact ne (nd.eq_of_getElem_eq hi hj eq)

theorem reg_join {xs ys : List Nat} (a : Regular xs) (b : Regular ys) :
    Regular (xs++ys) := fun p hp => (List.mem_append.mp hp).elim (a p) (b p)

theorem one_round {n la ha lb hb lc hc : Nat} (a : Row n la ha)
    (b : Row n lb hb) (c : Row n lc hc) : Regular (Round.mk a.ps b.ps c.ps).pool :=
  reg_join a.cuts (reg_join b.cuts c.cuts)

#print axioms weave
#print axioms marks
#print axioms tagging
end PSR.Fixed
