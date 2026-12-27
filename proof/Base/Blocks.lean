import EndTest

namespace PSR.Fixed

def asc (hi : Nat) : Nat → List Nat → Bool
  | _, [] => true
  | lo, p::ps => lo < p && p ≤ hi && asc hi p ps

structure Interval (lo hi : Nat) (xs : List Nat) : Prop where
  nd : xs.Nodup
  range : ∀ p ∈ xs, lo < p ∧ p ≤ hi

theorem asc_ok {hi lo : Nat} {xs : List Nat} (check : asc hi lo xs = true) :
    Interval lo hi xs := by
  induction xs generalizing lo with
  | nil => exact ⟨List.nodup_nil,by simp⟩
  | cons p ps ih =>
    simp only [asc,Bool.and_eq_true,decide_eq_true_eq] at check
    obtain ⟨⟨a,b⟩,c⟩ := check
    have h := ih c
    have no : p ∉ ps := fun bad => (Nat.lt_irrefl p) (h.range p bad).1
    refine ⟨List.nodup_cons.mpr ⟨no,h.nd⟩,?_⟩
    intro q hq
    rcases List.mem_cons.mp hq with rfl|m
    · exact ⟨a,b⟩
    · exact ⟨Nat.lt_trans a (h.range _ m).1,(h.range _ m).2⟩

theorem Interval.join {lo mid hi : Nat} {xs ys : List Nat}
    (a : Interval lo mid xs) (b : Interval mid hi ys)
    (left : lo ≤ mid) (right : mid ≤ hi) : Interval lo hi (xs++ys) := by
  refine ⟨List.nodup_append.mpr ⟨a.nd,b.nd,?_⟩,?_⟩
  · rintro p hp _ hq rfl
    exact Nat.not_lt_of_ge (a.range _ hp).2 (b.range _ hq).1
  · intro p hp
    rcases List.mem_append.mp hp with h|h
    · exact ⟨(a.range _ h).1,Nat.le_trans (a.range _ h).2 right⟩
    · exact ⟨Nat.lt_of_le_of_lt left (b.range _ h).1,(b.range _ h).2⟩

structure Row (n lo hi : Nat) where
  ps : List Nat
  count : ps.length = n
  cuts : Regular ps
  sorted : Interval lo hi ps

def rowOf {n lo hi : Nat} (zs : List Pair) (len : zs.length = n)
    (ok : zs.all ordinaryOK = true) (unique : asc hi lo (zs.map Prod.fst) = true) :
    Row n lo hi :=
  ⟨zs.map Prod.fst,by rw [List.length_map,len],read_ordinary ok,asc_ok unique⟩

def baseA := 277*353*373*419*283*379*337*383
def baseB := 431*433*317*509*463*479*457*577
def baseC := 439*601*569*587*503*547*467*491

structure Batch (n d : Nat) where
  ps : List Nat
  count : ps.length = n
  tests : Ends d ps

def batchOf {n d : Nat} (g : Fin 3) (zs : List EndRow) (len : zs.length = n)
    (ok : zs.all (checkLast g d) = true) : Batch n d :=
  ⟨zs.map Prod.fst,by rw [List.length_map,len],check_all ok⟩

def Batch.join {n m d : Nat} (x : Batch n d) (y : Batch m d) : Batch (n+m) d :=
  ⟨x.ps++y.ps,by rw [List.length_append,x.count,y.count],ends_append x.tests y.tests⟩

theorem negative : asc 8 1 [2,3,3] = false ∧ asc 8 1 [2,8,4] = false ∧
    asc 8 1 [2,3,9] = false ∧ checkLast 0 baseA (632101,134587,0) = false ∧
    ([(2,1),(3,1)] : List Pair).length ≠ 3 := by decide +kernel

#print axioms asc_ok
#print axioms rowOf
#print axioms batchOf
#print axioms negative
end PSR.Fixed
