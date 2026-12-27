import SiteCut

namespace PSR.Rim
open Transfer ScaleStock

def booked (uses : List Key) (k : Key) :=
  List.replicate (uses.count k * allot) (slot k)

theorem partition_units (act : List Nat) {uses : List Key} (cap : ∀ k, uses.count k ≤ E 214)
    (k : Key) : units act k = leftOver act uses k ++ booked uses k := by
  rw [units,leftOver,booked,← copies_eq,Nat.sub_add_cancel (space cap act k)]

theorem area_booked (uses : List Key) (k : Key) :
    area (booked uses k) = uses.count k * area (block k) := by
  rw [booked,block,slot_sum,slot_sum,Nat.mul_assoc]

/-- A different position in the list of visits, or a different position in one
visit's block, has a different physical slot number, even for two equal keys. -/
theorem slot_indices {act : List Nat} {uses : List Key} {k : Key}
    (cap : ∀ q, uses.count q ≤ E 214) :
    ∃ index : Fin (uses.count k) × Fin allot → Fin (places act k),
      (∀ x y, index x = index y → x=y) ∧
      (∀ x, (index x).val < uses.count k*allot) := by
  let f := fun x : Fin (uses.count k) × Fin allot => x.1.val * allot + x.2.val
  have bound (x) : f x < uses.count k*allot := by
    refine Nat.lt_of_lt_of_le ?_ (Nat.mul_le_mul_right _ x.1.isLt)
    rw [Nat.succ_mul]
    exact Nat.add_lt_add_left x.2.isLt _
  let g := fun x => (⟨f x,Nat.lt_of_lt_of_le (bound x) (space cap act k)⟩ : Fin (places act k))
  refine ⟨g,?_,bound⟩
  intro x y h
  have e : x.1.val*allot+x.2.val = y.1.val*allot+y.2.val := congrArg Fin.val h
  have p := Nat.lt_of_le_of_lt (Nat.zero_le _) x.2.isLt
  have a := congrArg (fun n => n / allot) e
  rw [Nat.mul_comm _ allot,Nat.mul_comm y.1.val,Nat.mul_add_div p,Nat.mul_add_div p,
    Nat.div_eq_of_lt x.2.isLt,Nat.div_eq_of_lt y.2.isLt,Nat.add_zero,Nat.add_zero] at a
  rw [a] at e
  exact Prod.ext (Fin.ext a) (Fin.ext (Nat.add_left_cancel e))

theorem add_repeated (n : Nat) (box : Key → Dim) (g : Key) (uses : List Key) :
    (fun k => List.replicate ((g::uses).count k * n) (box k)) =
      combine (post g (List.replicate n (box g)))
        (fun k => List.replicate (uses.count k*n) (box k)) := by
  funext k
  by_cases h : g=k
  · subst g
    simp only [combine,post,List.count_cons_self,Nat.succ_mul]
    rw [Nat.add_comm,copies_eq,ite_true]
  · simp [combine,post,List.count_cons_of_ne h,Ne.symm h]

theorem one_book (g : Key) (uses : List Key) :
    booked (g::uses) = combine (post g (block g)) (booked uses) :=
  add_repeated allot slot g uses

theorem group_visits {ks uses : List Key} (nd : ks.Nodup) (ok : uses ⊆ ks) :
    (uses.flatMap block).Perm (ks.flatMap (booked uses)) := by
  induction uses with
  | nil => simp [booked]
  | cons g uses ih =>
    have h := ok List.mem_cons_self
    have p : (block g).Perm (ks.flatMap (post g (block g))) := by
      rw [unique_post nd,ite_eq_left h]
    rw [one_book,List.flatMap_cons]
    exact (p.append (ih (fun _ m => ok (.tail _ m)))).trans (group_lists ..)

theorem underwritten {ks uses : List Key} (act : List Nat) (nd : ks.Nodup)
    (ok : uses ⊆ ks) (cap : ∀ k, uses.count k ≤ E 214) :
    (ks.flatMap (units act)).Perm
      (ks.flatMap (leftOver act uses) ++ uses.flatMap block) := by
  have eq : units act = combine (leftOver act uses) (booked uses) :=
    funext (partition_units act cap)
  rw [eq]
  exact (group_lists ks (leftOver act uses) (booked uses)).symm.trans
    ((group_visits nd ok).symm.append_left _)

theorem value (act : List Nat) {xs ys : List Key}
    (cap : ∀ k, (xs++ys).count k ≤ E 214) (k : Key) :
    area (leftOver act (xs++ys) k) + area (booked xs k) + area (booked ys k)
      + costCut act k = quota k := by
  have a := unit_area act k
  rw [partition_units act cap k,add_areas,area_booked,List.count_append,Nat.add_mul] at a
  rw [area_booked,area_booked, Nat.add_assoc (area _) (_ * area (block k))]
  exact a

variable {X : Type}
theorem cost_calls (es : List X) (g f : X → Key) (k : Key) :
    sumF es (fun e => (reserve (g e) (f e)).credit (g e) (f e) k) =
      (area (booked (calls es g f) k) : Int) := by
  rw [area_booked,call_count]
  induction es with
  | nil => simp [sumF]
  | cons e es ih =>
    change (reserve (g e) (f e)).credit (g e) (f e) k + sumF es _ = _
    rw [ih]
    by_cases a : g e=k <;> by_cases b : f e=k <;>
      simp [reserve,Bank.credit,a,b,List.count_cons_of_ne,Nat.add_mul] <;> omega

theorem flat_calls (es : List X) (g f : X → Key) :
    (calls es g f).flatMap block =
      es.flatMap (fun e => (reserve (g e) (f e)).bays) := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    change ([g e,f e] ++ calls es g f).flatMap block = _
    rw [List.flatMap_append,ih,List.flatMap_cons (x:=e)]
    simp [reserve,Bank.bays]

#print axioms slot_indices
#print axioms underwritten
#print axioms value
#print axioms cost_calls
end PSR.Rim
