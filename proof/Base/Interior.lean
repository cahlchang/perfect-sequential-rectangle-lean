import Assembly

namespace PSR.Example
open ScaleStock

def AllowedLabel (k : Nat) : Prop := 0 < k ∧ k < 2^395001
def Small (xs : List Nat) := ∀ k ∈ xs, AllowedLabel k

/-- One part with a forbidden list. This is the remaining local input of §§3,5–8. -/
def PieceTask : Prop :=
  ∀ (d : Nat), 188000 ≤ d → d ≤ 395000 →
    ∀ r : Dim, Allowed d r.1 → Allowed d r.2 →
    ∀ seen : List Nat, seen.Nodup → Small seen → seen.length < 2^7520 →
    ∃ ys, Refines [r] (ys.map sq) ∧ (ys ++ seen).Nodup ∧ Small ys ∧ ys.length ≤ 2^255

def limit : Nat := 2^255

theorem less_limit {a b : Nat} (h : a + (b+1)*limit < 2^7520) :
    a + b*limit < 2^7520 :=
  Nat.lt_of_le_of_lt (Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.le_succ b)) _) h

theorem local_batch (one : PieceTask) (d : Nat) (lo : 188000 ≤ d) (hi : d ≤ 395000)
    (xs : List Dim) (ok : Good d xs) (seen : List Nat) (free : seen.Nodup) (old : Small seen)
    (room : seen.length + xs.length*limit < 2^7520) :
    ∃ ys, Refines xs (ys.map sq) ∧ (ys ++ seen).Nodup ∧ Small ys ∧ ys.length ≤ xs.length*limit := by
  induction xs with
  | nil => exact ⟨[],Refines.refl [],free,fun _ h => by simp at h,by simp⟩
  | cons x xs ih =>
    obtain ⟨ys, r, h, good, bound⟩ := ih (fun v hv => ok _ (List.mem_cons_of_mem _ hv))
      (less_limit room)
    have enough : (ys++seen).length < 2^7520 := by
      rw [List.length_append, Nat.add_comm]
      exact Nat.lt_of_le_of_lt (Nat.add_le_add_left bound _) (less_limit room)
    have all : Small (ys++seen) := fun k hk => (List.mem_append.mp hk).elim (good k) (old k)
    obtain ⟨a,b⟩ := ok x List.mem_cons_self
    obtain ⟨zs,cut,disj,nice,len⟩ := one d lo hi x a b (ys++seen) h all enough
    refine ⟨zs++ys,by rw [List.map_append]; exact cut.append r,
      by rw [List.append_assoc];exact disj,fun k hk => (List.mem_append.mp hk).elim (nice k) (good k),?_⟩
    rw [List.length_append,List.length_cons,Nat.succ_mul,Nat.add_comm zs.length]
    exact Nat.add_le_add bound len

theorem extend (one : PieceTask) {ds : List Nat} (nd : ds.Nodup)
    (range : ∀ d ∈ ds, 188000 ≤ d ∧ d ≤ 395000)
    {S : StockList} (ready : Ready ds S)
    (room : (ds.flatMap S).length * limit < 2^7520) :
    ∃ js : LabelList, (∀ d ∈ ds, Refines (S d) ((js d).map sq)) ∧
      (ds.flatMap js).Nodup ∧ Small (ds.flatMap js) ∧
      (ds.flatMap js).length ≤ (ds.flatMap S).length * limit := by
  induction ds with
  | nil => exact ⟨fun _ => [],fun _ h => by simp at h,by simp,
      fun _ h => by simp at h, by simp⟩
  | cons d ds ih =>
    obtain ⟨absent,nd'⟩ := List.nodup_cons.mp nd
    rw [List.flatMap_cons,List.length_append,Nat.add_mul] at room
    obtain ⟨js,cuts,free,old,b⟩ := ih nd' (fun x hx => range x (List.mem_cons_of_mem _ hx))
      (fun x hx => ready x (List.mem_cons_of_mem _ hx)) (Nat.lt_of_le_of_lt (Nat.le_add_left ..) room)
    obtain ⟨lo,hi⟩ := range d List.mem_cons_self
    have enough : (ds.flatMap js).length + (S d).length*limit < 2^7520 := by
      rw [Nat.add_comm]
      exact Nat.lt_of_le_of_lt (Nat.add_le_add_left b _) room
    obtain ⟨us,sub,diff,ok,bound⟩ := local_batch one d lo hi (S d)
      (ready _ List.mem_cons_self).good _ free old enough
    let next : LabelList := fun k => if k=d then us else js k
    have untouched (k : Nat) (hk : k ∈ ds) : next k = js k := by
      have ne : k ≠ d := fun e => absent (e ▸ hk)
      exact ite_eq_right ne
    have same : (d::ds).flatMap next = us ++ ds.flatMap js := by
      rw [List.flatMap_cons, show next d = us from ite_eq_left rfl]
      rw [List.flatMap_def,List.flatMap_def,List.map_congr_left untouched]
    refine ⟨next,?_,?_,?_,?_⟩
    · intro k hk
      rcases List.mem_cons.mp hk with rfl|mem
      · simpa [next] using sub
      · rw [untouched _ mem]; exact cuts k mem
    · rw [same]; exact diff
    · rw [same]; exact fun k hk => (List.mem_append.mp hk).elim (ok k) (old k)
    · rw [same,List.flatMap_cons,List.length_append,List.length_append,Nat.add_mul]
      exact Nat.add_le_add bound b

theorem range_unique (a b : Nat) : (List.range' a b).Nodup := by
  induction b generalizing a with
  | zero => simp
  | succ b ih =>
    rw [List.range'_succ,List.nodup_cons]
    refine ⟨?_,ih _⟩
    intro ha
    obtain ⟨i,_,e⟩ := List.mem_range'.mp ha
    omega

theorem count_stock {ds : List Nat} {S : StockList} (ready : Ready ds S)
    (hi : ∀ d ∈ ds, d ≤ 395000) :
    (ds.flatMap S).length ≤ ds.length*(wide^2*395000^2) := by
  induction ds with
  | nil => simp
  | cons d ds ih =>
    rw [List.flatMap_cons,List.length_append,List.length_cons,Nat.succ_mul,Nat.add_comm (ds.length*_)]
    exact Nat.add_le_add (Nat.le_trans (ready d List.mem_cons_self).count (Nat.mul_le_mul_left _
      (Nat.pow_le_pow_left (hi _ List.mem_cons_self) 2)))
      (ih (fun v hv => ready v (List.mem_cons_of_mem _ hv))
        (fun v hv => hi v (List.mem_cons_of_mem _ hv)))

set_option exponentiation.threshold 8000 in
theorem total_capacity : 207001*(wide^2*395000^2)*limit < 2^7520 := by
  unfold wide limit
  decide +kernel

theorem inside_of_piece (one : PieceTask) : InternalTask := by
  intro S ready
  have len := count_stock ready (fun _ hd => (stage_bounds hd).2)
  rw [stages,List.length_range'] at len
  have room := Nat.lt_of_le_of_lt (Nat.mul_le_mul_right limit len) total_capacity
  obtain ⟨js,c,d,pos,b⟩ := extend one (range_unique ..) (fun _ hd => stage_bounds hd) ready room
  exact ⟨js,⟨c,d,fun x hx => (pos x hx).1⟩,Nat.lt_of_le_of_lt b room,fun x hx => (pos x hx).2⟩

#print axioms total_capacity
#print axioms inside_of_piece
end PSR.Example
