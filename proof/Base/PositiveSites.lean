import Occupied

namespace PSR.Placed
open ScaleGrid ScaleStock Transfer Rim Example
set_option exponentiation.threshold 4000

def Positive (xs : List Rect) : Prop :=
  ∀ r ∈ xs, r.left < r.right ∧ r.bottom < r.top

theorem Positive.append {xs ys : List Rect} (x : Positive xs) (y : Positive ys) :
    Positive (xs++ys) :=
  fun r hr => (List.mem_append.mp hr).elim (x r) (y r)

theorem positive_of_extent {r : Rect} (x : 0 < (extent r).1) (y : 0 < (extent r).2) :
    r.left < r.right ∧ r.bottom < r.top := by
  have a := extent_x r
  have b := extent_y r
  omega

theorem usable_positive {t m : Nat} {r : Rect} (pos : 0 < m) (u : Usable t m (extent r)) :
    r.left < r.right ∧ r.bottom < r.top :=
  positive_of_extent (Nat.lt_of_lt_of_le pos u.2.1) (Nat.lt_of_lt_of_le pos u.2.2.2)

theorem before_pos (q : Receipt) : Positive q.before := by
  have h : 0 < 5*span q.request.g q.request.f :=
    Nat.mul_pos (by decide) (Nat.lt_of_lt_of_le q.valid.edge.pos q.valid.edge.small)
  intro r hr
  rcases List.mem_append.mp hr with l|d
  · apply usable_positive (t:=q.request.g.1) h
    apply q.valid.l
    rw [← q.sourceL]
    exact List.mem_map_of_mem l
  · apply usable_positive (t:=q.request.f.1) h
    apply q.valid.r
    rw [← q.sourceR]
    exact List.mem_map_of_mem d

theorem after_pos (q : Receipt) (g : 0 < minimum q.request.g) (f : 0 < minimum q.request.f) :
    Positive q.after := by
  intro r hr
  rcases List.mem_append.mp hr with l|d
  · exact usable_positive g (q.useL _ (List.mem_map_of_mem l))
  · exact usable_positive f (q.useR _ (List.mem_map_of_mem d))

theorem snapshot_pos (qs : List Receipt)
    (positive : ∀ q ∈ qs, Positive q.after) (mask : Nat → Bool) :
    Positive (Receipt.snapshot qs mask) := by
  induction qs generalizing mask with
  | nil => exact fun _ h => by simp [Receipt.snapshot] at h
  | cons q qs ih =>
    rw [Receipt.snapshot]
    refine Positive.append ?_ (ih (fun q h => positive q (.tail _ h)) _)
    split
    · exact positive _ List.mem_cons_self
    · exact before_pos q

variable {js : LabelList} {p : Plan js}

theorem slot_positive {g : Key} (mem : g ∈ book p.ts) : 0 < minimum g := by
  obtain ⟨t,d⟩ := (keyed _).mp mem
  have l : 0 < L g.2 :=
    Nat.mul_pos (Nat.lt_of_lt_of_le (by decide) (stage_bounds d).1) (Nat.two_pow_pos _)
  exact Nat.mul_pos l (p.usable.positive _ t)

theorem rear_positive {g : Key} (mem : g ∈ book p.ts) :
    0 < (zoom g.1 (rear g.2 wide thin)).1 ∧ 0 < (zoom g.1 (rear g.2 wide thin)).2 := by
  have m := slot_positive (p:=p) mem
  have lt : thin < wide := Nat.mul_lt_mul_of_pos_left
    (Nat.pow_lt_pow_right (by decide) (by decide)) (by decide)
  change 0 < (wide-thin)*L g.2*g.1 ∧ 0 < wide*L g.2*g.1
  rw [Nat.mul_assoc,Nat.mul_assoc]
  exact ⟨Nat.mul_pos (Nat.sub_pos_of_lt lt) m,
    Nat.mul_pos (Nat.lt_of_le_of_lt (Nat.zero_le _) lt) m⟩

namespace WorkSite
variable (v : WorkSite p)

theorem loose_positive : Positive v.loose := by
  intro r hr
  have e : extent r ∈ inputs p.ts js := v.sizeL ▸ List.mem_map_of_mem hr
  obtain ⟨k,hk,d⟩ := List.mem_map.mp e
  have h := (mem_sizes.mp (List.mem_filter.mp hk).1).1
  exact positive_of_extent (by rw [← d];exact h) (by rw [← d];exact h)

theorem keep_positive : Positive v.keep := by
  intro r hr
  have e : extent r ∈ (book p.ts).flatMap (floor v.a) :=
    v.sizeK ▸ List.mem_map_of_mem hr
  obtain ⟨g,hg,c⟩ := List.mem_flatMap.mp e
  rcases List.mem_cons.mp c with eq|a
  · obtain ⟨x,y⟩ := rear_positive (p:=p) hg
    exact positive_of_extent (by rw [eq];exact x) (by rw [eq];exact y)
  · exact usable_positive (slot_positive (p:=p) hg) (v.bills.keep g hg _ a)

theorem outputs_positive (q : Receipt) (mem : q ∈ v.qs) : Positive q.after := by
  have h := v.bills.valid q.request (List.mem_map_of_mem mem)
  exact after_pos q (slot_positive (p:=p) h.2.1) (slot_positive (p:=p) h.2.2)

theorem active (mask : Nat → Bool) : Positive (v.state mask) :=
  v.loose_positive.append
    (v.keep_positive.append (snapshot_pos _ v.outputs_positive mask))

theorem throughout (mask : Nat → Bool) :
    ProperCover w h (v.state mask) ∧ Positive (v.state mask) ∧
    (∀ r ∈ v.state mask, inside r (frame w h)) :=
  ⟨v.no_conflict mask,v.active mask,fun r hr =>
    (v.no_conflict mask).2.1 _ hr (v.active mask r hr)⟩

#print axioms throughout
end WorkSite
end PSR.Placed
