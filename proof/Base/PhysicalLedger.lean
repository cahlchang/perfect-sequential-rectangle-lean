import Receipts
import Invoices

namespace PSR.Placed
open ScaleGrid ScaleStock Transfer Rim

namespace Receipt

def share (q : Receipt) : Account :=
  combine (post q.request.g (q.first.map extent)) (post q.request.f (q.second.map extent))

theorem share_usable (q : Receipt) (k : Key) : scaleJob k (q.share k) :=
  (usable_post q.useL k).join (usable_post q.useR k)

theorem value (q : Receipt) (k : Key) :
    (area (q.share k) : Int) = available q.request k := by
  have l := q.sub
  have r := q.add
  rw [q.sourceL] at l
  rw [q.sourceR] at r
  rw [share,add_balance]
  unfold post available
  split <;> split <;> simp [l,r,show area [] = 0 from rfl]

theorem distribution {ks : List Key} (nd : ks.Nodup) (q : Receipt)
    (l : q.request.g ∈ ks) (r : q.request.f ∈ ks) :
    (q.after.map extent).Perm (ks.flatMap q.share) := by
  have p := group_lists ks (post q.request.g (q.first.map extent))
    (post q.request.f (q.second.map extent))
  rw [unique_post nd,unique_post nd,ite_eq_left l,ite_eq_left r] at p
  rw [after,List.map_append]
  exact p

def totals (qs : List Receipt) : Account := fun k => qs.flatMap (fun q => q.share k)

theorem usable (qs : List Receipt) (k : Key) : scaleJob k (totals qs k) := by
  intro d h
  obtain ⟨q,_,m⟩ := List.mem_flatMap.mp h
  exact q.share_usable k d m

theorem paid (qs : List Receipt) (k : Key) :
    (area (totals qs k) : Int) = balance (qs.map request) k := by
  induction qs with
  | nil => rfl
  | cons q qs ih =>
    change (area (q.share k ++ totals qs k) : Int) =
        available q.request k + balance (qs.map request) k
    rw [add_areas,Int.natCast_add,value,ih]

theorem distribute_all {ks : List Key} (nd : ks.Nodup) (qs : List Receipt)
    (v : Valid ks (qs.map request)) :
    ((qs.flatMap after).map extent).Perm (ks.flatMap (totals qs)) := by
  induction qs with
  | nil =>
    have emp : (ks.flatMap (totals [])) = [] := by
      simp [totals]
    rw [emp]
    exact .nil
  | cons q qs ih =>
    obtain ⟨_,l,r⟩ := v q.request List.mem_cons_self
    have h := ih (fun e he => v e (.tail _ he))
    rw [List.flatMap_cons,List.map_append]
    exact ((q.distribution nd l r).append h).trans (group_lists ks q.share (totals qs))

end Receipt

/-- The retained pieces and both lists of real outputs from each exchange
are regrouped by key using permutation only. There is no new tiling choice. -/
theorem actual_bills {ks : List Key} (nd : ks.Nodup)
    {a : Account} {qs : List Receipt} (paid : Balanced ks a (qs.map Receipt.request))
    {keep : List Rect} (same : keep.map extent = ks.flatMap (floor a)) :
    ∃ b : Account,
      ((keep ++ qs.flatMap Receipt.after).map extent).Perm (ks.flatMap (floor b)) ∧
      ∀ g ∈ ks, scaleJob g (b g) ∧ area (b g) = quota g := by
  refine ⟨combine a (Receipt.totals qs),?_,?_⟩
  · rw [List.map_append,same]
    have p := (Receipt.distribute_all nd qs paid.valid).append_left (ks.flatMap (floor a))
    exact p.trans (group_lists ks (floor a) (Receipt.totals qs))
  · intro g hg
    refine ⟨(paid.keep g hg).join (Receipt.usable qs g),Int.ofNat_inj.mp ?_⟩
    rw [add_balance,Receipt.paid]
    exact paid.bill _ hg

private theorem flat_match {α β : Type} {xs : List α} {f g : α → List β}
    (h : ∀ a ∈ xs, f a = g a) : xs.flatMap f = xs.flatMap g := by
  simp only [List.flatMap_def]
  exact congrArg List.flatten (List.map_congr_left h)

theorem account_rooms {ts : List Nat} {b : Account}
    (paid : ∀ g ∈ book ts, scaleJob g (b g) ∧ area (b g) = quota g)
    (pos : ∀ t ∈ ts, 0 < t) :
    (∀ t ∈ ts, ∀ d ∈ stages, FitsBand d wide thin (reduceUnits b t d)) ∧
    (book ts).flatMap (floor b) = ts.flatMap (rooms stages (reduceUnits b)) := by
  have f (t : Nat) (ht : t ∈ ts) (d : Nat) (hd : d ∈ stages) :=
    unscale b (t,d) (pos _ ht) (paid (t,d) ((keyed _).mpr ⟨ht,hd⟩)).1
      (paid (t,d) ((keyed _).mpr ⟨ht,hd⟩)).2
  refine ⟨fun t ht d hd => (f t ht d hd).1,?_⟩
  rw [book,keys,List.flatMap_assoc]
  apply flat_match
  intro t ht
  rw [List.flatMap_map,rooms]
  apply flat_match
  intro d hd
  exact (f t ht d hd).2

#print axioms Receipt.distribute_all
#print axioms actual_bills
#print axioms account_rooms
end PSR.Placed
