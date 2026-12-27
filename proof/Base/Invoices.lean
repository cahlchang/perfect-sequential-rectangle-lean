import GapGeometry

namespace PSR.Rim
open ScaleStock Transfer
abbrev book (ts : List Nat) := keys stages ts
def invoice (ts : List Nat) (a : Account) (i : Nat) := tally ts (fun t => area (a (t,i)))

theorem distinct_book {ts : List Nat} (nd : ts.Nodup) : (book ts).Nodup :=
  unique_keys (Example.range_unique ..) nd

theorem flat_area {α : Type} (ks : List α) (f : α → List Dim) :
    area (ks.flatMap f) = tally ks (fun k => area (f k)) := tally.flat ..

theorem switch {α : Type} (xs ys zs ws : List α) :
    ((xs++ys)++(zs++ws)).Perm ((xs++zs)++(ys++ws)) := by
  simp only [List.append_assoc]
  exact List.Perm.append_left _ (List.perm_append_comm_assoc ..)

theorem group_lists {α β : Type} (ks : List α) (a b : α → List β) :
    (ks.flatMap a ++ ks.flatMap b).Perm (ks.flatMap (fun k => a k ++ b k)) := by
  induction ks with
  | nil => exact .nil
  | cons k ks ih =>
    simp only [List.flatMap_cons]
    exact (switch ..).trans (ih.append_left _)

theorem combine_eq (ts : List Nat) (a b : Account) (i : Nat) :
    invoice ts (combine a b) i = invoice ts a i + invoice ts b i := by
  simp only [invoice,combine,add_areas,tally.plus]

theorem post_eq {ts : List Nat} (nd : ts.Nodup) {t : Nat} (mem : t ∈ ts)
    (i j : Nat) (r : Dim) :
    invoice ts (post (t,i) [r]) j = if i=j then r.1*r.2 else 0 := by
  unfold invoice
  by_cases h : i=j
  · subst j
    have eq (x : Nat) : area (post (t,i) [r] (x,i)) = if t=x then r.1*r.2 else 0 := by
      by_cases e : t=x <;> simp [post,area,e,eq_comm]
    simp only [eq,tally.single nd,ite_eq_left mem,ite_true]
  · have eq (x : Nat) : area (post (t,i) [r] (x,j)) = 0 := by
      simp [post,area,Ne.symm h]
    simp only [eq,tally.zero,ite_eq_right h]

theorem sorting {active ts bad : List Nat} {i : Nat} {ys : List Dim} (nd : ts.Nodup)
    (mem : i ∈ stages) (incl : active ⊆ ts) (legal : ∀ y ∈ ys, ok active bad i y) :
    ∃ a : Account, ys.Perm ((book ts).flatMap a) ∧ (∀ k, scaleJob k (a k)) ∧
       (∀ j, invoice ts a j = if i=j then area ys else 0) ∧
       ∀ k, a k ≠ [] → k.1 ∈ active ∧ k.1 ∉ bad ∧ k.2=i := by
  induction ys with
  | nil =>
    refine ⟨fun _ => [],by simp,(fun _ _ h => nomatch h),?_,by simp⟩
    intro j
    simp [invoice,area,tally.zero]
  | cons y ys ih =>
    obtain ⟨t,ht,avoid,u⟩ := legal y List.mem_cons_self
    obtain ⟨a,p,good,charge,nonempty⟩ := ih (fun r hr => legal _ (.tail _ hr))
    have h : (t,i) ∈ book ts := (keyed _).mpr ⟨incl ht,mem⟩
    let b := post (t,i) [y]
    have eq : (book ts).flatMap b = [y] := by
      rw [show b = post (t,i) [y] from rfl,unique_post (distinct_book nd),ite_eq_left h]
    have hu : scaleJob (t,i) [y] := fun _ m => (List.mem_singleton.mp m).symm ▸ u
    refine ⟨combine b a,?_,fun k => (usable_post hu k).join (good k),?_,?_⟩
    · have one : [y].Perm ((book ts).flatMap b) := eq ▸ .refl _
      exact (one.append p).trans (group_lists _ b a)
    · intro j
      rw [combine_eq,charge,post_eq nd (incl ht)]
      by_cases hj : i=j <;> simp [hj,area]
    · intro k hk
      by_cases e : k=(t,i)
      · subst k;exact ⟨ht,avoid,rfl⟩
      · refine nonempty k ?_
        intro z
        exact hk (by simp [combine,b,post,e,z])

theorem at_most {ts : List Nat} {a : Account} {k : Key} (h : k.1 ∈ ts) :
    area (a k) ≤ invoice ts a k.2 := tally.each h (fun t => area (a (t,k.2)))

theorem cost_total (ts : List Nat) (a : Account) :
    area ((book ts).flatMap a) = tally stages (invoice ts a) := by
  rw [flat_area,book,keys,tally.flat]
  simp only [tally.map]
  exact tally.swap ts stages (fun t i => area (a (t,i)))

#print axioms sorting
#print axioms cost_total
end PSR.Rim
