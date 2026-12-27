import Discount

namespace PSR.Rim
open Transfer ScaleStock Band Spread

/-- n counts units of the allowance needed by levels strictly below the top. -/
def Zones (rs : List Dim) (n : Nat) : Prop :=
  ∃ ps : List Patch, Cuts rs (ps.map Prod.snd) ∧ area (ps.map Prod.snd) = area rs ∧
    (∀ p ∈ ps, SoundPatch p) ∧
    ∀ i, i ≠ top → load ps i ≤ n * (E 108 * base i^2)

theorem no_holes : Zones [] 0 :=
  ⟨[],.order (.refl _),rfl,by simp,fun _ _ => Nat.zero_le _⟩

theorem Zones.more {xs : List Dim} {n m} (z : Zones xs n) (le : n ≤ m) :
    Zones xs m := by
  obtain ⟨ps,c,a,h,b⟩ := z
  exact ⟨ps,c,a,h,fun _ ne => Nat.le_trans (b _ ne) (Nat.mul_le_mul_right _ le)⟩

theorem Zones.move {xs ys : List Dim} {n} (z : Zones xs n) (e : ys.Perm xs) :
    Zones ys n := by
  obtain ⟨ps,c,a,h,b⟩ := z
  exact ⟨ps,(Cuts.order e).follow c,a.trans (area_perm e).symm,h,b⟩

theorem Zones.join {xs ys : List Dim} {n m} (x : Zones xs n) (y : Zones ys m) :
    Zones (xs++ys) (n+m) := by
  obtain ⟨ps,c,a,h,b⟩ := x
  obtain ⟨qs,d,e,j,f⟩ := y
  refine ⟨ps++qs,by rw [List.map_append];exact c.join d,?_,
    fun p hp => (List.mem_append.mp hp).elim (h p) (j p),?_⟩
  · rw [List.map_append,add_areas,a,e,add_areas]
  · intro i ne
    rw [load,tally.append,Nat.add_mul]
    exact Nat.add_le_add (b _ ne) (f _ ne)

theorem one_zone {r : Dim} {j n : Nat} (hj : j ∈ stages) (x : gap j ≤ r.1)
    (y : gap j ≤ r.2) (sm : j ≠ top → r.1*r.2 ≤ n*(E 108*base j^2)) :
    Zones [r] n := by
  obtain ⟨ys,h,c⟩ := regular_cut (gap_pos (stage_bounds hj).1) (r:=r) ⟨x,y⟩
  have equal := (c.sound.run (fills_box r)).area_eq
  refine ⟨ys.map (Prod.mk j),?_,?_,?_,?_⟩
  · simpa [Function.comp_def] using c
  · simpa [Function.comp_def,area] using equal
  · intro p hp
    obtain ⟨z,m,rfl⟩ := List.mem_map.mp hp
    obtain ⟨a,b,e,f⟩ := h z m
    exact ⟨hj,a,e,Nat.le_trans b (by dsimp;omega),Nat.le_trans f (by dsimp;omega)⟩
  · intro i ne
    rw [load,tally.map]
    by_cases v : j=i
    · subst i
      simp only
      exact Nat.le_trans (Nat.le_of_eq equal) (sm ne)
    · simp only [ite_eq_right v,tally.zero,Nat.zero_le]

theorem free_zone {xs : List Dim} (h : Shelves.Wide (gap top) xs) : Zones xs 0 := by
  induction xs with
  | nil => exact no_holes
  | cons x xs ih =>
    obtain ⟨a,b⟩ := h _ List.mem_cons_self
    exact (one_zone (n:=0) top_in a b (fun n => (n rfl).elim)).join
      (ih (fun y hy => h _ (.tail _ hy)))

theorem small_zone {xs : List Dim} {j : Nat} (hj : j ∈ stages)
    (h : ∀ r ∈ xs, gap j ≤ r.1 ∧ r.1 ≤ 30*gap j ∧ gap j ≤ r.2 ∧ r.2 ≤ 30*gap j) :
    Zones xs xs.length := by
  induction xs with
  | nil => exact no_holes
  | cons x xs ih =>
    obtain ⟨a,b,c,d⟩ := h x List.mem_cons_self
    have size : x.1*x.2 ≤ 1*(E 108 * base j^2) := by
      have u : 30*constant ≤ E 54 := by rw [e_eq];decide
      refine Nat.le_trans (Nat.mul_le_mul b d) ?_
      rw [gap,← Nat.mul_assoc 30 constant,← Nat.pow_two,Nat.mul_pow,Nat.one_mul]
      exact Nat.mul_le_mul_right _ (esq u)
    have cut := one_zone (r:=x) hj a c (fun _ => size)
    rw [List.length_cons,Nat.add_comm]
    exact cut.join (ih (fun r hr => h r (.tail _ hr)))

variable {js : LabelList} {s : Scales js} (v : ProductNet s)
structure Routed (rs : List Dim) (a : Account) : Prop where
  cut : Cuts rs ((book s.ts).flatMap a)
  valid : ∀ k, scaleJob k (a k)
  live : ∀ k, a k ≠ [] → k.1 ∈ v.active
  exactSum : area ((book s.ts).flatMap a) = v.saving
  limited : ∀ k, area (a k) ≤ allowance k.2

theorem route {rs : List Dim} (z : Zones rs (E 1570100)) (sum : area rs = v.saving) :
    ∃ a, Routed v rs a := by
  obtain ⟨ps,c,ar,valid,low⟩ := z
  have bound (i : Nat) (hi : i ∈ stages) : load ps i ≤ budget i := by
    by_cases eq : i=top
    · subst i
      have b := tally.each hi (load ps)
      rw [load_total ps valid,ar,sum] at b
      exact Nat.le_trans b v.upper
    · have b := low _ eq
      rw [← Nat.mul_assoc,emul] at b
      exact Nat.le_trans b (Nat.mul_le_mul_right _ (ele (by decide)))
  obtain ⟨a,h,live⟩ := assign v.activeDeck v.active_sub s.usable.unique ps valid bound
  exact ⟨a,c.follow h.partition,h.real,live,(amount h valid).trans (ar.trans sum),h.limited⟩

#print axioms small_zone
#print axioms route
end PSR.Rim
