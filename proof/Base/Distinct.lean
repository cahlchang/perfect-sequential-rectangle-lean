import Target
import ExchangeFacts

namespace PSR

/-- t is the outer index. Multiplicity is retained until injectivity is proved. -/
def labelsAt (js : List Nat) (t : Nat) := js.map fun j => j*t
def saved (ts js : List Nat) := ts.flatMap (labelsAt js)
def ordinary (n : Nat) (xs : List Nat) := (sizes n).filter fun k => decide (k ∉ xs)

structure SafeScales (n : Nat) (ts js : List Nat) (p : Int) : Prop where
  unique : ts.Nodup
  positive : ∀ t ∈ ts, 0 < t
  congruent : ∀ t ∈ ts, p ∣ (t : Int) - 1
  separate : ∀ a ∈ js, ∀ b ∈ js, a ≠ b → ¬ p ∣ (a : Int) - (b : Int)
  bound : ∀ t ∈ ts, ∀ j ∈ js, j*t ≤ n

theorem nodup_scaled (js : List Nat) (dj : js.Nodup) {t : Nat} (pos : 0 < t) :
    (labelsAt js t).Nodup := by
  induction js with
  | nil => simp [labelsAt]
  | cons x xs ih =>
    obtain ⟨ha,hb⟩ := List.nodup_cons.mp dj
    apply List.nodup_cons.mpr
    refine ⟨?_,ih hb⟩
    intro h
    obtain ⟨j,hj,eq⟩ := List.mem_map.mp h
    exact ha ((Nat.eq_of_mul_eq_mul_right pos eq : j = x) ▸ hj)

theorem distinct_flat {α β : Type} {ts : List α} {f : α → List β} (dt : ts.Nodup)
    (localOk : ∀ t ∈ ts, (f t).Nodup)
    (cross : ∀ t ∈ ts, ∀ r ∈ ts, ∀ k ∈ f t, k ∈ f r → t = r) :
    (ts.flatMap f).Nodup := by
  induction ts with
  | nil => simp
  | cons t ts ih =>
    obtain ⟨notin,dt'⟩ := List.nodup_cons.mp dt
    rw [List.flatMap_cons, List.nodup_append]
    refine ⟨localOk _ List.mem_cons_self, ih dt'
      (fun v hv => localOk _ (List.mem_cons_of_mem _ hv))
      (fun a ha b hb => cross _ (List.mem_cons_of_mem _ ha) _ (List.mem_cons_of_mem _ hb)), ?_⟩
    rintro x hx y hy rfl
    obtain ⟨r,hr,hrx⟩ := List.mem_flatMap.mp hy
    have e := cross t List.mem_cons_self r (List.mem_cons_of_mem _ hr) x hx hrx
    exact notin (e.symm ▸ hr)

theorem saved_distinct {p : Int} {ts js : List Nat} {n : Nat}
    (safe : SafeScales n ts js p) (dj : js.Nodup) (pos : ∀ j ∈ js, 0 < j) :
    (saved ts js).Nodup := by
  apply distinct_flat safe.unique (fun t ht => nodup_scaled js dj (safe.positive _ ht))
  intro t ht r hr k kt kr
  obtain ⟨a,ha,ea⟩ := List.mem_map.mp kt
  obtain ⟨b,hb,eb⟩ := List.mem_map.mp kr
  have same : (a : Int)*t = (b : Int)*r := by
    exact_mod_cast (ea.trans eb.symm : a*t = b*r)
  have h := ScaleExchange.scaledLabels_injective p a b t r (by have := pos a ha; omega)
    (fun ne => safe.separate a ha b hb (by omega)) (safe.congruent _ ht) (safe.congruent _ hr) same
  exact Int.ofNat_inj.mp h.2

theorem partition {n : Nat} {xs : List Nat} (dx : xs.Nodup) (sub : ∀ x ∈ xs, x ∈ sizes n) :
    (ordinary n xs ++ xs).Perm (sizes n) := by
  have ds := sizes_distinct n
  have do' : (ordinary n xs).Nodup := ds.sublist List.filter_sublist
  apply (List.perm_ext_iff_of_nodup (List.nodup_append.mpr ⟨do',dx,?_⟩) ds).mpr
  · intro k
    simp only [ordinary,List.mem_append,List.mem_filter,decide_eq_true_eq]
    exact ⟨fun h => h.elim And.left (sub k),fun h => (Classical.em (k ∈ xs)).elim (fun u => .inr u) (fun u => .inl ⟨h,u⟩)⟩
  · rintro a ha b hb rfl
    exact of_decide_eq_true (List.mem_filter.mp ha).2 hb

theorem all_labels {p : Int} {ts js : List Nat} {n : Nat}
    (safe : SafeScales n ts js p) (dj : js.Nodup) (pos : ∀ j ∈ js, 0 < j) :
    (ordinary n (saved ts js) ++ saved ts js).Perm (sizes n) := by
  apply partition (saved_distinct safe dj pos)
  intro k hk
  obtain ⟨t,ht,kt⟩ := List.mem_flatMap.mp hk
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp kt
  exact mem_sizes.mpr ⟨Nat.mul_pos (pos _ hj) (safe.positive _ ht), safe.bound _ ht _ hj⟩

#print axioms saved_distinct
#print axioms all_labels
end PSR
