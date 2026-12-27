import Rules

namespace PSR.EndRows
open Catalogue Euclidean Words Example Identity ScaleFingerprint Markers

/-- A child length and the zero-based index of its final catalogue row. -/
abbrev Job := Nat × Fin 24
def row (j : Job) : Entry := catalogue[j.2.val]'(show j.2.val < 24 from j.2.isLt)
theorem member (j : Job) : row j ∈ catalogue := List.getElem_mem _
def lengths (j : Job) := sides (row j).2
def width (j : Job) := (row j).1
def scale (d : Nat) (j : Job) := j.1 * (d / width j)
def leaves (p d : Nat) (j : Job) := (lengths j).map (fun s =>
  Leaf.mk p (row j) j.1 s (s * scale d j))

def good (d : Nat) (j : Job) :=
  decide (0 < j.1 ∧ j.1 < 524288 ∧ width j ∣ d ∧ ¬ width j ∣ j.1)

/-- Only multiples of the second child size need a product comparison. -/
def apart (j k : Job) :=
  decide (width j ≠ width k) || (lengths j).all fun s =>
    decide (¬ k.1 ∣ j.1*s) || (lengths k).all fun t => decide (j.1*s ≠ k.1*t)

def separated : List Job → Bool
  | [] => true
  | j::js => js.all (apart j) && separated js

theorem width_info (j : Job) : Prime (width j) ∧ width j < 610 :=
  primes.2 _ (List.mem_map.mpr ⟨row j, member j,rfl⟩)

theorem side_info {j : Job} {s : Nat} (hs : s ∈ lengths j) :
    0 < s ∧ s < width j := (verified (member j)).2.2.1 s hs

theorem separate {j k : Job} {s t : Nat} (test : apart j k = true)
    (hs : s ∈ lengths j) (ht : t ∈ lengths k) (w : width j = width k) :
    j.1*s ≠ k.1*t := by
  simp only [apart,Bool.or_eq_true,decide_eq_true_eq,List.all_eq_true] at test
  rcases test with bad|h
  · exact (bad w).elim
  · intro e
    exact (h _ hs).elim (fun no => no ⟨t,e⟩) (fun a => a _ ht e)

theorem unpack {d : Nat} {j : Job} (h : good d j = true) :
    0 < j.1 ∧ j.1 < 524288 ∧ width j ∣ d ∧ ¬ width j ∣ j.1 :=
  of_decide_eq_true h

theorem injective_map {A B : Type} (f : A → B) {l : List A} (h : l.Nodup)
    (inj : ∀ x y, f x = f y → x = y) : (l.map f).Nodup := by
  induction l with
  | nil => exact List.nodup_nil
  | cons a l ih =>
    obtain ⟨fresh,nd⟩ := List.nodup_cons.mp h
    refine List.nodup_cons.mpr ⟨?_,ih nd⟩
    intro eq
    obtain ⟨b,hb,r⟩ := List.mem_map.mp eq
    exact fresh (inj _ _ r ▸ hb)

theorem unique_keys {p d : Nat} {js : List Job} (ok : js.all (good d) = true)
    (sep : separated js = true) : ((js.flatMap (leaves p d)).map key).Nodup := by
  induction js with
  | nil => simp
  | cons j js ih =>
    rw [List.all_cons,Bool.and_eq_true] at ok
    rw [separated,Bool.and_eq_true] at sep
    rw [List.flatMap_cons,List.map_append,List.nodup_append]
    refine ⟨?_,ih ok.2 sep.2,?_⟩
    · rw [leaves,List.map_map]
      apply injective_map _ ((verified (member j)).2.1)
      intro s t e
      have q := congrArg (fun u : Nat × Nat × Nat => u.2.2) e
      exact Nat.eq_of_mul_eq_mul_left (unpack ok.1).1 q
    · intro x hx y hy same
      subst y
      obtain ⟨l,hl,rfl⟩ := List.mem_map.mp hx
      obtain ⟨s,hs,rfl⟩ := List.mem_map.mp hl
      obtain ⟨m,hm,eq⟩ := List.mem_map.mp hy
      obtain ⟨k,hk,h⟩ := List.mem_flatMap.mp hm
      obtain ⟨t,ht,rfl⟩ := List.mem_map.mp h
      exact separate (List.all_eq_true.mp sep.1 _ hk) hs ht
        (congrArg (fun u : Nat × Nat × Nat => u.2.1) eq.symm)
        (congrArg (fun u : Nat × Nat × Nat => u.2.2) eq.symm)

theorem scaling {j : Job} {d : Nat} (ok : good d j = true) (pos : 0 < d) :
    width j * scale d j = j.1*d ∧ 0 < scale d j := by
  have a := unpack ok
  have e : width j * scale d j = j.1*d := by
    unfold scale
    rw [Nat.mul_left_comm,Nat.mul_div_cancel' a.2.2.1]
  exact ⟨e,Nat.pos_of_mul_pos_left (e.symm ▸ Nat.mul_pos a.1 pos)⟩

theorem lay {js : List Job} {p d : Nat} (pos : 0 < d)
    (ok : js.all (good d) = true) :
    Cuts (js.map (fun j => sq (j.1*d))) (((js.flatMap (leaves p d)).map Leaf.value).map sq) := by
  induction js with
  | nil => exact Cuts.order (.refl _)
  | cons j js ih =>
    rw [List.all_cons,Bool.and_eq_true] at ok
    rw [List.map_cons,List.flatMap_cons,List.map_append,List.map_append]
    obtain ⟨eq,h⟩ := scaling ok.1 pos
    rw [← eq]
    refine Cuts.join (a:=[sq (width j*scale d j)]) ?_ (ih ok.2)
    simpa only [leaves,List.map_map,Function.comp_def,lengths,width] using
      Cuts.row (member j) h

theorem total {p d : Nat} (js : List Job) :
    (js.flatMap (leaves p d)).length = js.length * 27 := by
  induction js with
  | nil => rfl
  | cons j js ih =>
    have h : (leaves p d j).length = 27 := by
      rw [leaves,List.length_map]
      exact (verified (member j)).1
    rw [List.flatMap_cons,List.length_append,h,ih,List.length_cons,Nat.succ_mul,Nat.add_comm]

#print axioms unique_keys
#print axioms lay
#print axioms total
end PSR.EndRows
