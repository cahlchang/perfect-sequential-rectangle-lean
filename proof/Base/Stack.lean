import Rounds

namespace PSR.Fixed
open Routes Fresh

def total (rs : List Round) (pick : Round → List Nat) (e : List Nat) (d : Nat) :=
  (rs.flatMap pick).prod * (e.prod * d)

theorem last_stage {s d : Nat} {ends : List Nat} (len : ends.length = s)
    (u : Ends d ends) (nd : ends.Nodup) :
    EndTable s (ends.prod*d) (fun q => q ∈ ends) := by
  have h := tagging len nd (fun p hp => (u p hp).1)
  refine ⟨_,h,?_⟩
  intro i hi
  have mem := (h.valid i hi).2
  obtain ⟨a,b,js,test,eq⟩ := (u _ mem).2.2
  exact ⟨a,b,d,js,test,eq,eq ▸ Nat.mul_dvd_mul (mem_divides mem) (Nat.dvd_refl d)⟩

theorem stack {pick : Round → List Nat} (ok : Fits pick) {d : Nat} {ends : List Nat}
    (len : ends.length = 90) (u : Ends d ends) {rs : List Round} {s : Nat}
    (cap : s ≤ 90) (size : shape pick s rs)
    (all : Regular (rs.flatMap Round.pool))
    (nd : (rs.flatMap Round.pool ++ ends).Nodup) :
    ∃ U, Tables rs.length s (total rs pick ends d) (pools rs) U ∧
      ∀ q, U q → q ∈ rs.flatMap Round.pool ++ ends := by
  induction rs generalizing s with
  | nil =>
    have eq : s = 90 := size
    subst s
    simp only [List.flatMap_nil,List.nil_append] at nd
    simp only [total,List.flatMap_nil,List.prod_nil,Nat.one_mul,List.length_nil,List.nil_append]
    exact ⟨fun q => q ∈ ends, .last (last_stage len u nd),fun _ h => h⟩
  | cons r rs ih =>
    rw [List.flatMap_cons,List.append_assoc,List.nodup_append] at nd
    rw [List.flatMap_cons] at all
    rw [shape] at size
    have below : Regular (rs.flatMap Round.pool) :=
      fun p hp => all p (List.mem_append.mpr (.inr hp))
    obtain ⟨V,steps,sub⟩ := ih (Nat.le_refl _) size.2 below nd.2.1
    have subset := (ok r).1
    have names := tagging size.1 ((ok r).2 nd.1) (fun p hp =>
      (all p (List.mem_append.mpr (.inl (subset p hp)))).1)
    have equality : total (r::rs) pick ends d = (pick r).prod * total rs pick ends d := by
      rw [total,total,List.flatMap_cons,List.prod_append_nat,Nat.mul_assoc]
    have level : Level rs.length s (total (r::rs) pick ends d)
        (total rs pick ends d) (pools (r::rs)) V (tag (pick r)) := by
      refine ⟨cap,?_,?_,?_,⟨?_,names.separate⟩,?_,?_,?_⟩
      · rw [equality];exact Nat.dvd_mul_left ..
      · intro j _ p hp
        have mem := in_pool hp
        rw [List.flatMap_cons] at mem
        exact (all p mem).1
      · intro q hq bad
        exact nd.2.2 _ hq _ (sub q bad) rfl
      · intro i hi
        exact ⟨(names.valid i hi).1,subset _ (names.valid i hi).2⟩
      · intro i hi j _ q hq eq
        have mem : q ∈ pools rs j := hq
        exact nd.2.2 _ (subset _ (names.valid i hi).2) _
          (List.mem_append.mpr (.inl (in_pool mem))) eq.symm
      · intro i hi
        rw [equality]
        exact Nat.mul_dvd_mul (mem_divides (names.valid i hi).2) (Nat.dvd_refl _)
      · intro i hi
        exact (all _ (List.mem_append.mpr (.inl (subset _ (names.valid i hi).2)))).2.2
    refine ⟨_,.more level steps,?_⟩
    intro q hq
    rw [List.flatMap_cons,List.append_assoc,List.mem_append]
    exact Or.imp id (sub q) hq

#print axioms last_stage
#print axioms stack
end PSR.Fixed
