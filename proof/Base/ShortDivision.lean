import QuotientBound
import RouteGrid

namespace PSR.Charges
open Example Euclidean Routes

theorem inverted {w : Nat} {l : List Nat} (nd : l.Nodup) (h : ∀ x ∈ l, x < w) :
    (l.map (fun x => w-x)).Nodup := by
  induction l with
  | nil => simp
  | cons x l ih =>
    obtain ⟨no,n⟩ := List.nodup_cons.mp nd
    refine List.nodup_cons.mpr ⟨?_,ih n (fun y hy => h y (List.mem_cons_of_mem _ hy))⟩
    intro bad
    obtain ⟨y,hy,e⟩ := List.mem_map.mp bad
    have lx := h _ List.mem_cons_self
    have ly := h _ (List.mem_cons_of_mem _ hy)
    change w-y=w-x at e
    have eq : y = x := by omega
    exact no (eq ▸ hy)

theorem obstruction {y w J : Nat} (l : List Nat)
    (h : ∀ x ∈ l, J ≤ (run y x).length + (run y (w-x)).length) :
    l.length*J ≤ (l.map (fee y J)).sum + ((l.map fun x => w-x).map (fee y J)).sum := by
  induction l with
  | nil => simp
  | cons x l ih =>
    have left := h _ List.mem_cons_self
    have right := ih (fun z hz => h z (List.mem_cons_of_mem _ hz))
    have both : J ≤ fee y J x + fee y J (w-x) := by unfold fee;omega
    rw [List.length_cons,Nat.succ_mul,List.map_cons,List.map_cons,List.map_cons,
      List.sum_cons,List.sum_cons]
    omega

theorem affordable {w y : Nat} (lo : 10 ≤ w) (ratio : y < 2*w)
    (hy : y ≤ 2^395001) : 4*buckets y (2^26) < (w-1)*2^26 := by
  have q := double_bound hy (by decide) (Nat.le_refl (2^26)) (by decide)
  change 25*buckets y (2^26) ≤ 1580009*(109*y) at q
  rw [Nat.mul_comm (w-1) (2^26)]
  omega

/-- Charge at most J per Euclidean division. If the combined length is at
least J then its capped cost still reaches J. No estimate of a real logarithm
or choice of an exceptional set of large quotients is needed. -/
theorem short_cut {w y : Nat} (lo : 10 ≤ w) (le : w ≤ y) (ratio : y < 2*w)
    (hy : y ≤ 2^395001) :
    ∃ a b, 0 < a ∧ 0 < b ∧ w = a+b ∧
      (run y a).length + (run y b).length < 2^26 := by
  let l := List.range' 1 (w-1)
  have nd : l.Nodup := range_unique _ _
  have bounds (x : Nat) (h : x ∈ l) : 0 < x ∧ x < w := by
    obtain ⟨k,hk,e⟩ := List.mem_range'.mp h
    omega
  have left := total_fee (J:=2^26) (y:=y) l nd
    (fun x hx => Nat.lt_of_lt_of_le (bounds x hx).2 le)
  have right := total_fee (J:=2^26) (y:=y) _ (inverted nd (fun x hx => (bounds x hx).2))
    (fun z hz => by
      obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hz
      have := bounds x hx
      omega)
  apply Classical.byContradiction
  intro bad
  have h (x : Nat) (hx : x ∈ l) :
      2^26 ≤ (run y x).length + (run y (w-x)).length := by
    have b := bounds x hx
    exact Nat.le_of_not_lt (fun less => bad ⟨x,w-x,b.1,by omega,by omega,less⟩)
  have z := obstruction l h
  have size : l.length = w-1 := List.length_range'
  rw [size] at z
  have ceiling := affordable lo ratio hy
  omega

theorem coarse : Coarse := by
  intro w y lo le ratio sm
  obtain ⟨a,b,_,_,e,p⟩ := short_cut lo le ratio (Nat.le_of_lt sm)
  exact ⟨a,b,e,Nat.le_of_lt p⟩

theorem rectangle_of_supply (packs : Packs) (plans : ShelfData) : FullRectangle n w h :=
  rectangle_of_tables coarse packs plans

#print axioms affordable
#print axioms short_cut
#print axioms coarse
#print axioms rectangle_of_supply
#check short_cut
#check rectangle_of_supply
end PSR.Charges
