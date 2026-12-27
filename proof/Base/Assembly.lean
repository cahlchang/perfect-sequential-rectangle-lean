import Distinct
import Flexible

namespace PSR
open ScaleStock

abbrev StockList := Nat → List Dim
abbrev LabelList := Nat → List Nat
abbrev Jobs := Nat → Nat → List Dim

def stages : List Nat := List.range' 188000 207001

theorem stage_bounds {d : Nat} (hd : d ∈ stages) : 188000 ≤ d ∧ d ≤ 395000 := by
  obtain ⟨i,hi,e⟩ := List.mem_range'.mp hd
  omega

def Ready (ds : List Nat) (S : StockList) :=
  ∀ d ∈ ds, Flexible d wide thin (S d)

theorem stock_exists : ∃ S, Ready stages S := by
  have h : ∀ d, ∃ s, d ∈ stages → Flexible d wide thin s := by
    intro d
    by_cases hd : d ∈ stages
    · obtain ⟨s,hs⟩ := stock_stage d (stage_bounds hd).1 (stage_bounds hd).2
      exact ⟨s,fun _ => hs⟩
    · exact ⟨[],fun h => (hd h).elim⟩
  exact ⟨fun d => Classical.choose (h d), fun d => Classical.choose_spec (h d)⟩

def rooms (ds : List Nat) (jobs : Jobs) (t : Nat) :=
  ds.flatMap fun d => (rear d wide thin :: jobs t d).map (zoom t)

def surrounding (n : Nat) (ds ts : List Nat) (js : LabelList) (jobs : Jobs) :=
  (ordinary n (saved ts (ds.flatMap js))).map sq ++ ts.flatMap (rooms ds jobs)

structure CutLabels (ds : List Nat) (S : StockList) (js : LabelList) : Prop where
  inside : ∀ d ∈ ds, Refines (S d) ((js d).map sq)
  once : (ds.flatMap js).Nodup
  positive : ∀ j ∈ ds.flatMap js, 0 < j

set_option exponentiation.threshold 4000 in
theorem sums_match {ds : List Nat} {S : StockList} {js : LabelList}
    (ready : Ready ds S) (labels : CutLabels ds S js) (d : Nat) (hd : d ∈ ds) :
    ((js d).map fun k => k*k).sum = (wide*L d)^2 := by
  have le : thin ≤ wide := Nat.mul_le_mul_left 3
    (Nat.pow_le_pow_right (n:=2) (by decide) (show (3450 : Nat) ≤ 3600 by decide))
  have pos : 0 < thin := Nat.mul_pos (by decide) (Nat.pow_pos (by decide))
  have h := (band_cut (d:=d) le).trans
    (((ready d hd).change _ (band_ok pos le)).trans (labels.inside _ hd))
  have a := Fills.area_eq (h.run (fills_box _))
  simpa only [area, List.map_map, Function.comp_def, sq, Nat.pow_two] using a

theorem scaled_rooms {ds : List Nat} {jobs : Jobs} {S : StockList} {js : LabelList}
    (ready : Ready ds S) (labels : CutLabels ds S js) {t : Nat} (pos : 0 < t)
    (ok : ∀ d ∈ ds, FitsBand d wide thin (jobs t d)) :
    Refines (rooms ds jobs t) ((labelsAt (ds.flatMap js) t).map sq) := by
  unfold labelsAt rooms
  rw [List.map_flatMap, List.map_flatMap]
  apply Refines.each
  intro d hd
  have c := ((ready _ hd).change _ (ok d hd)).trans (labels.inside _ hd)
  simpa only [List.map_map, Function.comp_def, sq, zoom] using c.scaled pos

theorem assembly {n w h : Nat} {ds ts : List Nat} {jobs : Jobs}
    {S : StockList} {js : LabelList} {p : Int}
    (ready : Ready ds S) (labels : CutLabels ds S js)
    (safe : SafeScales n ts (ds.flatMap js) p)
    (ok : ∀ t ∈ ts, ∀ d ∈ ds, FitsBand d wide thin (jobs t d))
    (outer : Refines [(w,h)] (surrounding n ds ts js jobs)) :
    Solution n w h := by
  have cover := (all_labels safe labels.once labels.positive).map sq
  rw [List.map_append] at cover
  apply (solution_iff_refinement ..).mpr
  refine outer.trans (Refines.trans ?_ (Refines.perm cover))
  apply Refines.left
  unfold saved
  rw [List.map_flatMap]
  exact Refines.each (fun t ht => scaled_rooms ready labels (safe.positive _ ht) (ok _ ht))

namespace Example

/-- The internal construction can be chosen before any external placement. -/
def InternalTask : Prop :=
  ∀ S, Ready stages S → ∃ js, CutLabels stages S js ∧
    (stages.flatMap js).length < 2^7520 ∧ ∀ j ∈ stages.flatMap js, j < 2^395001

/-- The remaining outer geometry uses exactly the complement of the reserved labels.
No coordinates or placements of any of the reserved squares occur in these hypotheses. -/
def ExternalTask : Prop :=
  ∀ js : LabelList, (stages.flatMap js).Nodup →
    (∀ j ∈ stages.flatMap js, 0 < j) →
    (stages.flatMap js).length < 2^7520 →
    (∀ j ∈ stages.flatMap js, j < 2^395001) →
    (∀ d ∈ stages, ((js d).map fun k => k*k).sum = (wide*L d)^2) →
    ∃ (p : Int) (ts : List Nat) (jobs : Jobs),
      SafeScales n ts (stages.flatMap js) p ∧
      (∀ t ∈ ts, ∀ d ∈ stages, FitsBand d wide thin (jobs t d)) ∧
      Refines [(w,h)] (surrounding n stages ts js jobs)

theorem reduce (inside : InternalTask) (outside : ExternalTask) : MainClaim := by
  obtain ⟨S,hs⟩ := stock_exists
  obtain ⟨js,c,l,m⟩ := inside S hs
  obtain ⟨_,_,_,safe,ok,r⟩ := outside js c.once c.positive l m (sums_match hs c)
  exact assembly hs c safe ok r

end Example

#print axioms stock_exists
#print axioms sums_match
#print axioms assembly
#print axioms Example.reduce
end PSR
