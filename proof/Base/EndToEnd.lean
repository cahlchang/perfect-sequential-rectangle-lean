import Crossing

namespace PSR.Placed
open ScaleGrid Transfer ScaleStock Rim Example

variable {js : LabelList} {p : Plan js} {S : StockList}

theorem complete_here (v : WorkSite p) (stock : Ready stages S)
    (labels : CutLabels stages S js) :
    ∃ made : List Rect, OnSite v.result made ∧
      (made.map extent).Perm ((saved p.ts (stages.flatMap js)).map sq) ∧
      ∃ pos, (v.loose ++ made).Perm (tiles n pos) := by
  obtain ⟨jobs,ok,bill⟩ := v.rooms_paid
  have fill : Refines (p.ts.flatMap (rooms stages jobs))
      ((saved p.ts (stages.flatMap js)).map sq) := by
    rw [saved,List.map_flatMap]
    exact Refines.each (fun t ht => scaled_rooms stock labels (p.usable.positive t ht) (ok t ht))
  obtain ⟨made,sizes,trace⟩ := fill.onSite bill
  refine ⟨made,trace,sizes,?_⟩
  have all := (all_labels p.usable labels.once labels.positive).map sq
  rw [List.map_append] at all
  apply coordinates (sizes_distinct n)
  rw [List.map_append,v.sizeL]
  exact (sizes.append_left _).trans all

/-- One linked trace for the same coordinate function. It includes the actual
shelf, a transfer of strictly positive area, and every partially completed
state. The ordinary squares do not participate in the transfers. -/
def ExchangeTrace (pos : Nat → Int × Int) : Prop :=
  ∃ (S : StockList) (js : LabelList) (p : Plan js) (v : WorkSite p),
    Ready stages S ∧ CutLabels stages S js ∧
    (∀ q ∈ v.qs, Measured q) ∧
    (∀ x y : Int, 0 ≤ movements x y v.qs ∧ movements x y v.qs ≤ cellAt (frame w h) x y) ∧
    (∃ q ∈ v.qs, Moved q ∧ Passed q) ∧
    ProperCover w h (v.boards ++ v.gaps) ∧
    ProperCover w h (v.loose ++ (v.stock ++ v.gaps)) ∧
    ProperCover w h v.start ∧
    (∀ mask, ProperCover w h (v.state mask) ∧ Positive (v.state mask) ∧
      ∀ r ∈ v.state mask, inside r (frame w h)) ∧
    ProperCover w h (v.loose ++ v.result) ∧
    ∃ made : List Rect, OnSite v.result made ∧
      (made.map extent).Perm ((saved p.ts (stages.flatMap js)).map sq) ∧
      (v.loose ++ made).Perm (tiles n pos) ∧
      OnSite [frame w h] (tiles n pos)

theorem from_inside (interior : InternalTask) :
    ∃ pos, ExchangeTrace pos ∧ exact (frame w h) (tiles n pos) := by
  obtain ⟨S,stock⟩ := stock_exists
  obtain ⟨js,labels,small,bounded⟩ := interior S stock
  have ex : Examples js := ⟨labels.once,labels.positive,small,bounded,sums_match stock labels⟩
  obtain ⟨p,v,q,hq,paid⟩ := moving_shelf ex
  obtain ⟨made,trace,dims,pos,all⟩ := complete_here v stock labels
  have before := v.shelf.follow (v.opened.join (.order (.refl _)))
  rw [List.append_assoc] at before
  have chain : OnSite [frame w h] (tiles n pos) :=
    ((v.occupied.follow v.exchanged).follow
      ((OnSite.order (.refl _)).join trace)).follow (.order all)
  exact ⟨pos,⟨S,js,p,v,stock,labels,v.measured,v.once,⟨q,hq,paid,v.passes q hq paid⟩,
    WorkSite.frame_cover v.shelf,
    WorkSite.frame_cover before,v.start_ok,v.throughout,v.finish_ok,
    made,trace,dims,all,chain⟩,(WorkSite.frame_cover chain).1⟩

#print axioms complete_here
#print axioms from_inside
end PSR.Placed
