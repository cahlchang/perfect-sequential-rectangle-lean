import SiteBoards
import BandBoards

namespace PSR.Rim
open ScaleStock Transfer Example Band
set_option maxRecDepth 4096
set_option exponentiation.threshold 2100000

theorem square_area (r : Nat) : area ((sizes r).map sq) = ScaleGrid.squareSum r := by
  induction r with
  | zero => rfl
  | succ r ih =>
    rw [sizes_succ,List.map_append,add_areas,ih,ScaleGrid.squareSum]
    simp [area,sq]

theorem spare_area {js : LabelList} (ex : Examples js) (t i : Nat) (hi : i ∈ stages) :
    tally (js i) (fun a => a*t*(a*t)) = fullSq (t,i) := by
  have fact (a : Nat) : a*t*(a*t) = a*a*t^2 := by rw [Nat.pow_two];ac_rfl
  simp only [fact,tally.times]
  have piece : tally (js i) (fun k => k*k) = (wide*L i)^2 := ex.2.2.2.2 _ hi
  rw [piece,← Nat.mul_pow,Nat.mul_assoc]
  rfl

theorem total_labels {js : LabelList} (ex : Examples js) (ts : List Nat) :
    area ((saved ts (stages.flatMap js)).map sq) = tally (book ts) fullSq := by
  change tally ((saved ts (stages.flatMap js)).map sq) (fun r => r.1*r.2) = _
  rw [tally.map,saved,tally.flat,book,keys,tally.flat]
  apply tally.congr
  intro t _
  rw [labelsAt,tally.map,tally.flat,tally.map]
  exact tally.congr (fun i hi => spare_area ex t i hi)

theorem top_charge (act : List Nat) (t : Nat) :
    tally stages (fun d => costCut act (t,d)) = credit act t := by
  have h : (fun d => costCut act (t,d)) =
      (fun d => if top=d then credit act t else 0) := by
    funext d
    simp [costCut,eq_comm]
  rw [h,tally.single stages_nd,ite_eq_left top_in]

variable {js : LabelList} {s : Scales js}

theorem shrunk_total (w : ProductNet s) :
    area (sites s.ts w.active) + w.saving = tally (book s.ts) fullSq := by
  have h : tally (book s.ts) (costCut w.active) = w.saving := by
    rw [book,keys,tally.flat,← all_credits]
    apply tally.congr
    intro t _
    rw [tally.map]
    exact top_charge _ _
  rw [← h]
  change tally ((book s.ts).map (site w.active)) (fun r => r.1*r.2) + _ = _
  rw [tally.map,← tally.plus]
  exact tally.congr (fun k _ => site_total w.active k)

theorem frame_sum (v : ProductNet s) (ex : Examples js) :
    area (inputs s.ts js ++ sites s.ts v.active) + v.saving = w*h := by
  have h := area_perm ((all_labels s.usable ex.1 ex.2.1).map sq)
  rw [List.map_append,add_areas,total_labels ex,square_area,← frame_area] at h
  rw [add_areas,Nat.add_assoc,shrunk_total]
  exact h

theorem batches (v : ProductNet s) (ex : Examples js) :
    Nonempty (BoardBatch (inputs s.ts js ++ sites s.ts v.active)
      (E 5577778) (E 1570100)) := by
  obtain ⟨bs,holes,e,t,l,x,z⟩ := ordinaryBoards s ex
  let plain : BoardBatch (inputs s.ts js) (E 5577600) (E 1570100) := ⟨bs,holes,e,t,l,x,z⟩
  obtain ⟨special⟩ := site_boards s v.active
  exact ⟨(plain.join special).more
    (eplus (ele (by decide : 5577600 ≤ 5577777)) (Nat.le_refl _)) (Nat.le_refl _)⟩

theorem board_area (bs : List Board) :
    area (bs.map Board.size) = area (bs.flatMap Board.contents) := by
  rw [flat_area]
  change tally (bs.map Board.size) (fun r => r.1*r.2) = _
  rw [tally.map]
  apply tally.congr
  intro b _
  exact ((b.realize.run (fills_box _)).area_eq).symm

#print axioms frame_sum
#print axioms batches
#print axioms board_area
end PSR.Rim
