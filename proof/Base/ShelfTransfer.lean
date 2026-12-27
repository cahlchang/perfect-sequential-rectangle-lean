import ShelfCost

namespace PSR.Rim
open ScaleStock Transfer Band Example
set_option maxRecDepth 4096
set_option exponentiation.threshold 4000000

variable {js : LabelList} {s : Scales js}

/-- These are the gaps of this very shelf, including the holes inside its boards. -/
theorem actual_sum (v : ProductNet s) (ex : Examples js) (p : Plan js)
    (ts : p.ts = s.ts) (ss : p.sites = sites s.ts v.active) :
    area (p.holes ++ actualGaps p) = v.saving := by
  have a := (actual_spec p).budget
  rw [board_area,area_perm p.inventory,ts,ss,← List.append_assoc,add_areas,
    Nat.add_assoc,← add_areas,← frame_sum v ex] at a
  exact Nat.add_left_cancel a

theorem actual_zones (p : Plan js) (z : Zones p.holes (E 1570100)) :
    Zones (p.holes ++ actualGaps p) (E 1570100) := by
  have r : Shelves.Wide (gap top) (actualGaps p) := by
    rw [gap_top]
    intro b hb
    have h := (actual_spec p).sizes b hb
    exact ⟨h.1,h.2.2.1⟩
  exact z.join (free_zone r)

theorem usable_shelf (v : ProductNet s) (ex : Examples js) :
    ∃ p : Plan js, ForShelf p := by
  obtain ⟨p,ts,ss,z⟩ := planning v ex
  have total := actual_sum v ex p ts ss
  have paid := allocate v (actual_zones p z) total
  refine ⟨p,?_⟩
  unfold ForShelf
  rw [ts,ss,List.append_assoc]
  exact paid

theorem allShelves : ShelfData := by
  intro js ex
  obtain ⟨s⟩ := Band.scales ex
  obtain ⟨v⟩ := Band.productNet s
  exact usable_shelf v ex

theorem exterior : ExternalTask := outer_of_shelf allShelves

#print axioms actual_sum
#print axioms actual_zones
#print axioms allShelves
#print axioms exterior
end PSR.Rim
