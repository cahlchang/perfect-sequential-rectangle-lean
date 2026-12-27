import Surface

namespace PSR.Rim
open ScaleStock Transfer Band Example
set_option maxRecDepth 4096
set_option exponentiation.threshold 4000000

theorem width_upper : w ≤ E 3000003 := by
  change multiplier*(n+1) ≤ _
  exact emono (Nat.le_of_eq (e_eq 1000000).symm) (eplus n_upper (eone _))

theorem height_lower : E 3000000 ≤ h := by
  have a (k m : Nat) : m*k ≤ m*(2*k+1)/2 := by
    apply (Nat.le_div_iff_mul_le (by decide : 0 < 2)).mpr
    rw [Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ (by omega)
  exact Nat.le_trans (ebelow (Nat.le_of_eq (e_eq 1000000)) n_large) (a n multiplier)

theorem clearance : G ≤ edgeLimit := Nat.le_trans gapScale_upper (ele (by decide))

theorem space_bound : edgeLimit + G ≤ E 2430011 := eplus (Nat.le_refl _) clearance

theorem vertical : edgeLimit + G ≤ h :=
  Nat.le_trans space_bound (Nat.le_trans (ele (by decide)) height_lower)

theorem horizontal : edgeLimit < w :=
  Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_add_right _ _) vertical) nondegenerate.2.2

theorem shelf_reserve : 2*((w+h)*(edgeLimit+G)) ≤ E 5577953 := by
  have hh := Nat.le_trans (Nat.le_of_lt nondegenerate.2.2) width_upper
  have area := emono (eplus width_upper hh) space_bound
  have twice := Nat.mul_le_mul_left 2 area
  rw [twiceE] at twice
  exact Nat.le_trans twice (ele (by decide))

theorem sort_boards (bs : List Board) :
    ∃ ns : List Board, ns.Perm bs ∧ Shelves.Desc (ns.map Board.size) := by
  let le := fun x y : Board => decide (y.size.2 ≤ x.size.2)
  refine ⟨bs.mergeSort le, List.mergeSort_perm bs le, List.pairwise_map.mpr ?_⟩
  have trans : ∀ x y z, le x y → le y z → le x z := by
    simp only [le,decide_eq_true_eq]
    exact fun _ _ _ a b => Nat.le_trans b a
  have total : ∀ x y, le x y || le y x := by
    simp only [le,Bool.or_eq_true,decide_eq_true_eq]
    exact fun _ _ => Nat.le_total ..
  exact (List.pairwise_mergeSort trans total bs).imp
    (fun h => of_decide_eq_true h)

variable {js : LabelList} {s : Scales js}

theorem shelf_cost (v : ProductNet s) (ex : Examples js)
    (b : BoardBatch (inputs s.ts js ++ sites s.ts v.active) (E 5577778) (E 1570100))
    {bs : List Board} (perm : bs.Perm b.boards) (order : Shelves.Desc (bs.map Board.size)) :
    Margin w h G edgeLimit (bs.map Board.size) := by
  have p := perm.map Board.size
  refine ⟨horizontal,vertical,clearance,order,fun r hr => b.wide r (p.mem_iff.mp hr),
    fun r hr => (b.limits r (p.mem_iff.mp hr)).1,
    fun r hr => (b.limits r (p.mem_iff.mp hr)).2, v.saving,E 5577778,?_,?_,
    Nat.le_trans shelf_reserve v.lower⟩
  · have same : Shelves.cost G (bs.map Board.size) =
        Shelves.cost G (b.boards.map Board.size) :=
      tally.perm p (fun r => (r.1+G)*(r.2+G))
    rw [same,← frame_sum v ex,Nat.add_right_comm (area _) v.saving]
    exact Nat.add_le_add_right b.cost v.saving
  · rw [twiceE]
    exact Nat.le_trans (ele (by decide)) v.lower

theorem planning (v : ProductNet s) (ex : Examples js) :
    ∃ p : Plan js, p.ts = s.ts ∧ p.sites = sites s.ts v.active ∧ Zones p.holes (E 1570100) := by
  obtain ⟨b⟩ := batches v ex
  obtain ⟨bs,perm,order⟩ := sort_boards b.boards
  have contents := (perm.flatMap_right Board.contents).trans b.contents
  rw [List.append_assoc] at contents
  exact ⟨⟨s.P,s.ts,edgeLimit,bs,b.holes,sites s.ts v.active,
    s.usable,s.nonempty,shelf_cost v ex b perm order,contents⟩,rfl,rfl,b.zones⟩

#print axioms planning
end PSR.Rim
