import Placement
import BandBoardsKinds

namespace PSR.Rim
open ScaleStock Transfer Band Example
set_option maxRecDepth 4096
set_option exponentiation.threshold 2100000

abbrev roomBound := E 1998654
theorem gap_small : G ≤ roomBound := Nat.le_trans gapScale_upper (ele (by decide))
theorem room_fit : roomBound ≤ n := Nat.le_trans (ele (by decide)) n_large

theorem flat_size {α β : Type} (xs : List α) (f : α → List β) :
    (xs.flatMap f).length = tally xs (fun x => (f x).length) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => rw [List.flatMap_cons,List.length_append,tally.cons,ih]

variable {js : LabelList} {s : Scales js}

theorem num_sites (s : Scales js) : (book s.ts).length ≤ E 1584051 := by
  have cap : s.ts.length ≤ E 1584033 := by rw [e_eq];exact Nat.le_of_lt s.size
  rw [book,keys,flat_size]
  simp only [List.length_map,tally.const]
  exact emono cap stages_size

theorem tall_enough {k : Key} (a : k ∈ book s.ts) :
    wide * minimum k ≤ roomBound := by
  obtain ⟨t,i⟩ := (keyed _).mp a
  have u := length_upper (stage_bounds i).2
  exact Nat.le_trans (emono big1 (emono u (s.bounds t).2)) (ele (by decide))

theorem shortened {k : Key} (h : k ∈ book s.ts) (act : List Nat) (small : shrinks act k) :
    G ≤ (site act k).1 := by
  have lo := (s.bounds ((keyed _).mp h).1).1
  have cap : constant ≤ wide-shrink act k := by
    have c : constant ≤ E 3599 := Nat.le_trans
      (show constant ≤ E 49 by rw [e_eq];decide) (ele (by decide))
    have a := Nat.le_trans (shrink_small act k) (ele (by decide : 1100 ≤ 3599))
    have m := Nat.le_trans (eplus c a) big0
    exact Nat.le_sub_of_add_le m
  have v : base top ≤ minimum k := by
    rw [minimum,small.1,Nat.mul_comm]
    exact Nat.mul_le_mul_right _ lo
  change gapScale ≤ (wide-shrink act k)*minimum k
  rw [← gap_top]
  exact Nat.mul_le_mul cap v

theorem room_extra {x y N g : Nat} (xle : x ≤ N) (yle : y ≤ N) (gle : g ≤ N) :
    (x+g)*(y+g) ≤ x*y+16*N*g := by
  have a := Nat.mul_le_mul_right g xle
  have b := Nat.mul_le_mul_right g yle
  have c := Nat.mul_le_mul_right g gle
  rw [Nat.add_mul,Nat.mul_add,Nat.mul_add,Nat.mul_comm g y,Nat.mul_assoc 16]
  omega

theorem site_board (act : List Nat) (k : Key) (mem : k ∈ book s.ts) :
    Nonempty (BoardBatch [site act k] (singleExtra roomBound) 0) := by
  have y := tall_enough (s:=s) mem
  by_cases c : shrinks act k
  · have l := shortened (s:=s) mem act c
    have xy : (site act k).1 ≤ (site act k).2 := Nat.mul_le_mul_right _ (Nat.sub_le ..)
    have y' : (site act k).2 ≤ roomBound := y
    have lim := Nat.le_trans (eplus y' gap_small) (ele (by decide : 1998655 ≤ 2430010))
    have cost := room_extra (Nat.le_trans xy y') y' gap_small
    refine ⟨BoardBatch.one (Board.plain (site act k)) (List.Perm.refl _)
      ⟨l,Nat.le_trans l xy⟩ ⟨Nat.le_trans (Nat.add_le_add_right xy _) lim,lim⟩ ?_ no_holes⟩
    simpa only [Board.size,area,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
      Nat.add_zero,singleExtra] using cost
  · have eq : site act k = sq (wide * minimum k) := by simp [site,sq,shrink,c]
    rw [eq]
    exact ⟨singleBatch y room_fit gap_small⟩

theorem site_boards (s : Scales js) (act : List Nat) :
    Nonempty (BoardBatch (sites s.ts act) (E 5577777) 0) := by
  let ins := fun k => [site act k]
  obtain ⟨b⟩ := BoardBatch.many (book s.ts) ins (fun _ => singleExtra roomBound)
    (fun _ => 0) (site_board (s:=s) act)
  have e : (book s.ts).flatMap ins = sites s.ts act := by
    unfold sites ins
    induction book s.ts <;> simp_all only [List.flatMap_cons,List.map_cons,List.flatMap_nil,
      List.map_nil,List.singleton_append]
  have ex : singleExtra roomBound ≤ E 3993726 :=
    emono (emono (b:=1998654) (show 16 ≤ E 4 by rw [e_eq];decide)
      (Nat.le_refl roomBound)) gapScale_upper
  have u : ((book s.ts).map (fun _ => singleExtra roomBound)).sum ≤ E 5577777 :=
    Nat.le_trans (tally.cap (fun _ _ => ex)) (emono (num_sites s) (Nat.le_refl _))
  exact ⟨(b.move (List.Perm.of_eq e)).more u (Nat.le_of_eq (tally.zero _))⟩

#print axioms site_board
#print axioms site_boards
end PSR.Rim
