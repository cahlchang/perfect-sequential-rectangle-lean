import Stock

namespace ScaleReserve
open ScaleStock

private def signedMoves (vertical : Bool) (level : Fin d) (fixed : Fin (d + 1)) : List (Move d) :=
  [⟨vertical, level, fixed, false⟩, ⟨vertical, level, fixed, true⟩]

private def fixedMoves (vertical : Bool) (level : Fin d) : List (Move d) :=
  (List.finRange (d + 1)).flatMap (signedMoves vertical level)

private def levelMoves (d : Nat) (vertical : Bool) : List (Move d) :=
  (List.finRange d).flatMap (fixedMoves vertical)

/-- One row contains one place for every orientation, level, fixed side and sign. -/
def moveTypes (d : Nat) : List (Move d) := [false, true].flatMap (levelMoves d)

private theorem signed_fields {vertical : Bool} {level : Fin d} {fixed : Fin (d + 1)} {m : Move d}
    (member : m ∈ signedMoves vertical level fixed) :
    m.vertical = vertical ∧ m.level = level ∧ m.fixed = fixed := by
  simp [signedMoves] at member
  rcases member with rfl | rfl <;> exact ⟨rfl, rfl, rfl⟩

private theorem signed_complete (m : Move d) : m ∈ signedMoves m.vertical m.level m.fixed := by
  cases m with
  | mk vertical level fixed negative => cases negative <;> simp [signedMoves]

theorem mem_moveTypes (m : Move d) : m ∈ moveTypes d :=
  List.mem_flatMap.mpr ⟨m.vertical, by cases m.vertical <;> simp,
    List.mem_flatMap.mpr ⟨m.level, List.mem_finRange m.level,
      List.mem_flatMap.mpr ⟨m.fixed, List.mem_finRange m.fixed, signed_complete m⟩⟩⟩

private theorem keyed_flatMap_nodup {α β : Type} (key : β → α) (groups : α → List β)
    (keys : List α) (keyNodup : keys.Nodup) (groupNodup : ∀ a, (groups a).Nodup)
    (groupKey : ∀ a b, b ∈ groups a → key b = a) : (keys.flatMap groups).Nodup := by
  induction keys with
  | nil => exact List.nodup_nil
  | cons first rest ih =>
    obtain ⟨notRest, restNodup⟩ := List.nodup_cons.mp keyNodup
    rw [List.flatMap_cons, List.nodup_append]
    refine ⟨groupNodup first, ih restNodup, ?_⟩
    intro a ha b hb equal
    subst b
    obtain ⟨other, belongs, ha'⟩ := List.mem_flatMap.mp hb
    have same : first = other := (groupKey first a ha).symm.trans (groupKey other a ha')
    exact notRest (same.symm ▸ belongs)

theorem moveTypes_nodup (d : Nat) : (moveTypes d).Nodup := by
  apply keyed_flatMap_nodup Move.vertical (levelMoves d) [false, true] (by simp)
  · intro vertical
    apply keyed_flatMap_nodup Move.level (fixedMoves vertical) (List.finRange d) (List.nodup_finRange d)
    · intro level
      apply keyed_flatMap_nodup Move.fixed (signedMoves vertical level) (List.finRange (d + 1))
        (List.nodup_finRange (d + 1))
      · intro fixed
        simp [signedMoves]
      · intro fixed m member
        exact (signed_fields member).2.2
    · intro level m member
      obtain ⟨_, _, signed⟩ := List.mem_flatMap.mp member
      exact (signed_fields signed).2.1
  · intro vertical m member
    obtain ⟨_, _, fixed⟩ := List.mem_flatMap.mp member
    obtain ⟨_, _, signed⟩ := List.mem_flatMap.mp fixed
    exact (signed_fields signed).1

private theorem length_uniform_flatMap {α β : Type} (groups : α → List β) (keys : List α) (n : Nat)
    (groupLength : ∀ a ∈ keys, (groups a).length = n) :
    (keys.flatMap groups).length = keys.length * n := by
  induction keys with
  | nil => simp
  | cons first rest ih =>
    simp only [List.flatMap_cons, List.length_append, List.length_cons, Nat.succ_mul]
    rw [groupLength first (by simp), ih (fun a ha => groupLength a (by simp [ha])), Nat.add_comm]

theorem moveTypes_length (d : Nat) : (moveTypes d).length = 4 * d * (d + 1) := by
  have fixedLength (vertical : Bool) (level : Fin d) :
      (fixedMoves vertical level).length = (d + 1) * 2 := by
    unfold fixedMoves
    rw [length_uniform_flatMap _ _ 2 (fun _ _ => rfl), List.length_finRange]
  have levelLength (vertical : Bool) : (levelMoves d vertical).length = d * ((d + 1) * 2) := by
    unfold levelMoves
    rw [length_uniform_flatMap _ _ ((d + 1) * 2) (fun level _ => fixedLength vertical level),
      List.length_finRange]
  unfold moveTypes
  rw [length_uniform_flatMap _ _ (d * ((d + 1) * 2)) (fun vertical _ => levelLength vertical)]
  change 2 * (d * ((d + 1) * 2)) = (2 * 2) * d * (d + 1)
  ac_rfl

/-- The reserve is fixed by the stage and the capacity, independently of
which allowed lists will later be exchanged. -/
def reserve (d capacity : Nat) : List (List (Move d)) := List.replicate capacity (moveTypes d)

theorem reserve_rows (d capacity : Nat) : (reserve d capacity).length = capacity := by
  simp [reserve]

/-- Each of the fixed rows has exactly one occurrence of each move. -/
theorem reserve_row_complete (d capacity : Nat) (row : List (Move d))
    (member : row ∈ reserve d capacity) : row.Nodup ∧ ∀ move : Move d, move ∈ row := by
  have same : row = moveTypes d := by
    induction capacity with
    | zero => simp [reserve] at member
    | succ capacity ih =>
      change row ∈ moveTypes d :: reserve d capacity at member
      rcases List.mem_cons.mp member with first | rest
      · exact first
      · exact ih rest
  subst row
  exact ⟨moveTypes_nodup d, mem_moveTypes⟩

theorem reserve_places (d capacity : Nat) :
    (reserve d capacity).flatten.length = 4 * d * (d + 1) * capacity := by
  induction capacity with
  | zero => simp [reserve]
  | succ capacity ih =>
    change (moveTypes d ++ (reserve d capacity).flatten).length = _
    rw [List.length_append, moveTypes_length, ih]
    calc
      _ = _ := Nat.add_comm _ _
      _ = _ := (Nat.mul_succ _ _).symm

theorem reserve_stage_zero (capacity : Nat) : (reserve 0 capacity).flatten = [] := by
  apply List.length_eq_zero_iff.mp
  rw [reserve_places]
  simp only [Nat.mul_zero, Nat.zero_mul]

abbrev Slot (d : Nat) := Move d × Bool

def switched (slots : List (Slot d)) : List (Move d) :=
  slots.filterMap (fun slot => if slot.2 then some slot.1 else none)

def slotParts (slot : Slot d) : List Dimensions :=
  if slot.2 then slot.1.positiveParts else slot.1.negativeParts

def initialParts (d capacity : Nat) : List Dimensions :=
  (reserve d capacity).flatten.flatMap Move.negativeParts

def finalParts (rows : List (List (Slot d))) : List Dimensions :=
  rows.flatten.flatMap slotParts

private def unmarked (row : List (Move d)) : List (Slot d) := row.map (fun move => (move, false))

private theorem unmarked_projection (row : List (Move d)) :
    (unmarked row).map Prod.fst = row := by
  simp [unmarked, List.map_map, Function.comp_def]

private theorem unmarked_switched (row : List (Move d)) : switched (unmarked row) = [] := by
  induction row with
  | nil => rfl
  | cons move rest ih =>
    change switched ((move, false) :: unmarked rest) = []
    exact ih

private theorem select_one {row : List (Move d)} {move : Move d} (member : move ∈ row) :
    ∃ slots : List (Slot d), slots.map Prod.fst = row ∧ switched slots = [move] := by
  induction row with
  | nil => simp at member
  | cons first rest ih =>
    rcases List.mem_cons.mp member with same | belongs
    · subst first
      refine ⟨(move, true) :: unmarked rest, ?_, ?_⟩
      · simp [unmarked_projection]
      · change move :: switched (unmarked rest) = [move]
        rw [unmarked_switched]
    · obtain ⟨slots, project, select⟩ := ih belongs
      refine ⟨(first, false) :: slots, ?_, select⟩
      simp [project]

private theorem select_rows (d capacity : Nat) (moves : List (Move d)) (count : moves.length ≤ capacity) :
    ∃ rows : List (List (Slot d)),
      rows.map (List.map Prod.fst) = reserve d capacity ∧
      (∀ row ∈ rows, (switched row).length ≤ 1) ∧ rows.flatMap switched = moves := by
  induction capacity generalizing moves with
  | zero =>
    cases moves with
    | nil => exact ⟨[], rfl, by simp, rfl⟩
    | cons move rest => simp at count
  | succ capacity ih =>
    cases moves with
    | nil =>
      obtain ⟨rows, project, limit, select⟩ := ih [] (Nat.zero_le capacity)
      refine ⟨unmarked (moveTypes d) :: rows, ?_, ?_, ?_⟩
      · simp [project, reserve, List.replicate_succ, unmarked_projection]
      · intro row member
        rcases List.mem_cons.mp member with rfl | inside
        · simp [unmarked_switched]
        · exact limit row inside
      · simp [select, unmarked_switched]
    | cons move rest =>
      have pass : rest.length ≤ capacity := by simp at count; exact count
      obtain ⟨rows, project, limit, select⟩ := ih rest pass
      obtain ⟨slots, projectRow, chosen⟩ := select_one (mem_moveTypes move)
      refine ⟨slots :: rows, ?_, ?_, ?_⟩
      · simp [projectRow, project, reserve, List.replicate_succ]
      · intro row member
        rcases List.mem_cons.mp member with rfl | inside
        · simp [chosen]
        · exact limit row inside
      · simp [chosen, select]

private theorem switched_flatten (rows : List (List (Slot d))) :
    switched rows.flatten = rows.flatMap switched := by
  induction rows with
  | nil => rfl
  | cons row rest ih =>
    change switched (row ++ rest.flatten) = _
    simp only [switched, List.filterMap_append, List.flatMap_cons] at ih ⊢
    rw [ih]

private theorem total_append {α : Type} (f : α → Coeff) (first second : List α) (w h : Nat) :
    total f (first ++ second) w h = total f first w h + total f second w h := by
  simp [total, List.sum_append]

private def splitDiff (move : Move d) : Coeff :=
  fun w h => total rectangleCoeff move.positiveParts w h - total rectangleCoeff move.negativeParts w h

private theorem switching_effect (slots : List (Slot d)) (w h : Nat) :
    total rectangleCoeff (slots.flatMap slotParts) w h -
      total rectangleCoeff ((slots.map Prod.fst).flatMap Move.negativeParts) w h =
        total splitDiff (switched slots) w h := by
  induction slots with
  | nil => rfl
  | cons slot rest ih =>
    change total rectangleCoeff (slotParts slot ++ rest.flatMap slotParts) w h -
      total rectangleCoeff (slot.1.negativeParts ++ (rest.map Prod.fst).flatMap Move.negativeParts) w h = _
    rw [total_append, total_append]
    obtain ⟨move, flag⟩ := slot
    cases flag
    · change total rectangleCoeff move.negativeParts w h +
        total rectangleCoeff (rest.flatMap slotParts) w h -
          (total rectangleCoeff move.negativeParts w h +
            total rectangleCoeff ((rest.map Prod.fst).flatMap Move.negativeParts) w h) =
              total splitDiff (switched rest) w h
      omega
    · have selected : switched ((move, true) :: rest) = move :: switched rest := rfl
      rw [selected]
      simp only [slotParts, ite_true, total, List.map_cons, List.sum_cons, splitDiff] at ih ⊢
      omega

private theorem count_eq_coeff (cards : List Dimensions) (w h : Nat) :
    (cards.count (w, h) : Int) = total rectangleCoeff cards w h := by
  induction cards with
  | nil => rfl
  | cons card rest ih =>
    obtain ⟨x, y⟩ := card
    rw [List.count_cons, Int.natCast_add, ih]
    change _ = rectangleCoeff (x, y) w h + total rectangleCoeff rest w h
    by_cases hx : x = w <;> by_cases hy : y = h <;>
      simp [rectangleCoeff, ScaleCarry.lengthSymbol, beq_iff_eq, Prod.mk.injEq, hx, hy, Int.add_comm]

private theorem perm_of_coeff_eq (first second : List Dimensions)
    (equal : ∀ w h, total rectangleCoeff first w h = total rectangleCoeff second w h) :
    first.Perm second := by
  apply List.perm_iff_count.mpr
  rintro ⟨w, h⟩
  exact Int.ofNat.inj ((count_eq_coeff first w h).trans ((equal w h).trans (count_eq_coeff second w h).symm))

/-- Initially every fixed place holds its negative partition. At most one
place per row switches to its positive partition, so at most `(32*d+16)*p`
places change. Every place keeps the same rectangular footprint. The
new reserve with `second` has exactly the old multiplicities with `first`
at each ordered width and height, and the same number of parts. -/
theorem reserve_exchange (d p : Nat) (first second : List Dimensions)
    (firstAllowed : ∀ r ∈ first, Allowed d r.1 ∧ Allowed d r.2)
    (secondAllowed : ∀ r ∈ second, Allowed d r.1 ∧ Allowed d r.2)
    (firstBound : first.length ≤ p) (secondBound : second.length ≤ p)
    (sameArea : area first = area second) :
    let capacity := (32 * d + 16) * p
    ∃ rows : List (List (Slot d)),
      rows.map (List.map Prod.fst) = reserve d capacity ∧
      (∀ row ∈ rows, (switched row).length ≤ 1) ∧ (switched rows.flatten).length ≤ capacity ∧
      (∀ slot ∈ rows.flatten, slot.1.SplitSpec ∧ area (slotParts slot) = area slot.1.negativeParts) ∧
      (finalParts rows ++ second).Perm (initialParts d capacity ++ first) ∧
      (finalParts rows ++ second).length = (initialParts d capacity ++ first).length := by
  let capacity := (32 * d + 16) * p
  obtain ⟨moves, bound, _, exactAt⟩ := stock_exchange first second firstAllowed secondAllowed
    firstBound secondBound sameArea
  obtain ⟨rows, project, rowLimit, picked⟩ := select_rows d capacity moves bound
  have fixed : rows.flatten.map Prod.fst = (reserve d capacity).flatten := by
    rw [List.map_flatten, project]
  have sameMoves : switched rows.flatten = moves := (switched_flatten rows).trans picked
  have swaps : (switched rows.flatten).length ≤ capacity := by rwa [sameMoves]
  have agreement : (finalParts rows ++ second).Perm (initialParts d capacity ++ first) := by
    apply perm_of_coeff_eq
    intro w h
    have effect := switching_effect rows.flatten w h
    rw [fixed, sameMoves] at effect
    change total rectangleCoeff (finalParts rows) w h - total rectangleCoeff (initialParts d capacity) w h =
      total splitDiff moves w h at effect
    have net := exactAt w h
    change total splitDiff moves w h = total rectangleCoeff first w h - total rectangleCoeff second w h at net
    simp only [total_append]
    omega
  refine ⟨rows, project, rowLimit, swaps, ?_, agreement, agreement.length_eq⟩
  intro slot _
  refine ⟨slot.1.split_spec, ?_⟩
  unfold slotParts
  cases slot.2
  · rfl
  · exact slot.1.split_areas_eq

#print axioms mem_moveTypes
#print axioms moveTypes_nodup
#print axioms moveTypes_length
#print axioms reserve_rows
#print axioms reserve_row_complete
#print axioms reserve_places
#print axioms reserve_stage_zero
#print axioms reserve_exchange

end ScaleReserve
