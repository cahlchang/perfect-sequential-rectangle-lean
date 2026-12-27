import CarryFacts

namespace ScaleStock

open ScaleCarry

abbrev Coeff := Nat → Nat → Int
abbrev Dimensions := Nat × Nat

def Allowed (d length : Nat) : Prop :=
  length = 2 ^ d ∨ ∃ j < d, length = 2 ^ d + 2 ^ j

def indexedLength (d j : Nat) : Nat :=
  if j = d then 2 ^ d else 2 ^ d + 2 ^ j

theorem indexedLength_allowed (d j : Nat) (bound : j ≤ d) : Allowed d (indexedLength d j) := by
  by_cases top : j = d
  · exact Or.inl (by simp [indexedLength, top])
  · exact Or.inr ⟨j, by omega, by simp [indexedLength, top]⟩

abbrev Part (d : Nat) := Fin (d + 1) × Fin (d + 1)

def dimensions {d : Nat} (part : Part d) : Dimensions :=
  (indexedLength d part.1, indexedLength d part.2)

def rectangleCoeff (r : Dimensions) : Coeff :=
  fun w h => lengthSymbol r.1 w * lengthSymbol r.2 h

def total {α : Type} (coefficient : α → Coeff) (items : List α) : Coeff :=
  fun w h => (items.map (fun item => coefficient item w h)).sum

def area (items : List Dimensions) : Nat := (items.map (fun r => r.1 * r.2)).sum

private def addCoeff (f g : Coeff) : Coeff := fun w h => f w h + g w h
private def subCoeff (f g : Coeff) : Coeff := fun w h => f w h - g w h

structure Move (d : Nat) where
  vertical : Bool
  level : Fin d
  fixed : Fin (d + 1)
  negative : Bool

private def oriented (vertical : Bool) (moving fixed : Nat → Int) : Coeff :=
  fun w h => if vertical then fixed w * moving h else moving w * fixed h

private def generator (d : Nat) (vertical : Bool) (level fixed : Nat) : Coeff :=
  oriented vertical (exchangeRelation (partUnit d) level) (lengthSymbol (indexedLength d fixed))

def moveCoeff {d : Nat} (move : Move d) : Coeff := fun w h =>
  if move.negative then -generator d move.vertical move.level move.fixed w h
  else generator d move.vertical move.level move.fixed w h

def Certificate (d limit : Nat) (f : Coeff) : Prop :=
  ∃ moves : List (Move d), moves.length ≤ limit ∧ ∀ w h, total moveCoeff moves w h = f w h

private theorem cert_congr {d n : Nat} {f g : Coeff}
    (has : Certificate d n f) (equal : ∀ w h, f w h = g w h) : Certificate d n g := by
  obtain ⟨moves, count, exactAt⟩ := has
  exact ⟨moves, count, fun w h => (exactAt w h).trans (equal w h)⟩

private theorem cert_mono {d n m : Nat} {f : Coeff}
    (has : Certificate d n f) (bound : n ≤ m) : Certificate d m f := by
  obtain ⟨moves, count, exactAt⟩ := has
  exact ⟨moves, Nat.le_trans count bound, exactAt⟩

private theorem cert_zero (d : Nat) : Certificate d 0 (fun _ _ => 0) :=
  ⟨[], Nat.le_refl 0, fun _ _ => rfl⟩

private theorem cert_add {d n m : Nat} {f g : Coeff}
    (first : Certificate d n f) (second : Certificate d m g) :
    Certificate d (n + m) (addCoeff f g) := by
  obtain ⟨a, an, af⟩ := first
  obtain ⟨b, bm, bf⟩ := second
  refine ⟨a ++ b, ?_, ?_⟩
  · simpa using Nat.add_le_add an bm
  · intro w h
    simp [total, addCoeff, List.sum_append, ← af w h, ← bf w h]

private def flip {d : Nat} (move : Move d) : Move d := { move with negative := !move.negative }

private theorem flip_coeff {d : Nat} (move : Move d) (w h : Nat) :
    moveCoeff (flip move) w h = -moveCoeff move w h := by
  unfold flip moveCoeff
  cases move.negative <;> simp

private theorem flipped_total {d : Nat} (moves : List (Move d)) (w h : Nat) :
    total moveCoeff (moves.map flip) w h = -total moveCoeff moves w h := by
  induction moves with
  | nil => rfl
  | cons move moves ih =>
    simp only [total, List.map_cons, List.sum_cons] at ih ⊢
    rw [flip_coeff, ih]
    omega

private theorem cert_neg {d n : Nat} {f : Coeff} (has : Certificate d n f) :
    Certificate d n (fun w h => -f w h) := by
  obtain ⟨moves, count, exactAt⟩ := has
  refine ⟨moves.map flip, by simpa using count, ?_⟩
  intro w h
  rw [flipped_total, exactAt]

private theorem cert_between {d n m : Nat} {f g h : Coeff}
    (fg : Certificate d n (subCoeff f g)) (gh : Certificate d m (subCoeff g h)) :
    Certificate d (n + m) (subCoeff f h) :=
  cert_congr (cert_add fg gh) (fun w t => by simp only [addCoeff, subCoeff]; omega)

private theorem cert_generator (d : Nat) (vertical : Bool) (level fixed : Nat)
    (hl : level < d) (hf : fixed ≤ d) : Certificate d 1 (generator d vertical level fixed) := by
  refine ⟨[⟨vertical, ⟨level, hl⟩, ⟨fixed, by omega⟩, false⟩], Nat.le_refl 1, ?_⟩
  intro w h
  simp [total, moveCoeff]

private theorem cert_relation_unit (d : Nat) (vertical : Bool) (j k : Nat) (hj : j < d) (hk : k ≤ d) :
    Certificate d 2 (oriented vertical (exchangeRelation (partUnit d) j) (partUnit d k)) := by
  have first := cert_generator d vertical j k hj hk
  by_cases top : k = d
  · apply cert_congr (cert_mono first (by decide))
    intro w h
    cases vertical <;> simp [generator, oriented, indexedLength, partUnit, top]
  · have second := cert_generator d vertical j d hj (Nat.le_refl d)
    apply cert_congr (cert_add first (cert_neg second))
    intro w h
    cases vertical <;>
      simp [addCoeff, generator, oriented, indexedLength, partUnit, top, Int.mul_sub, Int.sub_mul] <;>
      omega

private def termCoeff (d : Nat) (indices : Dimensions) : Coeff :=
  fun w h => partUnit d indices.1 w * partUnit d indices.2 h

private def repCoeff (d s : Nat) : Coeff := termCoeff d (representative d s)

private theorem cert_shift (d j k : Nat) (hj : j < d) (hk : k < d) :
    Certificate d 4 (subCoeff (termCoeff d (j, k + 1)) (termCoeff d (j + 1, k))) := by
  have horizontal := cert_relation_unit d false j k hj (Nat.le_of_lt hk)
  have vertical := cert_relation_unit d true k j hk (Nat.le_of_lt hj)
  apply cert_congr (cert_add horizontal (cert_neg vertical))
  intro w h
  have shift := shift_component (partUnit d) j k w h
  simp only [addCoeff, subCoeff, oriented, Bool.false_eq_true, ite_false, ite_true, termCoeff]
  omega

private theorem cert_chain {d : Nat} (steps cost : Nat) (f : Nat → Coeff)
    (each : ∀ i < steps, Certificate d cost (subCoeff (f i) (f (i + 1)))) :
    Certificate d (cost * steps) (subCoeff (f 0) (f steps)) := by
  induction steps with
  | zero =>
    simpa only [Nat.mul_zero] using
      cert_congr (cert_zero d) (fun w h => by simp [subCoeff])
  | succ steps ih =>
    have before := ih (fun i bound => each i (by omega))
    have last := each steps (by omega)
    rw [Nat.mul_succ]
    exact cert_between before last

private theorem cert_to_representative (d j k : Nat) (hj : j ≤ d) (hk : k ≤ d) :
    Certificate d (4 * d) (subCoeff (termCoeff d (j, k)) (repCoeff d (j + k))) := by
  obtain ⟨steps, bound, endPair, _, valid⟩ := reachesRepresentative d j k hj hk
  have path := cert_chain (d := d) steps 4 (fun i => termCoeff d (j + i, k - i)) (by
    intro i hi
    obtain ⟨west, east⟩ := valid i hi
    have same : k - i = (k - (i + 1)) + 1 := by omega
    have shift := cert_shift d (j + i) (k - (i + 1)) west (by omega)
    simpa only [← same, Nat.add_assoc] using shift)
  apply cert_congr (cert_mono path (Nat.mul_le_mul_left _ bound))
  intro w h
  simp [subCoeff, repCoeff, endPair]

private def expandSide (d i : Nat) : List Nat := if i = d then [d] else [d, i]

private def expandPart {d : Nat} (part : Part d) : List Dimensions :=
  (expandSide d part.1).flatMap fun j => (expandSide d part.2).map fun k => (j, k)

private def expand {d : Nat} (parts : List (Part d)) : List Dimensions :=
  parts.flatMap expandPart

private def weight (t : Dimensions) : Nat := 2 ^ (t.1 + t.2)

private theorem side_index_bound {d i j : Nat} (hi : i ≤ d) (mem : j ∈ expandSide d i) : j ≤ d := by
  by_cases top : i = d
  · simp [expandSide, top] at mem
    omega
  · simp [expandSide, top] at mem
    omega

private theorem part_indices {d : Nat} (part : Part d) {t : Dimensions} (mem : t ∈ expandPart part) :
    t.1 ≤ d ∧ t.2 ≤ d := by
  obtain ⟨j, hj, next⟩ := List.mem_flatMap.mp mem
  obtain ⟨k, hk, pair⟩ := List.mem_map.mp next
  subst t
  exact ⟨side_index_bound (by have h := part.1.isLt; omega) hj,
    side_index_bound (by have h := part.2.isLt; omega) hk⟩

private theorem expanded_indices {d : Nat} (parts : List (Part d)) {t : Dimensions} (mem : t ∈ expand parts) :
    t.1 ≤ d ∧ t.2 ≤ d := by
  obtain ⟨part, _, hp⟩ := List.mem_flatMap.mp mem
  exact part_indices part hp

private theorem expandPart_count {d : Nat} (part : Part d) : (expandPart part).length ≤ 4 := by
  by_cases w : (part.1 : Nat) = d <;> by_cases h : (part.2 : Nat) = d <;>
    simp [expandPart, expandSide, w, h]

private theorem expand_count {d : Nat} (parts : List (Part d)) : (expand parts).length ≤ 4 * parts.length := by
  induction parts with
  | nil => exact Nat.le_refl 0
  | cons part rest ih =>
    have count := expandPart_count part
    change ((expandPart part) ++ expand rest).length ≤ 4 * (part :: rest).length
    simp only [List.length_append, List.length_cons]
    omega

private theorem expandPart_coeff {d : Nat} (part : Part d) (w h : Nat) :
    total (termCoeff d) (expandPart part) w h = rectangleCoeff (dimensions part) w h := by
  by_cases hw : (part.1 : Nat) = d <;> by_cases hh : (part.2 : Nat) = d <;>
    simp [expandPart, expandSide, hw, hh, total, termCoeff, rectangleCoeff, dimensions, indexedLength,
      partUnit, Int.sub_mul, Int.mul_sub] <;> omega

private theorem expand_coeff {d : Nat} (parts : List (Part d)) (w h : Nat) :
    total (termCoeff d) (expand parts) w h = total rectangleCoeff (parts.map dimensions) w h := by
  induction parts with
  | nil => rfl
  | cons part rest ih =>
    change total (termCoeff d) (expandPart part ++ expand rest) w h =
      total rectangleCoeff (dimensions part :: rest.map dimensions) w h
    simp only [total, List.map_append, List.sum_append, List.map_cons, List.sum_cons] at ih ⊢
    rw [ih]
    congr 1
    exact expandPart_coeff part w h

private theorem expandPart_weight {d : Nat} (part : Part d) :
    ((expandPart part).map weight).sum = (dimensions part).1 * (dimensions part).2 := by
  by_cases hw : (part.1 : Nat) = d <;> by_cases hh : (part.2 : Nat) = d <;>
    simp [expandPart, expandSide, hw, hh, weight, dimensions, indexedLength, Nat.pow_add,
      Nat.add_mul, Nat.mul_add] <;> omega

private theorem expand_weight {d : Nat} (parts : List (Part d)) :
    ((expand parts).map weight).sum = area (parts.map dimensions) := by
  induction parts with
  | nil => rfl
  | cons part rest ih =>
    change ((expandPart part ++ expand rest).map weight).sum = area (dimensions part :: rest.map dimensions)
    simp only [List.map_append, List.sum_append, ih, area, List.map_cons, List.sum_cons]
    exact congrArg (fun x => x + area (rest.map dimensions)) (expandPart_weight part)

private def recordAt : Nat → List Nat → List Nat
  | _, [] => []
  | 0, digit :: rest => (digit + 1) :: rest
  | i + 1, digit :: rest => digit :: recordAt i rest

private theorem record_length (i : Nat) (digits : List Nat) :
    (recordAt i digits).length = digits.length := by
  induction i generalizing digits <;> cases digits <;> simp_all [recordAt]

private theorem record_count (i : Nat) (digits : List Nat) (bound : i < digits.length) :
    (recordAt i digits).sum = digits.sum + 1 := by
  induction i generalizing digits with
  | zero => cases digits <;> simp_all [recordAt] <;> omega
  | succ i ih =>
    cases digits with
    | nil => simp at bound
    | cons digit rest =>
      have tail := ih rest (by simp at bound; omega)
      simp [recordAt, tail, Nat.add_assoc]

private theorem record_value (i : Nat) (digits : List Nat) (bound : i < digits.length) :
    value (recordAt i digits) = value digits + 2 ^ i := by
  induction i generalizing digits with
  | zero => cases digits <;> simp_all [recordAt, value] <;> omega
  | succ i ih =>
    cases digits with
    | nil => simp at bound
    | cons digit rest =>
      have tail := ih rest (by simp at bound; omega)
      simp only [recordAt, value, tail, Nat.pow_succ]
      omega

private def eval (coeff : Nat → Int) : Nat → List Nat → Int
  | _, [] => 0
  | i, digit :: rest => (digit : Int) * coeff i + eval coeff (i + 1) rest

private theorem record_eval (coeff : Nat → Int) (i k : Nat) (digits : List Nat)
    (bound : k < digits.length) :
    eval coeff i (recordAt k digits) = eval coeff i digits + coeff (i + k) := by
  induction k generalizing i digits with
  | zero =>
    cases digits with
    | nil => simp at bound
    | cons digit rest =>
      simp only [recordAt, eval, Int.natCast_add, Int.natCast_one, Int.add_mul, Int.one_mul, Nat.add_zero]
      omega
  | succ k ih =>
    cases digits with
    | nil => simp at bound
    | cons digit rest =>
      have tail := ih (i + 1) rest (by simp at bound; omega)
      have place : i + 1 + k = i + (k + 1) := by omega
      simp only [recordAt, eval, tail, place]
      omega

private def histogram (slots : Nat) : List Dimensions → List Nat
  | [] => List.replicate slots 0
  | t :: rest => recordAt (t.1 + t.2) (histogram slots rest)

private theorem eval_replicate_zero (coeff : Nat → Int) (slots i : Nat) :
    eval coeff i (List.replicate slots 0) = 0 := by
  induction slots generalizing i with
  | zero => rfl
  | succ slots ih => simp [List.replicate_succ, eval, ih]

private theorem value_replicate_zero (slots : Nat) : value (List.replicate slots 0) = 0 := by
  induction slots with
  | zero => rfl
  | succ slots ih => simp [List.replicate_succ, value, ih]

private theorem histogram_spec (slots : Nat) (terms : List Dimensions)
    (valid : ∀ t ∈ terms, t.1 + t.2 < slots) :
    (histogram slots terms).length = slots ∧ (histogram slots terms).sum = terms.length ∧
      value (histogram slots terms) = (terms.map weight).sum ∧
      ∀ coeff, eval coeff 0 (histogram slots terms) = (terms.map (fun t => coeff (t.1 + t.2))).sum := by
  induction terms with
  | nil => simp [histogram, eval_replicate_zero, value_replicate_zero]
  | cons t rest ih =>
    obtain ⟨len, count, val, evaluate⟩ := ih (fun t ht => valid t (by simp [ht]))
    have bound : t.1 + t.2 < (histogram slots rest).length := by
      rw [len]
      exact valid t (by simp)
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp only [histogram, record_length, len]
    · simp only [histogram, record_count _ _ bound, count, List.length_cons]
    · simp only [histogram, record_value _ _ bound, val, weight, List.map_cons, List.sum_cons]
      omega
    · intro coeff
      simp only [histogram, record_eval _ _ _ _ bound, evaluate, Nat.zero_add, List.map_cons, List.sum_cons]
      omega

private def digitsCoeff (d position : Nat) (digits : List Nat) : Coeff :=
  fun w h => eval (fun s => repCoeff d s w h) position digits

private theorem rep_le (d s : Nat) (bound : s ≤ d) : repCoeff d s = termCoeff d (s, 0) := by
  simp [repCoeff, representative, Nat.min_eq_right bound, Nat.sub_eq_zero_of_le bound]

private theorem rep_ge (d s : Nat) (bound : d ≤ s) : repCoeff d s = termCoeff d (d, s - d) := by
  simp [repCoeff, representative, Nat.min_eq_left bound]

private theorem cert_carry_rep (d s : Nat) (limit : s < 2 * d) :
    Certificate d 2 (fun w h => 2 * repCoeff d s w h - repCoeff d (s + 1) w h) := by
  by_cases below : s < d
  · apply cert_congr (cert_relation_unit d false s 0 below (Nat.zero_le d))
    intro w h
    rw [rep_le d s (by omega), rep_le d (s + 1) (by omega)]
    exact (carry_component (partUnit d) s 0 w h).1.symm
  · apply cert_congr (cert_relation_unit d true (s - d) d (by omega) (Nat.le_refl d))
    intro w h
    rw [rep_ge d s (by omega), rep_ge d (s + 1) (by omega)]
    rw [show s + 1 - d = s - d + 1 by omega]
    exact (carry_component (partUnit d) d (s - d) w h).2.symm

private theorem cert_carry_step (d position : Nat) {before after : List Nat}
    (step : CarryStep before after) (bound : position + before.length ≤ 2 * d + 1) :
    Certificate d 2 (subCoeff (digitsCoeff d position before) (digitsCoeff d position after)) := by
  induction step generalizing position with
  | head digit next rest =>
    have valid : position < 2 * d := by simp only [List.length_cons] at bound; omega
    apply cert_congr (cert_carry_rep d position valid)
    intro w h
    simp only [subCoeff, digitsCoeff, eval, Int.natCast_add, Int.add_mul]
    omega
  | keepHead digit _ ih =>
    apply cert_congr (ih (position + 1) (by simp only [List.length_cons] at bound; omega))
    intro w h
    simp only [subCoeff, digitsCoeff, eval]
    omega

private theorem cert_carries (d : Nat) {before after : List Nat} {n : Nat}
    (path : Carries before n after) (bound : before.length ≤ 2 * d + 1) :
    Certificate d (2 * n) (subCoeff (digitsCoeff d 0 before) (digitsCoeff d 0 after)) := by
  induction path with
  | refl =>
    simpa only [Nat.mul_zero] using cert_congr (cert_zero d) (fun w h => by simp [subCoeff])
  | step head _ ih =>
    have len := head.spec.1
    have first := cert_carry_step d 0 head (by simpa using bound)
    have rest := ih (by rwa [len])
    apply cert_mono (cert_between first rest)
    omega

private def repsCoeff (d : Nat) (terms : List Dimensions) : Coeff :=
  total (fun t => repCoeff d (t.1 + t.2)) terms

private theorem cert_to_reps (d : Nat) (terms : List Dimensions)
    (valid : ∀ t ∈ terms, t.1 ≤ d ∧ t.2 ≤ d) :
    Certificate d ((4 * d) * terms.length) (subCoeff (total (termCoeff d) terms) (repsCoeff d terms)) := by
  induction terms with
  | nil =>
    simp only [List.length_nil, Nat.mul_zero]
    apply cert_congr (cert_zero d)
    intro w h
    rfl
  | cons t rest ih =>
    have ht := valid t (by simp)
    have first := cert_to_representative d t.1 t.2 ht.1 ht.2
    have restCert := ih (fun x hx => valid x (by simp [hx]))
    have merged := cert_add first restCert
    rw [List.length_cons, Nat.mul_succ]
    apply cert_mono (cert_congr merged ?_) (by omega)
    intro w h
    have same : (t.1, t.2) = t := by cases t; rfl
    simp only [same, addCoeff, subCoeff, repsCoeff, total, List.map_cons, List.sum_cons]
    omega

private theorem indexed_stock_normalizes {d : Nat} (parts : List (Part d)) :
    ∃ normalized : List Nat, normalized.length = 2 * d + 1 ∧ IsNormal normalized ∧
      value normalized = area (parts.map dimensions) ∧
      Certificate d ((16 * d + 8) * parts.length)
        (subCoeff (total rectangleCoeff (parts.map dimensions)) (digitsCoeff d 0 normalized)) := by
  let terms := expand parts
  let counts := histogram (2 * d + 1) terms
  have termBounds (t : Dimensions) (mem : t ∈ terms) : t.1 ≤ d ∧ t.2 ≤ d :=
    expanded_indices parts mem
  obtain ⟨slots, count, val, evaluate⟩ := histogram_spec (2 * d + 1) terms (fun t mem => by
    have bound := termBounds t mem
    omega)
  change counts.length = 2 * d + 1 at slots
  change counts.sum = terms.length at count
  change value counts = (terms.map weight).sum at val
  obtain ⟨normLen, normal, normValue, _⟩ := normalize_spec counts
  have regrouped : Certificate d ((4 * d) * terms.length)
      (subCoeff (total rectangleCoeff (parts.map dimensions)) (digitsCoeff d 0 counts)) := by
    apply cert_congr (cert_to_reps d terms termBounds)
    intro w h
    have evalRep := evaluate (fun s => repCoeff d s w h)
    change digitsCoeff d 0 counts w h = repsCoeff d terms w h at evalRep
    change total (termCoeff d) (expand parts) w h - repsCoeff d terms w h = _
    rw [expand_coeff, ← evalRep]
    rfl
  have carried := cert_carries d (normalize_path counts) (Nat.le_of_eq slots)
  have carryBound : (normalize counts).2 ≤ terms.length := by
    rw [← count]
    exact carryCount_le counts
  have budget : (4 * d) * terms.length + 2 * (normalize counts).2 ≤ (16 * d + 8) * parts.length := by
    calc
      _ ≤ (4 * d) * terms.length + 2 * terms.length :=
        Nat.add_le_add (Nat.le_refl _) (Nat.mul_le_mul_left _ carryBound)
      _ = (4 * d + 2) * terms.length := (Nat.add_mul _ _ _).symm
      _ ≤ (4 * d + 2) * (4 * parts.length) := Nat.mul_le_mul_left _ (expand_count parts)
      _ = _ := by
        rw [← Nat.mul_assoc, show (4 * d + 2) * 4 = 16 * d + 8 by omega]
  refine ⟨(normalize counts).1, normLen.trans slots, normal, ?_, cert_mono (cert_between regrouped carried) budget⟩
  exact normValue.trans (val.trans (expand_weight parts))

theorem indexed_stock_exchange {d p : Nat} (first second : List (Part d))
    (firstBound : first.length ≤ p) (secondBound : second.length ≤ p)
    (sameArea : area (first.map dimensions) = area (second.map dimensions)) :
    Certificate d ((32 * d + 16) * p)
      (subCoeff (total rectangleCoeff (first.map dimensions)) (total rectangleCoeff (second.map dimensions))) := by
  obtain ⟨a, aLen, aNormal, aValue, aCert⟩ := indexed_stock_normalizes first
  obtain ⟨b, bLen, bNormal, bValue, bCert⟩ := indexed_stock_normalizes second
  have same : a = b :=
    normal_unique aNormal bNormal (aLen.trans bLen.symm) (aValue.trans (sameArea.trans bValue.symm))
  subst b
  have backwards : Certificate d ((16 * d + 8) * second.length)
      (subCoeff (digitsCoeff d 0 a) (total rectangleCoeff (second.map dimensions))) :=
    cert_congr (cert_neg bCert) (fun w h => by simp only [subCoeff]; omega)
  apply cert_mono (cert_between aCert backwards)
  calc
    _ ≤ (16 * d + 8) * p + (16 * d + 8) * p :=
      Nat.add_le_add (Nat.mul_le_mul_left _ firstBound) (Nat.mul_le_mul_left _ secondBound)
    _ = (32 * d + 16) * p := by
      rw [← Nat.add_mul, show (16 * d + 8) + (16 * d + 8) = 32 * d + 16 by omega]

private theorem index_of_allowed (d length : Nat) (allowed : Allowed d length) :
    ∃ i : Fin (d + 1), indexedLength d i = length := by
  rcases allowed with base | ⟨j, lower, offset⟩
  · refine ⟨⟨d, by omega⟩, ?_⟩
    simpa [indexedLength] using base.symm
  · refine ⟨⟨j, by omega⟩, ?_⟩
    have notTop : j ≠ d := by omega
    simpa [indexedLength, notTop] using offset.symm

private theorem index_stock (d : Nat) (items : List Dimensions)
    (allowed : ∀ item ∈ items, Allowed d item.1 ∧ Allowed d item.2) :
    ∃ parts : List (Part d), parts.map dimensions = items := by
  induction items with
  | nil => exact ⟨[], rfl⟩
  | cons item rest ih =>
    obtain ⟨parts, tail⟩ := ih (fun r hr => allowed r (by simp [hr]))
    obtain ⟨iw, hw⟩ := index_of_allowed d item.1 (allowed item (by simp)).1
    obtain ⟨ih, hh⟩ := index_of_allowed d item.2 (allowed item (by simp)).2
    refine ⟨(iw, ih) :: parts, ?_⟩
    simp only [List.map_cons, dimensions, hw, hh, tail]

private def doubledCut (d j : Nat) : List Nat :=
  [2 ^ d + 2 ^ j, 2 ^ d + 2 ^ j]

private def alternateCut (d j : Nat) : List Nat :=
  if j + 1 = d then [2 ^ d, 2 ^ d, 2 ^ d] else [2 ^ d, 2 ^ d + 2 ^ (j + 1)]

private theorem equal_cut_length (d j : Nat) : (doubledCut d j).sum = (alternateCut d j).sum := by
  by_cases top : j + 1 = d
  · have power : 2 ^ d = 2 ^ j * 2 := by rw [← top, Nat.pow_succ]
    simp [doubledCut, alternateCut, top]
    omega
  · simp [doubledCut, alternateCut, top, Nat.pow_succ]
    omega

private theorem doubledCut_allowed {d j len : Nat} (bound : j < d) (mem : len ∈ doubledCut d j) :
    Allowed d len := by
  simp [doubledCut] at mem
  exact Or.inr ⟨j, bound, mem⟩

private theorem alternateCut_allowed {d j len : Nat} (bound : j < d) (mem : len ∈ alternateCut d j) :
    Allowed d len := by
  by_cases top : j + 1 = d
  · exact Or.inl (by simpa [alternateCut, top] using mem)
  · simp [alternateCut, top] at mem
    rcases mem with base | next
    · exact Or.inl base
    · exact Or.inr ⟨j + 1, by omega, next⟩

private theorem relation_eq_cut_difference (d j component : Nat) (bound : j < d) :
    exchangeRelation (partUnit d) j component =
      ((doubledCut d j).map (fun len => lengthSymbol len component)).sum -
        ((alternateCut d j).map (fun len => lengthSymbol len component)).sum := by
  by_cases top : j + 1 = d
  · rw [exchangeRelation_atTop d j component top]
    simp [doubledCut, alternateCut, top]
    omega
  · rw [exchangeRelation_belowTop d j component (by omega)]
    simp [doubledCut, alternateCut, top]
    omega

def strips (vertical : Bool) (fixed : Nat) (cuts : List Nat) : List Dimensions :=
  cuts.map fun len => if vertical then (fixed, len) else (len, fixed)

/-- Strips with a shared side and moving sides whose lengths sum to the
other side of the rectangle. -/
def StripPartition (vertical : Bool) (fixed moving : Nat) (pieces : List Dimensions) : Prop :=
  ∃ cuts : List Nat, cuts.sum = moving ∧ pieces = strips vertical fixed cuts

private theorem strips_area (vertical : Bool) (fixed : Nat) (cuts : List Nat) :
    area (strips vertical fixed cuts) = fixed * cuts.sum := by
  induction cuts with
  | nil => simp [strips, area]
  | cons len cuts ih =>
    rw [show strips vertical fixed (len :: cuts) =
      (if vertical then (fixed, len) else (len, fixed)) :: strips vertical fixed cuts from rfl]
    change _ + area (strips vertical fixed cuts) = fixed * (len + cuts.sum)
    rw [ih, Nat.mul_add]
    cases vertical <;> simp [Nat.mul_comm]

theorem StripPartition.area_eq {vertical : Bool} {fixed moving : Nat} {pieces : List Dimensions}
    (partition : StripPartition vertical fixed moving pieces) : area pieces = fixed * moving := by
  obtain ⟨cuts, sum, rfl⟩ := partition
  rw [strips_area, sum]

private theorem strips_allowed (d : Nat) (vertical : Bool) (fixed : Nat) (cuts : List Nat)
    (fixedAllowed : Allowed d fixed) (cutAllowed : ∀ x ∈ cuts, Allowed d x) :
    ∀ r ∈ strips vertical fixed cuts, Allowed d r.1 ∧ Allowed d r.2 := by
  intro r member
  obtain ⟨len, inside, eq⟩ := List.mem_map.mp member
  subst r
  cases vertical
  · exact ⟨cutAllowed len inside, fixedAllowed⟩
  · exact ⟨fixedAllowed, cutAllowed len inside⟩

private theorem strips_coeff (vertical : Bool) (fixed : Nat) (cuts : List Nat) (w h : Nat) :
    total rectangleCoeff (strips vertical fixed cuts) w h =
      oriented vertical (fun dim => (cuts.map (fun len => lengthSymbol len dim)).sum)
        (lengthSymbol fixed) w h := by
  induction cuts with
  | nil => cases vertical <;> simp [total, strips, oriented]
  | cons len cuts ih =>
    cases vertical <;>
      simp_all [strips, total, rectangleCoeff, oriented, Int.mul_add, Int.add_mul]

def Move.positiveParts {d : Nat} (move : Move d) : List Dimensions :=
  strips move.vertical (indexedLength d move.fixed)
    (if move.negative then alternateCut d move.level else doubledCut d move.level)

def Move.negativeParts {d : Nat} (move : Move d) : List Dimensions :=
  strips move.vertical (indexedLength d move.fixed)
    (if move.negative then doubledCut d move.level else alternateCut d move.level)

/-- Both signs are partitions of the identical rectangle into allowed parts. -/
def Move.SplitSpec {d : Nat} (move : Move d) : Prop :=
  let fixed := indexedLength d move.fixed
  let moving := (doubledCut d move.level).sum
  StripPartition move.vertical fixed moving move.positiveParts ∧
    StripPartition move.vertical fixed moving move.negativeParts ∧
    ∀ r ∈ move.positiveParts ++ move.negativeParts, Allowed d r.1 ∧ Allowed d r.2

theorem Move.split_spec {d : Nat} (move : Move d) : move.SplitSpec := by
  let fixed := indexedLength d move.fixed
  have fixedAllowed : Allowed d fixed :=
    indexedLength_allowed d move.fixed (by have h := move.fixed.isLt; omega)
  have twiceAllowed := strips_allowed d move.vertical fixed (doubledCut d move.level) fixedAllowed
    (fun _ mem => doubledCut_allowed move.level.isLt mem)
  have alternateAllowed := strips_allowed d move.vertical fixed (alternateCut d move.level) fixedAllowed
    (fun _ mem => alternateCut_allowed move.level.isLt mem)
  have same := equal_cut_length d move.level
  unfold Move.SplitSpec Move.positiveParts Move.negativeParts
  change
    StripPartition move.vertical fixed (doubledCut d move.level).sum (strips move.vertical fixed _) ∧
      StripPartition move.vertical fixed (doubledCut d move.level).sum (strips move.vertical fixed _) ∧ _
  cases move.negative
  · refine ⟨⟨_, rfl, rfl⟩, ⟨_, same.symm, rfl⟩, ?_⟩
    intro r mem
    rcases List.mem_append.mp mem with hp | hn
    · exact twiceAllowed r hp
    · exact alternateAllowed r hn
  · refine ⟨⟨_, same.symm, rfl⟩, ⟨_, rfl, rfl⟩, ?_⟩
    intro r mem
    rcases List.mem_append.mp mem with hp | hn
    · exact alternateAllowed r hp
    · exact twiceAllowed r hn

theorem Move.split_areas_eq {d : Nat} (move : Move d) :
    area move.positiveParts = area move.negativeParts := by
  have ⟨positive, negative, _⟩ := move.split_spec
  exact positive.area_eq.trans negative.area_eq.symm

theorem Move.coeff_eq_split_difference {d : Nat} (move : Move d) (w h : Nat) :
    moveCoeff move w h =
      total rectangleCoeff move.positiveParts w h - total rectangleCoeff move.negativeParts w h := by
  have moving := relation_eq_cut_difference d move.level
  have levelBound := move.level.isLt
  unfold moveCoeff generator Move.positiveParts Move.negativeParts
  cases move.negative <;> cases move.vertical <;>
    simp [strips_coeff, oriented, moving _ levelBound, Int.sub_mul, Int.mul_sub] <;> omega

/-- Equal-area lists of at most `p` allowed parts admit a single list of at
most `(32*d+16)*p` simultaneous signed split differences, valid at every
ordered width–height component. -/
theorem stock_exchange {d p : Nat} (first second : List Dimensions)
    (firstAllowed : ∀ r ∈ first, Allowed d r.1 ∧ Allowed d r.2)
    (secondAllowed : ∀ r ∈ second, Allowed d r.1 ∧ Allowed d r.2)
    (firstBound : first.length ≤ p) (secondBound : second.length ≤ p)
    (sameArea : area first = area second) :
    ∃ moves : List (Move d), moves.length ≤ (32 * d + 16) * p ∧
      (∀ move ∈ moves, move.SplitSpec) ∧
      ∀ w h, total (fun (move : Move d) x y =>
          total rectangleCoeff move.positiveParts x y - total rectangleCoeff move.negativeParts x y)
        moves w h = total rectangleCoeff first w h - total rectangleCoeff second w h := by
  obtain ⟨a, aDims⟩ := index_stock d first firstAllowed
  obtain ⟨b, bDims⟩ := index_stock d second secondAllowed
  have aBound : a.length ≤ p := by rw [← aDims, List.length_map] at firstBound; exact firstBound
  have bBound : b.length ≤ p := by rw [← bDims, List.length_map] at secondBound; exact secondBound
  obtain ⟨moves, count, exactAt⟩ := indexed_stock_exchange a b aBound bBound
    (by rw [aDims, bDims]; exact sameArea)
  refine ⟨moves, count, fun move _ => move.split_spec, ?_⟩
  have splitCoeff : (fun (move : Move d) x y =>
      total rectangleCoeff move.positiveParts x y - total rectangleCoeff move.negativeParts x y) =
      moveCoeff := by
    funext move x y
    exact (move.coeff_eq_split_difference x y).symm
  rw [aDims, bDims] at exactAt
  simpa only [splitCoeff, subCoeff] using exactAt

#print axioms indexedLength_allowed
#print axioms indexed_stock_exchange
#print axioms StripPartition.area_eq
#print axioms Move.split_spec
#print axioms Move.split_areas_eq
#print axioms Move.coeff_eq_split_difference
#print axioms stock_exchange

end ScaleStock
