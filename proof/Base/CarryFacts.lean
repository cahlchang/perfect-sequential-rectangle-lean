import Std

namespace ScaleCarry

/-- Digits are listed from lowest to highest, with base two place values. -/
def value : List Nat → Nat
  | [] => 0
  | digit :: rest => digit + 2 * value rest

/-- All digits except the highest must be zero or one. -/
def IsNormal : List Nat → Prop
  | [] => True
  | [_] => True
  | digit :: next :: rest => digit < 2 ∧ IsNormal (next :: rest)

private theorem isNormal_cons {digit : Nat} {rest : List Nat}
    (small : digit < 2) (normal : IsNormal rest) : IsNormal (digit :: rest) := by
  cases rest with
  | nil => trivial
  | cons next rest => exact ⟨small, normal⟩

private def carryFrom : Nat → List Nat → List Nat × Nat
  | _, [] => ([], 0)
  | incoming, [top] => ([incoming + top], 0)
  | incoming, digit :: next :: rest =>
    let total := incoming + digit
    let tail := carryFrom (total / 2) (next :: rest)
    (total % 2 :: tail.1, total / 2 + tail.2)

/-- Return the normalized digits and the number of two-for-one carries. -/
def normalize (digits : List Nat) : List Nat × Nat := carryFrom 0 digits

private theorem carryFrom_nonemptySpec (rest : List Nat) (first incoming : Nat) :
    let result := carryFrom incoming (first :: rest)
    result.1.length = rest.length + 1 ∧ IsNormal result.1 ∧
      value result.1 = incoming + value (first :: rest) ∧
      result.1.sum + result.2 = incoming + (first :: rest).sum := by
  induction rest generalizing first incoming with
  | nil => simp [carryFrom, IsNormal, value]
  | cons next rest ih =>
    obtain ⟨hlen, hnormal, hvalue, hsum⟩ := ih next ((incoming + first) / 2)
    simp only [value] at hvalue
    simp only [List.sum_cons] at hsum
    simp only [carryFrom, List.length_cons, value, List.sum_cons]
    exact ⟨by omega, isNormal_cons (by omega) hnormal, by omega, by omega⟩

/-- Normalization preserves the number of places and the weighted value.
The total number of terms drops by the number of carries. -/
theorem normalize_spec (digits : List Nat) :
    let result := normalize digits
    result.1.length = digits.length ∧ IsNormal result.1 ∧
      value result.1 = value digits ∧ result.1.sum + result.2 = digits.sum := by
  cases digits with
  | nil => simp [normalize, carryFrom, IsNormal, value]
  | cons first rest => simpa [normalize] using carryFrom_nonemptySpec rest first 0

theorem normal_unique {a b : List Nat} (na : IsNormal a) (nb : IsNormal b)
    (sameLength : a.length = b.length) (sameValue : value a = value b) : a = b := by
  induction a generalizing b with
  | nil => cases b <;> simp_all
  | cons first rest ih =>
    cases b with
    | nil => simp at sameLength
    | cons other tail =>
      cases rest with
      | nil =>
        cases tail with
        | nil => simpa [value] using sameValue
        | cons next tail => simp at sameLength
      | cons next rest =>
        cases tail with
        | nil => simp at sameLength
        | cons last tail =>
          obtain ⟨smallFirst, normalRest⟩ := na
          obtain ⟨smallOther, normalTail⟩ := nb
          simp only [value] at sameValue
          have sameFirst : first = other := by omega
          have sameTail : next :: rest = last :: tail := by
            apply ih normalRest normalTail
            · simpa using sameLength
            · simp only [value]
              omega
          rw [sameFirst, sameTail]

/-- Among lists with the same number of places, the area determines the digits. -/
theorem normalForms_eq_of_value_eq {a b : List Nat}
    (sameLength : a.length = b.length) (sameValue : value a = value b) :
    (normalize a).1 = (normalize b).1 := by
  obtain ⟨lenA, normalA, valueA, _⟩ := normalize_spec a
  obtain ⟨lenB, normalB, valueB, _⟩ := normalize_spec b
  exact normal_unique normalA normalB (lenA.trans (sameLength.trans lenB.symm))
    (valueA.trans (sameValue.trans valueB.symm))

theorem carryCount_eq_decrease (digits : List Nat) :
    (normalize digits).2 = digits.sum - (normalize digits).1.sum := by
  have h := (normalize_spec digits).2.2.2
  omega

theorem carryCount_le (digits : List Nat) : (normalize digits).2 ≤ digits.sum := by
  rw [carryCount_eq_decrease]
  omega

/-- An elementary carry removes two terms at a place and adds one at the
next place. It requires a next place in the original list. -/
inductive CarryStep : List Nat → List Nat → Prop where
  | head (digit next : Nat) (rest : List Nat) :
      CarryStep ((digit + 2) :: next :: rest) (digit :: (next + 1) :: rest)
  | keepHead (digit : Nat) {before after : List Nat} : CarryStep before after →
      CarryStep (digit :: before) (digit :: after)

inductive Carries : List Nat → Nat → List Nat → Prop where
  | refl (digits : List Nat) : Carries digits 0 digits
  | step {before middle after : List Nat} {n : Nat} :
      CarryStep before middle → Carries middle n after → Carries before (n + 1) after

private theorem Carries.append {a b c : List Nat} {n m : Nat}
    (ab : Carries a n b) (bc : Carries b m c) : Carries a (n + m) c := by
  induction ab with
  | refl => simpa using bc
  | step h _ ih =>
    simpa [Nat.add_assoc, Nat.add_comm] using Carries.step h (ih bc)

private theorem Carries.prepend (digit : Nat) {a b : List Nat} {n : Nat}
    (path : Carries a n b) : Carries (digit :: a) n (digit :: b) := by
  induction path with
  | refl => exact Carries.refl _
  | step h _ ih => exact Carries.step (CarryStep.keepHead digit h) ih

private theorem carry_head_repeated (digit count next : Nat) (rest : List Nat) :
    Carries ((digit + 2 * count) :: next :: rest) count
      (digit :: (count + next) :: rest) := by
  induction count generalizing next with
  | zero => simpa using Carries.refl (digit :: next :: rest)
  | succ count ih =>
    have source : digit + 2 * (count + 1) = digit + 2 * count + 2 := by omega
    have target : count + 1 + next = count + (next + 1) := by omega
    rw [source, target]
    exact Carries.step (CarryStep.head _ _ _) (ih (next + 1))

private theorem carryFrom_path (rest : List Nat) (first incoming : Nat) :
    Carries ((incoming + first) :: rest) (carryFrom incoming (first :: rest)).2
      (carryFrom incoming (first :: rest)).1 := by
  induction rest generalizing first incoming with
  | nil => exact Carries.refl _
  | cons next rest ih =>
    let q := (incoming + first) / 2
    let r := (incoming + first) % 2
    have split : r + 2 * q = incoming + first := by dsimp [q, r]; omega
    have firstPlace := carry_head_repeated r q next rest
    rw [split] at firstPlace
    exact firstPlace.append ((ih next q).prepend r)

/-- The computed count is realized by elementary two-for-one carries. -/
theorem normalize_path (digits : List Nat) :
    Carries digits (normalize digits).2 (normalize digits).1 := by
  cases digits with
  | nil => exact Carries.refl []
  | cons first rest => simpa [normalize] using carryFrom_path rest first 0

theorem CarryStep.spec {before after : List Nat} (step : CarryStep before after) :
    after.length = before.length ∧ value after = value before ∧ after.sum + 1 = before.sum := by
  induction step with
  | head digit next rest =>
    simp only [List.length_cons, value, List.sum_cons, true_and]
    omega
  | keepHead digit _ ih =>
    obtain ⟨len, val, count⟩ := ih
    simp only [List.length_cons, len, value, val, List.sum_cons, true_and]
    omega

/-- The designated pair of indices of a term at place `s`. -/
def representative (d s : Nat) : Nat × Nat := (min d s, s - d)

theorem representative_area (d s : Nat) :
    2 ^ (representative d s).1 * 2 ^ (representative d s).2 = 2 ^ s := by
  rw [← Nat.pow_add]
  unfold representative
  congr 1
  omega

/-- Repeatedly increasing the first index and decreasing the second
by one reaches the representative in at most `d` steps. -/
theorem reachesRepresentative (d j k : Nat) (hj : j ≤ d) (hk : k ≤ d) :
    ∃ steps : Nat, steps ≤ d ∧ representative d (j + k) = (j + steps, k - steps) ∧
      (∀ elapsed ≤ steps, j + elapsed ≤ d ∧ k - elapsed ≤ d ∧
        j + elapsed + (k - elapsed) = j + k) ∧
      (∀ elapsed < steps, j + elapsed < d ∧ 0 < k - elapsed) := by
  let steps := min d (j + k) - j
  have stepBound : steps ≤ d := by dsimp [steps]; omega
  have available : steps ≤ k := by dsimp [steps]; omega
  refine ⟨steps, stepBound, ?_, ?_, ?_⟩
  · simp only [representative, Prod.mk.injEq, steps]
    omega
  · intro elapsed bound
    dsimp [steps] at bound
    omega
  · intro elapsed bound
    dsimp [steps] at bound
    omega

/-- Coefficient of an exact length in the formal length symbols. -/
def lengthSymbol (length component : Nat) : Int := if length = component then 1 else 0

def partUnit (d digit component : Nat) : Int :=
  if digit = d then lengthSymbol (2 ^ d) component else
    lengthSymbol (2 ^ d + 2 ^ digit) component - lengthSymbol (2 ^ d) component

def exchangeRelation (unit : Nat → Nat → Int) (digit component : Nat) : Int :=
  2 * unit digit component - unit (digit + 1) component

theorem exchangeRelation_belowTop (d digit component : Nat) (below : digit + 1 < d) :
    exchangeRelation (partUnit d) digit component =
      2 * lengthSymbol (2 ^ d + 2 ^ digit) component - lengthSymbol (2 ^ d) component -
        lengthSymbol (2 ^ d + 2 ^ (digit + 1)) component := by
  have h0 : digit ≠ d := by omega
  have h1 : digit + 1 ≠ d := by omega
  simp only [exchangeRelation, partUnit, h0, h1, ite_false]
  omega

theorem exchangeRelation_atTop (d digit component : Nat) (top : digit + 1 = d) :
    exchangeRelation (partUnit d) digit component =
      2 * lengthSymbol (2 ^ d + 2 ^ digit) component - 3 * lengthSymbol (2 ^ d) component := by
  have h0 : digit ≠ d := by omega
  simp [exchangeRelation, partUnit, h0, top] <;> omega

/-- The equal-index-sum shift identity, evaluated at any width and height. -/
theorem shift_component (unit : Nat → Nat → Int) (j k width height : Nat) :
    unit (j + 1) width * unit k height - unit j width * unit (k + 1) height =
      unit j width * exchangeRelation unit k height -
        exchangeRelation unit j width * unit k height := by
  simp only [exchangeRelation, Int.mul_sub, Int.sub_mul]
  have commuted : unit j width * (2 * unit k height) = (2 * unit j width) * unit k height := by
    ac_rfl
  rw [commuted]
  omega

/-- Carrying the first or second index uses the corresponding oriented relation. -/
theorem carry_component (unit : Nat → Nat → Int) (j k width height : Nat) :
    2 * (unit j width * unit k height) - unit (j + 1) width * unit k height =
      exchangeRelation unit j width * unit k height ∧
    2 * (unit j width * unit k height) - unit j width * unit (k + 1) height =
      unit j width * exchangeRelation unit k height := by
  constructor
  · simp only [exchangeRelation, Int.sub_mul, Int.mul_assoc]
  · simp only [exchangeRelation, Int.mul_sub]
    ac_rfl

#print axioms normalize_spec
#print axioms normal_unique
#print axioms normalForms_eq_of_value_eq
#print axioms carryCount_eq_decrease
#print axioms carryCount_le
#print axioms normalize_path
#print axioms CarryStep.spec
#print axioms representative_area
#print axioms reachesRepresentative
#print axioms exchangeRelation_belowTop
#print axioms exchangeRelation_atTop
#print axioms shift_component
#print axioms carry_component

end ScaleCarry
