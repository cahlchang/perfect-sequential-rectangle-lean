import Std

namespace ScaleFingerprint

/-- The positive primes, expressed using the absence of proper divisors. -/
def Prime (p : Nat) : Prop := 2 ≤ p ∧ ∀ d < p, 2 ≤ d → ¬ d ∣ p

private theorem prime_coprime_of_not_dvd {p a : Nat} (prime : Prime p) (notDvd : ¬ p ∣ a) :
    Nat.Coprime p a := by
  let g := Nat.gcd p a
  change g = 1
  have left : g ∣ p := Nat.gcd_dvd_left p a
  have right : g ∣ a := Nat.gcd_dvd_right p a
  have pPos : 0 < p := by have h := prime.1; omega
  have gPos := Nat.pos_of_dvd_of_pos left pPos
  have gLe := Nat.le_of_dvd pPos left
  by_cases unit : g = 1
  · exact unit
  · have lt : g < p := by
      by_cases equal : g = p
      · exact False.elim (notDvd (equal ▸ right))
      · omega
    exact False.elim (prime.2 g lt (by omega) left)

private theorem prime_dvd_mul {p a b : Nat} (prime : Prime p) (divides : p ∣ a * b) :
    p ∣ a ∨ p ∣ b := by
  by_cases right : p ∣ b
  · exact Or.inr right
  · exact Or.inl ((prime_coprime_of_not_dvd prime right).dvd_of_dvd_mul_right divides)

private theorem prime_dvd_prime {p q : Nat} (pPrime : Prime p) (qPrime : Prime q)
    (divides : p ∣ q) : p = q := by
  have pos : 0 < q := by have h := qPrime.1; omega
  have le := Nat.le_of_dvd pos divides
  by_cases equal : p = q
  · exact equal
  · exact False.elim (qPrime.2 p (by omega) pPrime.1 divides)

private def product : List Nat → Nat
  | [] => 1
  | head :: tail => head * product tail

private theorem prime_dvd_product {p : Nat} (prime : Prime p) (factors : List Nat) :
    p ∣ product factors ↔ ∃ a ∈ factors, p ∣ a := by
  induction factors with
  | nil =>
    constructor
    · intro divides
      have unit : p = 1 := Nat.dvd_one.mp divides
      have bound := prime.1
      omega
    · rintro ⟨a, member, _⟩
      simp at member
  | cons head tail ih =>
    constructor
    · intro divides
      change p ∣ head * product tail at divides
      rcases prime_dvd_mul prime divides with first | rest
      · exact ⟨head, by simp, first⟩
      · obtain ⟨a, member, da⟩ := ih.mp rest
        exact ⟨a, by simp [member], da⟩
    · rintro ⟨a, member, da⟩
      change p ∣ head * product tail
      rcases List.mem_cons.mp member with equal | rest
      · subst a
        exact Nat.dvd_trans da ⟨product tail, rfl⟩
      · exact Nat.dvd_trans (ih.mpr ⟨a, rest, da⟩) ⟨head, Nat.mul_comm _ _⟩

/-- The child labels 1 through 160 are represented by 0 through 159. -/
structure Tag (depth : Nat) where
  group : Fin 3
  stage : Fin depth
  digit : Bool
  flag : Fin 160

/-- The assignment is injective across groups, stages, digits and flags. -/
structure Marking (depth : Nat) where
  marker : Tag depth → Nat
  prime : ∀ tag, Prime (marker tag)
  injective : ∀ {a b}, marker a = marker b → a = b

/-- A terminal ratio before reduction. Both the numerator and the small
table width avoid all marker primes. -/
structure Path {depth : Nat} (marking : Marking depth) where
  group : Fin 3
  word : Fin depth → Bool
  flags : Fin depth → Fin 160
  numerator : Nat
  width : Nat
  numeratorPositive : 0 < numerator
  widthPositive : 0 < width
  numeratorUnmarked : ∀ tag, ¬ marking.marker tag ∣ numerator
  widthUnmarked : ∀ tag, ¬ marking.marker tag ∣ width

def Path.tag {depth : Nat} {marking : Marking depth} (path : Path marking) (stage : Fin depth) : Tag depth :=
  ⟨path.group, stage, path.word stage, path.flags stage⟩

def Path.denominator {depth : Nat} {marking : Marking depth} (path : Path marking) : Nat :=
  path.width * product ((List.finRange depth).map fun stage => marking.marker (path.tag stage))

private theorem product_positive (factors : List Nat) (positive : ∀ a ∈ factors, 0 < a) :
    0 < product factors := by
  induction factors with
  | nil => decide
  | cons head rest ih =>
    exact Nat.mul_pos (positive head (by simp)) (ih (fun a ha => positive a (by simp [ha])))

theorem Path.denominator_positive {depth : Nat} {marking : Marking depth} (path : Path marking) :
    0 < path.denominator := by
  unfold Path.denominator
  apply Nat.mul_pos path.widthPositive
  apply product_positive
  intro a member
  obtain ⟨stage, _, rfl⟩ := List.mem_map.mp member
  have lower := (marking.prime (path.tag stage)).1
  omega

/-- A marker divides the denominator exactly when it was selected at its
own stage. In particular markers from other stages cannot be substituted. -/
theorem marker_dvd_denominator {depth : Nat} {marking : Marking depth}
    (path : Path marking) (tag : Tag depth) :
    marking.marker tag ∣ path.denominator ↔ path.tag tag.stage = tag := by
  constructor
  · intro divides
    unfold Path.denominator at divides
    rcases prime_dvd_mul (marking.prime tag) divides with width | markers
    · exact False.elim (path.widthUnmarked tag width)
    · obtain ⟨p, member, pDivides⟩ :=
        (prime_dvd_product (marking.prime tag) _).mp markers
      obtain ⟨stage, _, rfl⟩ := List.mem_map.mp member
      have sameTag := marking.injective (prime_dvd_prime (marking.prime tag)
        (marking.prime (path.tag stage)) pDivides)
      have sameStage : tag.stage = stage := congrArg Tag.stage sameTag
      rw [sameStage]
      exact sameTag.symm
  · intro selected
    unfold Path.denominator
    apply Nat.dvd_trans ?_ ⟨path.width, Nat.mul_comm _ _⟩
    apply (prime_dvd_product (marking.prime tag) _).mpr
    refine ⟨marking.marker tag, ?_, Nat.dvd_refl _⟩
    exact List.mem_map.mpr ⟨tag.stage, List.mem_finRange _, congrArg marking.marker selected⟩

private theorem different_stage_not_dvd {depth : Nat} {marking : Marking depth} (path : Path marking)
    {first second : Fin depth} (different : first ≠ second) :
    ¬ marking.marker (path.tag first) ∣ marking.marker (path.tag second) := by
  intro divides
  have same := marking.injective
    (prime_dvd_prime (marking.prime (path.tag first)) (marking.prime (path.tag second)) divides)
  exact different (congrArg Tag.stage same)

private theorem extract_stage_factor {depth : Nat} {marking : Marking depth} (path : Path marking)
    (stage : Fin depth) (stages : List (Fin depth)) (unique : stages.Nodup) (member : stage ∈ stages) :
    ∃ rest, product (stages.map (fun i => marking.marker (path.tag i))) =
      marking.marker (path.tag stage) * rest ∧ ¬ marking.marker (path.tag stage) ∣ rest := by
  induction stages with
  | nil => simp at member
  | cons head tail ih =>
    obtain ⟨fresh, tailUnique⟩ := List.nodup_cons.mp unique
    by_cases same : stage = head
    · subst head
      refine ⟨product (tail.map (fun i => marking.marker (path.tag i))), rfl, ?_⟩
      intro divides
      obtain ⟨p, inside, hp⟩ := (prime_dvd_product (marking.prime (path.tag stage)) _).mp divides
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp inside
      have different : stage ≠ i := by
        intro equal
        apply fresh
        rwa [equal]
      exact different_stage_not_dvd path different hp
    · have inTail : stage ∈ tail := (List.mem_cons.mp member).resolve_left same
      obtain ⟨rest, exactFactor, unmarked⟩ := ih tailUnique inTail
      refine ⟨marking.marker (path.tag head) * rest, ?_, ?_⟩
      · change marking.marker (path.tag head) *
          product (tail.map (fun i => marking.marker (path.tag i))) = _
        rw [exactFactor]
        ac_rfl
      · intro divides
        rcases prime_dvd_mul (marking.prime (path.tag stage)) divides with first | rest
        · exact different_stage_not_dvd path same first
        · exact unmarked rest

/-- The denominator contains the selected marker exactly once: after
removing it the remaining denominator is not divisible by that marker. -/
theorem marker_occurs_once {depth : Nat} {marking : Marking depth} (path : Path marking)
    (stage : Fin depth) :
    ∃ cofactor, path.denominator = marking.marker (path.tag stage) * cofactor ∧
      ¬ marking.marker (path.tag stage) ∣ cofactor := by
  obtain ⟨rest, factor, noMarker⟩ :=
    extract_stage_factor path stage (List.finRange depth) (List.nodup_finRange depth) (List.mem_finRange stage)
  refine ⟨path.width * rest, ?_, ?_⟩
  · unfold Path.denominator
    rw [factor]
    ac_rfl
  · intro divides
    rcases prime_dvd_mul (marking.prime (path.tag stage)) divides with width | rest
    · exact path.widthUnmarked (path.tag stage) width
    · exact noMarker rest

/-- Equality of the two physical sizes, with denominators cleared. -/
def Collision {depth : Nat} {marking : Marking depth} (T T' : Nat) (new old : Path marking) : Prop :=
  T * new.numerator * old.denominator = T' * old.numerator * new.denominator

private theorem eliminate_scales {depth : Nat} {marking : Marking depth} {T T' : Nat}
    {newFirst newSecond oldFirst oldSecond : Path marking} (positive : 0 < T')
    (first : Collision T T' newFirst oldFirst) (second : Collision T T' newSecond oldSecond) :
    (oldFirst.numerator * newSecond.numerator) * (newFirst.denominator * oldSecond.denominator) =
      (oldSecond.numerator * newFirst.numerator) * (newSecond.denominator * oldFirst.denominator) := by
  unfold Collision at first second
  apply Nat.eq_of_mul_eq_mul_left positive
  calc
    _ = (T' * oldFirst.numerator * newFirst.denominator) *
          (newSecond.numerator * oldSecond.denominator) := by ac_rfl
    _ = (T * newFirst.numerator * oldFirst.denominator) *
          (newSecond.numerator * oldSecond.denominator) := by rw [← first]
    _ = (T * newSecond.numerator * oldSecond.denominator) *
          (newFirst.numerator * oldFirst.denominator) := by ac_rfl
    _ = (T' * oldSecond.numerator * newSecond.denominator) *
          (newFirst.numerator * oldFirst.denominator) := by rw [second]
    _ = _ := by ac_rfl

private theorem must_match {depth : Nat} {marking : Marking depth}
    (newFirst newSecond oldFirst oldSecond : Path marking) (i : Fin depth)
    (same :
      (oldFirst.numerator * newSecond.numerator) * (newFirst.denominator * oldSecond.denominator) =
        (oldSecond.numerator * newFirst.numerator) * (newSecond.denominator * oldFirst.denominator)) :
    newFirst.tag i = newSecond.tag i ∨ newFirst.tag i = oldFirst.tag i := by
  let tag := newFirst.tag i
  have inFirst : marking.marker tag ∣ newFirst.denominator :=
    (marker_dvd_denominator newFirst tag).mpr rfl
  have inProduct : marking.marker tag ∣
      (oldFirst.numerator * newSecond.numerator) * (newFirst.denominator * oldSecond.denominator) :=
    Nat.dvd_trans inFirst
      ⟨(oldFirst.numerator * newSecond.numerator) * oldSecond.denominator, by ac_rfl⟩
  rw [same] at inProduct
  rcases prime_dvd_mul (marking.prime tag) inProduct with numerators | denominators
  · rcases prime_dvd_mul (marking.prime tag) numerators with oldNumerator | newNumerator
    · exact False.elim (oldSecond.numeratorUnmarked tag oldNumerator)
    · exact False.elim (newFirst.numeratorUnmarked tag newNumerator)
  · rcases prime_dvd_mul (marking.prime tag) denominators with newMarker | oldMarker
    · exact Or.inl ((marker_dvd_denominator newSecond tag).mp newMarker).symm
    · exact Or.inr ((marker_dvd_denominator oldFirst tag).mp oldMarker).symm

/-- Both collisions use the same coarse sizes. At any stage the two new
markers either agree, or each equals its respective old marker. The latter
case fixes their common digit even if the old flags are different. -/
theorem colliding_words_eq {depth : Nat} {marking : Marking depth} {T T' : Nat}
    {newFirst newSecond oldFirst oldSecond : Path marking} (positive : 0 < T')
    (oldWord : oldFirst.word = oldSecond.word)
    (first : Collision T T' newFirst oldFirst) (second : Collision T T' newSecond oldSecond) :
    newFirst.word = newSecond.word := by
  have same := eliminate_scales positive first second
  funext i
  rcases must_match newFirst newSecond oldFirst oldSecond i same with shared | oldOne
  · exact congrArg Tag.digit shared
  · rcases must_match newSecond newFirst oldSecond oldFirst i same.symm with shared | oldTwo
    · exact (congrArg Tag.digit shared).symm
    · exact (congrArg Tag.digit oldOne).trans
        ((congrFun oldWord i).trans (congrArg Tag.digit oldTwo).symm)

def Forbidden {depth : Nat} (marking : Marking depth) (T T' : Nat)
    (oldWord newWord : Fin depth → Bool) : Prop :=
  ∃ new old : Path marking, new.word = newWord ∧ old.word = oldWord ∧ Collision T T' new old

/-- A fixed prior coarse square can exclude at most one candidate word,
even when collisions use different terminal tiles and flags. -/
theorem at_most_one_forbidden_word {depth : Nat} {marking : Marking depth} {T T' : Nat}
    {oldWord first second : Fin depth → Bool} (positive : 0 < T')
    (firstForbidden : Forbidden marking T T' oldWord first)
    (secondForbidden : Forbidden marking T T' oldWord second) : first = second := by
  obtain ⟨newFirst, oldFirst, hn1, ho1, h1⟩ := firstForbidden
  obtain ⟨newSecond, oldSecond, hn2, ho2, h2⟩ := secondForbidden
  exact hn1.symm.trans ((colliding_words_eq positive (ho1.trans ho2.symm) h1 h2).trans hn2)

/-- Within a fixed positive coarse square, equal sizes recover each
selected tag, including its previous-child flag. -/
theorem same_square_same_tags {depth : Nat} {marking : Marking depth} {T : Nat}
    {first second : Path marking} (positive : 0 < T) (same : Collision T T first second) :
    ∀ i, first.tag i = second.tag i := by
  unfold Collision at same
  have productEq : second.numerator * first.denominator = first.numerator * second.denominator := by
    apply Nat.eq_of_mul_eq_mul_left positive
    calc
      _ = T * second.numerator * first.denominator := by ac_rfl
      _ = T * first.numerator * second.denominator := same.symm
      _ = _ := by ac_rfl
  intro i
  let tag := first.tag i
  have inFirst : marking.marker tag ∣ first.denominator :=
    (marker_dvd_denominator first tag).mpr rfl
  have inProduct : marking.marker tag ∣ second.numerator * first.denominator :=
    Nat.dvd_trans inFirst ⟨second.numerator, Nat.mul_comm _ _⟩
  rw [productEq] at inProduct
  rcases prime_dvd_mul (marking.prime tag) inProduct with numerator | denominator
  · exact False.elim (first.numeratorUnmarked tag numerator)
  · exact ((marker_dvd_denominator second tag).mp denominator).symm

#print axioms Path.denominator_positive
#print axioms marker_dvd_denominator
#print axioms marker_occurs_once
#print axioms colliding_words_eq
#print axioms at_most_one_forbidden_word
#print axioms same_square_same_tags

end ScaleFingerprint
