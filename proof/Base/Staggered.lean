import Std

namespace ScaleStaggered

def reflect (k i : Nat) : Nat := k - 1 - i

def evenFormula (k a c : Nat) : Nat := reflect k a * k + c
def oddFormula (k a c : Nat) : Nat := reflect k c * k + reflect k a

def rankValue (k a c : Nat) : Nat :=
  if (a + c) % 2 = 0 then evenFormula k a c else oddFormula k a c

private theorem reflect_lt {k i : Nat} (hi : i < k) : reflect k i < k := by unfold reflect; omega

private theorem reflect_reflect {k i : Nat} (hi : i < k) : reflect k (reflect k i) = i := by unfold reflect; omega

private theorem packed_lt {k i j : Nat} (hi : i < k) (hj : j < k) : i * k + j < k * k := by
  calc
    _ < i * k + k := Nat.add_lt_add_left hj _
    _ = (i + 1) * k := by rw [Nat.add_mul, Nat.one_mul]
    _ ≤ k * k := Nat.mul_le_mul_right _ (by omega)

theorem rankValue_lt {k a c : Nat} (ha : a < k) (hc : c < k) : rankValue k a c < k * k := by
  unfold rankValue
  split
  · exact packed_lt (reflect_lt ha) hc
  · exact packed_lt (reflect_lt hc) (reflect_lt ha)

private theorem packed_parity {k : Nat} (odd : k % 2 = 1) (i j : Nat) :
    (i * k + j) % 2 = (i + j) % 2 := by
  rw [Nat.add_mod (i * k) j 2, Nat.mul_mod i k 2, odd, Nat.mul_one, Nat.mod_mod, ← Nat.add_mod]

private theorem even_parity {k a c : Nat} (odd : k % 2 = 1) (ha : a < k) :
    evenFormula k a c % 2 = (a + c) % 2 := by
  rw [evenFormula, packed_parity odd]
  unfold reflect
  omega

private theorem odd_parity {k a c : Nat} (odd : k % 2 = 1) (ha : a < k) (hc : c < k) :
    oddFormula k a c % 2 = (a + c) % 2 := by
  rw [oddFormula, packed_parity odd]
  unfold reflect
  omega

theorem rank_parity {k a c : Nat} (odd : k % 2 = 1) (ha : a < k) (hc : c < k) :
    rankValue k a c % 2 = (a + c) % 2 := by
  unfold rankValue
  split
  · exact even_parity odd ha
  · exact odd_parity odd ha hc

private theorem packed_injective {k i j u v : Nat} (hj : j < k) (hv : v < k)
    (same : i * k + j = u * k + v) : i = u ∧ j = v := by
  have remainder := congrArg (· % k) same
  rw [Nat.mul_add_mod_self_right, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hj, Nat.mod_eq_of_lt hv] at remainder
  have product : i * k = u * k := by
    rw [remainder] at same
    exact Nat.add_right_cancel same
  exact ⟨Nat.eq_of_mul_eq_mul_right (by omega) product, remainder⟩

private theorem rank_injective {k a c b e : Nat} (odd : k % 2 = 1)
    (ha : a < k) (hc : c < k) (hb : b < k) (he : e < k)
    (same : rankValue k a c = rankValue k b e) : a = b ∧ c = e := by
  have parity : (a + c) % 2 = (b + e) % 2 :=
    (rank_parity odd ha hc).symm.trans ((congrArg (· % 2) same).trans (rank_parity odd hb he))
  by_cases first : (a + c) % 2 = 0
  · have second : (b + e) % 2 = 0 := parity.symm.trans first
    simp only [rankValue, first, second, ite_true, evenFormula] at same
    obtain ⟨columns, rows⟩ := packed_injective hc he same
    unfold reflect at columns
    exact ⟨by omega, rows⟩
  · have second : (b + e) % 2 ≠ 0 := fun eq => first (parity.trans eq)
    simp only [rankValue, first, second, ite_false, oddFormula] at same
    obtain ⟨rows, columns⟩ := packed_injective (reflect_lt ha) (reflect_lt hb) same
    unfold reflect at rows columns
    exact ⟨by omega, by omega⟩

private theorem rank_surjective {k n : Nat} (odd : k % 2 = 1) (bound : n < k * k) :
    ∃ a c, a < k ∧ c < k ∧ rankValue k a c = n := by
  have positive : 0 < k := by omega
  let i := n / k
  let j := n % k
  have hi : i < k := (Nat.div_lt_iff_lt_mul positive).mpr bound
  have hj : j < k := Nat.mod_lt _ positive
  have packed : i * k + j = n := by simpa [i, j, Nat.mul_comm] using Nat.div_add_mod n k
  by_cases even : n % 2 = 0
  · have formula : evenFormula k (reflect k i) j = n := by
      rw [evenFormula, reflect_reflect hi, packed]
    have parity : (reflect k i + j) % 2 = 0 := by
      rw [← even_parity odd (reflect_lt hi), formula, even]
    exact ⟨reflect k i, j, reflect_lt hi, hj, by simpa only [rankValue, parity, ite_true] using formula⟩
  · have formula : oddFormula k (reflect k j) (reflect k i) = n := by
      rw [oddFormula, reflect_reflect hi, reflect_reflect hj, packed]
    have parity : (reflect k j + reflect k i) % 2 ≠ 0 := by
      rw [← odd_parity odd (reflect_lt hj) (reflect_lt hi), formula]
      exact even
    exact ⟨reflect k j, reflect k i, reflect_lt hj, reflect_lt hi,
      by simpa only [rankValue, parity, ite_false] using formula⟩

def rank (k : Nat) (point : Fin k × Fin k) : Fin (k * k) :=
  ⟨rankValue k point.1.val point.2.val, rankValue_lt point.1.isLt point.2.isLt⟩

/-- The two formulas partition their outputs by parity and use every rank once. -/
theorem rank_bijective (k : Nat) (odd : k % 2 = 1) :
    (∀ x y, rank k x = rank k y → x = y) ∧ (∀ n, ∃ point, rank k point = n) := by
  constructor
  · intro x y same
    obtain ⟨column, row⟩ := rank_injective odd x.1.isLt x.2.isLt y.1.isLt y.2.isLt (congrArg Fin.val same)
    exact Prod.ext (Fin.ext column) (Fin.ext row)
  · intro n
    obtain ⟨a, c, ha, hc, value⟩ := rank_surjective odd n.isLt
    exact ⟨(⟨a, ha⟩, ⟨c, hc⟩), Fin.ext value⟩

private theorem reflect_succ {k a : Nat} (inside : a + 1 < k) : reflect k a = reflect k (a + 1) + 1 := by
  unfold reflect
  omega

theorem rank_rows_equal {k a c : Nat} (ha : a + 1 < k) (hc : c + 1 < k) (odd : (a + c) % 2 = 1) :
    rankValue k a c + rankValue k (a + 1) c = rankValue k a (c + 1) + rankValue k (a + 1) (c + 1) := by
  have p00 : (a + c) % 2 ≠ 0 := by omega
  have p10 : (a + 1 + c) % 2 = 0 := by omega
  have p01 : (a + (c + 1)) % 2 = 0 := by omega
  have p11 : (a + 1 + (c + 1)) % 2 ≠ 0 := by omega
  simp only [rankValue, p00, p10, p01, p11, ite_true, ite_false, evenFormula, oddFormula,
    reflect_succ ha, reflect_succ hc, Nat.add_mul, Nat.one_mul]
  omega

theorem rank_columns_equal {k a c : Nat} (ha : a + 1 < k) (hc : c + 1 < k) (even : (a + c) % 2 = 0) :
    rankValue k a c + rankValue k a (c + 1) = rankValue k (a + 1) c + rankValue k (a + 1) (c + 1) := by
  have p10 : (a + 1 + c) % 2 ≠ 0 := by omega
  have p01 : (a + (c + 1)) % 2 ≠ 0 := by omega
  have p11 : (a + 1 + (c + 1)) % 2 = 0 := by omega
  simp only [rankValue, even, p10, p01, p11, ite_true, ite_false, evenFormula, oddFormula,
    reflect_succ ha, reflect_succ hc, Nat.add_mul, Nat.one_mul]
  omega

def side (k first step a c : Nat) : Int := (first : Int) + (step : Int) * (rankValue k a c : Int)

theorem side_rows_equal {k a c : Nat} (first step : Nat) (ha : a + 1 < k) (hc : c + 1 < k)
    (odd : (a + c) % 2 = 1) :
    side k first step a c + side k first step (a + 1) c =
      side k first step a (c + 1) + side k first step (a + 1) (c + 1) := by
  have scaled := congrArg (fun n : Nat => (step : Int) * (n : Int)) (rank_rows_equal ha hc odd)
  simp only [Int.natCast_add, Int.mul_add] at scaled
  unfold side
  omega

theorem side_columns_equal {k a c : Nat} (first step : Nat) (ha : a + 1 < k) (hc : c + 1 < k)
    (even : (a + c) % 2 = 0) :
    side k first step a c + side k first step a (c + 1) =
      side k first step (a + 1) c + side k first step (a + 1) (c + 1) := by
  have scaled := congrArg (fun n : Nat => (step : Int) * (n : Int)) (rank_columns_equal ha hc even)
  simp only [Int.natCast_add, Int.mul_add] at scaled
  unfold side
  omega

def rowCut (k first step : Nat) (start : Nat → Int) (c : Nat) : Nat → Int
  | 0 => start c
  | a + 1 => rowCut k first step start c a + side k first step a c

def columnCut (k first step : Nat) (start : Nat → Int) (a : Nat) : Nat → Int
  | 0 => start a
  | c + 1 => columnCut k first step start a c + side k first step a c

theorem row_alignment_next {k a c : Nat} (first step : Nat) (start : Nat → Int)
    (ha : a + 1 < k) (hc : c + 1 < k) (odd : (a + c) % 2 = 1)
    (aligned : rowCut k first step start c a = rowCut k first step start (c + 1) a) :
    rowCut k first step start c (a + 2) = rowCut k first step start (c + 1) (a + 2) := by
  have rowSum := side_rows_equal first step ha hc odd
  simp only [rowCut]
  omega

theorem column_alignment_next {k a c : Nat} (first step : Nat) (start : Nat → Int)
    (ha : a + 1 < k) (hc : c + 1 < k) (even : (a + c) % 2 = 0)
    (aligned : columnCut k first step start a c = columnCut k first step start (a + 1) c) :
    columnCut k first step start a (c + 2) = columnCut k first step start (a + 1) (c + 2) := by
  have columnSum := side_columns_equal first step ha hc even
  simp only [columnCut]
  omega

/-- Alignment propagates to every second cut, including the last wall cut. -/
theorem row_alignment {k a c : Nat} (first step : Nat) (start : Nat → Int) (j : Nat)
    (span : a + 2 * j ≤ k) (hc : c + 1 < k) (odd : (a + c) % 2 = 1)
    (aligned : rowCut k first step start c a = rowCut k first step start (c + 1) a) :
    rowCut k first step start c (a + 2 * j) = rowCut k first step start (c + 1) (a + 2 * j) := by
  induction j with
  | zero => simpa using aligned
  | succ j ih =>
    have next := row_alignment_next first step start (a := a + 2 * j) (by omega) hc (by omega) (ih (by omega))
    rwa [show a + 2 * (j + 1) = (a + 2 * j) + 2 by omega]

theorem column_alignment {k a c : Nat} (first step : Nat) (start : Nat → Int) (j : Nat)
    (ha : a + 1 < k) (span : c + 2 * j ≤ k) (even : (a + c) % 2 = 0)
    (aligned : columnCut k first step start a c = columnCut k first step start (a + 1) c) :
    columnCut k first step start a (c + 2 * j) = columnCut k first step start (a + 1) (c + 2 * j) := by
  induction j with
  | zero => simpa using aligned
  | succ j ih =>
    have next := column_alignment_next first step start (c := c + 2 * j) ha (by omega) (by omega) (ih (by omega))
    rwa [show c + 2 * (j + 1) = (c + 2 * j) + 2 by omega]

def rowStart (k first step : Nat) (origin : Int) : Nat → Int
  | 0 => origin
  | c + 1 => rowStart k first step origin c +
      (if c % 2 = 1 then 0 else side k first step 0 c - side k first step 0 (c + 1))

def columnStart (k first step : Nat) (origin : Int) : Nat → Int
  | 0 => origin
  | a + 1 => columnStart k first step origin a +
      (if a % 2 = 0 then 0 else side k first step a 0 - side k first step (a + 1) 0)

private theorem row_seed (k first step c : Nat) (origin : Int) :
    let seed := if c % 2 = 1 then 0 else 1
    rowCut k first step (rowStart k first step origin) c seed =
      rowCut k first step (rowStart k first step origin) (c + 1) seed := by
  by_cases h : c % 2 = 1
  · simp [h, rowCut, rowStart]
  · simp only [h, ite_false, rowCut, rowStart]
    omega

private theorem column_seed (k first step a : Nat) (origin : Int) :
    let seed := if a % 2 = 0 then 0 else 1
    columnCut k first step (columnStart k first step origin) a seed =
      columnCut k first step (columnStart k first step origin) (a + 1) seed := by
  by_cases h : a % 2 = 0
  · simp [h, columnCut, columnStart]
  · simp only [h, ite_false, columnCut, columnStart]
    omega

theorem row_aligned_at_parity {k a c : Nat} (first step : Nat) (origin : Int)
    (ha : a ≤ k) (hc : c + 1 < k) (odd : (a + c) % 2 = 1) :
    rowCut k first step (rowStart k first step origin) c a =
      rowCut k first step (rowStart k first step origin) (c + 1) a := by
  let seed := if c % 2 = 1 then 0 else 1
  have same : seed + 2 * (a / 2) = a := by dsimp only [seed]; split <;> omega
  have seedOdd : (seed + c) % 2 = 1 := by dsimp only [seed]; split <;> omega
  have aligned := row_alignment first step (rowStart k first step origin) (a / 2)
    (by rw [same]; exact ha) hc seedOdd (row_seed k first step c origin)
  rwa [same] at aligned

theorem column_aligned_at_parity {k a c : Nat} (first step : Nat) (origin : Int)
    (ha : a + 1 < k) (hc : c ≤ k) (even : (a + c) % 2 = 0) :
    columnCut k first step (columnStart k first step origin) a c =
      columnCut k first step (columnStart k first step origin) (a + 1) c := by
  let seed := if a % 2 = 0 then 0 else 1
  have same : seed + 2 * (c / 2) = c := by dsimp only [seed]; split <;> omega
  have seedEven : (a + seed) % 2 = 0 := by dsimp only [seed]; split <;> omega
  have aligned := column_alignment first step (columnStart k first step origin) (c / 2)
    ha (by rw [same]; exact hc) seedEven (column_seed k first step a origin)
  rwa [same] at aligned

/-- At each internal joint at least one of the two cut coordinates agrees. -/
theorem joint_aligned {k a c : Nat} (first step : Nat) (xOrigin yOrigin : Int)
    (ha : a + 1 < k) (hc : c + 1 < k) :
    rowCut k first step (rowStart k first step xOrigin) c (a + 1) =
      rowCut k first step (rowStart k first step xOrigin) (c + 1) (a + 1) ∨
    columnCut k first step (columnStart k first step yOrigin) a (c + 1) =
      columnCut k first step (columnStart k first step yOrigin) (a + 1) (c + 1) := by
  by_cases parity : (a + c) % 2 = 0
  · exact Or.inl (row_aligned_at_parity first step xOrigin (by omega) hc (by omega))
  · exact Or.inr (column_aligned_at_parity first step yOrigin ha (by omega) (by omega))

#print axioms rankValue_lt
#print axioms rank_parity
#print axioms rank_bijective
#print axioms rank_rows_equal
#print axioms rank_columns_equal
#print axioms side_rows_equal
#print axioms side_columns_equal
#print axioms row_alignment_next
#print axioms column_alignment_next
#print axioms row_alignment
#print axioms column_alignment
#print axioms row_aligned_at_parity
#print axioms column_aligned_at_parity
#print axioms joint_aligned

end ScaleStaggered
