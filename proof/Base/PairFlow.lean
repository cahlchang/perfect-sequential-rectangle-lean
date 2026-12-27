import CubeFlow
import ExchangeFacts

namespace ScalePairFlow

open ScaleCube ScaleExchange

abbrev Point (d : Nat) := Vertex d × Bool
abbrev PairEdge (d : Nat) := Sum (Edge d × Bool × Bool) (Vertex d)
abbrev Matrix := Bool → Bool → Int

def pairSource (d : Nat) : PairEdge d → Point d
  | .inl (e, a, _) => (source d e, a)
  | .inr v => (v, false)

def pairTarget (d : Nat) : PairEdge d → Point d
  | .inl (e, _, b) => (target d e, b)
  | .inr v => (v, true)

/-- The unique crossing edge at each level, with `true` marking an outgoing
incidence and `false` an incoming incidence. -/
def incident : (d : Nat) → Vertex d → List (Edge d × Bool)
  | 0, _ => []
  | d + 1, (side, v) =>
    (.inl v, !side) :: (incident d v).map (fun child => (.inr (side, child.1), child.2))

theorem incident_length (d : Nat) (v : Vertex d) : (incident d v).length = d := by
  induction d with
  | zero => rfl
  | succ d ih =>
    obtain ⟨side, v⟩ := v
    simp [incident, ih]

private theorem source_mem (d : Nat) (e : Edge d) : (e, true) ∈ incident d (source d e) := by
  induction d with
  | zero => nomatch e
  | succ d ih =>
    rcases e with cross | ⟨side, child⟩
    · exact List.mem_cons.mpr (Or.inl rfl)
    · apply List.mem_cons.mpr
      exact Or.inr (List.mem_map.mpr ⟨(child, true), ih child, rfl⟩)

private theorem target_mem (d : Nat) (e : Edge d) : (e, false) ∈ incident d (target d e) := by
  induction d with
  | zero => nomatch e
  | succ d ih =>
    rcases e with cross | ⟨side, child⟩
    · exact List.mem_cons.mpr (Or.inl rfl)
    · apply List.mem_cons.mpr
      exact Or.inr (List.mem_map.mpr ⟨(child, false), ih child, rfl⟩)

private theorem incident_sound (d : Nat) (v : Vertex d) (entry : Edge d × Bool)
    (member : entry ∈ incident d v) :
    (if entry.2 then source d entry.1 else target d entry.1) = v := by
  induction d with
  | zero => simp [incident] at member
  | succ d ih =>
    obtain ⟨side, v⟩ := v
    rcases List.mem_cons.mp member with same | rest
    · subst entry
      cases side <;> rfl
    · obtain ⟨child, inside, rfl⟩ := List.mem_map.mp rest
      have endpoint := ih v child inside
      obtain ⟨e, outgoing⟩ := child
      cases outgoing
      · exact congrArg (fun w : Vertex d => (side, w)) endpoint
      · exact congrArg (fun w : Vertex d => (side, w)) endpoint

private def expandedIncident {d : Nat} (a : Bool) (entry : Edge d × Bool) : List (PairEdge d) :=
  if entry.2 then [.inl (entry.1, a, false), .inl (entry.1, a, true)]
  else [.inl (entry.1, false, a), .inl (entry.1, true, a)]

/-- A list of all incident edges at a paired vertex. One internal edge is
added to the two edges for each incident cube edge. -/
def pairedIncident (d : Nat) (v : Point d) : List (PairEdge d) :=
  .inr v.1 :: (incident d v.1).flatMap (expandedIncident v.2)

theorem pairedIncident_length (d : Nat) (v : Point d) : (pairedIncident d v).length = 2 * d + 1 := by
  have expandedLength (entries : List (Edge d × Bool)) :
      (entries.flatMap (expandedIncident v.2)).length = 2 * entries.length := by
    induction entries with
    | nil => rfl
    | cons entry rest ih =>
      have two : (expandedIncident v.2 entry).length = 2 := by
        obtain ⟨e, direction⟩ := entry
        cases direction <;> rfl
      simp only [List.flatMap_cons, List.length_append, List.length_cons, two, ih]
      omega
  simp only [pairedIncident, List.length_cons, expandedLength, incident_length]

theorem paired_source_mem (d : Nat) (edge : PairEdge d) :
    edge ∈ pairedIncident d (pairSource d edge) := by
  rcases edge with ⟨e, a, b⟩ | v
  · apply List.mem_cons.mpr
    refine Or.inr (List.mem_flatMap.mpr ⟨(e, true), source_mem d e, ?_⟩)
    cases b <;> simp [expandedIncident, pairSource]
  · exact List.mem_cons.mpr (Or.inl rfl)

theorem paired_target_mem (d : Nat) (edge : PairEdge d) :
    edge ∈ pairedIncident d (pairTarget d edge) := by
  rcases edge with ⟨e, a, b⟩ | v
  · apply List.mem_cons.mpr
    refine Or.inr (List.mem_flatMap.mpr ⟨(e, false), target_mem d e, ?_⟩)
    cases a <;> simp [expandedIncident, pairTarget]
  · exact List.mem_cons.mpr (Or.inl rfl)

private theorem injective_map_nodup {α β : Type} (items : List α) (f : α → β)
    (injective : ∀ a b, f a = f b → a = b) (nodup : items.Nodup) : (items.map f).Nodup := by
  induction items with
  | nil => exact List.nodup_nil
  | cons x rest ih =>
    obtain ⟨fresh, noTail⟩ := List.nodup_cons.mp nodup
    refine List.nodup_cons.mpr ⟨?_, ih noTail⟩
    intro member
    obtain ⟨y, inside, equal⟩ := List.mem_map.mp member
    have same := injective y x equal
    exact fresh (same ▸ inside)

private theorem cube_incident_nodup (d : Nat) (v : Vertex d) :
    ((incident d v).map Prod.fst).Nodup := by
  induction d with
  | zero => exact List.nodup_nil
  | succ d ih =>
    obtain ⟨side, v⟩ := v
    let lift := fun e : Edge d => (Sum.inr (side, e) : Edge (d + 1))
    have injective (a b : Edge d) (eq : lift a = lift b) : a = b :=
      congrArg Prod.snd (Sum.inr.inj eq)
    have tailNodup := injective_map_nodup ((incident d v).map Prod.fst) lift injective (ih v)
    simp only [List.map_map, Function.comp_def] at tailNodup
    simp only [incident, List.map_cons, List.map_map, Function.comp_def]
    refine List.nodup_cons.mpr ⟨?_, tailNodup⟩
    intro hit
    obtain ⟨entry, _, equal⟩ := List.mem_map.mp hit
    change Sum.inr (side, entry.1) = Sum.inl v at equal
    cases equal

private def originalEdge {d : Nat} : PairEdge d → Option (Edge d)
  | .inl (e, _, _) => some e
  | .inr _ => none

private theorem expanded_original {d : Nat} {a : Bool} {entry : Edge d × Bool} {e : PairEdge d}
    (mem : e ∈ expandedIncident a entry) : originalEdge e = some entry.1 := by
  obtain ⟨edge, outgoing⟩ := entry
  cases outgoing <;> simp [expandedIncident] at mem <;>
    rcases mem with rfl | rfl <;> rfl

private theorem expanded_nodup {d : Nat} (a : Bool) (entries : List (Edge d × Bool))
    (nodup : (entries.map Prod.fst).Nodup) : (entries.flatMap (expandedIncident a)).Nodup := by
  induction entries with
  | nil => exact List.nodup_nil
  | cons entry rest ih =>
    obtain ⟨fresh, tailNodup⟩ := List.nodup_cons.mp nodup
    rw [List.flatMap_cons, List.nodup_append]
    refine ⟨?_, ih tailNodup, ?_⟩
    · obtain ⟨e, outgoing⟩ := entry
      cases outgoing <;> simp [expandedIncident]
    · intro e here other there equal
      subst other
      obtain ⟨entry', member, inBlock⟩ := List.mem_flatMap.mp there
      have base := Option.some.inj ((expanded_original here).symm.trans (expanded_original inBlock))
      apply fresh
      rw [base]
      exact List.mem_map.mpr ⟨entry', member, rfl⟩

theorem pairedIncident_nodup (d : Nat) (v : Point d) : (pairedIncident d v).Nodup := by
  apply List.nodup_cons.mpr
  refine ⟨?_, expanded_nodup v.2 (incident d v.1) (cube_incident_nodup d v.1)⟩
  intro inside
  obtain ⟨_, _, inBlock⟩ := List.mem_flatMap.mp inside
  have bad := expanded_original inBlock
  change none = some _ at bad
  cases bad

theorem pairedIncident_iff (d : Nat) (point : Point d) (e : PairEdge d) :
    e ∈ pairedIncident d point ↔ pairSource d e = point ∨ pairTarget d e = point := by
  constructor
  · intro member
    obtain ⟨v, a⟩ := point
    rcases List.mem_cons.mp member with first | outside
    · subst e
      cases a
      · exact Or.inl rfl
      · exact Or.inr rfl
    · obtain ⟨entry, atPoint, expanded⟩ := List.mem_flatMap.mp outside
      have endpoint := incident_sound d v entry atPoint
      obtain ⟨base, outgoing⟩ := entry
      cases outgoing
      · change target d base = v at endpoint
        simp [expandedIncident] at expanded
        rcases expanded with rfl | rfl <;> exact Or.inr (by simp [pairTarget, endpoint])
      · change source d base = v at endpoint
        simp [expandedIncident] at expanded
        rcases expanded with rfl | rfl <;> exact Or.inl (by simp [pairSource, endpoint])
  · rintro (atSource | atTarget)
    · rw [← atSource]
      exact paired_source_mem d e
    · rw [← atTarget]
      exact paired_target_mem d e

def rowSum (m : Matrix) (a : Bool) : Int := m a false + m a true
def columnSum (m : Matrix) (b : Bool) : Int := m false b + m true b
def matrixSum (m : Matrix) : Int := rowSum m false + rowSum m true

private def cubeContribution {d : Nat} (f : Flow d) (entry : Edge d × Bool) : Int :=
  if entry.2 then f entry.1 else -f entry.1

private def externalContribution {d : Nat} (f : Edge d → Matrix) (a : Bool) (entry : Edge d × Bool) : Int :=
  if entry.2 then rowSum (f entry.1) a else -columnSum (f entry.1) a

def externalDivergence (d : Nat) (f : Edge d → Matrix) (v : Vertex d) (a : Bool) : Int :=
  ((incident d v).map (externalContribution f a)).sum

/-- Sum outgoing row contributions, incoming column contributions, and the
signed internal transfer from the false member to the true member. -/
def pairDivergence (d : Nat) (f : PairEdge d → Int) (point : Point d) : Int :=
  externalDivergence d (fun e a b => f (.inl (e, a, b))) point.1 point.2 +
    (if point.2 then -f (.inr point.1) else f (.inr point.1))

def pairIncidence (d : Nat) (f : PairEdge d → Int) (point : Point d) (e : PairEdge d) : Int :=
  (if pairSource d e = point then f e else 0) -
    (if pairTarget d e = point then f e else 0)

private theorem cube_edge_distinct (d : Nat) (e : Edge d) : source d e ≠ target d e := by
  induction d with
  | zero => nomatch e
  | succ d ih =>
    rcases e with cross | ⟨side, child⟩
    · intro equal
      exact Bool.false_ne_true (congrArg (fun v : Vertex (d + 1) => v.1) equal)
    · intro equal
      exact ih child (congrArg (fun v : Vertex (d + 1) => v.2) equal)

private theorem expanded_incidence_sum (d : Nat) (f : PairEdge d → Int)
    (v : Vertex d) (a : Bool) (entry : Edge d × Bool) (member : entry ∈ incident d v) :
    ((expandedIncident a entry).map (pairIncidence d f (v, a))).sum =
      externalContribution (fun e b c => f (.inl (e, b, c))) a entry := by
  have endpoint := incident_sound d v entry member
  obtain ⟨e, outgoing⟩ := entry
  have distinct := cube_edge_distinct d e
  cases outgoing
  · change target d e = v at endpoint
    subst v
    simp [expandedIncident, pairIncidence, pairSource, pairTarget, externalContribution,
      columnSum, Prod.mk.injEq, distinct]
    omega
  · change source d e = v at endpoint
    subst v
    simp [expandedIncident, pairIncidence, pairSource, pairTarget, externalContribution,
      rowSum, Prod.mk.injEq, Ne.symm distinct]

private theorem sum_flatMap_of_local {α β : Type} (items : List α) (expand : α → List β)
    (f : β → Int) (g : α → Int) (localSum : ∀ a ∈ items, ((expand a).map f).sum = g a) :
    ((items.flatMap expand).map f).sum = (items.map g).sum := by
  induction items with
  | nil => rfl
  | cons a rest ih =>
    simp only [List.flatMap_cons, List.map_append, List.sum_append, List.map_cons, List.sum_cons,
      localSum a (by simp), ih (fun t ht => localSum t (by simp [ht]))]

/-- The row/column definition agrees with the signed sum of the incident
edges at each paired point. -/
theorem pairDivergence_eq_incident_sum (d : Nat) (f : PairEdge d → Int) (v : Point d) :
    pairDivergence d f v = ((pairedIncident d v).map (pairIncidence d f v)).sum := by
  obtain ⟨v, a⟩ := v
  have external := sum_flatMap_of_local (incident d v) (expandedIncident a) (pairIncidence d f (v, a))
    (externalContribution (fun e b c => f (.inl (e, b, c))) a) (expanded_incidence_sum d f v a)
  have internal : pairIncidence d f (v, a) (.inr v) = if a then -f (.inr v) else f (.inr v) := by
    cases a <;> simp [pairIncidence, pairSource, pairTarget, Prod.mk.injEq]
  simp only [pairedIncident, List.map_cons, List.sum_cons, external, internal, pairDivergence, externalDivergence]
  omega

private theorem cube_incident_sum (d : Nat) (f : Flow d) (v : Vertex d) :
    ((incident d v).map (cubeContribution f)).sum = divergence d f v := by
  induction d with
  | zero => rfl
  | succ d ih =>
    obtain ⟨side, v⟩ := v
    let inside : Flow d := fun e => f (.inr (side, e))
    have child := ih inside v
    change ((incident d v).map (fun e => cubeContribution f (.inr (side, e.1), e.2))).sum =
      divergence d inside v at child
    simp only [incident, List.map_cons, List.map_map, Function.comp_def, List.sum_cons, child]
    cases side <;> simp [inside, cubeContribution, divergence] <;> omega

private theorem sum_map_add {α : Type} (items : List α) (f g : α → Int) :
    (items.map (fun x => f x + g x)).sum = (items.map f).sum + (items.map g).sum := by
  induction items with
  | nil => rfl
  | cons x rest ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    omega

theorem external_aggregate (d : Nat) (f : Edge d → Matrix) (v : Vertex d) :
    externalDivergence d f v false + externalDivergence d f v true =
      divergence d (fun e => matrixSum (f e)) v := by
  unfold externalDivergence
  rw [← sum_map_add, ← cube_incident_sum]
  have pointwise (entry : Edge d × Bool) :
      externalContribution f false entry + externalContribution f true entry =
        cubeContribution (fun e => matrixSum (f e)) entry := by
    obtain ⟨e, outgoing⟩ := entry
    cases outgoing <;> simp [externalContribution, cubeContribution, matrixSum, rowSum, columnSum] <;> omega
  simp only [pointwise]

def cubeUnit (d : Nat) (value : Vertex d → Bool → Int) (e : Edge d) (a b : Bool) : Int :=
  value (source d e) a ^ 2 * value (target d e) b ^ 2

private theorem sum_dvd {α : Type} (items : List α) (f : α → Int) (m : Int)
    (each : ∀ x ∈ items, m ∣ f x) : m ∣ (items.map f).sum := by
  induction items with
  | nil => exact ⟨0, (Int.mul_zero m).symm⟩
  | cons x rest ih =>
    exact Int.dvd_add (each x (by simp)) (ih (fun y hy => each y (by simp [hy])))

private theorem row_dvd (d : Nat) (value : Vertex d → Bool → Int) (f : Edge d → Matrix)
    (units : ∀ e a b, cubeUnit d value e a b ∣ f e a b) (e : Edge d) (a : Bool) :
    value (source d e) a ^ 2 ∣ rowSum (f e) a := by
  have factor (b : Bool) : value (source d e) a ^ 2 ∣ cubeUnit d value e a b :=
    ⟨value (target d e) b ^ 2, rfl⟩
  exact Int.dvd_add (Int.dvd_trans (factor false) (units e a false))
    (Int.dvd_trans (factor true) (units e a true))

private theorem column_dvd (d : Nat) (value : Vertex d → Bool → Int) (f : Edge d → Matrix)
    (units : ∀ e a b, cubeUnit d value e a b ∣ f e a b) (e : Edge d) (b : Bool) :
    value (target d e) b ^ 2 ∣ columnSum (f e) b := by
  have factor (a : Bool) : value (target d e) b ^ 2 ∣ cubeUnit d value e a b :=
    ⟨value (source d e) a ^ 2, Int.mul_comm _ _⟩
  exact Int.dvd_add (Int.dvd_trans (factor false) (units e false b))
    (Int.dvd_trans (factor true) (units e true b))

theorem external_dvd (d : Nat) (value : Vertex d → Bool → Int) (f : Edge d → Matrix)
    (units : ∀ e a b, cubeUnit d value e a b ∣ f e a b) (v : Vertex d) (a : Bool) :
    value v a ^ 2 ∣ externalDivergence d f v a := by
  apply sum_dvd
  intro entry membership
  have endpoint := incident_sound d v entry membership
  obtain ⟨e, outgoing⟩ := entry
  cases outgoing
  · change target d e = v at endpoint
    subst v
    change value (target d e) a ^ 2 ∣ -columnSum (f e) a
    obtain ⟨k, eq⟩ := column_dvd d value f units e a
    exact ⟨-k, by rw [Int.mul_neg, ← eq]⟩
  · change source d e = v at endpoint
    subst v
    exact row_dvd d value f units e a

private theorem sum_abs_bound {α : Type} (items : List α) (f : α → Int) (L : Nat)
    (each : ∀ x ∈ items, (f x).natAbs ≤ L) :
    (items.map f).sum.natAbs ≤ items.length * L := by
  induction items with
  | nil => simp
  | cons x rest ih =>
    calc
      _ ≤ (f x).natAbs + (rest.map f).sum.natAbs := Int.natAbs_add_le _ _
      _ ≤ L + rest.length * L := Nat.add_le_add (each x (by simp))
        (ih (fun y hy => each y (by simp [hy])))
      _ = _ := by rw [List.length_cons, Nat.succ_mul, Nat.add_comm]

theorem external_abs_bound (d : Nat) (f : Edge d → Matrix) (L : Nat)
    (bound : ∀ e a b, (f e a b).natAbs ≤ L) (v : Vertex d) (a : Bool) :
    (externalDivergence d f v a).natAbs ≤ d * (2 * L) := by
  have total :
      (externalDivergence d f v a).natAbs ≤ (incident d v).length * (2 * L) := by
    apply sum_abs_bound
    intro entry _
    obtain ⟨e, outgoing⟩ := entry
    cases outgoing
    · change (-columnSum (f e) a).natAbs ≤ 2 * L
      rw [Int.natAbs_neg]
      exact Nat.le_trans (Int.natAbs_add_le _ _) (by
        have h0 := bound e false a
        have h1 := bound e true a
        omega)
    · change (rowSum (f e) a).natAbs ≤ 2 * L
      exact Nat.le_trans (Int.natAbs_add_le _ _) (by
        have h0 := bound e a false
        have h1 := bound e a true
        omega)
  simpa only [incident_length] using total

private theorem signed_bounds {x : Int} {U : Nat} (b : x.natAbs ≤ U) :
    -(U : Int) ≤ x ∧ x ≤ (U : Int) := by
  by_cases nonnegative : 0 ≤ x
  · have eq := Int.natAbs_of_nonneg nonnegative
    omega
  · have eq := Int.natAbs_of_nonneg (show 0 ≤ -x by omega)
    rw [Int.natAbs_neg] at eq
    omega

private theorem abs_bound_of_signed {x : Int} (U : Nat) (lo : -(U : Int) ≤ x) (hi : x ≤ (U : Int)) :
    x.natAbs ≤ U := by
  by_cases nonnegative : 0 ≤ x
  · have eq := Int.natAbs_of_nonneg nonnegative
    omega
  · have eq := Int.natAbs_of_nonneg (show 0 ≤ -x by omega)
    rw [Int.natAbs_neg] at eq
    omega

private theorem cubeDemand_range (d : Nat) (demand : Vertex d → Bool → Int) (U : Nat)
    (bound : ∀ v a, (demand v a).natAbs ≤ U) :
    RangeAtMost d (fun v => demand v false + demand v true) (4 * (U : Int)) := by
  intro v w
  have v0 := (signed_bounds (bound v false)).2
  have v1 := (signed_bounds (bound v true)).2
  have w0 := (signed_bounds (bound w false)).1
  have w1 := (signed_bounds (bound w true)).1
  change demand v false + demand v true - (demand w false + demand w true) ≤ 4 * (U : Int)
  omega

/-- At most two expanded edges per incident cube edge and one internal edge
can meet a paired point. -/
theorem paired_degree_bound (d : Nat) (v : Point d) :
    ∃ edges : List (PairEdge d), edges.length = 2 * d + 1 ∧
      ∀ e, pairSource d e = v ∨ pairTarget d e = v → e ∈ edges := by
  refine ⟨pairedIncident d v, pairedIncident_length d v, ?_⟩
  rintro e (atSource | atTarget)
  · rw [← atSource]
    exact paired_source_mem d e
  · rw [← atTarget]
    exact paired_target_mem d e

theorem cube_degree_bound (d : Nat) (v : Vertex d) :
    ∃ edges : List (Edge d), edges.length = d ∧
      ∀ e, source d e = v ∨ target d e = v → e ∈ edges := by
  refine ⟨(incident d v).map Prod.fst, by simp [incident_length], ?_⟩
  rintro e (atSource | atTarget)
  · rw [← atSource]
    exact List.mem_map.mpr ⟨(e, true), source_mem d e, rfl⟩
  · rw [← atTarget]
    exact List.mem_map.mpr ⟨(e, false), target_mem d e, rfl⟩

/-- Balance pairs with a cube flow, refine each cube edge into four square
product multiples, and clear the two opposite residuals on the internal edge. -/
theorem exists_paired_flow (d : Nat) (value demand : Vertex d → Bool → Int) (B U : Nat)
    (pairBezout : ∀ v, BezoutPair (value v false) (value v true))
    (valuePos : ∀ v a, 0 < value v a)
    (valueBound : ∀ v a, (value v a).natAbs ≤ B)
    (demandUnit : ∀ v a, value v a ^ 2 ∣ demand v a)
    (demandBound : ∀ v a, (demand v a).natAbs ≤ U)
    (sumZero : vertexSum d (fun v => demand v false + demand v true) = 0) :
    ∃ flow : PairEdge d → Int,
      (∀ v : Point d, pairDivergence d flow v = demand v.1 v.2) ∧
      (∀ e, value (pairSource d e).1 (pairSource d e).2 ^ 2 *
        value (pairTarget d e).1 (pairTarget d e).2 ^ 2 ∣ flow e) ∧
      (∀ e, (flow e).natAbs ≤ (2 * d + 1) * (4 * U + d + B ^ 12) + U) := by
  let L := 4 * U + d + B ^ 12
  obtain ⟨coarse, coarseDivergence, coarseBound⟩ := exists_integer_cube_flow d
    (fun v => demand v false + demand v true) (4 * (U : Int)) sumZero (cubeDemand_range d demand U demandBound)
  have coarseAbs (e : Edge d) : (coarse e).natAbs ≤ 4 * U + d := by
    obtain ⟨lower, upper⟩ := coarseBound e
    exact abs_bound_of_signed (4 * U + d) (by omega) (by omega)
  have split (e : Edge d) : ∃ mat : Matrix, matrixSum mat = coarse e ∧
      (∀ a b, cubeUnit d value e a b ∣ mat a b) ∧ (∀ a b, (mat a b).natAbs ≤ L) := by
    let s := source d e
    let t := target d e
    obtain ⟨x00, x01, x10, x11, total, u00, u01, u10, u11, b00, _, b01, b10, b11⟩ :=
      splitFourSquareMultiples_bounded (pairBezout s) (pairBezout t) (coarse e) B
        ⟨valuePos s false, valuePos s true, valuePos t false, valuePos t true⟩
        ⟨valueBound s false, valueBound s true, valueBound t false, valueBound t true⟩
    let mat : Matrix := fun a b =>
      match a, b with
      | false, false => x00
      | false, true => x01
      | true, false => x10
      | true, true => x11
    refine ⟨mat, ?_, ?_, ?_⟩
    · simp only [matrixSum, rowSum, mat]
      omega
    · intro a b
      cases a <;> cases b <;> assumption
    · have b := coarseAbs e
      intro a b
      cases a <;> cases b <;> dsimp only [mat, L] <;> omega
  let refined (e : Edge d) : Matrix := Classical.choose (split e)
  have facts (e : Edge d) := Classical.choose_spec (split e)
  have totals : (fun e => matrixSum (refined e)) = coarse := funext (fun e => (facts e).1)
  have units : ∀ e a b, cubeUnit d value e a b ∣ refined e a b := fun e => (facts e).2.1
  have bounds : ∀ e a b, (refined e a b).natAbs ≤ L := fun e => (facts e).2.2
  have externalTotal (v : Vertex d) :
      externalDivergence d refined v false + externalDivergence d refined v true =
        demand v false + demand v true := by
    rw [external_aggregate, totals]
    exact coarseDivergence v
  let residual (v : Vertex d) (a : Bool) := demand v a - externalDivergence d refined v a
  have opposing (v : Vertex d) : residual v false + residual v true = 0 := by
    have exactSum := externalTotal v
    dsimp only [residual]
    omega
  have residualUnit (v : Vertex d) (a : Bool) : value v a ^ 2 ∣ residual v a :=
    Int.dvd_sub (demandUnit v a) (external_dvd d value refined units v a)
  have internalUnit (v : Vertex d) : value v false ^ 2 * value v true ^ 2 ∣ residual v false :=
    (opposingResiduals_squareProduct_dvd (squareBezout (pairBezout v))
      (residualUnit v false) (residualUnit v true) (opposing v)).1
  let flow : PairEdge d → Int := fun edge =>
    match edge with
    | .inl (e, a, b) => refined e a b
    | .inr v => residual v false
  have expandedBound : L ≤ (2 * d + 1) * L + U := by
    calc
      L = 1 * L := (Nat.one_mul L).symm
      _ ≤ (2 * d + 1) * L := Nat.mul_le_mul_right _ (by omega)
      _ ≤ _ := by omega
  refine ⟨flow, ?_, ?_, ?_⟩
  · rintro ⟨v, a⟩
    cases a
    · change externalDivergence d refined v false + residual v false = demand v false
      dsimp only [residual]
      omega
    · change externalDivergence d refined v true + -residual v false = demand v true
      have sum := opposing v
      dsimp only [residual] at sum ⊢
      omega
  · rintro (⟨e, a, b⟩ | v)
    · exact units e a b
    · exact internalUnit v
  · rintro (⟨e, a, b⟩ | v)
    · exact Nat.le_trans (bounds e a b) expandedBound
    · change (residual v false).natAbs ≤ (2 * d + 1) * L + U
      calc
        _ ≤ (demand v false).natAbs + (externalDivergence d refined v false).natAbs :=
          Int.natAbs_sub_le _ _
        _ ≤ U + d * (2 * L) :=
          Nat.add_le_add (demandBound v false) (external_abs_bound d refined L bounds v false)
        _ = (2 * d) * L + U := by ac_rfl
        _ ≤ _ := Nat.add_le_add_right (Nat.mul_le_mul_right _ (by omega)) _

#print axioms incident_length
#print axioms pairedIncident_length
#print axioms paired_source_mem
#print axioms paired_target_mem
#print axioms pairedIncident_nodup
#print axioms pairedIncident_iff
#print axioms pairDivergence_eq_incident_sum
#print axioms external_aggregate
#print axioms external_dvd
#print axioms external_abs_bound
#print axioms paired_degree_bound
#print axioms cube_degree_bound
#print axioms exists_paired_flow

end ScalePairFlow
