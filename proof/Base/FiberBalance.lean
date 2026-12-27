import EdgeLift

namespace ScaleFiberBalance

open ScaleCube ScaleExchange ScalePairFlow

abbrev FiberField (d : Nat) := Vertex d → Bool → Int

/-- Each previous incident edge supplies its signed old contribution and its
signed contribution at every new point. -/
structure SignedContribution (d : Nat) where
  old : Int
  atPoint : FiberField d

def whole (d : Nat) (f : FiberField d) : Int :=
  vertexSum d (fun v => f v false + f v true)

def collected {d : Nat} (edges : List (SignedContribution d)) (v : Vertex d) (a : Bool) : Int :=
  (edges.map (fun edge => edge.atPoint v a)).sum

def residual {d : Nat} (demand : FiberField d) (edges : List (SignedContribution d))
    (v : Vertex d) (a : Bool) : Int :=
  demand v a - collected edges v a

private theorem vertexSum_add (d : Nat) (f g : Vertex d → Int) :
    vertexSum d (fun v => f v + g v) = vertexSum d f + vertexSum d g := by
  induction d with
  | zero => rfl
  | succ d ih => simp only [vertexSum, ih]; omega

private theorem vertexSum_scale (d : Nat) (p : Int) (f : Vertex d → Int) :
    vertexSum d (fun v => p * f v) = p * vertexSum d f := by
  induction d with
  | zero => rfl
  | succ d ih => simp only [vertexSum, ih, Int.mul_add]

private theorem whole_add (d : Nat) (f g : FiberField d) :
    whole d (fun v a => f v a + g v a) = whole d f + whole d g := by
  unfold whole
  rw [← vertexSum_add]
  congr 1
  funext v
  dsimp only
  omega

private theorem whole_scale (d : Nat) (p : Int) (f : FiberField d) :
    whole d (fun v a => p * f v a) = p * whole d f := by
  simp only [whole, ← Int.mul_add, vertexSum_scale]

private theorem whole_zero (d : Nat) : whole d (fun _ _ => 0) = 0 := by
  have eq := whole_scale d 0 (fun _ _ => 0)
  simpa using eq

private theorem collected_total {d : Nat} (edges : List (SignedContribution d))
    (each : ∀ e ∈ edges, whole d e.atPoint = e.old) :
    whole d (collected edges) = (edges.map SignedContribution.old).sum := by
  induction edges with
  | nil => exact whole_zero d
  | cons e rest ih =>
    change whole d (fun v a => e.atPoint v a + collected rest v a) = e.old + _
    rw [whole_add, each e (by simp), ih (fun f hf => each f (by simp [hf]))]
    rfl

private theorem collected_unit {d : Nat} (edges : List (SignedContribution d)) (v : Vertex d)
    (a : Bool) (u : Int) (each : ∀ e ∈ edges, u ∣ e.atPoint v a) :
    u ∣ collected edges v a := by
  induction edges with
  | nil => exact ⟨0, (Int.mul_zero u).symm⟩
  | cons e rest ih =>
    exact Int.dvd_add (each e (by simp)) (ih (fun f hf => each f (by simp [hf])))

private theorem collected_bound {d : Nat} (edges : List (SignedContribution d)) (v : Vertex d)
    (a : Bool) (M : Nat) (each : ∀ e ∈ edges, (e.atPoint v a).natAbs ≤ M) :
    (collected edges v a).natAbs ≤ edges.length * M := by
  induction edges with
  | nil => simp [collected]
  | cons e rest ih =>
    change (e.atPoint v a + collected rest v a).natAbs ≤ (rest.length + 1) * M
    rw [Nat.add_mul, Nat.one_mul]
    exact Nat.le_trans (Int.natAbs_add_le ..)
      (by have first := each e (by simp); have tail := ih (fun f hf => each f (by simp [hf])); omega)

/-- Summing the residual requires only signed conservation at each old
incidence. Pointwise divisibility and the triangle inequality give its bounds. -/
theorem residual_facts (d p A D L : Nat) (value demand : FiberField d)
    (edges : List (SignedContribution d)) (count : edges.length ≤ D)
    (demandUnit : ∀ v a, ((p : Int) * value v a) ^ 2 ∣ demand v a)
    (demandBound : ∀ v a, (demand v a).natAbs ≤ A)
    (edgeTotal : ∀ e ∈ edges, whole d e.atPoint = e.old)
    (edgeUnit : ∀ e ∈ edges, ∀ v a, ((p : Int) * value v a) ^ 2 ∣ e.atPoint v a)
    (edgeBound : ∀ e ∈ edges, ∀ v a, (e.atPoint v a).natAbs ≤ 2 * L)
    (oldBalance : (edges.map SignedContribution.old).sum = whole d demand) :
    whole d (residual demand edges) = 0 ∧
    (∀ v a, ((p : Int) * value v a) ^ 2 ∣ residual demand edges v a) ∧
    (∀ v a, (residual demand edges v a).natAbs ≤ A + 2 * D * L) := by
  have collectedTotal := (collected_total edges edgeTotal).trans oldBalance
  have decomposed : whole d (residual demand edges) + whole d (collected edges) = whole d demand := by
    rw [← whole_add]
    have eq : (fun v a => residual demand edges v a + collected edges v a) = demand := by
      funext v a
      simp [residual]
    rw [eq]
  refine ⟨by omega, ?_, ?_⟩
  · intro v a
    exact Int.dvd_sub (demandUnit v a) (collected_unit edges v a _ (fun e he => edgeUnit e he v a))
  · intro v a
    have incoming := collected_bound edges v a (2 * L) (fun e he => edgeBound e he v a)
    have triangle := Int.natAbs_add_le (demand v a) (-collected edges v a)
    rw [← Int.sub_eq_add_neg, Int.natAbs_neg] at triangle
    calc
      _ ≤ (demand v a).natAbs + (collected edges v a).natAbs := triangle
      _ ≤ A + edges.length * (2 * L) := Nat.add_le_add (demandBound v a) incoming
      _ ≤ A + D * (2 * L) := Nat.add_le_add_left (Nat.mul_le_mul_right (2 * L) count) A
      _ = A + 2 * D * L := by rw [show D * (2 * L) = 2 * D * L by ac_rfl]

/-- Divide the residual by the positive old square. The quotients still
have the new point's square as a divisor, and their sum is zero. -/
theorem normalize (d p M : Nat) (pPos : 0 < p) (value rest : FiberField d)
    (total : whole d rest = 0)
    (units : ∀ v a, ((p : Int) * value v a) ^ 2 ∣ rest v a)
    (bounds : ∀ v a, (rest v a).natAbs ≤ M) :
    ∃ normalized : FiberField d,
      (∀ v a, ((p ^ 2 : Nat) : Int) * normalized v a = rest v a) ∧
      (∀ v a, value v a ^ 2 ∣ normalized v a) ∧
      (∀ v a, (normalized v a).natAbs ≤ M / p ^ 2) ∧
      whole d normalized = 0 := by
  let normalized (v : Vertex d) (a : Bool) := value v a ^ 2 * Classical.choose (units v a)
  have magnitude (v : Vertex d) (a : Bool) : ((p ^ 2 : Nat) : Int) * normalized v a = rest v a := by
    calc
      _ = ((p : Int) * value v a) ^ 2 * Classical.choose (units v a) := by
        simp only [normalized, Int.natCast_pow, Int.mul_pow, Int.mul_assoc]
      _ = rest v a := (Classical.choose_spec (units v a)).symm
  refine ⟨normalized, magnitude, fun v a => ⟨_, rfl⟩, ?_, ?_⟩
  · intro v a
    apply (Nat.le_div_iff_mul_le (Nat.pow_pos pPos)).mpr
    calc
      _ = (rest v a).natAbs := by
        simpa [Int.natAbs_mul, Nat.mul_comm] using congrArg Int.natAbs (magnitude v a)
      _ ≤ M := bounds v a
  · have eq : (fun v a => ((p ^ 2 : Nat) : Int) * normalized v a) = rest := by
      funext v a; exact magnitude v a
    have scaled := whole_scale d ((p ^ 2 : Nat) : Int) normalized
    rw [eq, total] at scaled
    apply Int.eq_of_mul_eq_mul_left (Int.ofNat_ne_zero.mpr (Nat.ne_of_gt (Nat.pow_pos pPos)))
    simpa using scaled.symm

private theorem list_sum_scale {α : Type} (xs : List α) (p : Int) (f : α → Int) :
    (xs.map (fun x => p * f x)).sum = p * (xs.map f).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp [ih, Int.mul_add]

private theorem divergence_scale (d : Nat) (p : Int) (flow : PairEdge d → Int) (point : Point d) :
    pairDivergence d (fun e => p * flow e) point = p * pairDivergence d flow point := by
  rw [pairDivergence_eq_incident_sum, pairDivergence_eq_incident_sum, ← list_sum_scale]
  congr 2
  funext e
  simp only [pairIncidence, Int.mul_sub]
  split <;> split <;> simp_all

/-- Supply the missing outflow using only edges within this fiber. A point
has exactly `2*d+1` possible internal incidences, before any zero flows
are removed. Each internal transfer has the old square as a factor once. -/
theorem balance_fiber (d p A D L B : Nat) (pPos : 0 < p) (value demand : FiberField d)
    (edges : List (SignedContribution d)) (count : edges.length ≤ D)
    (pairBezout : ∀ v, BezoutPair (value v false) (value v true))
    (valuePos : ∀ v a, 0 < value v a) (valueBound : ∀ v a, (value v a).natAbs ≤ B)
    (demandUnit : ∀ v a, ((p : Int) * value v a) ^ 2 ∣ demand v a)
    (demandBound : ∀ v a, (demand v a).natAbs ≤ A)
    (edgeTotal : ∀ e ∈ edges, whole d e.atPoint = e.old)
    (edgeUnit : ∀ e ∈ edges, ∀ v a, ((p : Int) * value v a) ^ 2 ∣ e.atPoint v a)
    (edgeBound : ∀ e ∈ edges, ∀ v a, (e.atPoint v a).natAbs ≤ 2 * L)
    (oldBalance : (edges.map SignedContribution.old).sum = whole d demand) :
    let U := (A + 2 * D * L) / p ^ 2
    ∃ flow : PairEdge d → Int,
      (∀ point : Point d, collected edges point.1 point.2 + pairDivergence d flow point =
        demand point.1 point.2) ∧
      (∀ e, ((p ^ 2 : Nat) : Int) *
        (value (pairSource d e).1 (pairSource d e).2 ^ 2 *
         value (pairTarget d e).1 (pairTarget d e).2 ^ 2) ∣ flow e) ∧
      (∀ e, (flow e).natAbs ≤ p ^ 2 * ((2 * d + 1) * (4 * U + d + B ^ 12) + U)) ∧
      (∀ point : Point d, (pairedIncident d point).Nodup ∧
        (pairedIncident d point).length = 2 * d + 1 ∧
        ∀ e, e ∈ pairedIncident d point ↔ pairSource d e = point ∨ pairTarget d e = point) := by
  obtain ⟨restTotal, restUnit, restBound⟩ := residual_facts d p A D L value demand edges count
    demandUnit demandBound edgeTotal edgeUnit edgeBound oldBalance
  obtain ⟨normalized, scaled, unit, bound, sumZero⟩ := normalize d p (A + 2 * D * L) pPos value
    (residual demand edges) restTotal restUnit restBound
  obtain ⟨flow, balance, multiple, estimate⟩ := exists_paired_flow d value normalized B
    ((A + 2 * D * L) / p ^ 2) pairBezout valuePos valueBound unit bound sumZero
  refine ⟨fun e => ((p ^ 2 : Nat) : Int) * flow e, ?_, ?_, ?_, ?_⟩
  · intro point
    rw [divergence_scale, balance, scaled]
    unfold residual
    omega
  · intro e
    obtain ⟨multipleOfUnit, eq⟩ := multiple e
    refine ⟨multipleOfUnit, ?_⟩
    dsimp only
    rw [eq]
    simp only [Int.mul_assoc]
  · intro e
    rw [Int.natAbs_mul]
    exact Nat.mul_le_mul_left (p ^ 2) (by simpa using estimate e)
  · intro point
    exact ⟨pairedIncident_nodup d point, pairedIncident_length d point, pairedIncident_iff d point⟩

/-- The total incidence count includes the internal edges and at most two
new incidences at this point for each incident old edge. -/
theorem total_incidence_bound {α : Type} (d D : Nat) (point : Point d)
    (outside : List (List α)) (count : outside.length ≤ D)
    (localBound : ∀ group ∈ outside, group.length ≤ 2) :
    (outside.flatMap id).length + (pairedIncident d point).length ≤ 2 * D + (2 * d + 1) := by
  have sumBound (groups : List (List α)) (small : ∀ group ∈ groups, group.length ≤ 2) :
      (groups.flatMap id).length ≤ 2 * groups.length := by
    induction groups with
    | nil => simp
    | cons group rest ih =>
      have first := small group (by simp)
      have tail := ih (fun other h => small other (by simp [h]))
      simp only [List.flatMap_cons, id_eq, List.length_append, List.length_cons]
      omega
  rw [pairedIncident_length]
  have bound := sumBound outside localBound
  omega

/-- At an outgoing incidence use the row; at an incoming incidence use the
negative column. The signed old transfer uses the same orientation. -/
def matrixContribution {d : Nat} (outgoing : Bool) (x : Int) (m : Vertex d → Matrix) :
    SignedContribution d where
  old := if outgoing then x else -x
  atPoint v a := if outgoing then rowSum (m v) a else -columnSum (m v) a

/-- The four-term output of `lift_cross_indices` gives a valid contribution
at either of its old endpoints. Each row or column sums only two flows. -/
theorem matrixContribution_facts {d : Nat} (outgoing : Bool) (U x p q : Int) (L : Nat)
    (left right : FiberField d) (m : Vertex d → Matrix)
    (oldLeft : p ^ 2 ∣ U) (oldRight : q ^ 2 ∣ U)
    (total : vertexSum d (fun v => matrixSum (m v)) = x)
    (units : ∀ v a b, U * (left v a ^ 2 * right v b ^ 2) ∣ m v a b)
    (bounds : ∀ v a b, (m v a b).natAbs ≤ L) :
    let entry := matrixContribution outgoing x m
    whole d entry.atPoint = entry.old ∧
    (∀ v a, (if outgoing then (p * left v a) ^ 2 else (q * right v a) ^ 2) ∣ entry.atPoint v a) ∧
    (∀ v a, (entry.atPoint v a).natAbs ≤ 2 * L) := by
  have endUnits (v : Vertex d) (a b : Bool) :=
    ScaleEdgeLift.cross_index_endpoint_divisibility oldLeft oldRight (units v a b)
  cases outgoing
  · refine ⟨?_, ?_, ?_⟩
    · have eq : (fun v a => -columnSum (m v) a) = (fun v a => (-1 : Int) * columnSum (m v) a) := by
        funext v a; simp
      change whole d (fun v a => -columnSum (m v) a) = -x
      rw [eq, whole_scale, Int.neg_one_mul]
      congr 1
      unfold whole
      rw [← total]
      congr 1
      funext v
      simp only [columnSum, matrixSum, rowSum]
      omega
    · intro v a
      exact Int.dvd_neg.mpr (Int.dvd_add (endUnits v false a).2 (endUnits v true a).2)
    · intro v a
      change (-columnSum (m v) a).natAbs ≤ 2 * L
      rw [Int.natAbs_neg, columnSum, Nat.two_mul]
      exact Nat.le_trans (Int.natAbs_add_le ..) (Nat.add_le_add (bounds v false a) (bounds v true a))
  · refine ⟨total, ?_, ?_⟩
    · intro v a
      exact Int.dvd_add (endUnits v a false).1 (endUnits v a true).1
    · intro v a
      change (rowSum (m v) a).natAbs ≤ 2 * L
      rw [rowSum, Nat.two_mul]
      exact Nat.le_trans (Int.natAbs_add_le ..) (Nat.add_le_add (bounds v a false) (bounds v a true))

#print axioms residual_facts
#print axioms normalize
#print axioms balance_fiber
#print axioms total_incidence_bound
#print axioms matrixContribution_facts

end ScaleFiberBalance
