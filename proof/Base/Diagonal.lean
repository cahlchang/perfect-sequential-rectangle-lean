import Network

namespace ScaleDiagonal

open ScaleCube ScaleExchange ScalePairFlow ScaleFiberBalance ScaleNetwork

/-- An external edge carries one index, shared by its source and target.
The internal edges are exactly those of the paired cube. -/
abbrev DiagonalEdge (X : Type u) (E : Type v) (d : Nat) := Sum (E × Point d) (X × PairEdge d)

def embed {d : Nat} : DiagonalEdge X E d → LiftEdge X E d
  | .inl (e, v, a) => .inl (e, v, a, a)
  | .inr inner => .inr inner

def diagSrc (g : Graph X E) (d : Nat) (e : DiagonalEdge X E d) : LiftVertex X d := liftSrc g d (embed e)
def diagDst (g : Graph X E) (d : Nat) (e : DiagonalEdge X E d) : LiftVertex X d := liftDst g d (embed e)

def diagIncident (g : Graph X E) (d : Nat) (point : LiftVertex X d) : List (DiagonalEdge X E d) :=
  (g.incident point.1).map (fun e => .inl (e, point.2)) ++
    (pairedIncident d point.2).map (fun e => .inr (point.1, e))

theorem diag_incident_iff (g : Graph X E) (d : Nat) (point : LiftVertex X d) (edge : DiagonalEdge X E d) :
    edge ∈ diagIncident g d point ↔ diagSrc g d edge = point ∨ diagDst g d edge = point := by
  obtain ⟨x, point⟩ := point
  rw [diagIncident, List.mem_append, List.mem_map, List.mem_map]
  rcases edge with ⟨e, memberPoint⟩ | ⟨y, inner⟩
  · constructor
    · rintro (⟨old, member, eq⟩ | ⟨_, _, eq⟩)
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Sum.inl.inj eq)
        exact ((g.incident_iff x old).mp member).imp (fun atSrc => congrArg (·, point) atSrc)
          (fun atDst => congrArg (·, point) atDst)
      · cases eq
    · intro ends
      have oldEnds : g.src e = x ∨ g.dst e = x := ends.imp (congrArg Prod.fst) (congrArg Prod.fst)
      have samePoint : memberPoint = point := ends.elim (congrArg Prod.snd) (congrArg Prod.snd)
      exact .inl ⟨e, (g.incident_iff x e).mpr oldEnds, by rw [samePoint]⟩
  · constructor
    · rintro (⟨_, _, eq⟩ | ⟨localEdge, member, eq⟩)
      · cases eq
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Sum.inr.inj eq)
        exact ((pairedIncident_iff d point localEdge).mp member).imp (congrArg (Prod.mk x)) (congrArg (Prod.mk x))
    · intro ends
      have sameFiber : y = x := ends.elim (congrArg Prod.fst) (congrArg Prod.fst)
      have innerEnds : pairSource d inner = point ∨ pairTarget d inner = point :=
        ends.imp (congrArg Prod.snd) (congrArg Prod.snd)
      exact .inr ⟨inner, (pairedIncident_iff d point inner).mpr innerEnds, by rw [sameFiber]⟩

theorem diag_incident_nodup (g : Graph X E) (d : Nat) (point : LiftVertex X d) :
    (diagIncident g d point).Nodup := by
  rw [diagIncident, List.nodup_append]
  refine ⟨?_, ?_, ?_⟩
  · exact (g.incident_nodup point.1).map _ (fun a b ne eq => ne (congrArg Prod.fst (Sum.inl.inj eq)))
  · exact (pairedIncident_nodup d point.2).map _ (fun a b ne eq => ne (congrArg Prod.snd (Sum.inr.inj eq)))
  · intro left leftMem right rightMem eq
    obtain ⟨old, _, rfl⟩ := List.mem_map.mp leftMem
    obtain ⟨inner, _, rfl⟩ := List.mem_map.mp rightMem
    cases eq

/-- There is exactly one external incidence per old incidence at every new point. -/
def diagonalGraph (g : Graph X E) (d : Nat) : Graph (LiftVertex X d) (DiagonalEdge X E d) where
  src := diagSrc g d
  dst := diagDst g d
  noLoop e := lift_noLoop g d (embed e)
  incident := diagIncident g d
  incident_nodup := diag_incident_nodup g d
  incident_iff := diag_incident_iff g d

theorem diagonal_degree (g : Graph X E) (d : Nat) (point : LiftVertex X d) :
    ((diagonalGraph g d).incident point).length = (g.incident point.1).length + (2 * d + 1) := by
  simp only [diagonalGraph, diagIncident, List.length_append, List.length_map, pairedIncident_length]

def diagonalFlow {d : Nat} (parts : E → FiberField d) (fibers : X → PairEdge d → Int) :
    DiagonalEdge X E d → Int
  | .inl (e, v, a) => parts e v a
  | .inr (x, e) => fibers x e

def diagonalMatrix {d : Nat} (parts : FiberField d) (v : Vertex d) (a b : Bool) : Int :=
  if a = b then parts v a else 0

@[simp] private theorem row_diagonal {d : Nat} (parts : FiberField d) (v : Vertex d) (a : Bool) :
    rowSum (diagonalMatrix parts v) a = parts v a := by cases a <;> simp [rowSum, diagonalMatrix]

@[simp] private theorem column_diagonal {d : Nat} (parts : FiberField d) (v : Vertex d) (a : Bool) :
    columnSum (diagonalMatrix parts v) a = parts v a := by cases a <;> simp [columnSum, diagonalMatrix]

variable [DecidableEq X]

def diagContribution (g : Graph X E) {d : Nat} (oldFlow : E → Int) (parts : E → FiberField d) (x : X) :
    E → SignedContribution d := contribution g oldFlow (fun e => diagonalMatrix (parts e)) x

private theorem signed_external (g : Graph X E) (d : Nat) (oldFlow : E → Int) (parts : E → FiberField d)
    (fibers : X → PairEdge d → Int) (x : X) (point : Point d) (e : E) (member : e ∈ g.incident x) :
    incidence (diagonalGraph g d) (diagonalFlow parts fibers) (x, point) (.inl (e, point)) =
      (diagContribution g oldFlow parts x e).atPoint point.1 point.2 := by
  obtain ⟨v, a⟩ := point
  by_cases atSource : g.src e = x
  · have notTarget : g.dst e ≠ x := fun eq => g.noLoop e (atSource.trans eq.symm)
    simp [incidence, diagonalGraph, diagSrc, diagDst, liftSrc, liftDst, embed, diagonalFlow,
      diagContribution, contribution, matrixContribution, atSource, notTarget, Prod.mk.injEq]
  · have atTarget := ((g.incident_iff x e).mp member).resolve_left atSource
    simp [incidence, diagonalGraph, diagSrc, diagDst, liftSrc, liftDst, embed, diagonalFlow,
      diagContribution, contribution, matrixContribution, atSource, atTarget, Prod.mk.injEq]

private theorem signed_internal (g : Graph X E) (d : Nat) (parts : E → FiberField d)
    (fibers : X → PairEdge d → Int) (x : X) (point : Point d) (e : PairEdge d) :
    incidence (diagonalGraph g d) (diagonalFlow parts fibers) (x, point) (.inr (x, e)) =
      pairIncidence d (fibers x) point e := by
  simp [incidence, diagonalGraph, diagSrc, diagDst, liftSrc, liftDst, embed, diagonalFlow,
    pairIncidence, Prod.mk.injEq]

theorem diagonal_divergence (g : Graph X E) (d : Nat) (oldFlow : E → Int) (parts : E → FiberField d)
    (fibers : X → PairEdge d → Int) (x : X) (point : Point d) :
    ScaleNetwork.divergence (diagonalGraph g d) (diagonalFlow parts fibers) (x, point) =
      collected ((g.incident x).map (diagContribution g oldFlow parts x)) point.1 point.2 +
        pairDivergence d (fibers x) point := by
  change ((diagIncident g d (x, point)).map _).sum = _
  simp only [diagIncident, List.map_append, List.sum_append, List.map_map, Function.comp_def,
    collected, pairDivergence_eq_incident_sum, signed_internal]
  congr 1
  apply congrArg List.sum
  exact List.map_congr_left (signed_external g d oldFlow parts fibers x point)

private theorem vertexSum_neg (d : Nat) (f : Vertex d → Int) :
    vertexSum d (fun v => -f v) = -vertexSum d f := by
  induction d with
  | zero => rfl
  | succ d ih => simp only [vertexSum, ih, Int.neg_add]

private theorem diagContribution_facts (g : Graph X E) (d : Nat) (oldFlow : E → Int)
    (parts : E → FiberField d) (value : FiberField d) (p : X → Nat) (U : E → Nat) (L : Nat)
    (x : X) (e : E) (member : e ∈ g.incident x)
    (oldLeft : (p (g.src e) : Int) ^ 2 ∣ (U e : Int)) (oldRight : (p (g.dst e) : Int) ^ 2 ∣ (U e : Int))
    (total : whole d (parts e) = oldFlow e)
    (units : ∀ v a, (U e : Int) * value v a ^ 2 ∣ parts e v a)
    (bounds : ∀ v a, (parts e v a).natAbs ≤ L) :
    let term := diagContribution g oldFlow parts x e
    whole d term.atPoint = term.old ∧
    (∀ v a, ((p x : Int) * value v a) ^ 2 ∣ term.atPoint v a) ∧
    (∀ v a, (term.atPoint v a).natAbs ≤ L) := by
  have endpoints (v : Vertex d) (a : Bool) :=
    ScaleEdgeLift.equal_index_endpoint_divisibility oldLeft oldRight (units v a)
  by_cases atSource : g.src e = x
  · refine ⟨?_, ?_, ?_⟩
    · simpa [diagContribution, contribution, matrixContribution, atSource] using total
    · intro v a
      simpa [diagContribution, contribution, matrixContribution, atSource] using (endpoints v a).1
    · intro v a
      simpa [diagContribution, contribution, matrixContribution, atSource] using bounds v a
  · have atTarget := ((g.incident_iff x e).mp member).resolve_left atSource
    refine ⟨?_, ?_, ?_⟩
    · have negated : whole d (fun v a => -parts e v a) = -oldFlow e := by
        simp only [whole, ← Int.neg_add, vertexSum_neg]
        exact congrArg Neg.neg total
      simpa [diagContribution, contribution, matrixContribution, atSource] using negated
    · intro v a
      have negated := Int.dvd_neg.mpr (endpoints v a).2
      simpa [diagContribution, contribution, matrixContribution, atSource, atTarget] using negated
    · intro v a
      simpa [diagContribution, contribution, matrixContribution, atSource] using bounds v a

def pointScale {d : Nat} (p : X → Nat) (value : FiberField d) (point : LiftVertex X d) : Int :=
  (p point.1 : Int) * value point.2.1 point.2.2

/-- New-coordinate factors are included once in an external edge unit. -/
def diagonalUnit (d : Nat) (p : X → Nat) (U : E → Nat) (value : FiberField d) : DiagonalEdge X E d → Int
  | .inl (e, v, a) => (U e : Int) * value v a ^ 2
  | .inr (x, e) => ((p x ^ 2 : Nat) : Int) *
      (value (pairSource d e).1 (pairSource d e).2 ^ 2 * value (pairTarget d e).1 (pairTarget d e).2 ^ 2)

def diagonalBound (d A D L B : Nat) (p : X → Nat) : DiagonalEdge X E d → Nat :=
  liftBound d A D L B p ∘ embed

omit [DecidableEq X] in
theorem diagonal_endpoint_squares (g : Graph X E) (d : Nat) (p : X → Nat) (U : E → Nat)
    (value : FiberField d) (oldLeft : ∀ e, (p (g.src e) : Int) ^ 2 ∣ (U e : Int))
    (oldRight : ∀ e, (p (g.dst e) : Int) ^ 2 ∣ (U e : Int))
    (edge : DiagonalEdge X E d) (flow : Int) (unit : diagonalUnit d p U value edge ∣ flow) :
    pointScale p value (diagSrc g d edge) ^ 2 ∣ flow ∧ pointScale p value (diagDst g d edge) ^ 2 ∣ flow := by
  rcases edge with ⟨e, v, a⟩ | ⟨x, e⟩
  · exact ScaleEdgeLift.equal_index_endpoint_divisibility (oldLeft e) (oldRight e) unit
  · let left := value (pairSource d e).1 (pairSource d e).2
    let right := value (pairTarget d e).1 (pairTarget d e).2
    change ((p x : Int) * left) ^ 2 ∣ flow ∧ ((p x : Int) * right) ^ 2 ∣ flow
    rw [Int.mul_pow, Int.mul_pow]
    have strong : (p x : Int) ^ 2 * (left ^ 2 * right ^ 2) ∣ flow := by
      simpa only [diagonalUnit, Int.natCast_pow] using unit
    exact ⟨Int.dvd_trans ⟨right ^ 2, by ac_rfl⟩ strong,
      Int.dvd_trans ⟨left ^ 2, by ac_rfl⟩ strong⟩

/-- Lift once through a shared list. The matrices are only an interface to
the signed-sum lemmas. The graph contains no off-diagonal edges. -/
theorem exists_balanced_diagonal (g : Graph X E) (d A D L B : Nat) (p : X → Nat) (U : E → Nat)
    (value : FiberField d) (demand : X → FiberField d) (oldFlow : E → Int)
    (parentPos : ∀ x, 0 < p x) (degree : ∀ x, (g.incident x).length ≤ D)
    (pairBezout : ∀ v, BezoutPair (value v false) (value v true))
    (valuePos : ∀ v a, 0 < value v a) (valueBound : ∀ v a, (value v a).natAbs ≤ B)
    (demandUnit : ∀ x v a, pointScale p value (x, v, a) ^ 2 ∣ demand x v a)
    (demandBound : ∀ x v a, (demand x v a).natAbs ≤ A)
    (oldLeft : ∀ e, (p (g.src e) : Int) ^ 2 ∣ (U e : Int))
    (oldRight : ∀ e, (p (g.dst e) : Int) ^ 2 ∣ (U e : Int))
    (oldUnit : ∀ e, (U e : Int) ∣ oldFlow e)
    (oldBound : ∀ e, (oldFlow e).natAbs / 2 ^ d + U e * (1 + B ^ 12) ≤ L)
    (oldBalance : ∀ x, ScaleNetwork.divergence g oldFlow x = whole d (demand x)) :
    ∃ flow : DiagonalEdge X E d → Int,
      (∀ x v a, ScaleNetwork.divergence (diagonalGraph g d) flow (x, v, a) = demand x v a) ∧
      (∀ e, diagonalUnit d p U value e ∣ flow e) ∧
      (∀ e, (flow e).natAbs ≤ diagonalBound d A D L B p e) ∧
      (∀ e, whole d (fun v a => flow (.inl (e, v, a))) = oldFlow e) ∧
      (∀ point : LiftVertex X d, ((diagonalGraph g d).incident point).length ≤ D + 2 * d + 1) := by
  have split (e : E) := ScaleEdgeLift.lift_equal_indices d (U e) B (oldFlow e) value (oldUnit e)
    pairBezout valuePos valueBound
  let parts (e : E) := Classical.choose (split e)
  have partFacts (e : E) := Classical.choose_spec (split e)
  have partBound (e : E) (v : Vertex d) (a : Bool) : (parts e v a).natAbs ≤ L :=
    Nat.le_trans ((partFacts e).2.2 v a) (oldBound e)
  let entries (x : X) := (g.incident x).map (diagContribution g oldFlow parts x)
  have entryFacts (x : X) (term : SignedContribution d) (member : term ∈ entries x) :
      whole d term.atPoint = term.old ∧
      (∀ v a, ((p x : Int) * value v a) ^ 2 ∣ term.atPoint v a) ∧
      (∀ v a, (term.atPoint v a).natAbs ≤ L) := by
    obtain ⟨e, oldMem, rfl⟩ := List.mem_map.mp member
    exact diagContribution_facts g d oldFlow parts value p U L x e oldMem (oldLeft e) (oldRight e)
      (partFacts e).1 (partFacts e).2.1 (partBound e)
  have oldTotal (x : X) : (((entries x).map SignedContribution.old).sum) = whole d (demand x) :=
    (old_contribution_sum g d oldFlow (fun e => diagonalMatrix (parts e)) x).trans (oldBalance x)
  have localFlow (x : X) := balance_fiber d (p x) A D L B (parentPos x) value (demand x) (entries x)
    (by simpa [entries] using degree x) pairBezout valuePos valueBound (demandUnit x) (demandBound x)
    (fun term ht => (entryFacts x term ht).1) (fun term ht => (entryFacts x term ht).2.1)
    (fun term ht v a => Nat.le_trans ((entryFacts x term ht).2.2 v a) (by omega)) (oldTotal x)
  let fibers (x : X) := Classical.choose (localFlow x)
  have fiberFacts (x : X) := Classical.choose_spec (localFlow x)
  refine ⟨diagonalFlow parts fibers, ?_, ?_, ?_, ?_, ?_⟩
  · intro x v a
    rw [diagonal_divergence g d oldFlow]
    exact (fiberFacts x).1 (v, a)
  · rintro (⟨e, v, a⟩ | ⟨x, e⟩)
    · exact (partFacts e).2.1 v a
    · exact (fiberFacts x).2.1 e
  · rintro (⟨e, v, a⟩ | ⟨x, e⟩)
    · exact partBound e v a
    · exact (fiberFacts x).2.2.1 e
  · intro e
    exact (partFacts e).1
  · intro point
    rw [diagonal_degree]
    have bound := degree point.1
    omega

#print axioms diag_incident_iff
#print axioms diag_incident_nodup
#print axioms diagonal_degree
#print axioms diagonal_divergence
#print axioms diagonal_endpoint_squares
#print axioms exists_balanced_diagonal

end ScaleDiagonal
