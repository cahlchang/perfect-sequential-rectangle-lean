import FiberBalance

namespace ScaleNetwork

open ScaleCube ScaleExchange ScalePairFlow ScaleFiberBalance

/-- Edges have their own identity, so different edges may have the same endpoints. -/
structure Graph (X : Type u) (E : Type v) where
  src : E → X
  dst : E → X
  noLoop : ∀ e, src e ≠ dst e
  incident : X → List E
  incident_nodup : ∀ x, (incident x).Nodup
  incident_iff : ∀ x e, e ∈ incident x ↔ src e = x ∨ dst e = x

abbrev LiftVertex (X : Type u) (d : Nat) := X × Point d
abbrev LiftEdge (X : Type u) (E : Type v) (d : Nat) :=
  Sum (E × Vertex d × Bool × Bool) (X × PairEdge d)

def liftSrc (g : Graph X E) (d : Nat) : LiftEdge X E d → LiftVertex X d
  | .inl (e, v, a, _) => (g.src e, v, a)
  | .inr (x, e) => (x, pairSource d e)

def liftDst (g : Graph X E) (d : Nat) : LiftEdge X E d → LiftVertex X d
  | .inl (e, v, _, b) => (g.dst e, v, b)
  | .inr (x, e) => (x, pairTarget d e)

private theorem cube_noLoop (d : Nat) (e : Edge d) : source d e ≠ target d e := by
  induction d with
  | zero => nomatch e
  | succ d ih =>
    rcases e with cross | ⟨side, child⟩
    · intro eq
      exact Bool.false_ne_true (congrArg (fun point : Vertex (d + 1) => point.1) eq)
    · intro eq
      exact ih child (congrArg (fun point : Vertex (d + 1) => point.2) eq)

theorem lift_noLoop (g : Graph X E) (d : Nat) (e : LiftEdge X E d) : liftSrc g d e ≠ liftDst g d e := by
  rcases e with ⟨e, v, a, b⟩ | ⟨x, e⟩
  · intro eq
    exact g.noLoop e (congrArg Prod.fst eq)
  · intro eq
    have inner := congrArg Prod.snd eq
    rcases e with ⟨e, a, b⟩ | v
    · exact cube_noLoop d e (congrArg Prod.fst inner)
    · exact Bool.false_ne_true (congrArg Prod.snd inner)

variable [DecidableEq X]

/-- At an old source, include both columns of the matching row. At an old
target, include both rows of the matching column. -/
def externalBlock (g : Graph X E) (d : Nat) (point : LiftVertex X d) (e : E) : List (LiftEdge X E d) :=
  let (x, v, a) := point
  if g.src e = x then [.inl (e, v, a, false), .inl (e, v, a, true)]
  else [.inl (e, v, false, a), .inl (e, v, true, a)]

def liftIncident (g : Graph X E) (d : Nat) (point : LiftVertex X d) : List (LiftEdge X E d) :=
  (g.incident point.1).flatMap (externalBlock g d point) ++
    (pairedIncident d point.2).map (fun e => .inr (point.1, e))

private def origin {d : Nat} : LiftEdge X E d → Option E
  | .inl (e, _, _, _) => some e
  | .inr _ => none

private theorem block_origin (g : Graph X E) (d : Nat) (point : LiftVertex X d) {e edge}
    (member : edge ∈ externalBlock g d point e) : origin edge = some e := by
  obtain ⟨x, v, a⟩ := point
  by_cases atSource : g.src e = x
  · simp [externalBlock, atSource] at member
    rcases member with rfl | rfl <;> rfl
  · simp [externalBlock, atSource] at member
    rcases member with rfl | rfl <;> rfl

private theorem block_endpoints (g : Graph X E) (d : Nat) (point : LiftVertex X d) (e : E)
    (incident : e ∈ g.incident point.1) (v : Vertex d) (a b : Bool) :
    Sum.inl (e, v, a, b) ∈ externalBlock g d point e ↔
      liftSrc g d (.inl (e, v, a, b)) = point ∨ liftDst g d (.inl (e, v, a, b)) = point := by
  obtain ⟨x, u, c⟩ := point
  by_cases atSource : g.src e = x
  · have notTarget : g.dst e ≠ x := fun atTarget => g.noLoop e (atSource.trans atTarget.symm)
    cases b <;> simp [externalBlock, atSource, notTarget, liftSrc, liftDst, Prod.mk.injEq]
  · have atTarget := ((g.incident_iff x e).mp incident).resolve_left atSource
    cases a <;> simp [externalBlock, atSource, atTarget, liftSrc, liftDst, Prod.mk.injEq]

theorem lift_incident_iff (g : Graph X E) (d : Nat) (point : LiftVertex X d) (edge : LiftEdge X E d) :
    edge ∈ liftIncident g d point ↔ liftSrc g d edge = point ∨ liftDst g d edge = point := by
  obtain ⟨x, point⟩ := point
  rw [liftIncident, List.mem_append, List.mem_flatMap, List.mem_map]
  rcases edge with ⟨e, v, a, b⟩ | ⟨y, e⟩
  · constructor
    · rintro (⟨old, member, inBlock⟩ | ⟨inner, member, eq⟩)
      · have key : e = old := Option.some.inj (block_origin g d (x, point) inBlock)
        subst old
        exact (block_endpoints g d (x, point) e member v a b).mp inBlock
      · cases eq
    · intro ends
      have oldEnds : g.src e = x ∨ g.dst e = x := ends.imp (congrArg Prod.fst) (congrArg Prod.fst)
      have member := (g.incident_iff x e).mpr oldEnds
      exact Or.inl ⟨e, member, (block_endpoints g d (x, point) e member v a b).mpr ends⟩
  · constructor
    · rintro (⟨old, _, inBlock⟩ | ⟨inner, member, eq⟩)
      · have bad := block_origin g d (x, point) inBlock
        change none = some old at bad
        cases bad
      · have both := Sum.inr.inj eq
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj both
        exact ((pairedIncident_iff d point inner).mp member).imp (congrArg (Prod.mk x)) (congrArg (Prod.mk x))
    · rintro (atSource | atTarget)
      · have first : y = x := congrArg Prod.fst atSource
        have second : pairSource d e = point := congrArg Prod.snd atSource
        subst y
        exact Or.inr ⟨e, (pairedIncident_iff d point e).mpr (.inl second), rfl⟩
      · have first : y = x := congrArg Prod.fst atTarget
        have second : pairTarget d e = point := congrArg Prod.snd atTarget
        subst y
        exact Or.inr ⟨e, (pairedIncident_iff d point e).mpr (.inr second), rfl⟩

private theorem external_nodup (g : Graph X E) (d : Nat) (point : LiftVertex X d) (es : List E)
    (hs : es.Nodup) : (es.flatMap (externalBlock g d point)).Nodup := by
  induction es with
  | nil => simp
  | cons e es ih =>
    obtain ⟨fresh, tail⟩ := List.nodup_cons.mp hs
    rw [List.flatMap_cons, List.nodup_append]
    refine ⟨?_, ih tail, ?_⟩
    · obtain ⟨x, v, a⟩ := point
      by_cases atSource : g.src e = x <;> simp [externalBlock, atSource]
    · intro left inLeft right inRight eq
      subst right
      obtain ⟨older, member, inBlock⟩ := List.mem_flatMap.mp inRight
      have same := Option.some.inj ((block_origin g d point inLeft).symm.trans (block_origin g d point inBlock))
      exact fresh (same ▸ member)

theorem lift_incident_nodup (g : Graph X E) (d : Nat) (point : LiftVertex X d) :
    (liftIncident g d point).Nodup := by
  rw [liftIncident, List.nodup_append]
  refine ⟨external_nodup g d point _ (g.incident_nodup point.1), ?_, ?_⟩
  · exact (pairedIncident_nodup d point.2).map _ (fun a b different eq => different (congrArg Prod.snd (Sum.inr.inj eq)))
  · intro left inLeft right inRight eq
    subst right
    obtain ⟨old, _, inBlock⟩ := List.mem_flatMap.mp inLeft
    obtain ⟨inner, _, rfl⟩ := List.mem_map.mp inRight
    have bad := block_origin g d point inBlock
    change none = some old at bad
    cases bad

private theorem external_length (g : Graph X E) (d : Nat) (point : LiftVertex X d) (es : List E) :
    (es.flatMap (externalBlock g d point)).length = 2 * es.length := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    have blockLength : (externalBlock g d point e).length = 2 := by
      obtain ⟨x, v, a⟩ := point
      by_cases atSource : g.src e = x <;> simp [externalBlock, atSource]
    simp only [List.flatMap_cons, List.length_append, List.length_cons, blockLength, ih]
    omega

theorem lift_degree (g : Graph X E) (d : Nat) (point : LiftVertex X d) :
    (liftIncident g d point).length = 2 * (g.incident point.1).length + (2 * d + 1) := by
  simp only [liftIncident, List.length_append, List.length_map, external_length, pairedIncident_length]

theorem lift_degree_bound (g : Graph X E) (d D : Nat) (point : LiftVertex X d)
    (degree : (g.incident point.1).length ≤ D) : (liftIncident g d point).length ≤ 2 * D + 2 * d + 1 := by
  rw [lift_degree]
  omega

/-- A single graph with external matrix edges and internal paired cube edges. -/
def liftGraph (g : Graph X E) (d : Nat) : Graph (LiftVertex X d) (LiftEdge X E d) where
  src := liftSrc g d
  dst := liftDst g d
  noLoop := lift_noLoop g d
  incident := liftIncident g d
  incident_nodup := lift_incident_nodup g d
  incident_iff := lift_incident_iff g d

def incidence (g : Graph X E) (flow : E → Int) (x : X) (e : E) : Int :=
  (if g.src e = x then flow e else 0) - (if g.dst e = x then flow e else 0)

def divergence (g : Graph X E) (flow : E → Int) (x : X) : Int :=
  ((g.incident x).map (incidence g flow x)).sum

def liftFlow {d : Nat} (matrices : E → Vertex d → Matrix) (fibers : X → PairEdge d → Int) : LiftEdge X E d → Int
  | .inl (e, v, a, b) => matrices e v a b
  | .inr (x, e) => fibers x e

def contribution (g : Graph X E) {d : Nat} (oldFlow : E → Int) (matrices : E → Vertex d → Matrix)
    (x : X) (e : E) : SignedContribution d :=
  matrixContribution (decide (g.src e = x)) (oldFlow e) (matrices e)

private theorem sum_flatMap {α : Type u} {β : Type v} (items : List α) (expand : α → List β)
    (f : β → Int) (g : α → Int) (localSum : ∀ a ∈ items, ((expand a).map f).sum = g a) :
    ((items.flatMap expand).map f).sum = (items.map g).sum := by
  induction items with
  | nil => rfl
  | cons a rest ih =>
    simp only [List.flatMap_cons, List.map_append, List.sum_append, List.map_cons, List.sum_cons,
      localSum a (by simp), ih (fun t ht => localSum t (by simp [ht]))]

private theorem external_signed (g : Graph X E) (d : Nat) (oldFlow : E → Int)
    (matrices : E → Vertex d → Matrix) (fibers : X → PairEdge d → Int) (x : X) (point : Point d)
    (e : E) (member : e ∈ g.incident x) :
    ((externalBlock g d (x, point) e).map (incidence (liftGraph g d) (liftFlow matrices fibers) (x, point))).sum =
      (contribution g oldFlow matrices x e).atPoint point.1 point.2 := by
  obtain ⟨v, a⟩ := point
  by_cases atSource : g.src e = x
  · have notTarget : g.dst e ≠ x := fun eq => g.noLoop e (atSource.trans eq.symm)
    simp [externalBlock, contribution, matrixContribution, incidence, liftGraph, liftSrc, liftDst,
      liftFlow, atSource, notTarget, rowSum, Prod.mk.injEq]
  · have atTarget := ((g.incident_iff x e).mp member).resolve_left atSource
    simp [externalBlock, contribution, matrixContribution, incidence, liftGraph, liftSrc, liftDst,
      liftFlow, atSource, atTarget, columnSum, Prod.mk.injEq, Int.neg_add]

private theorem internal_signed (g : Graph X E) (d : Nat) (matrices : E → Vertex d → Matrix)
    (fibers : X → PairEdge d → Int) (x : X) (point : Point d) (e : PairEdge d) :
    incidence (liftGraph g d) (liftFlow matrices fibers) (x, point) (.inr (x, e)) =
      pairIncidence d (fibers x) point e := by
  simp [incidence, liftGraph, liftSrc, liftDst, liftFlow, pairIncidence, Prod.mk.injEq]

theorem lift_divergence (g : Graph X E) (d : Nat) (oldFlow : E → Int)
    (matrices : E → Vertex d → Matrix) (fibers : X → PairEdge d → Int) (x : X) (point : Point d) :
    divergence (liftGraph g d) (liftFlow matrices fibers) (x, point) =
      collected ((g.incident x).map (contribution g oldFlow matrices x)) point.1 point.2 +
        pairDivergence d (fibers x) point := by
  change ((liftIncident g d (x, point)).map _).sum = _
  rw [liftIncident, List.map_append, List.sum_append, List.map_map, pairDivergence_eq_incident_sum]
  rw [sum_flatMap (g.incident x) (externalBlock g d (x, point)) _ _
    (external_signed g d oldFlow matrices fibers x point)]
  simp only [collected, List.map_map, Function.comp_def, internal_signed]

theorem old_contribution_sum (g : Graph X E) (d : Nat) (oldFlow : E → Int)
    (matrices : E → Vertex d → Matrix) (x : X) :
    (((g.incident x).map (contribution g oldFlow matrices x)).map SignedContribution.old).sum =
      divergence g oldFlow x := by
  unfold divergence
  rw [List.map_map]
  apply congrArg List.sum
  apply List.map_congr_left
  intro e member
  by_cases atSource : g.src e = x
  · have notTarget : g.dst e ≠ x := fun eq => g.noLoop e (atSource.trans eq.symm)
    simp [contribution, matrixContribution, incidence, atSource, notTarget]
  · have atTarget := ((g.incident_iff x e).mp member).resolve_left atSource
    simp [contribution, matrixContribution, incidence, atSource, atTarget]

private theorem contribution_facts (g : Graph X E) (d : Nat) (oldFlow : E → Int)
    (matrices : E → Vertex d → Matrix) (value : X → FiberField d) (p : X → Nat) (U : E → Nat)
    (L : Nat) (x : X) (e : E) (member : e ∈ g.incident x)
    (oldLeft : ((p (g.src e) : Nat) : Int) ^ 2 ∣ (U e : Int))
    (oldRight : ((p (g.dst e) : Nat) : Int) ^ 2 ∣ (U e : Int))
    (total : vertexSum d (fun v => matrixSum (matrices e v)) = oldFlow e)
    (units : ∀ v a b, (U e : Int) * (value (g.src e) v a ^ 2 * value (g.dst e) v b ^ 2) ∣ matrices e v a b)
    (bounds : ∀ v a b, (matrices e v a b).natAbs ≤ L) :
    let term := contribution g oldFlow matrices x e
    whole d term.atPoint = term.old ∧
    (∀ v a, ((p x : Int) * value x v a) ^ 2 ∣ term.atPoint v a) ∧
    (∀ v a, (term.atPoint v a).natAbs ≤ 2 * L) := by
  by_cases atSource : g.src e = x
  · simpa [contribution, atSource] using matrixContribution_facts true (U e : Int) (oldFlow e)
      (p (g.src e)) (p (g.dst e)) L (value (g.src e)) (value (g.dst e)) (matrices e)
      oldLeft oldRight total units bounds
  · have atTarget := ((g.incident_iff x e).mp member).resolve_left atSource
    simpa [contribution, atSource, atTarget] using matrixContribution_facts false (U e : Int) (oldFlow e)
      (p (g.src e)) (p (g.dst e)) L (value (g.src e)) (value (g.dst e)) (matrices e)
      oldLeft oldRight total units bounds

/-- External edges keep the old unit multiplied by both new endpoint squares.
An internal edge uses its parent square once and both endpoint squares. -/
def liftUnit (g : Graph X E) (d : Nat) (p : X → Nat) (U : E → Nat) (value : X → FiberField d) :
    LiftEdge X E d → Int
  | .inl (e, v, a, b) => (U e : Int) * (value (g.src e) v a ^ 2 * value (g.dst e) v b ^ 2)
  | .inr (x, e) => ((p x ^ 2 : Nat) : Int) *
      (value x (pairSource d e).1 (pairSource d e).2 ^ 2 * value x (pairTarget d e).1 (pairTarget d e).2 ^ 2)

def liftBound (d A D L B : Nat) (p : X → Nat) : LiftEdge X E d → Nat
  | .inl _ => L
  | .inr (x, _) =>
      let normalized := (A + 2 * D * L) / p x ^ 2
      p x ^ 2 * ((2 * d + 1) * (4 * normalized + d + B ^ 12) + normalized)

/-- One cross-list lift of a balanced old network. Keep the old transfer as
the sum over its matrix edges and solve the remaining demands independently
within each fiber. The vertex and edge types need no global finiteness assumption. -/
theorem exists_balanced_lift (g : Graph X E) (d A D L B : Nat) (p : X → Nat) (U : E → Nat)
    (value demand : X → FiberField d) (oldFlow : E → Int)
    (parentPos : ∀ x, 0 < p x) (degree : ∀ x, (g.incident x).length ≤ D)
    (pairBezout : ∀ x v, BezoutPair (value x v false) (value x v true))
    (valuePos : ∀ x v a, 0 < value x v a) (valueBound : ∀ x v a, (value x v a).natAbs ≤ B)
    (demandUnit : ∀ x v a, ((p x : Int) * value x v a) ^ 2 ∣ demand x v a)
    (demandBound : ∀ x v a, (demand x v a).natAbs ≤ A)
    (oldLeft : ∀ e, (p (g.src e) : Int) ^ 2 ∣ (U e : Int))
    (oldRight : ∀ e, (p (g.dst e) : Int) ^ 2 ∣ (U e : Int))
    (oldUnit : ∀ e, (U e : Int) ∣ oldFlow e)
    (oldBound : ∀ e, (oldFlow e).natAbs / 2 ^ d + U e * (1 + B ^ 12) ≤ L)
    (oldBalance : ∀ x, divergence g oldFlow x = whole d (demand x)) :
    ∃ flow : LiftEdge X E d → Int,
      (∀ x : LiftVertex X d, divergence (liftGraph g d) flow x = demand x.1 x.2.1 x.2.2) ∧
      (∀ e, liftUnit g d p U value e ∣ flow e) ∧
      (∀ e, (flow e).natAbs ≤ liftBound d A D L B p e) ∧
      (∀ e, vertexSum d (fun v => matrixSum (fun a b => flow (.inl (e, v, a, b)))) = oldFlow e) ∧
      (∀ x : LiftVertex X d, ((liftGraph g d).incident x).length ≤ 2 * D + 2 * d + 1) := by
  have split (e : E) := ScaleEdgeLift.lift_cross_indices d (U e) B (oldFlow e)
    (value (g.src e)) (value (g.dst e)) (oldUnit e) (pairBezout (g.src e)) (pairBezout (g.dst e))
    (valuePos (g.src e)) (valuePos (g.dst e)) (valueBound (g.src e)) (valueBound (g.dst e))
  let matrices (e : E) := Classical.choose (split e)
  have matrixFacts (e : E) := Classical.choose_spec (split e)
  have matrixBound (e : E) (v : Vertex d) (a b : Bool) : (matrices e v a b).natAbs ≤ L :=
    Nat.le_trans ((matrixFacts e).2.2 v a b) (oldBound e)
  let entries (x : X) := (g.incident x).map (contribution g oldFlow matrices x)
  have entryFacts (x : X) (term : SignedContribution d) (member : term ∈ entries x) :
      whole d term.atPoint = term.old ∧
      (∀ v a, ((p x : Int) * value x v a) ^ 2 ∣ term.atPoint v a) ∧
      (∀ v a, (term.atPoint v a).natAbs ≤ 2 * L) := by
    obtain ⟨e, oldMem, rfl⟩ := List.mem_map.mp member
    exact contribution_facts g d oldFlow matrices value p U L x e oldMem (oldLeft e) (oldRight e)
      (matrixFacts e).1 (matrixFacts e).2.1 (matrixBound e)
  have localFlow (x : X) := balance_fiber d (p x) A D L B (parentPos x) (value x) (demand x)
    (entries x) (by simpa [entries] using degree x) (pairBezout x) (valuePos x) (valueBound x)
    (demandUnit x) (demandBound x) (fun term ht => (entryFacts x term ht).1)
    (fun term ht => (entryFacts x term ht).2.1) (fun term ht => (entryFacts x term ht).2.2)
    ((old_contribution_sum g d oldFlow matrices x).trans (oldBalance x))
  let fibers (x : X) := Classical.choose (localFlow x)
  have fiberFacts (x : X) := Classical.choose_spec (localFlow x)
  refine ⟨liftFlow matrices fibers, ?_, ?_, ?_, ?_, ?_⟩
  · rintro ⟨x, point⟩
    rw [lift_divergence g d oldFlow]
    exact (fiberFacts x).1 point
  · rintro (⟨e, v, a, b⟩ | ⟨x, e⟩)
    · exact (matrixFacts e).2.1 v a b
    · exact (fiberFacts x).2.1 e
  · rintro (⟨e, v, a, b⟩ | ⟨x, e⟩)
    · exact matrixBound e v a b
    · exact (fiberFacts x).2.2.1 e
  · intro e
    exact (matrixFacts e).1
  · intro x
    exact lift_degree_bound g d D x (degree x.1)

#print axioms lift_noLoop
#print axioms lift_incident_iff
#print axioms lift_incident_nodup
#print axioms lift_degree
#print axioms lift_degree_bound
#print axioms lift_divergence
#print axioms old_contribution_sum
#print axioms exists_balanced_lift

end ScaleNetwork
