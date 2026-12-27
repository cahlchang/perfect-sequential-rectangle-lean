import MergeFlow
import Sites

namespace PSR.Transfer
open ScaleStock ScaleNetwork ScaleIterated ScaleFiberBalance

/-- Banks are committed before the flow amounts or their signs are known. -/
structure Bank where
  left : List Dim
  right : List Dim

def Bank.bays (b : Bank) := b.left ++ b.right
def Bank.credit (b : Bank) (g f k : Key) : Int :=
  (if g=k then (area b.left : Int) else 0) + (if f=k then (area b.right : Int) else 0)

structure Reserved (b : Bank) (g f : Key) : Prop where
  left : All g.1 (5*span g f) b.left
  right : All f.1 (5*span g f) b.right
  countL : 2*(powTwo 6700+2) ≤ b.left.length
  countR : 2*(powTwo 6700+2) ≤ b.right.length

def Bank.order (b : Bank) (g f : Key) (z : Int) (u : Nat) : Request :=
  ⟨g,f,z,u,powTwo 6700,b.left,b.right⟩

theorem available_eq (b : Bank) (g f k : Key) (z : Int) (u : Nat) :
    available (b.order g f z u) k = b.credit g f k - charge g f k z := by
  by_cases x : g=k <;> by_cases y : f=k <;>
    simp [available,Bank.order,Bank.credit,charge,x,y,Ne.symm,eq_comm] <;> omega

variable {X E : Type}

structure Supply (g : Graph X E) (label : X → Key) (ks : List Key)
    (a : Account) (carry : List Request) (demand : X → Int) where
  edges : List E
  once : edges.Nodup
  all : ∀ e, e ∈ edges
  active : ∀ x, label x ∈ ks
  bank : E → Bank
  space : ∀ e, Reserved (bank e) (label (g.src e)) (label (g.dst e))
  grouped : Key → List X
  distinct : ∀ k, (grouped k).Nodup
  same : ∀ k x, x ∈ grouped k ↔ label x = k
  carryOK : Valid ks carry
  retained : ∀ k ∈ ks, scaleJob k (a k)
  initialBills : ∀ k ∈ ks, (area (a k) : Int) + balance carry k +
    sumF edges (fun e => (bank e).credit (label (g.src e)) (label (g.dst e)) k) =
      (quota k : Int) + sumF (grouped k) demand

theorem solve_supply [DecidableEq X] {g : Graph X E} {label : X → Key} {ks : List Key}
    {a : Account} {carry : List Request} {demand : X → Int}
    (s : Supply g label ks a carry demand)
    (flow : E → Int) (bal : ∀ x, divergence g flow x = demand x)
    (units : ∀ e, ∃ u, EdgeOK (label (g.src e)) (label (g.dst e)) (flow e) u (powTwo 6700)) :
    ∃ es, Balanced ks a es ∧
      initial ks a es = initial ks a carry ++ s.edges.flatMap (fun e => (s.bank e).bays) := by
  let u := fun e => Classical.choose (units e)
  let src := fun e => label (g.src e)
  let dst := fun e => label (g.dst e)
  let req := fun e => (s.bank e).order (src e) (dst e) (flow e) (u e)
  refine ⟨carry ++ s.edges.map req,⟨?_,s.retained,?_⟩,?_⟩
  · intro b hb
    rcases List.mem_append.mp hb with h | h
    · exact s.carryOK b h
    obtain ⟨e,_,rfl⟩ := List.mem_map.mp h
    have ok := s.space e
    exact ⟨⟨Classical.choose_spec (units e),ok.left,ok.right,ok.countL,ok.countR⟩,
      s.active _,s.active _⟩
  · intro k hk
    have tot := merged g label s.edges s.once s.all flow demand bal k
      (s.grouped k) (s.distinct k) (s.same k)
    have gross := s.initialBills k hk
    have trans : balance (carry ++ s.edges.map req) k = balance carry k +
        sumF s.edges (fun e => (s.bank e).credit (src e) (dst e) k) -
        sumF s.edges (fun e => charge (src e) (dst e) k (flow e)) := by
      rw [Int.add_sub_assoc, ← sumMinus]
      simp only [balance,List.map_append,List.sum_append,List.map_map,Function.comp_def,
        req,available_eq,sumF]
    rw [trans]
    unfold src dst
    omega
  · rw [initial,initial,List.flatMap_append,List.flatMap_map,List.append_assoc]
    rfl

structure Demand where
  d : Nat
  l : Nat
  dp : 49981 ≤ d ∧ d ≤ 49999
  dl : 33996 ≤ l ∧ l ≤ 33999
  f : FactorList d topFactorCap
  last : PrimePoint d 31 → FactorList l topFactorCap
  lower : ∀ x, topT ≤ finalScale f last x
  demand : TopVertex d l → Int
  units : ∀ x, (finalScale f last x : Int) ^ 2 ∣ demand x
  bounds : ∀ x, (demand x).natAbs ≤ topDemandLimit
  zero : primeSum d 31 (fun x => whole l (fun v a => demand (x,v,a))) = 0

def Demand.label (m : Demand) (x : TopVertex m.d m.l) := atTop (finalScale m.f m.last x)

abbrev Banks (m : Demand) (ks : List Key) (a : Account) (carry : List Request) :=
  Supply (finalGraph m.d 31 m.l) m.label ks a carry m.demand

theorem distribute {ks : List Key} {a : Account} {carry : List Request}
    (m : Demand) (s : Banks m ks a carry) :
    ∃ es, Balanced ks a es ∧
      initial ks a es = initial ks a carry ++ s.edges.flatMap (fun e => (s.bank e).bays) := by
  obtain ⟨dec,flow,bal,_,units⟩ :=
    graph_transfers m.dp m.dl m.f m.last m.lower m.demand m.units m.bounds m.zero
  letI := dec
  exact solve_supply s flow bal units

#print axioms solve_supply
#print axioms distribute
end PSR.Transfer
