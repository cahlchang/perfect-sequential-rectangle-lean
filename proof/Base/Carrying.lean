import ShelfTransfer

namespace PSR.Placed
open Transfer ScaleStock ScaleNetwork ScaleIterated ScaleFiberBalance

variable {X E : Type}

/-- Keep explicit evidence that every prior carry is among the requests
selected after the flow is computed. -/
theorem include_carry [DecidableEq X] {g : Graph X E} {label : X → Key} {ks : List Key}
    {a : Account} {carry : List Request} {demand : X → Int}
    (s : Supply g label ks a carry demand)
    (flow : E → Int) (bal : ∀ x, divergence g flow x = demand x)
    (units : ∀ e, ∃ u, EdgeOK (label (g.src e)) (label (g.dst e)) (flow e) u (powTwo 6700)) :
    ∃ es, carry ⊆ es ∧ Balanced ks a es ∧
      initial ks a es = initial ks a carry ++ s.edges.flatMap (fun e => (s.bank e).bays) := by
  let u := fun e => Classical.choose (units e)
  let src := fun e => label (g.src e)
  let dst := fun e => label (g.dst e)
  let req := fun e => (s.bank e).order (src e) (dst e) (flow e) (u e)
  refine ⟨carry ++ s.edges.map req,fun _ h => List.mem_append.mpr (.inl h),
    ⟨?_,s.retained,?_⟩,?_⟩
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

theorem full_distribution {ks : List Key} {a : Account} {carry : List Request}
    (m : Demand) (s : Banks m ks a carry) :
    ∃ es, carry ⊆ es ∧ Balanced ks a es ∧
      initial ks a es = initial ks a carry ++ s.edges.flatMap (fun e => (s.bank e).bays) := by
  obtain ⟨dec,flow,bal,_,units⟩ :=
    graph_transfers m.dp m.dl m.f m.last m.lower m.demand m.units m.bounds m.zero
  letI := dec
  exact include_carry s flow bal units

#print axioms full_distribution
end PSR.Placed
