import CollectFlow

namespace PSR.Rim
open Transfer Band ScaleIterated ScaleNetwork
set_option maxRecDepth 4000
set_option maxHeartbeats 1000000

def posted (act : List Nat) (a : Account) (k : Key) :=
  if k.2=top then imbalance act a k.1 else 0

structure Venue (ts act : List Nat) (a : Account) (m : Demand) where
  all : List (TopVertex m.d m.l)
  full : ∀ x, x ∈ all
  grouped : Key → List (TopVertex m.d m.l)
  tag : ∀ x, m.label x ∈ book ts ∧ (m.label x).2=top
  distinct : ∀ k, (grouped k).Nodup
  same : ∀ k x, x ∈ grouped k ↔ m.label x = k
  size : ∀ k, (grouped k).length ≤ 2^186
  bill : ∀ k, sumF (grouped k) m.demand = posted act a k

theorem degree (m : Demand) (x : TopVertex m.d m.l) :
    ((finalGraph m.d 31 m.l).incident x).length ≤ 2^26 := by
  rw [final_degree]
  have := m.dp.2
  have := m.dl.2
  omega

variable {js : LabelList} {s : Scales js} {v : ProductNet s} {a : Account} {rs : List Dim}

theorem venue (r : Routed v rs a) : ∃ m, Nonempty (Venue s.ts v.active a m) := by
  let c := imbalance v.active a
  let z := liftFirst v.vs v.t c
  have out (t : Nat) (no : t ∉ v.vs.map v.t) : c t = 0 :=
    inactive r (fun h => no (of_decide_eq_true (List.mem_filter.mp h).2))
  have sum : (v.vs.map z).sum = 0 :=
    (lift_total v.vs_nodup s.usable.unique v.t c v.t_mem out).trans (conservation r)
  have unit (x) : (v.t x : Int)^2 ∣ z x := by
    rcases lift_either v.vs v.t c x with eq|eq
    · rw [show z x = c (v.t x) from eq]
      exact residual_unit r.valid _ _
    · rw [show z x = 0 from eq];exact Int.dvd_zero _
  have cap (x) : (z x).natAbs ≤ topDemandLimit := by
    rcases lift_either v.vs v.t c x with eq|eq
    · rw [show z x = c (v.t x) from eq]
      exact small_demand r (v.t_mem x)
    · rw [show z x = 0 from eq];exact Nat.zero_le _
  let m : Demand := ⟨v.d,v.l,by rw [v.d_eq];decide,by rw [v.l_eq];decide,
    v.f,v.last,v.topT_le,z,unit,cap,(v.vs_sum z).symm.trans sum⟩
  refine ⟨m,⟨⟨v.vs,v.vs_mem,groupAt v.vs v.t,?_,group_unique v.vs_nodup v.t,
    group_exact v.vs_mem v.t,group_size (f:=v.t) v.fiber_bound,?_⟩⟩⟩
  · intro x
    exact ⟨(keyed _).mpr ⟨v.t_mem x,top_in⟩,rfl⟩
  · exact group_sum v.vs_nodup v.t c out

#print axioms degree
#print axioms venue
end PSR.Rim
