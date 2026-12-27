import Occupied
import ActivePatch
import Carrying

namespace PSR.Placed
open ScaleGrid Transfer ScaleStock Rim Example Band

variable {js : LabelList} {s : Scales js}

theorem live_orders (v : ProductNet s) {rs : List Dim}
    (z : Zones rs (E 1570100)) (sum : area rs = v.saving) :
    ∃ a es, Balanced (book s.ts) a es ∧
      Cuts (sites s.ts v.active ++ rs) (initial (book s.ts) a es) ∧
      ∃ e ∈ es, e.f = up e.g ∧ 0 < e.z := by
  obtain ⟨a,r,k,hk,pos⟩ := live_route v z sum
  obtain ⟨m,⟨venues⟩⟩ := venue r
  obtain ⟨es,once,all⟩ := list_edges venues
  let banks := readyBanks r venues es once all
  obtain ⟨orders,mem,billed,cover⟩ := full_distribution m banks
  refine ⟨_,_,billed,?_,forward a k,mem (List.mem_map_of_mem hk),rfl,?_⟩
  · rw [cover]
    exact placed venues s.usable.unique once r.cut
  · change 0 < (rise a k : Int)
    omega

/-- A nonzero signed exchange between distinct levels, with the amount
measured from both actual lists of output rectangles. -/
def Moved (q : Receipt) : Prop :=
  q.request.f = up q.request.g ∧ q.request.g ≠ q.request.f ∧ 0 < q.request.z ∧
  area (q.first.map extent) < area (q.west.map extent) ∧
  area (q.east.map extent) < area (q.second.map extent) ∧
  (area (q.west.map extent) : Int) - area (q.first.map extent) =
    (area (q.second.map extent) : Int) - area (q.east.map extent)

theorem moved (q : Receipt) (u : q.request.f = up q.request.g)
    (pos : 0 < q.request.z) : Moved q := by
  have ne : q.request.g ≠ q.request.f := by
    intro e
    have f := congrArg Prod.snd (e.trans u)
    simp [up] at f
  have l := q.sub
  have r := q.add
  exact ⟨u,ne,pos,by omega,by omega,by omega⟩

theorem live_shelf (v : ProductNet s) (ex : Examples js) :
    ∃ (p : Plan js) (x : WorkSite p), ∃ q ∈ x.qs, Moved q := by
  obtain ⟨p,ts,ss,z⟩ := planning v ex
  obtain ⟨a,es,h,c,e,mem,upward,pos⟩ :=
    live_orders v (actual_zones p z) (actual_sum v ex p ts ss)
  have fees : Balanced (book p.ts) a es := by rw [ts];exact h
  have cut : Cuts (p.sites ++ p.holes ++ actualGaps p) (initial (book p.ts) a es) := by
    rw [ss,ts,List.append_assoc]
    exact c
  obtain ⟨x,orders⟩ := occupy_given p a es fees cut
  rw [← orders] at mem
  obtain ⟨q,hq,rfl⟩ := List.mem_map.mp mem
  exact ⟨p,x,q,hq,moved q upward pos⟩

theorem moving_shelf (ex : Examples js) :
    ∃ (p : Plan js) (x : WorkSite p), ∃ q ∈ x.qs, Moved q := by
  obtain ⟨s⟩ := Band.scales ex
  obtain ⟨v⟩ := Band.productNet s
  exact live_shelf v ex

#print axioms live_orders
#print axioms moving_shelf
end PSR.Placed
