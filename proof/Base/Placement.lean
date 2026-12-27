import Carried

namespace PSR.Rim
open Transfer Band

def backList (ks : List Key) := ks.flatMap (fun k => [rearPiece k])

theorem open_sites (ts act : List Nat) :
    Cuts (sites ts act) (backList (book ts) ++ (book ts).flatMap (units act)) := by
  suffices h : ∀ ks : List Key, Cuts (ks.map (site act))
      (ks.flatMap (fun k => rearPiece k :: units act k)) from
    (h _).follow (.order (group_lists _ (fun k => [rearPiece k]) (units act)).symm)
  intro ks
  induction ks with
  | nil => exact .order (.refl _)
  | cons k ks ih => exact (full_strip act k).join ih

theorem shift_right {α : Type} (w x y z : List α) :
    ((w++(x++y))++z).Perm ((w++(x++z))++y) := by
  simp only [List.append_assoc]
  exact ((List.perm_append_comm (l₁:=y) (l₂:=z)).append_left x).append_left w

theorem written_calls (ts : List Nat) (a : Account) (m : Demand) (es : Edges m) :
    (visits ts m es).flatMap block =
      (carries ts a).flatMap source ++ es.flatMap (fun e => (bankAt m e).bays) := by
  rw [visits,List.flatMap_append,raised,ends,flat_calls,flat_calls,carries,List.flatMap_map]
  rfl

theorem placed {ts act : List Nat} {a : Account} {m : Demand} {rs : List Dim}
    (v : Venue ts act a m) (nd : ts.Nodup) {es : Edges m} (once : es.Nodup)
    (c : Cuts rs ((book ts).flatMap a)) :
    Cuts (sites ts act ++ rs)
      (initial (book ts) (remainder act ts m es a) (carries ts a) ++
        es.flatMap (fun e => (bankAt m e).bays)) := by
  have reserveAll := underwritten act (distinct_book nd) (visit_members v es) (total_count v nd once)
  refine ((open_sites ts act).join c).follow (.order ?_)
  refine ((reserveAll.append_left _).append_right _).trans ((shift_right ..).trans ?_)
  have gather : (backList (book ts) ++ ((book ts).flatMap (leftOver act (visits ts m es)) ++
      (book ts).flatMap a)).Perm ((book ts).flatMap (floor (remainder act ts m es a))) :=
    ((group_lists _ _ _).append_left _).trans
      (group_lists _ (fun k => [rearPiece k]) (remainder act ts m es a))
  refine (gather.append_right _).trans ?_
  rw [written_calls ts a,initial,List.append_assoc]

theorem physical {js : LabelList} {s : Scales js} {w : ProductNet s}
    {rs : List Dim} {a : Account} (r : Routed w rs a) :
    ∃ (m : Demand) (p : Account) (carry : List Request) (banks : Banks m (book s.ts) p carry),
      Cuts (sites s.ts w.active ++ rs)
        (initial (book s.ts) p carry ++ banks.edges.flatMap (fun e => (banks.bank e).bays)) := by
  obtain ⟨m,⟨v⟩⟩ := venue r
  obtain ⟨es,once,all⟩ := list_edges v
  exact ⟨m,_,_,readyBanks r v es once all,placed v s.usable.unique once r.cut⟩

theorem allocate {js : LabelList} {s : Scales js} (w : ProductNet s)
    {rs : List Dim} (z : Zones rs (E 1570100)) (sum : ScaleStock.area rs = w.saving) :
    ∃ (m : Demand) (p : Account) (carry : List Request) (banks : Banks m (book s.ts) p carry),
      Cuts (sites s.ts w.active ++ rs)
        (initial (book s.ts) p carry ++ banks.edges.flatMap (fun e => (banks.bank e).bays)) := by
  obtain ⟨a,ok⟩ := route w z sum
  exact physical ok

#print axioms placed
#print axioms physical
#print axioms allocate
end PSR.Rim
