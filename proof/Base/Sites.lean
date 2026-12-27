import Ledger

namespace PSR.Transfer
open ScaleStock

def keys (ds ts : List Nat) := ts.flatMap fun t => ds.map fun d => (t,d)

theorem keyed {ds ts : List Nat} (k : Key) : k ∈ keys ds ts ↔ k.1 ∈ ts ∧ k.2 ∈ ds := by
  rcases k with ⟨t,d⟩
  simp [keys]

theorem unique_keys {ds ts : List Nat} (d : ds.Nodup) (s : ts.Nodup) :
    (keys ds ts).Nodup := by
  apply distinct_flat s
  · intro t _
    induction ds with
    | nil => simp
    | cons i ds ih =>
      obtain ⟨notin,tail⟩ := List.nodup_cons.mp d
      simp [notin,ih tail]
  · intro t _ r _ k kt kr
    obtain ⟨a,_,rfl⟩ := List.mem_map.mp kt
    obtain ⟨b,_,h⟩ := List.mem_map.mp kr
    exact (Prod.mk.inj h).1.symm

def floor (a : Account) (g : Key) := zoom g.1 (rear g.2 wide thin) :: a g
def quota (g : Key) : Nat := wide*thin*L g.2^2*(g.1*g.1)
def initial (ks : List Key) (a : Account) (es : List Request) :=
  ks.flatMap (floor a) ++ es.flatMap source

/-- Each bay is reserved before the cut. All cost equations refer to input
areas, not to any postulated assignment after the transfers. -/
structure Balanced (ks : List Key) (a : Account) (es : List Request) : Prop where
  valid : Valid ks es
  keep : ∀ g ∈ ks, scaleJob g (a g)
  bill : ∀ g ∈ ks, (area (a g) : Int) + balance es g = quota g

theorem pay {ks : List Key} {a : Account} {es : List Request}
    (nd : ks.Nodup) (ok : Balanced ks a es) :
    ∃ b : Account, Refines (initial ks a es) (ks.flatMap (floor b)) ∧
      ∀ g ∈ ks, scaleJob g (b g) ∧ area (b g) = quota g := by
  obtain ⟨b,u,h,r⟩ := settle nd ok.valid
  refine ⟨combine a b,(r.left _).trans (collect ks (floor a) b),?_⟩
  intro g hg
  refine ⟨(ok.keep _ hg).join (u g),Int.ofNat_inj.mp ?_⟩
  rw [add_balance,h]
  exact ok.bill _ hg

def reduceUnits (b : Account) : Jobs :=
  fun t d => (b (t,d)).map (fun r => (r.1/t,r.2/t))

theorem unscale (b : Account) (g : Key) (pos : 0 < g.1)
    (use : scaleJob g (b g)) (bill : area (b g) = quota g) :
    FitsBand g.2 wide thin (reduceUnits b g.1 g.2) ∧
    floor b g = (rear g.2 wide thin :: reduceUnits b g.1 g.2).map (zoom g.1) := by
  obtain ⟨zs,hz,eq,e⟩ := divide_jobs (d:=g.2) pos use
  have back : reduceUnits b g.1 g.2 = zs := by
    unfold reduceUnits
    change (b g).map _ = _
    rw [← eq,List.map_map]
    have iden : (fun r : Dim => (r.1/g.1,r.2/g.1)) ∘ zoom g.1 = id := by
      funext x
      simp [zoom,Nat.mul_div_cancel _ pos]
    rw [iden,List.map_id]
  rw [back]
  exact ⟨⟨hz,Nat.eq_of_mul_eq_mul_right (Nat.mul_pos pos pos) (e.symm.trans bill)⟩,
    by rw [floor,List.map_cons,eq]⟩

theorem final_rooms {ds ts : List Nat} {a : Account} {es : List Request}
    (nd : (keys ds ts).Nodup) (ok : Balanced (keys ds ts) a es)
    (pos : ∀ t ∈ ts, 0 < t) :
    ∃ jobs, (∀ t ∈ ts, ∀ d ∈ ds, FitsBand d wide thin (jobs t d)) ∧
      Refines (initial (keys ds ts) a es) (ts.flatMap (rooms ds jobs)) := by
  obtain ⟨b,p,h⟩ := pay nd ok
  have f (t : Nat) (ht : t ∈ ts) (d : Nat) (hd : d ∈ ds) :=
    unscale b (t,d) (pos _ ht) (h (t,d) ((keyed _).mpr ⟨ht,hd⟩)).1
      (h (t,d) ((keyed _).mpr ⟨ht,hd⟩)).2
  refine ⟨reduceUnits b,fun t ht d hd => (f t ht d hd).1, p.trans ?_⟩
  unfold keys
  rw [List.flatMap_assoc]
  apply Refines.each
  intro t ht
  rw [List.flatMap_map]
  apply Refines.each
  intro d hd
  rw [(f t ht d hd).2]
  exact Refines.refl _

#print axioms pay
#print axioms final_rooms
end PSR.Transfer
