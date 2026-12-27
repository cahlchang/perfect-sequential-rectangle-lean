import Booking
import BlockSize

namespace PSR.Rim
open Transfer ScaleStock Band ScaleIterated

def visits (ts : List Nat) (m : Demand) (es : Edges m) := raised ts ++ ends m es

def remainder (act ts : List Nat) (m : Demand) (es : Edges m) (a : Account) :=
  combine (leftOver act (visits ts m es)) a

def bankAt (m : Demand) (e : TopEdge m.d m.l) := reserve (srcKey m e) (dstKey m e)

theorem visit_members {ts act : List Nat} {a : Account} {m : Demand}
    (v : Venue ts act a m) (es : Edges m) : visits ts m es ⊆ book ts := by
  intro k hk
  rcases List.mem_append.mp hk with h|h
  · exact call_sub (g:=id) (f:=up) (fun _ mem => both_keys mem) h
  · exact call_sub (g:=srcKey m) (f:=dstKey m) (fun _ _ => ⟨(v.tag _).1,(v.tag _).1⟩) h

theorem carry_balance (ts : List Nat) (a : Account) (k : Key) :
    balance (carries ts a) k = (area (booked (raised ts) k) : Int) - uplift ts a k := by
  have one (x : Key) : Transfer.available (forward a x) k =
      (reserve x (up x)).credit x (up x) k - charge x (up x) k (rise a x) :=
    available_eq ..
  rw [balance,carries,List.map_map]
  simp only [Function.comp_def,one]
  exact (sumMinus (keys lows ts) (fun x => (reserve x (up x)).credit x (up x) k)
    (fun x => charge x (up x) k (rise a x))).trans
    (congrArg (fun z => z - uplift ts a k) (cost_calls (keys lows ts) id up k))

theorem tally_bills {ts act : List Nat} {a : Account} {m : Demand}
    (v : Venue ts act a m) (nd : ts.Nodup) {es : Edges m} (once : es.Nodup)
    (k : Key) (hk : k ∈ book ts) :
    (area (remainder act ts m es a k) : Int) + balance (carries ts a) k +
      sumF es (fun e => (bankAt m e).credit (srcKey m e) (dstKey m e) k) =
        (quota k : Int) + sumF (v.grouped k) m.demand := by
  have eq := value act (xs:=raised ts) (ys:=ends m es) (total_count v nd once) k
  have p : sumF es (fun e => (bankAt m e).credit (srcKey m e) (dstKey m e) k) =
      (area (booked (ends m es) k) : Int) := cost_calls es _ _ k
  rw [remainder,add_balance,p,carry_balance,uplift_eq nd _ _ hk,v.bill,posted]
  unfold visits at *
  unfold costCut at eq
  unfold imbalance
  by_cases hi : k.2=top
  · simp only [ite_eq_left hi] at eq ⊢;omega
  · simp only [ite_eq_right hi] at eq ⊢;omega

theorem space_bank {js : LabelList} {s : Scales js} {act : List Nat}
    {a : Account} {m : Demand} (v : Venue s.ts act a m) (e : TopEdge m.d m.l) :
    Reserved (bankAt m e) (srcKey m e) (dstKey m e) :=
  high_blocks (s:=s) (v.tag ((net m).src e)).1 (v.tag ((net m).dst e)).1
    (v.tag ((net m).src e)).2 (v.tag ((net m).dst e)).2

def readyBanks {js : LabelList} {s : Scales js} {w : ProductNet s}
    {a : Account} {rs : List Dim} (r : Routed w rs a) {m : Demand}
    (v : Venue s.ts w.active a m) (es : Edges m) (once : es.Nodup) (all : ∀ e, e ∈ es) :
    Banks m (book s.ts) (remainder w.active s.ts m es a) (carries s.ts a) where
  edges := es
  once := once
  all := all
  active := fun x => (v.tag x).1
  bank := bankAt m
  space := space_bank (s:=s) v
  grouped := v.grouped
  distinct := v.distinct
  same := v.same
  carryOK := valid_carries r
  retained := fun k _ => (slot_ok k _).join (r.valid k)
  initialBills := tally_bills v s.usable.unique once

#print axioms carry_balance
#print axioms tally_bills
#print axioms readyBanks
end PSR.Rim
