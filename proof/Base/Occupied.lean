import PhysicalLedger
import ShelfGaps

namespace PSR.Placed
open ScaleGrid ScaleStock Transfer Rim Example

variable {js : LabelList}

/-- Actual coordinates, starting with the shelves in the frame. The ordinary
squares and the unallocated stock in 'keep' stay fixed during every exchange. -/
structure WorkSite (p : Plan js) where
  boards : List Rect
  gaps : List Rect
  loose : List Rect
  stock : List Rect
  keep : List Rect
  qs : List Receipt
  a : Account
  sizeB : boards.map extent = p.boards.map Board.size
  sizeG : gaps.map extent = actualGaps p
  sizeL : loose.map extent = inputs p.ts js
  sizeS : stock.map extent = p.sites ++ p.holes
  sizeK : keep.map extent = (book p.ts).flatMap (floor a)
  shelf : OnSite [frame w h] (boards ++ gaps)
  opened : OnSite boards (loose ++ stock)
  assigned : OnSite (stock ++ gaps) (keep ++ qs.flatMap Receipt.before)
  bills : Balanced (book p.ts) a (qs.map Receipt.request)

theorem occupy_given (p : Plan js) (a : Account) (es : List Request)
    (bills : Balanced (book p.ts) a es)
    (c : Cuts (p.sites ++ p.holes ++ actualGaps p) (initial (book p.ts) a es)) :
    ∃ v : WorkSite p, v.qs.map Receipt.request = es := by
  have unit : ([frame w h].map extent).Perm [(w,h)] := by simp
  obtain ⟨rs,pr,here⟩ := (actual_spec p).placed.onSite unit
  obtain ⟨bs,gs,qb,b,g⟩ := divide pr
  have contents := (board_cut p.boards).trans (Refines.perm p.inventory)
  obtain ⟨us,pu,step⟩ := contents.onSite (List.Perm.of_eq b)
  obtain ⟨ls,ss,ql,l,d⟩ := divide pu
  have matchSites : ((ss++gs).map extent).Perm (p.sites ++ p.holes ++ actualGaps p) := by
    rw [List.map_append,d,g]
  obtain ⟨ys,py,forward⟩ := c.sound.onSite matchSites
  obtain ⟨ks,xs,qk,k,x⟩ := pull_list py
  obtain ⟨qs,requests,perm⟩ :=
    Receipt.create (es:=es) (fun e he => (bills.valid _ he).1) x
  exact ⟨⟨bs,gs,ls,ss,ks,qs,a,b,g,l,d,k,here.follow (.order qb),
    step.follow (.order ql),forward.follow (.order (qk.trans (perm.append_left _))),
    by rw [requests];exact bills⟩,requests⟩

theorem occupy (p : Plan js) (ok : ForShelf p) : Nonempty (WorkSite p) := by
  obtain ⟨m,a,carry,s,c⟩ := ok
  obtain ⟨es,bills,e⟩ := distribute m s
  rw [← e] at c
  obtain ⟨v,_⟩ := occupy_given p a es bills c
  exact ⟨v⟩

namespace WorkSite
variable {p : Plan js} (v : WorkSite p)

def start := v.loose ++ (v.keep ++ v.qs.flatMap Receipt.before)
def result := v.keep ++ v.qs.flatMap Receipt.after
def state (mask : Nat → Bool) := v.loose ++ (v.keep ++ Receipt.snapshot v.qs mask)

theorem occupied : OnSite [frame w h] v.start := by
  have h := v.shelf.follow (v.opened.join (.order (.refl _)))
  rw [List.append_assoc] at h
  exact h.follow ((OnSite.order (.refl _)).join v.assigned)

theorem exchanged : OnSite v.start (v.loose ++ v.result) :=
  .join (.order (.refl _)) (.join (.order (.refl _)) (Receipt.finish v.qs))

theorem frame_cover {rs : List Rect} (trace : OnSite [frame w h] rs) :
    ProperCover w h rs := by
  have hp := nondegenerate.2.1
  exact proper_cover (Nat.lt_trans hp nondegenerate.2.2) hp
    (trace.covers (fun _ _ => by simp [sumAt]))

theorem start_ok : ProperCover w h v.start := frame_cover v.occupied

theorem finish_ok : ProperCover w h (v.loose ++ v.result) :=
  frame_cover (v.occupied.follow v.exchanged)

theorem no_conflict (mask : Nat → Bool) : ProperCover w h (v.state mask) :=
  frame_cover (v.occupied.follow
    (.join (.order (.refl _)) (.join (.order (.refl _)) (Receipt.progress _ mask))))

theorem rooms_paid :
    ∃ jobs : Jobs, (∀ t ∈ p.ts, ∀ d ∈ stages, FitsBand d wide thin (jobs t d)) ∧
      (v.result.map extent).Perm (p.ts.flatMap (rooms stages jobs)) := by
  obtain ⟨b,h,paid⟩ := actual_bills (distinct_book p.usable.unique) v.bills v.sizeK
  obtain ⟨valid,perm⟩ := account_rooms paid p.usable.positive
  exact ⟨reduceUnits b,valid,by rw [perm] at h;exact h⟩

#print axioms occupy
#print axioms no_conflict
#print axioms rooms_paid
end WorkSite
end PSR.Placed
