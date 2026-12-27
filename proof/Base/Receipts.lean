import Ledger
import CoordinateFacts

namespace PSR.Placed
open ScaleGrid ScaleStock Transfer

theorem arrange {rs : List Rect} {ds : List Dim} (p : (rs.map extent).Perm ds) :
    ∃ ts, rs.Perm ts ∧ ts.map extent = ds := by
  have a : (rs.map extent).Perm (ds ++ []) := by rw [List.append_nil];exact p
  obtain ⟨us,vs,h,e,y⟩ := pull_list a
  have z := y.length_eq
  rw [List.length_nil,List.length_map] at z
  rw [List.eq_nil_of_length_eq_zero z,List.append_nil] at h
  exact ⟨us,h,e⟩

theorem divide {rs : List Rect} {a b : List Dim} (p : (rs.map extent).Perm (a++b)) :
    ∃ xs ys, rs.Perm (xs++ys) ∧ xs.map extent = a ∧ ys.map extent = b := by
  obtain ⟨xs,vs,h,e,d⟩ := pull_list p
  obtain ⟨ys,q,f⟩ := arrange d
  exact ⟨xs,ys,h.trans (q.append_left _),e,f⟩

/-- Every request occurrence has its own lists of rectangles on the two
sides. The two output lists are cut from this pair of input lists alone. -/
structure Receipt where
  request : Request
  west : List Rect
  east : List Rect
  first : List Rect
  second : List Rect
  valid : OK request
  sourceL : west.map extent = request.left
  sourceR : east.map extent = request.right
  localCut : OnSite (west ++ east) (first ++ second)
  useL : scaleJob request.g (first.map extent)
  useR : scaleJob request.f (second.map extent)
  sub : (area (first.map extent) : Int) = (area (west.map extent) : Int) - request.z
  add : (area (second.map extent) : Int) = (area (east.map extent) : Int) + request.z

namespace Receipt
def before (q : Receipt) := q.west ++ q.east
def after (q : Receipt) := q.first ++ q.second

theorem source_eq (q : Receipt) : q.before.map extent = source q.request := by
  rw [before,List.map_append,q.sourceL,q.sourceR,source]

theorem identical_cells (q : Receipt) (x y : Int) :
    sumAt (fun r => cellAt r x y) q.before = sumAt (fun r => cellAt r x y) q.after :=
  q.localCut.counts x y

theorem make {e : Request} (ok : OK e) {rs : List Rect}
    (p : (rs.map extent).Perm (source e)) :
    ∃ q : Receipt, q.request = e ∧ rs.Perm q.before := by
  obtain ⟨l,r,perm,x,y⟩ := divide p
  obtain ⟨a,b,useA,useB,billA,billB,dissect⟩ := realize ok
  have sh : ((l++r).map extent).Perm (source e) := by
    rw [List.map_append,x,y]
    exact .refl _
  obtain ⟨zs,out,cut⟩ := dissect.onSite sh
  obtain ⟨u,v,d,i,j⟩ := divide out
  exact ⟨⟨e,l,r,u,v,ok,x,y,cut.follow (.order d),
    by rw [i];exact useA,by rw [j];exact useB,
    by rw [i,x];exact billA,by rw [j,y];exact billB⟩,rfl,perm⟩

theorem create {es : List Request} (ok : ∀ e ∈ es, OK e)
    {rs : List Rect} (p : (rs.map extent).Perm (es.flatMap source)) :
    ∃ qs : List Receipt, qs.map request = es ∧ rs.Perm (qs.flatMap before) := by
  induction es generalizing rs with
  | nil =>
    have h := p.length_eq
    rw [List.flatMap_nil,List.length_nil,List.length_map] at h
    exact ⟨[],rfl,List.Perm.of_eq (List.eq_nil_of_length_eq_zero h)⟩
  | cons e es ih =>
    rw [List.flatMap_cons] at p
    obtain ⟨u,v,d,i,j⟩ := pull_list p
    obtain ⟨q,rfl,perm⟩ := make (ok e List.mem_cons_self) (List.Perm.of_eq i)
    obtain ⟨qs,c,t⟩ := ih (fun x h => ok x (.tail _ h)) j
    exact ⟨q::qs,by rw [List.map_cons,c],d.trans (perm.append t)⟩

/-- A mask selects occurrences, not keys. Equal requests can be in
different states. Even a non-prefix subset can have been processed. -/
def snapshot : List Receipt → (Nat → Bool) → List Rect
  | [], _ => []
  | q::qs, f => (if f 0 then q.after else q.before) ++ snapshot qs (fun i => f (i+1))

theorem progress (qs : List Receipt) (f : Nat → Bool) :
    OnSite (qs.flatMap before) (snapshot qs f) := by
  induction qs generalizing f with
  | nil => exact .order (.refl _)
  | cons q qs ih =>
    rw [List.flatMap_cons,snapshot]
    refine OnSite.join ?_ (ih _)
    split
    · exact q.localCut
    · exact .order (.refl _)

theorem finish (qs : List Receipt) : OnSite (qs.flatMap before) (qs.flatMap after) := by
  induction qs with
  | nil => exact .order (.refl _)
  | cons q qs ih => exact .join q.localCut ih

#print axioms make
#print axioms create
#print axioms progress
#print axioms identical_cells
end Receipt
end PSR.Placed
