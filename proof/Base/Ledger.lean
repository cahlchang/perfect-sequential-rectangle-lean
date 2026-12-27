import Requests
import Assembly

namespace PSR.Transfer
open ScaleStock

abbrev Account := Key → List Dim

def post (k : Key) (rs : List Dim) : Account := fun a => if a = k then rs else []
def combine (x y : Account) : Account := fun k => x k ++ y k

theorem collect (ks : List Key) (x y : Account) :
    Refines (ks.flatMap x ++ ks.flatMap y) (ks.flatMap (combine x y)) := by
  induction ks with
  | nil => exact Refines.refl []
  | cons k ks ih =>
    simp only [List.flatMap_cons]
    exact (swap_middle _ _ _ _).trans (ih.left _)

theorem unique_post {ks : List Key} (nd : ks.Nodup) (g : Key) (rs : List Dim) :
    ks.flatMap (post g rs) = if g ∈ ks then rs else [] := by
  induction ks with
  | nil => simp
  | cons k ks ih =>
    obtain ⟨no,ok⟩ := List.nodup_cons.mp nd
    rw [List.flatMap_cons,ih ok]
    by_cases h : k=g
    · subst k
      simp [post,no]
    · simp [post,h,Ne.symm h]

def available (e : Request) (a : Key) : Int :=
  (if a=e.g then (area e.left : Int) - e.z else 0) +
  (if a=e.f then (area e.right : Int) + e.z else 0)

def balance (es : List Request) (a : Key) : Int := (es.map fun e => available e a).sum
def Valid (ks : List Key) (es : List Request) :=
  ∀ e ∈ es, OK e ∧ e.g ∈ ks ∧ e.f ∈ ks

theorem usable_post {g : Key} {xs : List Dim} (h : scaleJob g xs) (a : Key) :
    scaleJob a (post g xs a) := by
  by_cases eq : a=g
  · subst a; simpa [post] using h
  · simp [post,eq,scaleJob,All]

theorem add_balance (x y : Account) (k : Key) :
    (area (combine x y k) : Int) = (area (x k) : Int) + area (y k) := by
  rw [combine,add_areas,Int.natCast_add]

theorem pay_one {ks : List Key} (nd : ks.Nodup) {e : Request} (ok : OK e)
    (l : e.g ∈ ks) (r : e.f ∈ ks) :
    ∃ a : Account, (∀ k, scaleJob k (a k)) ∧
      (∀ k, (area (a k) : Int) = available e k) ∧ Refines (source e) (ks.flatMap a) := by
  obtain ⟨x,y,u,v,b,c,h⟩ := realize ok
  refine ⟨combine (post e.g x) (post e.f y),fun k => (usable_post u k).join (usable_post v k),?_,?_⟩
  · intro k
    rw [add_balance]
    unfold post available
    split <;> split <;> simp [b,c, show area [] = 0 from rfl]
  · apply h.trans
    have both := collect ks (post e.g x) (post e.f y)
    rw [unique_post nd,unique_post nd,ite_eq_left l,ite_eq_left r] at both
    exact both

/-- Repeated keys, self-loops and parallel transfers are permitted. Each physical
bay must occur in the input dissection, with its full multiplicity. -/
theorem settle {ks : List Key} (nd : ks.Nodup) {es : List Request} (valid : Valid ks es) :
    ∃ a : Account, (∀ k, scaleJob k (a k)) ∧
      (∀ k, (area (a k) : Int) = balance es k) ∧
      Refines (es.flatMap source) (ks.flatMap a) := by
  induction es with
  | nil =>
    refine ⟨fun _ => [],fun _ _ h => by simp at h,by simp [area,balance],?_⟩
    have emp : ks.flatMap (fun _ => ([] : List Dim)) = [] := by
      rw [List.flatMap_def]
      induction ks <;> simp_all
    rw [emp]
    exact Refines.refl _
  | cons e es ih =>
    obtain ⟨ok,l,r⟩ := valid e List.mem_cons_self
    obtain ⟨a,ua,ba,pa⟩ := pay_one nd ok l r
    obtain ⟨b,ub,bb,pb⟩ := ih (fun e he => valid e (List.mem_cons_of_mem _ he))
    refine ⟨combine a b,fun k => (ua k).join (ub k),?_,(pa.append pb).trans (collect ks a b)⟩
    intro k
    rw [add_balance,ba,bb]
    rfl

#print axioms settle
end PSR.Transfer
