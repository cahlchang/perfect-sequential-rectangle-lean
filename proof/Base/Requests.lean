import Bays
import TopFlow

namespace PSR.Transfer
open ScaleStock ScaleFiberBalance ScaleNetwork ScaleIterated ScaleFlowUnit

abbrev Key := Nat × Nat
def minimum (g : Key) := L g.2 * g.1
def scaleJob (g : Key) (rs : List Dim) := All g.1 (minimum g) rs
def span (g f : Key) : Nat := max (minimum g) (minimum f)

structure EdgeOK (g f : Key) (z : Int) (u k : Nat) : Prop where
  left : g.1 ∣ u
  right : f.1 ∣ u
  pos : 0 < u
  small : u ≤ span g f
  multiple : u^2 ∣ z.natAbs
  cap : z.natAbs ≤ k*(span g f)^2

structure Request where
  g : Key
  f : Key
  z : Int
  u : Nat
  k : Nat
  left : List Dim
  right : List Dim

structure OK (e : Request) : Prop where
  edge : EdgeOK e.g e.f e.z e.u e.k
  l : All e.g.1 (5*span e.g e.f) e.left
  r : All e.f.1 (5*span e.g e.f) e.right
  lc : 2*(e.k+2) ≤ e.left.length
  rc : 2*(e.k+2) ≤ e.right.length

def source (e : Request) := e.left ++ e.right

theorem realize {e : Request} (h : OK e) :
    ∃ x y, scaleJob e.g x ∧ scaleJob e.f y ∧
    (area x : Int) = area e.left - e.z ∧ (area y : Int) = area e.right + e.z ∧
    Refines (source e) (x ++ y) := by
  have a : minimum e.g ≤ span e.g e.f := Nat.le_max_left _ _
  have b : minimum e.f ≤ span e.g e.f := Nat.le_max_right _ _
  have v := h.edge
  by_cases hx : 0 ≤ e.z
  · obtain ⟨p,q,x,y,c,d,r⟩ := switch_bays v.left v.right v.pos v.small a b
      h.l h.r h.lc h.rc v.multiple v.cap
    exact ⟨_,_,x,y,by omega,by omega,r⟩
  · obtain ⟨p,q,x,y,c,d,r⟩ := switch_bays v.right v.left v.pos v.small b a
      h.r h.l h.rc h.lc v.multiple v.cap
    exact ⟨_,_,y,x,by omega,by omega,(Refines.perm List.perm_append_comm).trans
      (r.trans (Refines.perm List.perm_append_comm))⟩

def atTop (t : Nat) : Key := (t,395000)

theorem at_top_min (t : Nat) : minimum (atTop t) = t*topL := by
  change L 395000 * t = t * flowLength 395000
  rw [flowLength_eq,Nat.mul_comm]

theorem top_edge {t s : Nat} {z : Int} (ht : topT ≤ t)
    (w : SmallCommonMultiple t s (topFactorCap ^ 2))
    (div : (w.value : Int)^2 ∣ z) (small : w.value ≤ t * topL)
    (bound : z.natAbs ≤ topFlowLimit) :
    EdgeOK (atTop t) (atTop s) z w.value (powTwo 6700) := by
  have big : t*topL ≤ span (atTop t) (atTop s) := by
    rw [← at_top_min]
    exact Nat.le_max_left _ _
  refine ⟨⟨w.leftRatio,w.leftEq⟩,⟨w.rightRatio,w.rightEq⟩,w.positive,
    Nat.le_trans small big,?_,?_⟩
  · have d := Int.natAbs_dvd_natAbs.mpr div
    rw [show (w.value : Int)^2 = w.value * (w.value : Int) by
      rw [Int.pow_succ,Int.pow_one], Int.natAbs_mul, Int.natAbs_natCast, ← Nat.pow_two] at d
    exact d
  · apply Nat.le_trans bound
    unfold topFlowLimit flowLimit
    rw [Nat.mul_comm]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left
      (Nat.le_trans (Nat.mul_le_mul_right _ ht) big) 2)

/-- A signed flow chooses transfers at every original edge. Repeated products
are still separate vertices here, so this makes no bound on merged degrees. -/
theorem graph_transfers {d lastDepth : Nat}
    (dp : 49981 ≤ d ∧ d ≤ 49999) (dl : 33996 ≤ lastDepth ∧ lastDepth ≤ 33999)
    (f : FactorList d topFactorCap) (last : PrimePoint d 31 → FactorList lastDepth topFactorCap)
    (lower : ∀ x, topT ≤ finalScale f last x)
    (demand : TopVertex d lastDepth → Int)
    (units : ∀ x, (finalScale f last x : Int) ^ 2 ∣ demand x)
    (bounds : ∀ x, (demand x).natAbs ≤ topDemandLimit)
    (zero : primeSum d 31 (fun x => whole lastDepth (fun v a => demand (x,v,a))) = 0) :
    ∃ (dec : DecidableEq (TopVertex d lastDepth)) (flow : TopEdge d lastDepth → Int),
      (∀ x, @divergence _ dec _ (finalGraph d 31 lastDepth) flow x = demand x) ∧
      (∀ x, ((finalGraph d 31 lastDepth).incident x).length ≤ 2^26) ∧
      ∀ e, ∃ u, EdgeOK (atTop (finalScale f last ((finalGraph d 31 lastDepth).src e)))
        (atTop (finalScale f last ((finalGraph d 31 lastDepth).dst e))) (flow e) u (powTwo 6700) := by
  obtain ⟨flow,bal,common,cap,degree⟩ := top_flow_exists dp dl f last demand units bounds zero
  refine ⟨_,flow,bal,degree,?_⟩
  intro e
  obtain ⟨w,_,mult,small,_⟩ := common e
  exact ⟨w.value,top_edge (lower _) w mult small (cap e)⟩

set_option exponentiation.threshold 8000 in
theorem total_bays :
    2^212*(2*(2^6700+2)) + 2*(2*(2^333+2)) < (2:Nat)^6917 := by decide +kernel

#print axioms realize
#print axioms graph_transfers
#print axioms total_bays
end PSR.Transfer
