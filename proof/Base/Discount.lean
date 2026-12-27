import Apportion
import ScaleDeck

set_option exponentiation.threshold 1601000
set_option maxRecDepth 3072

namespace PSR.Rim
open Transfer ScaleStock Band Spread

abbrev top := 395000
theorem top_in : top ∈ stages := by
  rw [stages,List.mem_range']
  exact ⟨207000,by decide,rfl⟩
theorem stages_nd : stages.Nodup := Example.range_unique ..
theorem stages_size : stages.length ≤ E 18 := by
  rw [stages,List.length_range',e_eq];decide
theorem big0 : E 3600 ≤ wide := by unfold wide;rw [e_eq];omega
theorem big1 : wide ≤ E 3602 := by
  unfold wide
  rw [← e_eq 3600]
  exact emono (a:=2) (b:=3600) (by rw [e_eq];decide) (Nat.le_refl _)

theorem top_base : E 1995000 ≤ base top ∧ base top ≤ E 1995019 := by
  have l : E 395000 ≤ L top := by
    unfold L top;rw [e_eq];exact Nat.le_mul_of_pos_left _ (by decide)
  exact ⟨ebelow (Nat.le_refl topT) l,emono (Nat.le_refl topT) (length_upper (by decide))⟩

theorem base_small {t : Nat} {js : LabelList} {s : Scales js} (ht : t ∈ s.ts) :
    base top ≤ minimum (atTop t) ∧ minimum (atTop t) ≤ E 32 * base top := by
  obtain ⟨a,b⟩ := s.bounds ht
  change topT * L top ≤ L top*t ∧ L top*t ≤ E 32 * (topT * L top)
  rw [Nat.mul_comm (L top),← Nat.mul_assoc (E 32),show E 32*topT = E 1600032 from emul ..]
  exact ⟨Nat.mul_le_mul_right _ a,Nat.mul_le_mul_right _ b⟩

def delta (t : Nat) := wide * E 1100 * minimum (atTop t)^2
theorem delta_low {t : Nat} (ht : topT ≤ t) :
    E 4700 * base top^2 ≤ delta t := by
  apply Nat.mul_le_mul (ebelow big0 (Nat.le_refl (E 1100)))
  apply Nat.pow_le_pow_left
  change topT*L top ≤ L top*t
  rw [Nat.mul_comm (L top)]
  exact Nat.mul_le_mul_right _ ht

theorem delta_high {js : LabelList} {s : Scales js} {t : Nat} (ht : t ∈ s.ts) :
    delta t ≤ E 4766 * base top^2 := by
  have b := (base_small (s:=s) ht).2
  have u := Nat.mul_le_mul (emono big1 (Nat.le_refl (E 1100))) (Nat.pow_le_pow_left b 2)
  rw [Nat.mul_pow,epow,← Nat.mul_assoc,emul] at u
  exact u

theorem hits_all {X : Type} (xs : List X) (f : X → Nat) {act : List Nat}
    (nd : act.Nodup) (sub : ∀ x ∈ xs, f x ∈ act) :
    tally act (fun t => (xs.filter (fun x => decide (f x = t))).length) = xs.length := by
  simp only [count_filter,decide_eq_true_eq]
  rw [tally.swap]
  have h : tally xs (fun x => tally act (fun t => if f x=t then 1 else 0)) =
      tally xs (fun _ => 1) := by
    apply tally.congr
    intro x hx
    rw [tally.single nd,ite_eq_left (sub x hx)]
  rw [h,tally.const,Nat.mul_one]

end PSR.Rim
namespace PSR.Band.ProductNet
open Rim Spread Transfer
variable {js : LabelList} {s : Scales js} (v : ProductNet s)

def active := s.ts.filter (fun t => decide (t ∈ v.vs.map v.t))
theorem active_sub : v.active ⊆ s.ts := fun _ m => (List.mem_filter.mp m).1
theorem active_nd : v.active.Nodup := List.filter_sublist.nodup s.usable.unique
theorem active_mem (x : TopVertex v.d v.l) : v.t x ∈ v.active :=
  List.mem_filter.mpr ⟨v.t_mem x,decide_eq_true (List.mem_map.mpr ⟨x,v.vs_mem x,rfl⟩)⟩

def activeDeck : Deck v.active where
  P := s.P
  positive := v.deck.positive
  odd := v.deck.odd
  Q := v.Q
  enough := v.deck.enough
  distinct := v.q_nodup
  primes := v.deck.primes
  terms := v.deck.terms
  order := v.deck.order
  size := v.deck.size
  legal := by
    intro z hz
    obtain ⟨x,_,rfl⟩ := List.mem_map.mp hz
    exact v.active_mem x
  repetitions := v.deck.repetitions
  runs := v.deck.runs

theorem active_size : E 1583253 ≤ v.active.length ∧ v.active.length ≤ E 1583439 := by
  have n : v.vs.length = E 1583439 := v.vs_length.trans (e_eq _).symm
  constructor
  · have h := tally.cap (xs:=v.active) (n:=E 186)
      (f:=fun t => (v.vs.filter (fun x => decide (v.t x=t))).length)
      (fun x _ => by rw [e_eq];exact v.fiber_bound x)
    rw [hits_all v.vs v.t v.active_nd (fun x _ => v.active_mem x),n] at h
    apply Nat.le_of_mul_le_mul_right _ (epos 186)
    rw [emul]
    exact h
  · have sub : v.active ⊆ v.vs.map v.t :=
      fun _ m => of_decide_eq_true (List.mem_filter.mp m).2
    have h := v.active_nd.length_le_of_subset sub
    rw [List.length_map,n] at h
    exact h

def saving := tally v.active delta
theorem lower : E 5577953 ≤ v.saving := by
  have h := tally.lower (xs:=v.active) (f:=delta)
    (n:=E 4700 * base top^2) (fun _ ht => delta_low (s.bounds (v.active_sub ht)).1)
  have e := ebelow v.active_size.1 (ebelow (Nat.le_refl (E 4700)) (esqLo top_base.1))
  exact Nat.le_trans e h

theorem upper : v.saving ≤ budget top := by
  have h := tally.cap (xs:=v.active) (f:=delta)
    (n:=E 4766 * base top^2) (fun _ ht => delta_high (s:=s) (v.active_sub ht))
  refine Nat.le_trans h (Nat.le_trans (Nat.mul_le_mul_right _ v.active_size.2) ?_)
  rw [← Nat.mul_assoc,emul]
  exact Nat.le_refl _

#print axioms activeDeck
#print axioms active_size
#print axioms lower
#print axioms upper
end PSR.Band.ProductNet
