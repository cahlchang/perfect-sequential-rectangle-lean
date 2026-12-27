import Interior
import Markers

namespace PSR.Words
open Markers Example

def digit (v : Nat) : Nat → Nat
  | 0 => v % 2
  | i+1 => digit (v/2) i

theorem recover {v w d : Nat} (hv : v < 2^d) (hw : w < 2^d)
    (eq : ∀ i < d, digit v i = digit w i) : v = w := by
  induction d generalizing v w with
  | zero => rw [Nat.pow_zero] at hv hw; omega
  | succ d ih =>
    rw [Nat.pow_succ] at hv hw
    have h := ih (v:=v/2) (w:=w/2) (by omega) (by omega)
      (fun i hi => eq (i+1) (by omega))
    have e : v%2 = w%2 := eq 0 (Nat.zero_lt_succ _)
    omega

theorem avoid {α : Type} (bad : Nat → α → Prop) (prior : List α) (pool : List Nat)
    (nd : pool.Nodup) (room : prior.length < pool.length)
    (single : ∀ r ∈ prior, ∀ a ∈ pool, ∀ b ∈ pool, bad a r → bad b r → a = b) :
    ∃ v ∈ pool, ∀ r ∈ prior, ¬ bad v r := by
  induction prior generalizing pool with
  | nil =>
    cases pool with
    | nil => simp at room
    | cons x xs => exact ⟨x,List.mem_cons_self,by simp⟩
  | cons r rs ih =>
    rw [List.length_cons] at room
    have tail := fun s hs => single s (List.mem_cons_of_mem r hs)
    by_cases issue : ∃ w ∈ pool, bad w r
    · obtain ⟨w,hw,fail⟩ := issue
      have len : rs.length < (pool.erase w).length := by
        rw [List.length_erase_of_mem hw]
        omega
      obtain ⟨v,hv,ok⟩ := ih _ (nd.erase w) len (fun s hs a ha b hb =>
        tail s hs a (List.mem_of_mem_erase ha) b (List.mem_of_mem_erase hb))
      obtain ⟨ne,good⟩ := nd.mem_erase_iff.mp hv
      refine ⟨v,good,?_⟩
      intro x hx
      rcases List.mem_cons.mp hx with rfl|h
      · exact fun wrong => ne (single x List.mem_cons_self v good w hw wrong fail)
      · exact ok x h
    · obtain ⟨v,hv,ok⟩ := ih _ nd (by omega) tail
      refine ⟨v,hv,?_⟩
      intro x hx
      rcases List.mem_cons.mp hx with rfl|h
      · exact fun wrong => issue ⟨v,hv,wrong⟩
      · exact ok x h

structure Tree where
  size : Nat
  emit : Nat → List Nat

def counted (z : Tree × Nat) := z.1.emit z.2
def hits (t : Tree) (v : Nat) (z : Tree × Nat) :=
  ∃ s ∈ t.emit v, s ∈ counted z

def Coded (d : Nat) (P : Nat → List Nat) (z : Tree × Nat) : Prop :=
  ∀ s ∈ counted z, ∀ i < d, weight (P i) z.1.size = weight (P i) s + digit z.2 i

/-- The candidate and the old tree may share more than one size. Each single
collision nevertheless forces the same entire word. -/
theorem unique_failure {d : Nat} {P : Nat → List Nat} {t : Tree} {z : Tree × Nat}
    (old : Coded d P z) {a b : Nat} (la : a < 2^d) (lb : b < 2^d)
    (ca : Coded d P (t,a)) (cb : Coded d P (t,b)) (x : hits t a z) (y : hits t b z) :
    a = b := by
  obtain ⟨s,sa,sz⟩ := x
  obtain ⟨r,rb,rz⟩ := y
  apply recover la lb
  intro i hi
  have v := old s sz i hi
  have w := old r rz i hi
  have u := ca s sa i hi
  have q := cb r rb i hi
  dsimp only at u q
  omega

theorem choose_word {d : Nat} {P : Nat → List Nat} (t : Tree) (prior : List (Tree × Nat))
    (old : ∀ z ∈ prior, Coded d P z) (new : ∀ a < 2^d, Coded d P (t,a))
    (room : prior.length < 2^d) :
    ∃ v < 2^d, ∀ z ∈ prior, ¬ hits t v z := by
  have mem {a : Nat} (h : a ∈ List.range' 0 (2^d)) : a < 2^d := by
    obtain ⟨i,hi,e⟩ := List.mem_range'.mp h
    omega
  obtain ⟨v,hv,ok⟩ := avoid (hits t) prior (List.range' 0 (2^d)) (range_unique ..)
    (by simpa using room) (fun z hz a ha b hb => unique_failure (old z hz) (mem ha)
      (mem hb) (new a (mem ha)) (new b (mem hb)))
  exact ⟨v,mem hv,ok⟩

def childBound := 90^30*160*27

structure Prepared (P : Nat → List Nat) (seen : List Nat) (t : Tree) : Prop where
  pos : 0 < t.size
  split : ∀ v < 2^30, Refines [sq t.size] ((t.emit v).map sq)
  unique : ∀ v < 2^30, (t.emit v).Nodup
  clear : ∀ v < 2^30, ∀ k ∈ t.emit v, k ∉ seen
  good : ∀ v < 2^30, Small (t.emit v)
  count : ∀ v < 2^30, (t.emit v).length ≤ childBound
  trace : ∀ v < 2^30, ∀ k ∈ t.emit v, ∀ i < 30, Trace (P i) t.size k (digit v i)

structure Marks (P : Nat → List Nat) : Prop where
  prime : ∀ i < 30, Family (P i)
  distinct : ∀ i < 30, (P i).Nodup

theorem give_code {P : Nat → List Nat} {seen : List Nat} {t : Tree}
    (m : Marks P) (prep : Prepared P seen t) (v : Nat) (hv : v < 2^30) : Coded 30 P (t,v) :=
  fun k hk i hi => account (m.prime i hi) (m.distinct i hi) prep.pos (prep.good v hv k hk).1
    (prep.trace v hv k hk i hi)

#print axioms unique_failure
#print axioms choose_word
#print axioms give_code
end PSR.Words
