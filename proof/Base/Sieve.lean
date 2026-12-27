import Spread
import Powers
import TableSupply

namespace PSR.Spread
open ScaleFingerprint

def Band (x : Nat) := E 50000 ≤ x ∧ x ≤ E 50001

structure Deck (ts : List Nat) where
  P : Nat
  positive : 0 < P
  odd : P % 2 = 1
  Q : List Nat
  enough : Q.length = E 49982
  distinct : Q.Nodup
  primes : ∀ p ∈ Q, Prime p ∧ Band p
  terms : List (Word × Nat)
  order : ∀ z ∈ terms, z.1.length = 31
  size : terms.length = E 1583439
  legal : ∀ z ∈ terms, z.2 ∈ ts
  repetitions : ∀ t, (terms.filter (fun z => decide (z.2 = t))).length ≤ E 186
  runs : ∀ w : Word, w.length = 31 → (∀ p ∈ w, p ∈ Q) →
    ∃ z : Nat, Nat.Coprime z P ∧ ∀ i < E 33997, Band (z+i*P) ∧ (w,w.prod*(z+i*P)) ∈ terms

theorem count_filter {α : Type} (xs : List α) (p : α → Bool) :
    (xs.filter p).length = tally xs (fun x => if p x then 1 else 0) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    cases eq : p x <;> simp [eq,ih,Nat.add_comm]

theorem many_filter {α : Type} (xs : List α) (f : α → Nat) (bad : List Nat) :
    (xs.filter (fun x => decide (f x ∈ bad))).length ≤
      tally bad (fun t => (xs.filter (fun x => decide (f x = t))).length) := by
  simp only [count_filter]
  rw [tally.swap]
  apply tally.mono
  intro x hx
  by_cases h : f x ∈ bad
  · have b := tally.each h (fun y => if decide (f x = y) then 1 else 0)
    simpa [h] using b
  · simp [h]

theorem projected {ts : List Nat} (d : Deck ts) {bad : List Nat}
    (size : bad.length ≤ E 1583175) :
    ∃ ps : List Nat, ps.Nodup ∧ ps.length = 33 ∧ (∀ p ∈ ps, p ∈ d.Q) ∧
    ∀ w : Word, w.Sublist ps →
      ((d.terms.filter (fun z => decide (z.2 ∈ bad))).map Prod.fst).count w ≤ E 33983 := by
  let dirty := d.terms.filter (fun z => decide (z.2 ∈ bad))
  let ws := dirty.map Prod.fst
  have len : ws.length ≤ E 1583361 := by
    rw [show ws = dirty.map Prod.fst from rfl,List.length_map]
    exact Nat.le_trans (many_filter d.terms Prod.snd bad)
      (Nat.le_trans (tally.cap (fun t _ => d.repetitions t)) (emono size (Nat.le_refl _)))
  have order : ∀ w ∈ ws, w.length = 31 := by
    intro w hw
    obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hw
    exact d.order z (List.mem_filter.mp hz).1
  have cap : E 49981 + 33 ≤ d.Q.length := by
    rw [d.enough]
    have lo : 33 ≤ E 49981 := Nat.le_trans (by rw [e_eq];decide : 33 ≤ E 6) (ele (by decide))
    exact eplus (Nat.le_refl _) lo
  obtain ⟨ps,nd,n,sub,h⟩ := select (epos 49981) 33 ws d.distinct cap
  refine ⟨ps,nd,n,sub,?_⟩
  intro w hw
  have b := h w hw
  rw [unit_price _ _ order,epow,← e_eq 33] at b
  apply Nat.le_of_mul_le_mul_right _ (epos (49981*31))
  rw [emul]
  exact Nat.le_trans b (emono (a:=33) (b:=1583361) (Nat.le_refl _) len)

theorem filter_word (xs : List (Word × Nat)) (w : Word) :
    (xs.filter (fun z => decide (z.1 = w))).length = (xs.map Prod.fst).count w := by
  induction xs with
  | nil => rfl
  | cons z xs ih =>
    by_cases h : z.1=w
    · subst w; simp [ih]
    · simp [h,ih,List.count_cons_of_ne h]

theorem skip_block {zs : List Nat} {q z p : Nat} (hq : 0 < q) (hp : 0 < p)
    (sm : zs.length ≤ E 33983) :
    ∃ i < E 33995, ∀ h : Nat, 4*i ≤ h → h < 4*i+4 → q*(z+h*p) ∉ zs := by
  let decode := fun t : Nat => (t/q-z)/p/4
  have miss : ∃ i ∈ List.range (E 33995), i ∉ zs.map decode := by
    apply Classical.byContradiction
    intro bad
    have sub : List.range (E 33995) ⊆ zs.map decode := by
      intro x hx
      exact Classical.byContradiction (fun h => bad ⟨x,hx,h⟩)
    have b := List.Nodup.length_le_of_subset List.nodup_range sub
    rw [List.length_range,List.length_map] at b
    exact (Nat.not_le.mpr (elt (by decide : 33983 < 33995))) (Nat.le_trans b sm)
  obtain ⟨i,hi,no⟩ := miss
  refine ⟨i,List.mem_range.mp hi,?_⟩
  intro h hlo hhi mem
  apply no
  apply List.mem_map.mpr
  refine ⟨_,mem,?_⟩
  unfold decode
  rw [Nat.mul_div_cancel_left _ hq,Nat.add_sub_cancel_left,Nat.mul_div_cancel _ hp]
  omega

#print axioms projected
#print axioms skip_block
end PSR.Spread
