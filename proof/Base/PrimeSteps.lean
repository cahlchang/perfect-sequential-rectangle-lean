import TerminalWord

namespace PSR.Routes
open EndRows Markers Words ScaleFingerprint
def Large (q : Nat) := Prime q ∧ 524288 < q
def Outside (U : Nat → Prop) (B : List Nat) := ∀ q ∈ B, Large q ∧ ¬ U q
def Other (p : Nat) (B : List Nat) := ∀ q ∈ B, Large q ∧ q ≠ p

theorem singleton (q : Nat) (h : Large q) : Family [q] := by
  intro p hp
  have eq := List.mem_singleton.mp hp
  exact eq.symm ▸ h.1

theorem avoids {p q : Nat} (hp : Prime p) (hq : Prime q) (ne : q ≠ p) : ¬q ∣ p := by
  intro div
  have := Nat.le_of_dvd (by have := hp.1;omega : 0 < p) div
  exact hp.2 q (by omega) hq.1 div

theorem pass {B : List Nat} {p d t : Nat} (large : Large p) (pos : 0 < t)
    (small : t < 524288) (h : Other p B) : Trace B (p*d) (t*d) 0 := by
  refine ⟨t,p,1,pos,by have := large.2;omega,?_,Or.inl ⟨rfl,rfl⟩,?_⟩
  · intro q hq
    obtain ⟨k,ne⟩ := h _ hq
    exact ⟨cannot_dvd k.2 pos small,avoids large.1 k.1 ne⟩
  · rw [Nat.mul_one];ac_rfl

theorem mark {B : List Nat} {p d t : Nat} (all : ∀ q ∈ B, Large q)
    (yes : p ∈ B) (pos : 0 < t) (small : t < 524288) : Trace B (p*d) (t*d) 1 := by
  refine ⟨t,1,p,pos,Nat.zero_lt_one,?_,Or.inr ⟨rfl,yes⟩,?_⟩
  · intro q hq
    have big := (all q hq).2
    exact ⟨cannot_dvd big pos small,cannot_dvd big (by decide) (by decide)⟩
  · rw [Nat.one_mul];ac_rfl

theorem compose {B : List Nat} {x y z bit : Nat} (pr : Family B)
    (f : Trace B x y bit) (g : Trace B y z 0) : Trace B x z bit := by
  obtain ⟨a,b,m,pa,pb,ok,flag,e⟩ := f
  obtain ⟨c,d,k,pc,pd,ok',flag',e'⟩ := g
  have k1 : k = 1 := flag'.elim (fun h => h.2) (fun h => by have := h.1;omega)
  rw [k1,Nat.mul_one] at e'
  refine ⟨a*c,b*d,m,Nat.mul_pos pa pc,Nat.mul_pos pb pd,?_,flag,?_⟩
  · intro q hq
    obtain ⟨u,v⟩ := ok q hq
    obtain ⟨i,j⟩ := ok' q hq
    exact ⟨not_in_product (pr q hq) u i,not_in_product (pr q hq) v j⟩
  · calc
      _ = (x*a)*c := by ac_rfl
      _ = (y*c)*(b*m) := by rw [e];ac_rfl
      _ = _ := by rw [e'];ac_rfl

theorem prepend_zero {B : List Nat} {x y z bit : Nat} (pr : Family B)
    (f : Trace B x y 0) (g : Trace B y z bit) : Trace B x z bit := by
  obtain ⟨c,d,k,pc,pd,ok',flag',e'⟩ := f
  obtain ⟨a,b,m,pa,pb,ok,flag,e⟩ := g
  have k1 : k = 1 := flag'.elim (fun h => h.2) (fun h => by have := h.1;omega)
  rw [k1,Nat.mul_one] at e'
  refine ⟨c*a,d*b,m,Nat.mul_pos pc pa,Nat.mul_pos pd pb,?_,flag,?_⟩
  · intro q hq
    obtain ⟨u,v⟩ := ok q hq
    obtain ⟨i,j⟩ := ok' q hq
    exact ⟨not_in_product (pr q hq) i u,not_in_product (pr q hq) j v⟩
  · calc
      _ = (x*c)*a := by ac_rfl
      _ = (y*a)*d := by rw [e'];ac_rfl
      _ = _ := by rw [e];ac_rfl

def budget (l : Nat) := 90^l*160*27

/-- The first used marker is determined by the slot and the word, not by
the absolute size of the square. Skipped levels do not overwrite it. -/
structure Names (slots : Nat) (U : Nat → Prop) (f : Nat → Nat) : Prop where
  valid : ∀ i < slots, Large (f i) ∧ U (f i)
  separate : ∀ i < slots, ∀ j < slots, i ≠ j → f i ≠ f j

structure Output (l slots : Nat) (P : Nat → List Nat) (U : Nat → Prop)
    (v : Nat) (f : Nat → Nat) (i R r : Nat) (xs : List Nat) : Prop where
  cut : Refines [sq R] (xs.map sq)
  nd : xs.Nodup
  bound : xs.length ≤ budget l
  sizes : ∀ s ∈ xs, 0 < s ∧ s ≤ R ∧ r ∣ s
  bits : ∀ s ∈ xs, ∀ j < l, Trace (P j) R s (digit v j)
  head : ∀ s ∈ xs, ∀ k < slots, Trace [f k] R s (if k = i then 1 else 0)
  rest : ∀ s ∈ xs, ∀ B, Outside U B → Trace B R s 0

def Source (l slots M : Nat) (P : Nat → List Nat) (U : Nat → Prop)
    (v : Nat) (f : Nat → Nat) :=
  ∀ i < slots, ∀ R r, 0 < R → r*M ∣ R → ∃ xs, Output l slots P U v f i R r xs

def Library (l slots M : Nat) (P : Nat → List Nat) (U : Nat → Prop) :=
  ∀ v < 2^l, ∃ f, Names slots U f ∧ Source l slots M P U v f

theorem choose_scale {r M p D R : Nat} (pos : 0 < R) (dvd : r*M ∣ R) (use : p*D ∣ M) :
    ∃ d, 0 < d ∧ R = p*d ∧ r*D ∣ d := by
  obtain ⟨x,ex⟩ := use
  obtain ⟨y,ey⟩ := dvd
  have eq : R = p*(r*D*(x*y)) := by rw [ey,ex];ac_rfl
  exact ⟨_,Nat.pos_of_mul_pos_left (eq ▸ pos),eq,x*y,rfl⟩

#print axioms pass
#print axioms mark
#print axioms compose
#print axioms prepend_zero
#print axioms choose_scale
end PSR.Routes
