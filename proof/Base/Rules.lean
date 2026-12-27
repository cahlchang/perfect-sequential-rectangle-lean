import Identity
import Euclidean

namespace PSR
open ScaleStock Words Example Identity

/-- Integer instructions with no placements, external checker or oracle.
The same rules can build the coarse rectangles and the terminal refinements. -/
inductive Cuts : List Dim → List Dim → Prop
  | order {a b : List Dim} (p : a.Perm b) : Cuts a b
  | join {a b c d : List Dim} (x : Cuts a b) (y : Cuts c d) : Cuts (a++c) (b++d)
  | follow {a b c : List Dim} (x : Cuts a b) (y : Cuts b c) : Cuts a c
  | enlarge {a b : List Dim} (x : Cuts a b) {k : Nat} (pos : 0 < k) :
      Cuts (a.map (zoom k)) (b.map (zoom k))
  | grid (xs ys : List Nat) : Cuts [(xs.sum,ys.sum)] (cart xs ys)
  | strip (v : Bool) (w : Nat) (l : List Nat) : Cuts [orient v w l.sum] (strips v w l)
  | coarse (a b y : Nat) (v : Bool) : Cuts [orient v y (a+b)]
      ((Euclidean.run y a ++ Euclidean.run y b).map sq)
  | marked (a b : Nat) : Cuts [sq (a+b)] ((Euclidean.children a b).map sq)
  | row {r : Catalogue.Entry} (mem : r ∈ Catalogue.catalogue) {k : Nat} (pos : 0 < k) :
      Cuts [sq (r.1*k)] (((Catalogue.sides r.2).map fun s => s*k).map sq)

theorem Cuts.sound {a b : List Dim} (p : Cuts a b) : Refines a b := by
  induction p with
  | order perm => exact Refines.perm perm
  | join _ _ x y => exact x.append y
  | follow _ _ x y => exact x.trans y
  | enlarge _ pos x => exact x.scaled pos
  | grid xs ys => exact cut_cart xs ys
  | strip v w l => exact cut_strips v w l
  | coarse a b y v => exact Euclidean.coarse a b y v
  | marked a b => exact Euclidean.marked_split a b
  | row mem pos => exact Catalogue.actual_row mem pos

/-- The keys contain only the product of chosen primes, a catalogue width and
the numerator within that width. They do not include the output length. -/
def EntryData (P : Nat → List Nat) (seen : List Nat) (t : Tree) (v : Nat) : Prop :=
  ∃ (a : Nat → Nat) (xs : List Leaf),
    xs.map Leaf.value = t.emit v ∧
    Cuts [sq t.size] ((t.emit v).map sq) ∧
    (∀ x ∈ xs, Local t.size a x) ∧ (∀ x ∈ xs, ∀ y ∈ xs, Compatible a x y) ∧
    (xs.map key).Nodup ∧
    (∀ x ∈ xs, ∃ r, (∀ s ∈ seen, ¬ r ∣ s) ∧ r ∣ x.value) ∧
    (∀ x ∈ xs, AllowedLabel x.value) ∧ xs.length ≤ childBound ∧
    ∀ x ∈ xs, ∀ i < 30, Exposes (P i) a x (digit v i)

theorem prepare {P : Nat → List Nat} {seen : List Nat} {t : Tree}
    (pos : 0 < t.size) (all : ∀ v < 2^30, EntryData P seen t v) :
    Prepared P seen t := by
  refine ⟨pos,?_,?_,?_,?_,?_,?_⟩
  · intro v hv
    obtain ⟨_,_,_,cuts,_⟩ := all v hv
    exact cuts.sound
  · intro v hv
    obtain ⟨_,_,eq,_,good,clean,unique,_⟩ := all v hv
    rw [← eq]
    exact distinct pos good clean unique
  · intro v hv k hk bad
    obtain ⟨_,_,eq,_,_,_,_,fresh,_⟩ := all v hv
    rw [← eq] at hk
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hk
    obtain ⟨r,absent,div⟩ := fresh _ hx
    exact absent _ bad div
  · intro v hv k hk
    obtain ⟨_,_,eq,_,_,_,_,_,small,_⟩ := all v hv
    rw [← eq] at hk
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hk
    exact small _ hx
  · intro v hv
    obtain ⟨_,_,eq,_,_,_,_,_,_,len,_⟩ := all v hv
    rwa [← eq,List.length_map]
  · intro v hv k hk i hi
    obtain ⟨_,_,eq,_,good,_,_,_,_,_,trace⟩ := all v hv
    rw [← eq] at hk
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hk
    exact read_bit (good x hx) (trace x hx i hi)

def LocalData : Prop :=
  ∀ (d : Nat), 188000 ≤ d → d ≤ 395000 →
    ∀ r : Dim, Allowed d r.1 → Allowed d r.2 →
    ∀ seen : List Nat, seen.Nodup → Small seen → seen.length < 2^7520 →
    ∃ (P : Nat → List Nat) (ts : List Tree), Marks P ∧ ts.length ≤ 2^30 ∧
      Cuts [r] (ts.map fun t => sq t.size) ∧
      ∀ t ∈ ts, 0 < t.size ∧ ∀ v < 2^30, EntryData P seen t v

theorem prepare_of_data (data : LocalData) : PrepareTask := by
  intro d lo hi r a b seen nd old cap
  obtain ⟨P,ts,m,few,coarse,each⟩ := data d lo hi r a b seen nd old cap
  exact ⟨P,ts,m,few,coarse.sound,fun t ht => prepare (each t ht).1 (each t ht).2⟩

#print axioms Cuts.sound
#print axioms prepare_of_data
end PSR
