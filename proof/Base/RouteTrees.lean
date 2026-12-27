import UseLevel

namespace PSR.Routes
open Words Example

/-- No choices on words outside the range affect the proof. -/
theorem one_tree {P : Nat → List Nat} {M R r : Nat} {U : Nat → Prop}
    (ready : Library 30 1 M P U) (pos : 0 < R) (small : R < 2^395001)
    (dvd : r*M ∣ R) {seen : List Nat} (fresh : ∀ s ∈ seen, ¬r ∣ s) :
    ∃ t : Tree, t.size = R ∧ Prepared P seen t := by
  have all (v : Nat) (hv : v < 2^30) :
      ∃ xs, ∃ f, Output 30 1 P U v f 0 R r xs := by
    obtain ⟨f,_,get⟩ := ready v hv
    obtain ⟨xs,h⟩ := get 0 (by decide) R r pos dvd
    exact ⟨xs,f,h⟩
  let emit (v : Nat) := if h : v < 2^30 then Classical.choose (all v h) else []
  have use (v : Nat) (h : v < 2^30) : ∃ f, Output 30 1 P U v f 0 R r (emit v) := by
    unfold emit
    rw [dite_eq_left h]
    exact Classical.choose_spec (all v h)
  refine ⟨⟨R,emit⟩,rfl,pos,?_,?_,?_,?_,?_,?_⟩
  · intro v hv
    obtain ⟨_,o⟩ := use v hv
    exact o.cut
  · intro v hv
    obtain ⟨_,o⟩ := use v hv
    exact o.nd
  · intro v hv s hs old
    obtain ⟨_,o⟩ := use v hv
    exact fresh s old (o.sizes _ hs).2.2
  · intro v hv s hs
    obtain ⟨_,o⟩ := use v hv
    exact ⟨(o.sizes _ hs).1,Nat.lt_of_le_of_lt (o.sizes _ hs).2.1 small⟩
  · intro v hv
    obtain ⟨_,o⟩ := use v hv
    exact o.bound
  · intro v hv
    obtain ⟨_,o⟩ := use v hv
    exact o.bits

def Available (P : Nat → List Nat) (seen : List Nat) (m : Nat) :=
  ∃ r M U, m = r*M ∧ (∀ s ∈ seen, ¬r ∣ s) ∧ Tables 30 1 M P U

theorem batch {P : Nat → List Nat} {seen : List Nat} {m : Nat}
    (table : Available P seen m) (sizes : List Nat)
    (valid : ∀ s ∈ sizes, 0 < s ∧ s*m < 2^395001) (pos : 0 < m) :
    ∃ ts : List Tree, ts.map Tree.size = sizes.map (fun s => s*m) ∧
      ∀ t ∈ ts, Prepared P seen t := by
  obtain ⟨r,M,U,rfl,old,cert⟩ := table
  have library := library_of_tables cert
  induction sizes with
  | nil => exact ⟨[],rfl,by simp⟩
  | cons s ss ih =>
    obtain ⟨p,h⟩ := valid _ List.mem_cons_self
    obtain ⟨t,e,ok⟩ := one_tree library (Nat.mul_pos p pos) h ⟨s,Nat.mul_comm _ _⟩ old
    obtain ⟨ts,ids,rest⟩ := ih (fun q hq => valid _ (List.mem_cons_of_mem _ hq))
    refine ⟨t::ts,by rw [List.map_cons,List.map_cons,ids,e],?_⟩
    intro u hu
    rcases List.mem_cons.mp hu with rfl|mem
    · exact ok
    · exact rest _ mem

/-- The remaining Euclidean assertion is purely numerical. The two
ordinary rectangles may use equal sizes in their coarse decompositions. -/
def Coarse : Prop :=
  ∀ w y : Nat, 10 ≤ w → w ≤ y → y < 2*w → y < 2^395001 →
    ∃ a b, w = a+b ∧
      (Euclidean.run y a).length + (Euclidean.run y b).length ≤ 2^26

def Placed (P : Nat → List Nat) (seen : List Nat) (r : Dim) :=
  ∃ ts : List Tree, Refines [r] (ts.map fun t => sq t.size) ∧
    ts.length ≤ 2^26 ∧ ∀ t ∈ ts, Prepared P seen t

theorem piece {P : Nat → List Nat} {seen : List Nat} {m w y : Nat} (coarse : Coarse)
    (table : Available P seen m) (pos : 0 < m) (v : Bool)
    (lo : 10 ≤ w) (le : w ≤ y) (ratio : y < 2*w) (sm : y*m < 2^395001) :
    Placed P seen (zoom m (orient v y w)) := by
  have ym : y ≤ y*m := Nat.le_mul_of_pos_right y pos
  obtain ⟨a,b,rfl,len⟩ := coarse w y lo le ratio (Nat.lt_of_le_of_lt ym sm)
  let sizes := Euclidean.run y a ++ Euclidean.run y b
  have h (s : Nat) (hs : s ∈ sizes) : 0 < s ∧ s*m < 2^395001 := by
    have z : 0 < s ∧ s ≤ y := by
      rcases List.mem_append.mp hs with ha|hb
      · obtain ⟨p,q⟩ := Euclidean.lengths ha
        exact ⟨p,by omega⟩
      · obtain ⟨p,q⟩ := Euclidean.lengths hb
        exact ⟨p,by omega⟩
    exact ⟨z.1,Nat.lt_of_le_of_lt (Nat.mul_le_mul_right m z.2) sm⟩
  obtain ⟨ts,eq,ok⟩ := batch table sizes h pos
  refine ⟨ts,?_,?_,ok⟩
  · change Refines _ (ts.map (sq ∘ Tree.size))
    rw [← List.map_map,eq]
    simpa only [List.map_map,List.map_cons,List.map_nil,Function.comp_def,sq,zoom,sizes]
      using (Euclidean.coarse a b y v).scaled pos
  · have l := congrArg List.length eq
    rw [List.length_map,List.length_map] at l
    rw [l]
    unfold sizes
    rwa [List.length_append]

#print axioms one_tree
#print axioms batch
#print axioms piece
end PSR.Routes
