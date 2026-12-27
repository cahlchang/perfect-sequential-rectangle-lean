import Congruence

namespace PSR.Nine
open Words ScaleStock Example Residues

def family (t : Tree) (P : Nat → List Nat) (seen : List Nat) :=
  0 < t.size ∧ ∀ v < 2^30, EntryData P seen t v

def Chunks (P : Nat → List Nat) (seen : List Nat) (r : Dim) :=
  ∃ (a b y t : Nat) (v : Bool) (ts : List Tree),
    0 < t ∧ r = zoom t (orient v y (a+b)) ∧
    ts.map Tree.size = (Euclidean.run y a ++ Euclidean.run y b).map (fun s => s*t) ∧
    (Euclidean.run y a).length + (Euclidean.run y b).length ≤ 2^26 ∧
    ∀ q ∈ ts, family q P seen

theorem chunk_cut {P : Nat → List Nat} {seen : List Nat} {r : Dim}
    (h : Chunks P seen r) :
    ∃ ts : List Tree, Cuts [r] (ts.map fun t => sq t.size) ∧
      ts.length ≤ 2^26 ∧ ∀ q ∈ ts, family q P seen := by
  obtain ⟨a,b,y,t,v,ts,pos,e,eq,len,all⟩ := h
  refine ⟨ts,?_,?_,all⟩
  · change Cuts [r] (ts.map (sq ∘ Tree.size))
    rw [e, ← List.map_map,eq]
    simpa only [List.map_map, List.map_cons, List.map_nil, Function.comp_def, sq, zoom] using
      (Cuts.coarse a b y v).enlarge pos
  · have z := congrArg List.length eq
    rw [List.length_map,List.length_map,List.length_append] at z
    omega

theorem splice {P : Nat → List Nat} {seen : List Nat} {xs : List Dim}
    (h : ∀ r ∈ xs, Chunks P seen r) :
    ∃ ts : List Tree, Cuts xs (ts.map fun t => sq t.size) ∧
      ts.length ≤ xs.length * 2^26 ∧ ∀ q ∈ ts, family q P seen := by
  induction xs with
  | nil => exact ⟨[],.order (.refl _),by simp,by simp⟩
  | cons r xs ih =>
    obtain ⟨l,pl,bl,al⟩ := chunk_cut (h _ List.mem_cons_self)
    obtain ⟨u,pu,bu,au⟩ := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
    refine ⟨l++u,by rw [List.map_append]; exact pl.join pu,?_,
      fun x hx => (List.mem_append.mp hx).elim (al x) (au x)⟩
    rw [List.length_append,List.length_cons,Nat.succ_mul]
    omega

theorem third {a b c p q : Nat} (nd : [a,b,c].Nodup) (u : p ∈ [a,b,c])
    (v : q ∈ [a,b,c]) : ∃ k ∈ [a,b,c], k ≠ p ∧ k ≠ q := by
  simp at nd u v ⊢
  omega

def Near (M d x : Nat) := d/3 < x+M ∧ x ≤ d/3 + 2*M

structure Grid (r : Dim) (seen : List Nat) where
  a : Nat
  b : Nat
  c : Nat
  P : Nat → List Nat
  marks : Marks P
  distinct : [a,b,c].Nodup
  coprime : CoprimeList [a,b,c]
  pos : 0 < [a,b,c].prod
  fitsX : [a,b,c].prod ≤ r.1/3
  fitsY : [a,b,c].prod ≤ r.2/3
  localCuts : ∀ x y m, Near [a,b,c].prod r.1 x → Near [a,b,c].prod r.2 y →
    m ∈ [a,b,c] → m ∣ x → m ∣ y → Chunks P seen (x,y)

theorem local_from_grid {r : Dim} {seen : List Nat} (v : Grid r seen) :
    ∃ (P : Nat → List Nat) (ts : List Tree), Marks P ∧ ts.length ≤ 2^30 ∧
      Cuts [r] (ts.map fun t => sq t.size) ∧ ∀ t ∈ ts, family t P seen := by
  let l := [v.a,v.b,v.c]
  obtain ⟨x,y,cx,cy,div⟩ := rectangle (ps:=[v.a,v.b]) (z:=v.c) (w:=r.1) (h:=r.2)
    v.distinct v.coprime v.pos v.fitsX v.fitsY
  have each : ∀ s ∈ cart (l.map x) (l.map y), Chunks v.P seen s := by
    intro s hs
    obtain ⟨i,hi,mem⟩ := List.mem_flatMap.mp hs
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp mem
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hi
    obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hj
    obtain ⟨k,hk,ku,kz⟩ := third v.distinct hu hz
    exact v.localCuts _ _ k ⟨cx.lower _ hu,cx.upper _ hu⟩ ⟨cy.lower _ hz,cy.upper _ hz⟩
      hk (cx.divides _ hu k hk ku) (cy.divides _ hz k hk kz)
  obtain ⟨ts,ps,len,ok⟩ := splice each
  have n : (cart (l.map x) (l.map y)).length = 9 := rfl
  rw [n] at len
  exact ⟨v.P,ts,v.marks,Nat.le_trans len (by decide),div.follow ps,ok⟩

def GridData : Prop :=
  ∀ (d : Nat), 188000 ≤ d → d ≤ 395000 →
    ∀ r : Dim, Allowed d r.1 → Allowed d r.2 →
    ∀ seen : List Nat, seen.Nodup → Small seen → seen.length < 2^7520 →
      Nonempty (Grid r seen)

theorem local_data (h : GridData) : LocalData := by
  intro d lo hi r a b seen nd small cap
  obtain ⟨g⟩ := h d lo hi r a b seen nd small cap
  exact local_from_grid g

#print axioms local_from_grid
#print axioms local_data
end PSR.Nine
