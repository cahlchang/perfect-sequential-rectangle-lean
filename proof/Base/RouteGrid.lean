import RouteTrees
import ShelfGaps

namespace PSR.Routes
open Words Residues Nine ScaleStock Example
set_option exponentiation.threshold 400000
set_option maxRecDepth 2048

/-- This supply has no geometric hypotheses. The moduli can depend on the
already used lengths, but not on which of the nine cells is selected. -/
structure Pack (seen : List Nat) where
  a : Nat
  b : Nat
  c : Nat
  P : Nat → List Nat
  marks : Marks P
  distinct : [a,b,c].Nodup
  co : CoprimeList [a,b,c]
  pos : 0 < [a,b,c].prod
  room : 64*[a,b,c].prod ≤ 2^188000
  tables : ∀ m ∈ [a,b,c], Available P seen m

def Packs : Prop :=
  ∀ seen : List Nat, seen.Nodup → Small seen → seen.length < 2^7520 → Nonempty (Pack seen)

theorem permute_cap {a b c m : Nat} (h : m ∈ [a,b,c]) (p : 0 < [a,b,c].prod) :
    0 < m ∧ m ≤ [a,b,c].prod := by
  have dv : m ∣ [a,b,c].prod := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    simp only [List.prod_cons,List.prod_nil,Nat.mul_one]
    rcases h with rfl|rfl|rfl
    · exact ⟨_,rfl⟩
    · exact ⟨a*c,by ac_rfl⟩
    · exact ⟨a*b,by ac_rfl⟩
  exact ⟨Nat.pos_of_dvd_of_pos dv p,Nat.le_of_dvd p dv⟩

theorem low {d x : Nat} (h : Allowed d x) : 2^d ≤ x := by
  rcases h with rfl|⟨j,_,rfl⟩
  · exact Nat.le_refl _
  · exact Nat.le_add_right _ _

theorem limits {M W H x y k : Nat}
    (cap : 64*M ≤ k) (a : k ≤ W) (b : k ≤ H)
    (c : W+W ≤ 3*k) (d : H+H ≤ 3*k)
    (u : Near M W x) (v : Near M H y) :
    10*M ≤ x ∧ 10*M ≤ y ∧ x < 2*y ∧ y < 2*x ∧ x < k ∧ y < k := by
  unfold Near at *
  omega

theorem order_cut {P : Nat → List Nat} {seen : List Nat} {m w y : Nat} (coarse : Coarse)
    (table : Available P seen m) (pos : 0 < m) (v : Bool)
    (lo : 10*m ≤ w) (le : w ≤ y) (ratio : y < 2*w) (sm : y < 2^395001)
    (u : m ∣ w) (z : m ∣ y) : Placed P seen (orient v y w) := by
  obtain ⟨w,rfl⟩ := u
  obtain ⟨y,rfl⟩ := z
  have hw : 10 ≤ w := Nat.le_of_mul_le_mul_right (by rwa [Nat.mul_comm w m]) pos
  have hy : w ≤ y := Nat.le_of_mul_le_mul_left le pos
  have upper : y < 2*w := by
    apply Classical.byContradiction
    intro bad
    have h := Nat.mul_le_mul_left m (show 2*w ≤ y by omega)
    rw [Nat.mul_left_comm] at h
    omega
  rw [Nat.mul_comm m y] at sm
  have result := piece coarse table pos v hw hy upper sm
  cases v <;> simpa only [orient,zoom,Bool.false_eq_true,ite_false,ite_true,
    Nat.mul_comm w m,Nat.mul_comm y m] using result

theorem join_cuts {P : Nat → List Nat} {seen : List Nat} {xs : List Dim}
    (all : ∀ r ∈ xs, Placed P seen r) :
    ∃ ts : List Tree, Refines xs (ts.map fun t => sq t.size) ∧
      ts.length ≤ xs.length*2^26 ∧ ∀ t ∈ ts, Prepared P seen t := by
  induction xs with
  | nil => exact ⟨[],Refines.refl [],by simp,by simp⟩
  | cons r xs ih =>
    obtain ⟨l,pl,bl,al⟩ := all _ List.mem_cons_self
    obtain ⟨u,pu,bu,au⟩ := ih (fun x hx => all x (List.mem_cons_of_mem _ hx))
    refine ⟨l++u,by rw [List.map_append];exact pl.append pu,?_,
      fun x hx => (List.mem_append.mp hx).elim (al x) (au x)⟩
    rw [List.length_append,List.length_cons,Nat.succ_mul]
    omega

theorem from_packs (coarse : Coarse) (packs : Packs) : PrepareTask := by
  intro d lo hi r w h seen nd old n
  obtain ⟨v⟩ := packs seen nd old n
  let ls := [v.a,v.b,v.c]
  have cap : 64*ls.prod ≤ 2^d :=
    Nat.le_trans v.room (Nat.pow_le_pow_right (n:=2) (by decide) lo)
  have upper : 2^d ≤ 2^395001 := Nat.pow_le_pow_right (n:=2) (by decide) (by omega)
  have lw := low w
  have lh := low h
  have fw : ls.prod ≤ r.1/3 := by omega
  have fh : ls.prod ≤ r.2/3 := by omega
  obtain ⟨x,y,cx,cy,div⟩ := rectangle (ps:=[v.a,v.b]) (z:=v.c) (w:=r.1) (h:=r.2)
    v.distinct v.co v.pos fw fh
  have each : ∀ s ∈ cart (ls.map x) (ls.map y), Placed v.P seen s := by
    intro s hs
    obtain ⟨i,hi,mem⟩ := List.mem_flatMap.mp hs
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp mem
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hi
    obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hj
    obtain ⟨k,hk,ku,kz⟩ := third v.distinct hu hz
    obtain ⟨mp,ml⟩ := permute_cap hk v.pos
    have xu := cx.divides _ hu k hk ku
    have yz := cy.divides _ hz k hk kz
    obtain ⟨left,right,rx,ry,sx,sy⟩ := limits (x:=x u) (y:=y z) cap lw lh
      (allowed_max w) (allowed_max h) ⟨cx.lower _ hu,cx.upper _ hu⟩ ⟨cy.lower _ hz,cy.upper _ hz⟩
    rcases Nat.le_total (x u) (y z) with le|le
    · exact order_cut coarse (v.tables k hk) mp false (Nat.le_trans (Nat.mul_le_mul_left 10 ml) left)
        le ry (Nat.lt_of_lt_of_le sy upper) xu yz
    · exact order_cut coarse (v.tables k hk) mp true (Nat.le_trans (Nat.mul_le_mul_left 10 ml) right)
        le rx (Nat.lt_of_lt_of_le sx upper) yz xu
  obtain ⟨ts,placed,len,ok⟩ := join_cuts each
  have size : (cart (ls.map x) (ls.map y)).length = 9 := rfl
  rw [size] at len
  exact ⟨v.P,ts,v.marks,Nat.le_trans len (by decide),div.sound.trans placed,ok⟩

theorem rectangle_of_tables (coarse : Coarse) (packs : Packs) (plans : ShelfData) :
    FullRectangle n w h :=
  closed_equivalence.mpr (reduce (inside_of_prepare (from_packs coarse packs)) (outer_of_shelf plans))

#print axioms limits
#print axioms order_cut
#print axioms join_cuts
#print axioms from_packs
#print axioms rectangle_of_tables
#check rectangle_of_tables
end PSR.Routes
