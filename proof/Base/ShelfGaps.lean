import Synthesis

namespace PSR
open ScaleStock Transfer Shelves

def RegularGaps (G : Nat) (xs : List Dim) :=
  ∀ b ∈ xs, G ≤ b.1 ∧ b.1 ≤ 2*G ∧ G ≤ b.2 ∧ b.2 ≤ 2*G

theorem bounded_strips {g a : Nat} (pos : 0 < g) (enough : g ≤ a) :
    ∃ xs : List Nat, xs.sum = a ∧ ∀ x ∈ xs, g ≤ x ∧ x ≤ 2*g := by
  have mod := Nat.mod_lt a pos
  have q : 0 < a/g := Nat.div_pos enough pos
  refine ⟨(g + a%g)::List.replicate (a/g-1) g, ?_,?_⟩
  · rw [List.sum_cons,List.sum_replicate_nat]
    have e : (a/g-1)*g+g = a/g*g := by
      rw [← Nat.succ_mul,show (a/g-1).succ = a/g by omega]
    have := Nat.div_add_mod' a g
    omega
  · intro x hx
    rcases List.mem_cons.mp hx with rfl|h
    · omega
    · obtain ⟨_,rfl⟩ := List.mem_replicate.mp h
      omega

theorem regular_cut {g : Nat} {r : Dim} (pos : 0 < g) (size : g ≤ r.1 ∧ g ≤ r.2) :
    ∃ ys, RegularGaps g ys ∧ Cuts [r] ys := by
  obtain ⟨xs,ex,hx⟩ := bounded_strips pos size.1
  obtain ⟨ys,ey,hy⟩ := bounded_strips pos size.2
  have c := Cuts.grid xs ys
  rw [ex,ey] at c
  refine ⟨_,?_,c⟩
  intro b hb
  obtain ⟨x,mx,h⟩ := List.mem_flatMap.mp hb
  obtain ⟨y,my,rfl⟩ := List.mem_map.mp h
  exact ⟨(hx x mx).1,(hx x mx).2,hy y my⟩

theorem normalize_gaps {g : Nat} {xs : List Dim} (pos : 0 < g) (ok : Wide g xs) :
    ∃ ys, RegularGaps g ys ∧ Cuts xs ys := by
  induction xs with
  | nil => exact ⟨[],fun _ h => by simp at h,.order (.refl _)⟩
  | cons r rs ih =>
    obtain ⟨x,hx,cx⟩ := regular_cut pos (ok _ List.mem_cons_self)
    obtain ⟨y,hy,cy⟩ := ih (fun b hb => ok b (List.mem_cons_of_mem _ hb))
    exact ⟨x++y,fun b hb => (List.mem_append.mp hb).elim (hx b) (hy b),cx.join cy⟩

theorem count_gaps {g : Nat} {xs : List Dim} (ok : RegularGaps g xs) :
    xs.length*g^2 ≤ area xs := by
  induction xs with
  | nil => simp [area]
  | cons r rs ih =>
    obtain ⟨a,_,b,_⟩ := ok _ List.mem_cons_self
    rw [List.length_cons,Nat.succ_mul,Nat.add_comm (rs.length*_)]
    exact Nat.add_le_add (show g^2 ≤ r.1*r.2 by rw [Nat.pow_two]; exact Nat.mul_le_mul a b)
      (ih (fun x hx => ok x (List.mem_cons_of_mem _ hx)))

namespace Example

theorem gap_pos : 0 < gapScale := by
  have t (d : Nat) : 0 < powTwo d := by rw [powTwo_eq];exact Nat.pow_pos (by decide)
  have l (d : Nat) (pos : 0 < d) : 0 < flowLength d := by
    rw [flowLength_eq,L];exact Nat.mul_pos pos (Nat.pow_pos (by decide))
  exact Nat.mul_pos (Nat.mul_pos (by decide) (t _)) (l _ (by decide))

structure ShelfResult {js : LabelList} (v : Plan js) (xs : List Dim) : Prop where
  sizes : RegularGaps gapScale xs
  count : xs.length * gapScale^2 ≤ area xs
  budget : area (v.boards.map Board.size) + area xs = w*h
  placed : Refines [(w,h)] (v.boards.map Board.size ++ xs)

theorem actual_shelf {js : LabelList} (v : Plan js) : ∃ xs, ShelfResult v xs := by
  obtain ⟨raw,large,_,ready⟩ := shelf_exists v.margin
  obtain ⟨xs,h,c⟩ := normalize_gaps gap_pos large
  have placed := ready.trans (c.sound.left _)
  have total := (placed.run (fills_box _)).area_eq
  rw [add_areas] at total
  dsimp only at total
  exact ⟨xs,h,count_gaps h,total,placed⟩

/-- This list depends on the plan alone. It is fixed before the demand and banks. -/
noncomputable def actualGaps {js : LabelList} (v : Plan js) : List Dim :=
  Classical.choose (actual_shelf v)

theorem actual_spec {js : LabelList} (v : Plan js) : ShelfResult v (actualGaps v) :=
  Classical.choose_spec (actual_shelf v)

/-- No allocation for arbitrary abstract lists of gaps is required. -/
def ForShelf {js : LabelList} (v : Plan js) : Prop :=
  ∃ (m : Demand) (a : Account) (carry : List Request) (s : Banks m (keys stages v.ts) a carry),
    Cuts (v.sites ++ v.holes ++ actualGaps v)
      (initial (keys stages v.ts) a carry ++ s.edges.flatMap (fun e => (s.bank e).bays))

def ShelfData : Prop := ∀ js, Examples js → ∃ v : Plan js, ForShelf v

theorem prior_is_sufficient (all : GlobalData) : ShelfData := by
  intro js h
  obtain ⟨v,ok⟩ := all js h
  have s := actual_spec v
  exact ⟨v,ok _ (fun b hb => ⟨(s.sizes b hb).1,(s.sizes b hb).2.2.1⟩) s.budget⟩

theorem outer_of_shelf (data : ShelfData) : ExternalTask := by
  intro js unique pos length bound sum
  obtain ⟨v,m,a,carry,s,c⟩ := data js ⟨unique,pos,length,bound,sum⟩
  obtain ⟨es,paid,e⟩ := distribute m s
  have nd := unique_keys (ds:=stages) (range_unique ..) v.usable.unique
  obtain ⟨jobs,ok,stage⟩ := final_rooms nd paid v.usable.positive
  rw [e] at stage
  have contents := (board_cut v.boards).trans (Refines.perm v.inventory)
  refine ⟨v.p,v.ts,jobs,v.usable,ok,(actual_spec v).placed.trans
    ((contents.right (actualGaps v)).trans ?_)⟩
  rw [List.append_assoc]
  exact (c.sound.trans stage).left _

/-- The reduced hypothesis concerns one chosen, physically realizable list of
shelf gaps. Internal holes of boards still occur separately in the plan. -/
theorem rectangle_of_shelf_data (grids : Nine.GridData) (plans : ShelfData) :
    FullRectangle n w h :=
  closed_equivalence.mpr (reduce
    (Words.inside_of_prepare (prepare_of_data (Nine.local_data grids))) (outer_of_shelf plans))

#print axioms actual_shelf
#print axioms actual_spec
#print axioms prior_is_sufficient
#print axioms outer_of_shelf
#print axioms rectangle_of_shelf_data
#check rectangle_of_shelf_data
end Example
end PSR
