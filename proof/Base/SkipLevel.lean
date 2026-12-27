import Siblings

namespace PSR.Routes
open EndRows Markers Words Euclidean

structure Ordinary (p : Nat) : Prop where
  data : ∃ a b, p = a+b ∧ 0 < a ∧ a < b ∧ b < 524288 ∧ (children a b).length ≤ 90

/-- V includes every marker that may occur below this level, including
terminal ones. The full pool P 0 may also contain other groups. -/
structure Level (l slots M N : Nat) (P : Nat → List Nat) (V : Nat → Prop)
    (g : Nat → Nat) : Prop where
  capacity : slots ≤ 90
  keep : N ∣ M
  high : ∀ j < l+1, ∀ p ∈ P j, Large p
  clean : ∀ q ∈ P 0, ¬V q
  names : Names slots (fun q => q ∈ P 0) g
  later : ∀ i < slots, ∀ j < l, ∀ q ∈ P (j+1), q ≠ g i
  stock : ∀ i < slots, g i * N ∣ M
  cut : ∀ i < slots, Ordinary (g i)

def addPool (P : Nat → List Nat) (V : Nat → Prop) (p : Nat) := p ∈ P 0 ∨ V p
def tailPools (P : Nat → List Nat) (j : Nat) := P (j+1)

variable {l slots M N v : Nat} {P : Nat → List Nat} {V : Nat → Prop} {g f : Nat → Nat}

theorem pass_pool (level : Level l slots M N P V g) : Outside V (P 0) :=
  fun p hp => ⟨level.high 0 (Nat.zero_lt_succ _) p hp,level.clean p hp⟩

theorem next_valid (level : Level l slots M N P V g) (names : Names 90 V f) :
    Names slots (addPool P V) f := by
  have sub (i : Nat) (h : i < slots) : i < 90 := Nat.lt_of_lt_of_le h level.capacity
  refine ⟨?_,fun i hi j hj => names.separate i (sub i hi) j (sub j hj)⟩
  intro i hi
  obtain ⟨lu,m⟩ := names.valid i (sub i hi)
  exact ⟨lu,Or.inr m⟩

theorem skip_level (level : Level l slots M N P V g) (zero : v%2 = 0)
    (src : Source l 90 N (tailPools P) V (v/2) f) :
    Source (l+1) slots M P (addPool P V) v f := by
  intro i hi R r pos dvd
  have keep : r*N ∣ R := by
    obtain ⟨z,e⟩ := dvd
    obtain ⟨k,u⟩ := level.keep
    exact ⟨k*z,by rw [e,u];ac_rfl⟩
  obtain ⟨xs,x⟩ := src i (Nat.lt_of_lt_of_le hi level.capacity) R r pos keep
  refine ⟨xs,x.cut,x.nd,?_,x.sizes,?_,?_,?_⟩
  · apply Nat.le_trans x.bound
    unfold budget
    rw [Nat.pow_succ]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))
  · intro s hs j hj
    cases j with
    | zero =>
      rw [digit,zero]
      exact x.rest s hs _ (pass_pool level)
    | succ j => exact x.bits s hs j (by omega)
  · exact fun s hs k hk => x.head s hs k (Nat.lt_of_lt_of_le hk level.capacity)
  · intro s hs B out
    exact x.rest s hs B (fun q hq =>
      ⟨(out q hq).1,fun bad => (out q hq).2 (Or.inr bad)⟩)

theorem ordinary_info {p : Nat} (h : Ordinary p) (d : Nat) (pos : 0 < d) :
    ∃ ts : List Nat, ts.length ≤ 90 ∧ (∀ t ∈ ts, Short t) ∧
      Refines [sq (p*d)] (ts.map fun t => sq (t*d)) := by
  obtain ⟨a,b,rfl,pa,lt,small,n⟩ := h.data
  refine ⟨children a b,n,?_,?_⟩
  · intro t ht
    obtain ⟨x,y⟩ := children_bound pa lt ht
    exact ⟨x,Nat.lt_of_le_of_lt y small⟩
  · simpa only [List.map_cons,List.map_nil,List.map_map,Function.comp_def,sq,zoom]
      using (marked_split a b).scaled pos

#print axioms next_valid
#print axioms skip_level
#print axioms ordinary_info
end PSR.Routes
