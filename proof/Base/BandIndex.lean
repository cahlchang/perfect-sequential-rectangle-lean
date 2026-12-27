import BandScales
import Supply

namespace PSR.Band

open ScaleCube ScalePairFlow ScaleNetwork ScaleIterated ScaleFiberBalance

theorem map_nodup_injOn {α β : Type} {xs : List α} {f : α → β} (nd : xs.Nodup)
    (inj : ∀ a ∈ xs, ∀ b ∈ xs, f a = f b → a = b) : (xs.map f).Nodup := by
  induction xs with
  | nil => exact List.nodup_nil
  | cons x xs ih =>
    obtain ⟨absent, rest⟩ := List.nodup_cons.mp nd
    apply List.nodup_cons.mpr
    refine ⟨?_, ih rest (fun a ha b hb => inj a (List.mem_cons_of_mem x ha) b (List.mem_cons_of_mem x hb))⟩
    intro mem
    obtain ⟨y, hy, eq⟩ := List.mem_map.mp mem
    have e := inj y (List.mem_cons_of_mem x hy) x List.mem_cons_self eq
    exact absent (e ▸ hy)

def productList {α β : Type} (xs : List α) (ys : List β) : List (α × β) :=
  xs.flatMap fun x => ys.map fun y => (x,y)

theorem mem_productList {α β : Type} {xs : List α} {ys : List β} {x : α} {y : β} :
    (x,y) ∈ productList xs ys ↔ x ∈ xs ∧ y ∈ ys := by
  constructor
  · intro mem
    obtain ⟨a, ha, ma⟩ := List.mem_flatMap.mp mem
    obtain ⟨b, hb, eq⟩ := List.mem_map.mp ma
    cases eq
    exact ⟨ha, hb⟩
  · rintro ⟨hx, hy⟩
    exact List.mem_flatMap.mpr ⟨x, hx, List.mem_map.mpr ⟨y, hy, rfl⟩⟩

theorem length_productList {α β : Type} (xs : List α) (ys : List β) :
    (productList xs ys).length = xs.length*ys.length := by
  induction xs with
  | nil => simp [productList]
  | cons x xs ih =>
    rw [productList, List.flatMap_cons, List.length_append, List.length_map,
      ← productList, ih, List.length_cons, Nat.add_mul, Nat.one_mul, Nat.add_comm]

theorem productList_nodup {α β : Type} {xs : List α} {ys : List β}
    (nx : xs.Nodup) (ny : ys.Nodup) : (productList xs ys).Nodup := by
  apply PSR.distinct_flat nx
  · intro x _
    exact map_nodup_injOn ny (fun a _ b _ e => congrArg Prod.snd e)
  · intro a _ b _ x ha hb
    obtain ⟨_, _, eqA⟩ := List.mem_map.mp ha
    obtain ⟨_, _, eqB⟩ := List.mem_map.mp hb
    exact congrArg Prod.fst (eqA.trans eqB.symm)

theorem sum_productList {α β : Type} (xs : List α) (ys : List β) (f : α × β → Int) :
    ((productList xs ys).map f).sum =
      (xs.map fun a => (ys.map fun b => f (a,b)).sum).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [productList, List.flatMap_cons, List.map_append, List.sum_append, List.map_map,
      List.map_cons, List.sum_cons]
    rw [← productList]
    exact congrArg ((ys.map fun b => f (x,b)).sum + ·) ih

def cubeList : (d : Nat) → List (Vertex d)
  | 0 => [()]
  | d+1 => productList [false,true] (cubeList d)

theorem cubeList_length (d : Nat) : (cubeList d).length = 2^d := by
  induction d with
  | zero => rfl
  | succ d ih =>
    rw [cubeList, length_productList, ih, Nat.pow_succ, Nat.mul_comm]
    rfl

theorem cubeList_nodup (d : Nat) : (cubeList d).Nodup := by
  induction d with
  | zero => simp [cubeList]
  | succ d ih => exact productList_nodup (by decide : ([false,true] : List Bool).Nodup) ih

theorem cubeList_mem (d : Nat) (v : Vertex d) : v ∈ cubeList d := by
  induction d with
  | zero => cases v; exact List.mem_cons_self
  | succ d ih =>
    obtain ⟨a, v⟩ := v
    exact mem_productList.mpr ⟨by cases a <;> simp, ih v⟩

theorem cubeList_sum (d : Nat) (u : Vertex d → Int) :
    ((cubeList d).map u).sum = vertexSum d u := by
  induction d with
  | zero => simp [cubeList, vertexSum]
  | succ d ih =>
    rw [cubeList, sum_productList, vertexSum]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Int.add_zero, ih]

def pointList (d : Nat) : List (Point d) :=
  productList (cubeList d) [false,true]

theorem pointList_length (d : Nat) : (pointList d).length = 2^(d+1) := by
  rw [pointList, length_productList, cubeList_length, Nat.pow_succ]
  rfl

theorem pointList_nodup (d : Nat) : (pointList d).Nodup :=
  productList_nodup (cubeList_nodup d) (by decide)

theorem pointList_mem (d : Nat) (p : Point d) : p ∈ pointList d := by
  obtain ⟨v, b⟩ := p
  exact mem_productList.mpr ⟨cubeList_mem d v, by cases b <;> simp⟩

theorem pointList_sum (d : Nat) (u : Point d → Int) :
    ((pointList d).map u).sum = whole d (fun v a => u (v,a)) := by
  rw [pointList, whole, sum_productList, ← cubeList_sum]
  simp

def primeList (d : Nat) : (k : Nat) → List (PrimePoint d k)
  | 0 => [()]
  | k+1 => productList (primeList d k) (pointList d)

theorem primeList_length (d k : Nat) : (primeList d k).length = (2^(d+1))^k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [primeList, length_productList, ih, pointList_length]
    exact (Nat.pow_succ _ _).symm

theorem primeList_nodup (d k : Nat) : (primeList d k).Nodup := by
  induction k with
  | zero => simp [primeList]
  | succ k ih => exact productList_nodup ih (pointList_nodup d)

theorem primeList_mem (d k : Nat) (x : PrimePoint d k) : x ∈ primeList d k := by
  induction k with
  | zero => cases x; exact List.mem_cons_self
  | succ k ih =>
    obtain ⟨x, p⟩ := x
    exact mem_productList.mpr ⟨ih x, pointList_mem d p⟩

theorem primeList_sum (d k : Nat) (u : PrimePoint d k → Int) :
    ((primeList d k).map u).sum = primeSum d k u := by
  induction k with
  | zero => simp [primeList, primeSum]
  | succ k ih =>
    rw [primeList, sum_productList, primeSum, ← ih]
    simp only [pointList_sum]

def topList (d l : Nat) : List (TopVertex d l) :=
  productList (primeList d 31) (pointList l)

theorem topList_length (d l : Nat) : (topList d l).length = 2^((d+1)*31+(l+1)) := by
  rw [topList, length_productList, primeList_length, pointList_length, ← Nat.pow_mul, ← Nat.pow_add]

theorem topList_nodup (d l : Nat) : (topList d l).Nodup :=
  productList_nodup (primeList_nodup d 31) (pointList_nodup l)

theorem topList_mem (d l : Nat) (x : TopVertex d l) : x ∈ topList d l := by
  obtain ⟨x,p⟩ := x
  exact mem_productList.mpr ⟨primeList_mem d 31 x, pointList_mem l p⟩

theorem topList_sum (d l : Nat) (u : TopVertex d l → Int) :
    ((topList d l).map u).sum = primeSum d 31 (fun x => whole l (fun v a => u (x,v,a))) := by
  rw [topList, sum_productList, ← primeList_sum]
  simp only [pointList_sum]

def cubeRank : (d : Nat) → Vertex d → Nat
  | 0, _ => 0
  | d+1, (b,v) => 2*cubeRank d v + b.toNat

theorem bool_toNat_le (b : Bool) : b.toNat ≤ 1 := by cases b <;> decide

theorem bool_toNat_inj {a b : Bool} (h : a.toNat=b.toNat) : a=b := by
  cases a <;> cases b <;> simp_all [Bool.toNat]

theorem cubeRank_lt (d : Nat) (v : Vertex d) : cubeRank d v < 2^d := by
  induction d with
  | zero => exact Nat.zero_lt_one
  | succ d ih =>
    obtain ⟨b,v⟩ := v
    have hv := ih v
    have hb := bool_toNat_le b
    rw [cubeRank, Nat.pow_succ]
    omega

theorem cubeRank_inj (d : Nat) {v w : Vertex d} (eq : cubeRank d v = cubeRank d w) : v=w := by
  induction d with
  | zero => cases v; cases w; rfl
  | succ d ih =>
    obtain ⟨a,v⟩ := v
    obtain ⟨b,w⟩ := w
    rw [cubeRank, cubeRank] at eq
    have ha := bool_toNat_le a
    have hb := bool_toNat_le b
    have e₁ : a=b := bool_toNat_inj (by omega)
    have e₂ : v=w := ih (by omega)
    exact Prod.ext e₁ e₂

theorem binary_split (i : Nat) : ∃ b : Bool, 2*(i/2)+b.toNat=i := by
  let b := i%2=1
  have h := Nat.mod_add_div i 2
  by_cases hh : b
  · refine ⟨true, ?_⟩
    change i%2=1 at hh
    change 2*(i/2)+1=i
    omega
  · refine ⟨false, ?_⟩
    change i%2≠1 at hh
    change 2*(i/2)+0=i
    omega

theorem cubeRank_hit (d i : Nat) (hi : i < 2^d) : ∃ v, cubeRank d v=i := by
  induction d generalizing i with
  | zero => exact ⟨(), by change 0=i; omega⟩
  | succ d ih =>
    rw [Nat.pow_succ] at hi
    obtain ⟨v,eq⟩ := ih (i/2) (by omega)
    obtain ⟨b,hb⟩ := binary_split i
    exact ⟨(b,v), by rw [cubeRank,eq,hb]⟩

def pointRank (d : Nat) (x : Point d) : Nat := 2*cubeRank d x.1 + x.2.toNat

theorem pointRank_lt (d : Nat) (x : Point d) : pointRank d x < 2^(d+1) := by
  have h := cubeRank_lt d x.1
  have hb := bool_toNat_le x.2
  rw [pointRank, Nat.pow_succ]
  omega

theorem pointRank_inj (d : Nat) {x y : Point d} (e : pointRank d x = pointRank d y) : x=y := by
  have hx := bool_toNat_le x.2
  have hy := bool_toNat_le y.2
  unfold pointRank at e
  exact Prod.ext (cubeRank_inj d (by omega)) (bool_toNat_inj (by omega))

theorem pointRank_hit (d i : Nat) (h : i < 2^(d+1)) : ∃ x, pointRank d x=i := by
  rw [Nat.pow_succ] at h
  obtain ⟨v,hv⟩ := cubeRank_hit d (i/2) (by omega)
  obtain ⟨b,hb⟩ := binary_split i
  exact ⟨(v,b), by rw [pointRank]; simpa only [hv] using hb⟩

end PSR.Band
