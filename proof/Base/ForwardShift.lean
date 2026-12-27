import DemandMap

namespace PSR.Rim
open Transfer ScaleStock Band

def lows := List.range' 188000 207000
def upto (i : Nat) := List.range' 188000 (i-188000)
def up (k : Key) : Key := (k.1,k.2+1)
def rise (a : Account) (k : Key) := subtotal a k.1 (upto (k.2+1))

theorem in_lows {i : Nat} : i ∈ lows ↔ 188000 ≤ i ∧ i < top := by
  rw [lows,List.mem_range']
  unfold top
  constructor
  · rintro ⟨d,h,e⟩;omega
  · rintro ⟨l,h⟩;exact ⟨i-188000,by omega,by omega⟩

theorem in_stages {i : Nat} : i ∈ stages ↔ 188000 ≤ i ∧ i ≤ top := by
  refine ⟨stage_bounds,?_⟩
  rw [stages,List.mem_range']
  unfold top
  rintro ⟨l,h⟩;exact ⟨i-188000,by omega,by omega⟩

theorem both_keys {ts : List Nat} {k : Key} (h : k ∈ keys lows ts) :
    k ∈ book ts ∧ up k ∈ book ts := by
  obtain ⟨t,m⟩ := (keyed k).mp h
  obtain ⟨l,u⟩ := in_lows.mp m
  exact ⟨(keyed _).mpr ⟨t,in_stages.mpr ⟨l,Nat.le_of_lt u⟩⟩,
    (keyed _).mpr ⟨t,in_stages.mpr ⟨Nat.le_succ_of_le l,u⟩⟩⟩

theorem advance {i : Nat} (lo : 188000 ≤ i) :
    upto (i+1) = upto i ++ [i] := by
  unfold upto
  rw [show i+1-188000=i-188000+1 by omega,List.range'_1_concat,
    Nat.add_sub_of_le lo]

theorem rise_eq {i : Nat} (lo : 188000 ≤ i) (a : Account) (t : Nat) :
    rise a (t,i) = subtotal a t (upto i) + area (a (t,i)) := by
  change subtotal a t (upto (i+1)) = _
  rw [advance lo,subtotal,tally.append,tally.cons,tally.nil,Nat.add_zero]
  rfl

theorem rise_size {ts : List Nat} {a : Account} (small : ∀ k, area (a k) ≤ allowance k.2)
    {k : Key} (h : k ∈ keys lows ts) : rise a k ≤ E 5049 * base k.2^2 := by
  obtain ⟨_,u⟩ := in_lows.mp ((keyed k).mp h).2
  unfold top at u
  apply subtotal_size small
  · rw [upto,List.length_range',e_eq];omega
  · intro j hj
    obtain ⟨d,hd,e⟩ := List.mem_range'.mp hj
    omega

theorem carry_edge {js : LabelList} {s : Scales js} {a : Account} {k : Key}
    (hk : k ∈ keys lows s.ts) (valid : ∀ k, scaleJob k (a k))
    (small : ∀ k, area (a k) ≤ allowance k.2) :
    EdgeOK k (up k) (rise a k : Int) k.1 (E 6700) := by
  obtain ⟨ht,hd⟩ := (keyed k).mp hk
  have lo := (in_lows.mp hd).1
  have le := Nat.le_max_left (minimum k) (minimum (up k))
  have pos := Nat.lt_of_lt_of_le (epos _) (length_lower lo)
  refine ⟨Nat.dvd_refl _,Nat.dvd_refl _,s.usable.positive _ ht,?_,?_,?_⟩
  · exact Nat.le_trans (Nat.le_mul_of_pos_left _ pos) le
  · rw [Int.natAbs_natCast];exact subtotal_dvd valid _ _
  · rw [Int.natAbs_natCast]
    have q : base k.2 ≤ minimum k := by
      unfold base minimum
      rw [Nat.mul_comm topT]
      exact Nat.mul_le_mul_left _ (s.bounds ht).1
    exact Nat.le_trans (rise_size small hk) (Nat.mul_le_mul (ele (by decide))
      (Nat.pow_le_pow_left (Nat.le_trans q le) _))

theorem select_value {α : Type} [DecidableEq α] (xs : List α) (nd : xs.Nodup)
    (b : α) (f : α → Int) :
    sumF xs (fun x => if x=b then f x else 0) = if b ∈ xs then f b else 0 := by
  rw [← select_one xs nd b (f b)]
  apply sumEq
  intro x _
  by_cases e : x=b
  · subst x;simp
  · simp [e,Ne.symm e]

def uplift (ts : List Nat) (a : Account) (k : Key) :=
  sumF (keys lows ts) (fun q => charge q (up q) k (rise a q))

theorem receive {ts : List Nat} (nd : ts.Nodup) (a : Account) (k : Key)
    (h : k ∈ book ts) :
    sumF (keys lows ts) (fun x => if up x=k then (rise a x : Int) else 0) =
      (subtotal a k.1 (upto k.2) : Int) := by
  obtain ⟨t,i⟩ := k
  obtain ⟨ht,hi⟩ := (keyed (t,i)).mp h
  obtain ⟨lo,ub⟩ := in_stages.mp hi
  change 188000 ≤ i at lo
  change i ≤ top at ub
  let prev : Key := (t,i-1)
  have eq (x : Key) : up x=(t,i) ↔ x=prev := by
    obtain ⟨r,j⟩ := x
    simp only [up,prev,Prod.mk.injEq];omega
  simp only [eq]
  rw [select_value _ (unique_keys (show lows.Nodup from Example.range_unique ..) nd)]
  have active : prev ∈ keys lows ts ↔ 188000 < i := by
    rw [keyed,in_lows]
    unfold prev
    change (t ∈ ts ∧ 188000 ≤ i-1 ∧ i-1 < top) ↔ _
    unfold top at *
    refine ⟨fun b => by omega,fun b => ⟨ht,by omega,by omega⟩⟩
  split
  · change (subtotal a t (upto (i-1+1)) : Int) = _
    rw [show i-1+1=i by omega]
  · rename_i no
    have e : i=188000 := Nat.le_antisymm (Nat.le_of_not_lt (mt active.mpr no)) lo
    subst i;rfl

theorem uplift_eq {ts : List Nat} (nd : ts.Nodup) (a : Account) (k : Key)
    (h : k ∈ book ts) :
    uplift ts a k = (area (a k) : Int) -
      if k.2=top then (subtotal a k.1 stages : Int) else 0 := by
  unfold uplift charge
  rw [sumMinus,receive nd a k h,select_value _ (unique_keys (show lows.Nodup from Example.range_unique ..) nd)]
  obtain ⟨t,i⟩ := k
  obtain ⟨ht,hi⟩ := (keyed (t,i)).mp h
  obtain ⟨lo,ub⟩ := in_stages.mp hi
  change 188000 ≤ i at lo
  change i ≤ top at ub
  have test : (t,i) ∈ keys lows ts ↔ i < top := by
    rw [keyed,in_lows]
    exact ⟨fun x => x.2.2,fun e => ⟨ht,lo,e⟩⟩
  have eq := rise_eq lo a t
  change (if (t,i) ∈ keys lows ts then (rise a (t,i) : Int) else 0) -
      (subtotal a t (upto i) : Int) =
      (area (a (t,i)) : Int) - if i=top then (subtotal a t stages : Int) else 0
  by_cases x : i=top
  · subst i
    have v : rise a (t,top) = subtotal a t stages := by
      change subtotal a t (upto (top+1)) = _
      rw [upto,show top+1-188000=207001 by decide,stages]
    rw [ite_eq_right (fun h => Nat.lt_irrefl _ (test.mp h)),ite_eq_left rfl,← v,eq]
    omega
  · rw [ite_eq_left (test.mpr (by omega)),ite_eq_right x,eq]
    omega

#print axioms carry_edge
#print axioms uplift_eq
end PSR.Rim
