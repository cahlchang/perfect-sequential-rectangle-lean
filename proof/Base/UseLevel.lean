import SkipLevel

namespace PSR.Routes
open EndRows Markers Words

variable {l slots M N v : Nat} {P : Nat → List Nat} {V : Nat → Prop} {g f : Nat → Nat}

theorem active_names (level : Level l slots M N P V g) : Names slots (addPool P V) g :=
  ⟨fun i hi => ⟨(level.names.valid i hi).1,Or.inl (level.names.valid i hi).2⟩,
    level.names.separate⟩

theorem use_level (level : Level l slots M N P V g) (one : v%2 = 1)
    (names : Names 90 V f) (src : Source l 90 N (tailPools P) V (v/2) f) :
    Source (l+1) slots M P (addPool P V) v g := by
  intro i hi R r pos dvd
  obtain ⟨large,mem⟩ := level.names.valid i hi
  obtain ⟨d,pd,rfl,div⟩ := choose_scale pos dvd (level.stock _ hi)
  obtain ⟨ts,n,tiny,cut⟩ := ordinary_info (level.cut _ hi) d pd
  obtain ⟨zs,z⟩ := forest names src pd div ts 0 (by omega) tiny
  refine ⟨zs,cut.trans z.lay,z.nd,?_,?_,?_,?_,?_⟩
  · apply Nat.le_trans z.budgeted
    have step : budget (l+1) = 90 * budget l := by
      unfold budget
      rw [Nat.pow_succ]
      ac_rfl
    rw [step]
    exact Nat.mul_le_mul_right _ n
  · intro s hs
    obtain ⟨_,t,_,_,_,_,short,x,hx⟩ := z.origin s hs
    obtain ⟨p,q,dv⟩ := x.sizes _ hx
    have le : t ≤ g i := Nat.le_of_lt (Nat.lt_trans short.2 large.2)
    exact ⟨p,Nat.le_trans q (Nat.mul_le_mul_right d le),dv⟩
  · intro s hs j hj
    obtain ⟨_,t,_,_,_,_,h,x,hx⟩ := z.origin s hs
    cases j with
    | zero =>
      rw [digit,one]
      exact compose (fun q hq => (level.high 0 hj q hq).1)
        (mark (level.high 0 hj) mem h.1 h.2) (x.rest _ hx _ (pass_pool level))
    | succ j =>
      have outside : Other (g i) (P (j+1)) :=
        fun q hq => ⟨level.high _ hj q hq,level.later i hi j (by omega) q hq⟩
      exact prepend_zero (fun q hq => (level.high _ hj q hq).1)
        (pass large h.1 h.2 outside) (x.bits _ hx j (by omega))
  · intro s hs k hk
    obtain ⟨_,t,_,_,_,_,h,x,hx⟩ := z.origin s hs
    obtain ⟨lu,m⟩ := level.names.valid k hk
    have o : Outside V [g k] := by
      intro q hq
      obtain rfl := List.mem_singleton.mp hq
      exact ⟨lu,level.clean _ m⟩
    refine compose (singleton _ lu) ?_ (x.rest _ hx _ o)
    by_cases e : k = i
    · subst k
      rw [ite_eq_left rfl]
      exact mark (fun q hq => by obtain rfl := List.mem_singleton.mp hq;exact large)
        (List.mem_singleton_self _) h.1 h.2
    · rw [ite_eq_right e]
      apply pass large h.1 h.2
      intro q hq
      obtain rfl := List.mem_singleton.mp hq
      exact ⟨lu,level.names.separate k hk i hi e⟩
  · intro s hs B outside
    obtain ⟨_,t,_,_,_,_,h,x,hx⟩ := z.origin s hs
    have ne : Other (g i) B := by
      intro q hq
      exact ⟨(outside q hq).1,fun eq => (outside q hq).2 (Or.inl (eq.symm ▸ mem))⟩
    exact compose (fun q hq => (outside q hq).1.1) (pass large h.1 h.2 ne)
      (x.rest _ hx B (fun q hq => ⟨(outside q hq).1,fun bad =>
        (outside q hq).2 (Or.inr bad)⟩))

theorem prepend (level : Level l slots M N P V g)
    (lower : Library l 90 N (tailPools P) V) :
    Library (l+1) slots M P (addPool P V) := by
  intro v hv
  rw [Nat.pow_succ] at hv
  obtain ⟨f,names,src⟩ := lower (v/2) (by omega)
  by_cases zero : v%2 = 0
  · exact ⟨f,next_valid level names,skip_level level zero src⟩
  · exact ⟨g,active_names level,use_level level (by omega) names src⟩

/-- These inputs contain finite arithmetic alone. Neither leaf lists nor
per-word cuts or valuations are fields of a table. -/
inductive Tables : Nat → Nat → Nat → (Nat → List Nat) → (Nat → Prop) → Prop
  | last {slots M : Nat} {U : Nat → Prop} {P : Nat → List Nat} : EndTable slots M U → Tables 0 slots M P U
  | more {l slots M N : Nat} {P : Nat → List Nat} {V : Nat → Prop} {g : Nat → Nat} : Level l slots M N P V g →
      Tables l 90 N (tailPools P) V → Tables (l+1) slots M P (addPool P V)

theorem library_of_tables {U : Nat → Prop} (tables : Tables l slots M P U) :
    Library l slots M P U := by
  induction tables with
  | last h => exact end_library h _
  | more h _ ih => exact prepend h ih

#print axioms active_names
#print axioms use_level
#print axioms prepend
#print axioms library_of_tables
end PSR.Routes
