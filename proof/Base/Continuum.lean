import Boundary

namespace PSR

/-- Dedekind's real line: inhabited, proper lower subsets of the rationals
with no largest member. An interval only needs the order and integer endpoints. -/
structure RealCut where
  lower : Rat → Prop
  inhabited : ∃ r, lower r
  proper : ∃ r, ¬lower r
  downward : ∀ {s t : Rat}, s ≤ t → lower t → lower s
  rounded : ∀ {r : Rat}, lower r → ∃ t, lower t ∧ r < t

namespace RealCut

instance : LE RealCut := ⟨fun x y => ∀ q, x.lower q → y.lower q⟩
instance : LT RealCut := ⟨fun x y => ¬y ≤ x⟩

theorem trans {a b c : RealCut} (h : a ≤ b) (g : b ≤ c) : a ≤ c :=
  fun q e => g q (h q e)

theorem antisymm {a b : RealCut} (h : a ≤ b) (g : b ≤ a) : a = b := by
  have e : a.lower = b.lower := funext fun q => propext ⟨h q,g q⟩
  cases a
  cases b
  cases e
  rfl

theorem total (a b : RealCut) : a ≤ b ∨ b ≤ a := by
  by_cases h : a ≤ b
  · exact .inl h
  right
  intro q bq
  apply Classical.byContradiction
  intro absent
  apply h
  intro r ar
  rcases Rat.le_total (a:=r) (b:=q) with e|e
  · exact b.downward e bq
  · exact (absent (a.downward e ar)).elim

theorem complete (P : RealCut → Prop) (nonempty : ∃ a, P a)
    (bounded : ∃ b, ∀ a, P a → a ≤ b) :
    ∃ s : RealCut, (∀ a, P a → a ≤ s) ∧ ∀ t, (∀ a, P a → a ≤ t) → s ≤ t := by
  obtain ⟨a,pa⟩ := nonempty
  obtain ⟨b,hb⟩ := bounded
  obtain ⟨l,al⟩ := a.inhabited
  obtain ⟨u,bu⟩ := b.proper
  let s : RealCut :=
    { lower := fun q => ∃ x, P x ∧ x.lower q
      inhabited := ⟨l,a,pa,al⟩
      proper := ⟨u,fun ⟨x,px,h⟩ => bu (hb x px u h)⟩
      downward := fun le ⟨x,px,h⟩ => ⟨x,px,x.downward le h⟩
      rounded := by
        rintro _ ⟨x,px,h⟩
        obtain ⟨t,c,d⟩ := x.rounded h
        exact ⟨t,⟨x,px,c⟩,d⟩ }
  refine ⟨s,fun x px _ h => ⟨x,px,h⟩,?_⟩
  intro t ht q h
  obtain ⟨x,px,hq⟩ := h
  exact ht x px q hq

theorem between {p q : Rat} (h : p < q) : ∃ t : Rat, t < q ∧ p < t := by
  have pos : 0 < (1:Rat)+1 := by
    have t := Rat.natCast_pos.mpr (show 0 < 1+1 by decide)
    rw [Rat.natCast_add] at t
    exact t
  refine ⟨(p+q)/(1+1),(Rat.div_lt_iff pos).mpr ?_,(Rat.lt_div_iff pos).mpr ?_⟩
  · rw [Rat.mul_add,Rat.mul_one]
    exact Rat.add_lt_add_right.mpr h
  · rw [Rat.mul_add,Rat.mul_one]
    exact Rat.add_lt_add_left.mpr h

def endpoint (i : Int) : RealCut where
  lower q := q < (i:Rat)
  inhabited := ⟨((i-1:Int):Rat),Rat.intCast_lt_intCast.mpr (by omega)⟩
  proper := ⟨(i:Rat),Rat.lt_irrefl⟩
  downward := fun h e => Rat.not_le.mp (fun f => Rat.not_le.mpr e (Rat.le_trans f h))
  rounded := between

theorem endpoint_le {i j : Int} : endpoint i ≤ endpoint j ↔ i ≤ j := by
  constructor
  · intro h
    apply Classical.byContradiction
    intro bad
    have hji := Rat.intCast_lt_intCast.mpr (show j < i by omega)
    exact Rat.lt_irrefl (a:=(j:Rat)) (h _ hji)
  · intro h q hq
    exact Rat.not_le.mp (fun f => Rat.not_le.mpr hq
      (Rat.le_trans (Rat.intCast_le_intCast.mpr h) f))

def axis : Axis RealCut := ⟨endpoint,total,trans,endpoint_le⟩

#print axioms complete
#print axioms axis
end RealCut
end PSR
