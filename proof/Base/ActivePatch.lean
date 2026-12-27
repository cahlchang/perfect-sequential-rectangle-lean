import ShelfTransfer

namespace PSR.Placed
open Rim Transfer ScaleStock Band
set_option maxRecDepth 4096
set_option exponentiation.threshold 2100000

/-- At any level take a first patch. If it was at the top, put it at the
preceding level instead. Recut it there rather than assuming an area transfer. -/
theorem adjacent {p : Patch} (h : SoundPatch p) :
    ∃ j ∈ lows, gap j ≤ gap p.1 ∧ gap p.1 ≤ 3*gap j := by
  by_cases e : p.1 = top
  · rw [e]
    exact ⟨394999,in_lows.mpr (by decide),gap_le (by decide),gap_step (i:=394999) (by decide)⟩
  have b := in_stages.mp h.level
  exact ⟨p.1,in_lows.mpr ⟨b.1,Nat.lt_of_le_of_ne b.2 e⟩,Nat.le_refl _,
    Nat.le_mul_of_pos_left _ (by decide)⟩

theorem recut {p : Patch} (h : SoundPatch p) :
    ∃ j ∈ lows, ∃ ys : List Dim, Cuts [p.2] ys ∧
      (∀ z ∈ ys, SoundPatch (j,z)) ∧ area ys = p.2.1*p.2.2 ∧
      0 < area ys ∧ area ys ≤ E 108 * base j^2 := by
  obtain ⟨j,hj,l,u⟩ := adjacent h
  have lo := (in_lows.mp hj).1
  have pos := gap_pos lo
  have a := Nat.le_trans l h.lowerX
  have b := Nat.le_trans l h.lowerY
  obtain ⟨ys,ok,c⟩ := regular_cut pos (r:=p.2) ⟨a,b⟩
  have ar : area ys = p.2.1*p.2.2 := (c.sound.run (fills_box p.2)).area_eq
  refine ⟨j,hj,ys,c,?_,ar,?_,?_⟩
  · intro z hz
    obtain ⟨e,f,g,i⟩ := ok z hz
    exact ⟨in_stages.mpr ⟨lo,Nat.le_of_lt (in_lows.mp hj).2⟩,e,g,
      Nat.le_trans f (Nat.mul_le_mul_right _ (by decide : 2 ≤ 6)),
      Nat.le_trans i (Nat.mul_le_mul_right _ (by decide : 2 ≤ 6))⟩
  · rw [ar]
    exact Nat.mul_pos (Nat.lt_of_lt_of_le pos a) (Nat.lt_of_lt_of_le pos b)
  · rw [ar]
    have bound : 6*gap p.1 ≤ 18*gap j := by
      have t := Nat.mul_le_mul_left 6 u
      rw [← Nat.mul_assoc] at t
      exact t
    refine Nat.le_trans (Nat.mul_le_mul (Nat.le_trans h.upperX bound)
      (Nat.le_trans h.upperY bound)) ?_
    rw [gap,← Nat.mul_assoc 18 constant,← Nat.pow_two,Nat.mul_pow]
    exact Nat.mul_le_mul_right _ (esq (show 18*constant ≤ E 54 by rw [e_eq];decide))

theorem tag_load (j i : Nat) (ys : List Dim) :
    load (ys.map (Prod.mk j)) i = if j=i then area ys else 0 := by
  rw [load,tally.map]
  by_cases e : j=i
  · simp only [e,ite_true];rfl
  · simp only [ite_eq_right e,tally.zero]

theorem choose_low {rs : List Dim} (z : Zones rs (E 1570100)) (positive : 0 < area rs) :
    ∃ ps : List Patch, Cuts rs (ps.map Prod.snd) ∧ area (ps.map Prod.snd) = area rs ∧
      (∀ p ∈ ps, SoundPatch p) ∧ (∀ i, i ≠ top → load ps i ≤ budget i) ∧
      ∃ j ∈ lows, 0 < load ps j := by
  obtain ⟨ps,c,ar,valid,b⟩ := z
  cases ps with
  | nil =>
    rw [← ar] at positive
    exact (Nat.not_lt_zero 0 positive).elim
  | cons p ps =>
    obtain ⟨j,hj,ys,cut,s,e,pos,lim⟩ := recut (valid p List.mem_cons_self)
    have map_eq : ((ys.map (Prod.mk j))++ps).map Prod.snd = ys ++ ps.map Prod.snd := by
      simp [Function.comp_def]
    refine ⟨(ys.map (Prod.mk j))++ps,?_,?_,?_,?_,j,hj,?_⟩
    · rw [map_eq]
      exact c.follow (cut.join (.order (.refl _)))
    · rw [map_eq,add_areas,e,← ar];rfl
    · intro x hx
      rcases List.mem_append.mp hx with m|m
      · obtain ⟨y,hy,rfl⟩ := List.mem_map.mp m
        exact s _ hy
      · exact valid x (.tail _ m)
    · intro i ne
      have t := b i ne
      rw [load_c,← Nat.mul_assoc,emul] at t
      have tail := Nat.le_trans (Nat.le_add_left ..) t
      have first : load (ys.map (Prod.mk j)) i ≤ E 108*base i^2 := by
        rw [tag_load]
        split
        · rename_i eq;rw [← eq];exact lim
        · exact Nat.zero_le _
      rw [load,tally.append]
      refine Nat.le_trans (Nat.add_le_add first tail) ?_
      rw [← Nat.add_mul]
      exact Nat.mul_le_mul_right _ (Nat.le_trans (eplus (ele (by decide))
        (Nat.le_refl _)) (ele (by decide)))
    · have pos' : 0 < load (ys.map (Prod.mk j)) j := by
        rw [tag_load,ite_eq_left rfl];exact pos
      rw [load,tally.append]
      exact Nat.lt_of_lt_of_le pos' (Nat.le_add_right _ _)

theorem entry {xs : List Nat} {f : Nat → Nat} (p : 0 < tally xs f) :
    ∃ x ∈ xs, 0 < f x := by
  apply Classical.byContradiction
  intro no
  have zero : tally xs f = tally xs (fun _ => 0) :=
    tally.congr (fun x h => Nat.eq_zero_of_not_pos (fun good => no ⟨x,h,good⟩))
  rw [zero,tally.zero] at p
  exact Nat.not_lt_zero _ p

variable {js : LabelList} {s : Scales js}

/-- Positive charge for a carry from level i to i+1. -/
theorem live_route (v : ProductNet s) {rs : List Dim} (z : Zones rs (E 1570100))
    (sum : area rs = v.saving) :
    ∃ a, Routed v rs a ∧ ∃ k ∈ keys lows s.ts, 0 < rise a k := by
  have pos : 0 < area rs := by
    rw [sum]
    exact Nat.lt_of_lt_of_le (epos _) v.lower
  obtain ⟨ps,c,ar,valid,b,j,hj,hp⟩ := choose_low z pos
  have bound (i : Nat) (hi : i ∈ stages) : load ps i ≤ budget i := by
    by_cases eq : i=top
    · subst i
      have h := tally.each hi (load ps)
      rw [load_total ps valid,ar,sum] at h
      exact Nat.le_trans h v.upper
    exact b _ eq
  obtain ⟨a,h,live⟩ := assign v.activeDeck v.active_sub s.usable.unique ps valid bound
  refine ⟨a,⟨c.follow h.partition,h.real,live,
    (amount h valid).trans (ar.trans sum),h.limited⟩,?_⟩
  rw [← h.stage] at hp
  obtain ⟨t,ht,atj⟩ := entry (xs:=s.ts) (f:=fun t => area (a (t,j))) hp
  refine ⟨(t,j),(keyed _).mpr ⟨ht,hj⟩,?_⟩
  rw [rise_eq (in_lows.mp hj).1]
  exact Nat.lt_of_lt_of_le atj (Nat.le_add_left ..)

#print axioms choose_low
#print axioms live_route
end PSR.Placed
