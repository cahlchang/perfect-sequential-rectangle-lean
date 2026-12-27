import BandSeriesCore

namespace PSR.Band

def Excluded (P T U j x : Nat) : Prop :=
  x%(j*P)=j ∧ j*T ≤ x ∧ x ≤ j*U

def ResidueUnique (P : Nat) (js : List Nat) : Prop :=
  ∀ a ∈ js, ∀ b ∈ js, a%P=b%P → a=b

theorem label_mod_of_excluded {P T U j x : Nat} (h : Excluded P T U j x) : x%P=j%P := by
  have p := Nat.mod_mul_left_mod x j P
  rw [h.1] at p
  exact p.symm

theorem saved_excluded {P T U : Nat} {ts js : List Nat} (hP : 1 < P)
    (labels : ∀ j ∈ js, 0 < j)
    (times : ∀ t, t ∈ ts ↔ T ≤ t ∧ t ≤ U ∧ t%P=1) (x : Nat) :
    x ∈ saved ts js ↔ ∃ j ∈ js, Excluded P T U j x := by
  constructor
  · intro mem
    obtain ⟨t,ht,hm⟩ := List.mem_flatMap.mp mem
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hm
    obtain ⟨lo,hi,rem⟩ := (times t).mp ht
    refine ⟨j,hj,?_,Nat.mul_le_mul_left j lo,Nat.mul_le_mul_left j hi⟩
    rw [Nat.mul_mod_mul_left, rem, Nat.mul_one]
  · rintro ⟨j,hj,rem,lo,hi⟩
    let t := (x/(j*P))*P+1
    have jeq : j*t=x := by
      have e := Nat.mod_add_div x (j*P)
      rw [rem] at e
      dsimp only [t]
      rw [Nat.mul_add,Nat.mul_one]
      calc
        j*(x/(j*P)*P)+j = j+(j*P)*(x/(j*P)) := by ac_rfl
        _ = x := e
    have ht : t ∈ ts := by
      apply (times t).mpr
      rw [← jeq] at lo hi
      refine ⟨Nat.le_of_mul_le_mul_left lo (labels j hj),
        Nat.le_of_mul_le_mul_left hi (labels j hj),?_⟩
      change ((x/(j*P))*P+1)%P=1
      rw [Nat.mul_add_mod_self_right,Nat.mod_eq_of_lt hP]
    exact List.mem_flatMap.mpr ⟨t,ht,List.mem_map.mpr ⟨j,hj,jeq⟩⟩

theorem residues_of_safe {P n : Nat} {ts js : List Nat}
    (safe : SafeScales n ts js (P : Int)) : ResidueUnique P js := by
  intro a ha b hb rem
  apply Classical.byContradiction
  intro ne
  apply safe.separate a ha b hb ne
  refine ⟨((a/P : Nat) : Int)-((b/P : Nat) : Int),?_⟩
  have ea := Nat.mod_add_div a P
  have eb := Nat.mod_add_div b P
  have ea' : (a%P : Nat) + P*(a/P)=a := ea
  have eaI := congrArg (fun k : Nat => (k : Int)) ea'
  have ebI := congrArg (fun k : Nat => (k : Int)) eb
  rw [Int.natCast_add,Int.natCast_mul] at eaI ebI
  rw [rem] at eaI
  rw [Int.mul_sub]
  omega

def cutResidue (P T U lo hi j r : Nat) : List Series :=
  if r=j then
    [segment lo (min hi (j*T-1)) r (j*P), segment (max lo (j*U+1)) hi r (j*P)]
  else [segment lo hi r (j*P)]

theorem cutResidue_mem {P T U lo hi j r x : Nat} (rLt : r < j*P) (jT : 0 < j*T) :
    x ∈ (cutResidue P T U lo hi j r).flatMap Series.vals ↔
      (lo ≤ x ∧ x ≤ hi ∧ x%(j*P)=r ∧ ¬ Excluded P T U j x) := by
  by_cases eq : r=j
  · subst r
    rw [cutResidue, ite_eq_left (show j=j from rfl)]
    simp only [List.flatMap_cons, List.flatMap_nil,
      List.append_nil, List.mem_append, segment_mem rLt, Nat.le_min, Nat.max_le, Excluded]
    omega
  · simp only [cutResidue, ite_eq_right eq, List.flatMap_cons, List.flatMap_nil,
      List.append_nil, segment_mem rLt, Excluded]
    omega

theorem cutResidue_nodup {P T U lo hi j r : Nat}
    (rLt : r < j*P) (order : T ≤ U) :
    ((cutResidue P T U lo hi j r).flatMap Series.vals).Nodup := by
  have pos : 0 < j*P := by omega
  by_cases eq : r=j
  · simp only [cutResidue, ite_eq_left eq, List.flatMap_cons, List.flatMap_nil, List.append_nil]
    apply append_disjoint_nodup (Series.vals_nodup pos) (Series.vals_nodup pos)
    intro x hx hy
    have hlo := ((segment_mem rLt).mp hx).2.1
    have hhi := ((segment_mem rLt).mp hy).1
    have th := Nat.mul_le_mul_left j order
    omega
  · simp only [cutResidue, ite_eq_right eq, List.flatMap_cons, List.flatMap_nil, List.append_nil]
    exact Series.vals_nodup pos

theorem cutResidue_step {P T U lo hi j r : Nat} {a : Series}
    (h : a ∈ cutResidue P T U lo hi j r) : a.step=j*P := by
  unfold cutResidue at h
  split at h <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  · rcases h with e | e <;> rw [e] <;> rfl
  · rw [h]
    rfl

theorem cutResidue_length (P T U lo hi j r : Nat) :
    (cutResidue P T U lo hi j r).length ≤ 2 := by
  unfold cutResidue
  split <;> simp

def labelRuns (P T U lo hi j : Nat) : List Series :=
  (List.range j).flatMap (fun h => cutResidue P T U lo hi j (j%P+h*P))

theorem residue_lt {P j h : Nat} (hp : 0 < P) (hh : h < j) :
    j % P + h*P < j*P := by
  have rem := Nat.mod_lt j hp
  have mul := Nat.mul_le_mul_right P (show h+1 ≤ j by omega)
  rw [Nat.add_mul,Nat.one_mul] at mul
  omega

theorem labelRuns_mem {P T U lo hi j x : Nat} (hp : 0 < P) (hj : 0 < j) (hT : 0 < T) :
    x ∈ (labelRuns P T U lo hi j).flatMap Series.vals ↔
      lo ≤ x ∧ x ≤ hi ∧ x%P=j%P ∧ ¬ Excluded P T U j x := by
  rw [labelRuns, List.flatMap_assoc]
  constructor
  · intro hx
    obtain ⟨h,hh,mem⟩ := List.mem_flatMap.mp hx
    have ⟨l,u,e,ne⟩ := (cutResidue_mem (residue_lt hp (List.mem_range.mp hh)) (Nat.mul_pos hj hT)).mp mem
    have eq := Nat.mod_mul_left_mod x j P
    rw [e, Nat.add_mul_mod_self_right, Nat.mod_mod] at eq
    exact ⟨l,u,eq.symm,ne⟩
  · rintro ⟨l,u,e,ne⟩
    let h := x/P%j
    have hh : h<j := Nat.mod_lt _ hj
    have eq : x%(j*P)=j%P+h*P := by
      rw [Nat.mul_comm j P, Nat.mod_mul, e]
      congr 1
      exact Nat.mul_comm _ _
    exact List.mem_flatMap.mpr ⟨h,List.mem_range.mpr hh,
      (cutResidue_mem (residue_lt hp hh) (Nat.mul_pos hj hT)).mpr ⟨l,u,eq,ne⟩⟩

theorem labelRuns_nodup {P T U lo hi j : Nat} (hp : 0 < P) (hj : 0 < j)
    (hT : 0 < T) (order : T ≤ U) :
    ((labelRuns P T U lo hi j).flatMap Series.vals).Nodup := by
  rw [labelRuns,List.flatMap_assoc]
  apply PSR.distinct_flat List.nodup_range
  · intro h hh
    exact cutResidue_nodup (residue_lt hp (List.mem_range.mp hh)) order
  · intro a ha b hb x xa xb
    have ea := ((cutResidue_mem (residue_lt hp (List.mem_range.mp ha)) (Nat.mul_pos hj hT)).mp xa).2.2.1
    have eb := ((cutResidue_mem (residue_lt hp (List.mem_range.mp hb)) (Nat.mul_pos hj hT)).mp xb).2.2.1
    exact Nat.eq_of_mul_eq_mul_right hp (Nat.add_left_cancel (ea.symm.trans eb))

theorem labelRuns_length (P T U lo hi j : Nat) :
    (labelRuns P T U lo hi j).length ≤ j*2 := by
  have h := length_flatMap_le (List.range j)
    (fun h => cutResidue P T U lo hi j (j%P+h*P))
    (b:=2) (fun _ _ => cutResidue_length ..)
  simpa only [labelRuns,List.length_range] using h

theorem labelRuns_step {P T U lo hi j : Nat} {a : Series}
    (h : a ∈ labelRuns P T U lo hi j) : a.step=j*P := by
  obtain ⟨_,_,ha⟩ := List.mem_flatMap.mp h
  exact cutResidue_step ha

def unusedResidues (P : Nat) (js : List Nat) : List Nat :=
  (List.range P).filter fun r => decide (r ∉ js.map (·%P))

def unusedRuns (P lo hi : Nat) (js : List Nat) : List Series :=
  (unusedResidues P js).map (fun r => segment lo hi r P)

theorem unusedResidues_mem {P r : Nat} {js : List Nat} :
    r ∈ unusedResidues P js ↔ r < P ∧ r ∉ js.map (·%P) := by
  rw [unusedResidues,List.mem_filter,List.mem_range,decide_eq_true_eq]

theorem unusedRuns_mem {P lo hi x : Nat} {js : List Nat} (hp : 0 < P) :
    x ∈ (unusedRuns P lo hi js).flatMap Series.vals ↔
      lo ≤ x ∧ x ≤ hi ∧ x%P ∉ js.map (·%P) := by
  rw [unusedRuns,List.flatMap_map]
  constructor
  · intro hx
    obtain ⟨r,hr,h⟩ := List.mem_flatMap.mp hx
    obtain ⟨lt,free⟩ := unusedResidues_mem.mp hr
    obtain ⟨lower,upper,rem⟩ := (segment_mem lt).mp h
    exact ⟨lower,upper,rem ▸ free⟩
  · rintro ⟨lower,upper,free⟩
    have lt := Nat.mod_lt x hp
    exact List.mem_flatMap.mpr ⟨x%P,unusedResidues_mem.mpr ⟨lt,free⟩,
      (segment_mem lt).mpr ⟨lower,upper,rfl⟩⟩

theorem unusedRuns_nodup {P lo hi : Nat} {js : List Nat} :
    ((unusedRuns P lo hi js).flatMap Series.vals).Nodup := by
  rw [unusedRuns,List.flatMap_map]
  apply PSR.distinct_flat (List.nodup_range.sublist List.filter_sublist)
  · intro r hr
    have lt := (unusedResidues_mem.mp hr).1
    exact Series.vals_nodup (show 0 < P by omega)
  · intro a ha b hb x xa xb
    exact (segment_mod_of_mem (unusedResidues_mem.mp ha).1 xa).symm.trans
      (segment_mod_of_mem (unusedResidues_mem.mp hb).1 xb)

def intervalRuns (P T U lo hi : Nat) (js : List Nat) : List Series :=
  unusedRuns P lo hi js ++ js.flatMap (labelRuns P T U lo hi)

theorem intervalRuns_mem {P T U lo hi x : Nat} {js : List Nat}
    (hp : 0 < P) (Tpos : 0 < T) (labels : ∀ j ∈ js, 0 < j) (unique : ResidueUnique P js) :
    x ∈ (intervalRuns P T U lo hi js).flatMap Series.vals ↔
      lo ≤ x ∧ x ≤ hi ∧ ¬ (∃ j ∈ js, Excluded P T U j x) := by
  rw [intervalRuns,List.flatMap_append,List.mem_append,List.flatMap_assoc]
  constructor
  · intro hx
    rcases hx with hx | hx
    · obtain ⟨l,u,free⟩ := (unusedRuns_mem hp).mp hx
      exact ⟨l,u,fun ⟨j,hj,h⟩ => free (List.mem_map.mpr ⟨j,hj,(label_mod_of_excluded h).symm⟩)⟩
    · obtain ⟨j,hj,hx⟩ := List.mem_flatMap.mp hx
      obtain ⟨l,u,eq,ne⟩ := (labelRuns_mem hp (labels j hj) Tpos).mp hx
      refine ⟨l,u,?_⟩
      rintro ⟨k,hk,ex⟩
      have e := unique k hk j hj ((label_mod_of_excluded ex).symm.trans eq)
      exact ne (e ▸ ex)
  · rintro ⟨l,u,ne⟩
    by_cases hit : x%P ∈ js.map (·%P)
    · obtain ⟨j,hj,eq⟩ := List.mem_map.mp hit
      exact Or.inr (List.mem_flatMap.mpr ⟨j,hj,(labelRuns_mem hp (labels j hj) Tpos).mpr
        ⟨l,u,eq.symm,fun h => ne ⟨j,hj,h⟩⟩⟩)
    · exact Or.inl ((unusedRuns_mem hp).mpr ⟨l,u,hit⟩)

theorem intervalRuns_nodup {P T U lo hi : Nat} {js : List Nat}
    (hp : 0 < P) (Tpos : 0 < T) (order : T ≤ U) (labels : ∀ j ∈ js, 0 < j)
    (nd : js.Nodup) (unique : ResidueUnique P js) :
    ((intervalRuns P T U lo hi js).flatMap Series.vals).Nodup := by
  rw [intervalRuns,List.flatMap_append,List.flatMap_assoc]
  apply append_disjoint_nodup unusedRuns_nodup ?_ ?_
  · apply PSR.distinct_flat nd
    · intro j hj
      exact labelRuns_nodup hp (labels j hj) Tpos order
    · intro a ha b hb x xa xb
      have ea := ((labelRuns_mem hp (labels a ha) Tpos).mp xa).2.2.1
      have eb := ((labelRuns_mem hp (labels b hb) Tpos).mp xb).2.2.1
      exact unique a ha b hb (ea.symm.trans eb)
  · intro x hx hy
    have none := ((unusedRuns_mem hp).mp hx).2.2
    obtain ⟨j,hj,h⟩ := List.mem_flatMap.mp hy
    exact none (List.mem_map.mpr ⟨j,hj,((labelRuns_mem hp (labels j hj) Tpos).mp h).2.2.1.symm⟩)

theorem intervalRuns_step {P T U lo hi : Nat} {js : List Nat} {a : Series}
    (h : a ∈ intervalRuns P T U lo hi js) :
    a.step=P ∨ ∃ j ∈ js, a.step=j*P := by
  rcases List.mem_append.mp h with free | known
  · obtain ⟨_,_,rfl⟩ := List.mem_map.mp free
    exact Or.inl rfl
  · obtain ⟨j,hj,ha⟩ := List.mem_flatMap.mp known
    exact Or.inr ⟨j,hj,labelRuns_step ha⟩

theorem intervalRuns_length {P T U lo hi J : Nat} {js : List Nat}
    (h : ∀ j ∈ js, j ≤ J) :
    (intervalRuns P T U lo hi js).length ≤ P+js.length*(J*2) := by
  rw [intervalRuns,List.length_append]
  apply Nat.add_le_add
  · rw [unusedRuns,List.length_map,unusedResidues]
    exact Nat.le_trans (List.length_filter_le _ _) (by rw [List.length_range]; exact Nat.le_refl _)
  · apply length_flatMap_le
    intro j hj
    exact Nat.le_trans (labelRuns_length ..) (Nat.mul_le_mul_right 2 (h j hj))

end PSR.Band
