import BandSeriesResidue

namespace PSR.Band

def lowSavedRuns (P T U S : Nat) (js : List Nat) : List Series :=
  js.map (fun j => segment (max 1 (j*T)) (min S (j*U)) j (j*P))

theorem label_lt_step {P j : Nat} (hP : 1 < P) (hj : 0 < j) : j < j*P := by
  have h := (Nat.mul_lt_mul_left hj).mpr hP
  rwa [Nat.mul_one] at h

theorem lowSavedRuns_mem {P T U S x : Nat} {js : List Nat} (hp : 1 < P)
    (labels : ∀ j ∈ js, 0 < j) :
    x ∈ (lowSavedRuns P T U S js).flatMap Series.vals ↔
      1 ≤ x ∧ x ≤ S ∧ ∃ j ∈ js, Excluded P T U j x := by
  rw [lowSavedRuns,List.flatMap_map]
  constructor
  · intro hx
    obtain ⟨j,hj,h⟩ := List.mem_flatMap.mp hx
    obtain ⟨lo,hi,mod⟩ := (segment_mem (label_lt_step hp (labels j hj))).mp h
    exact ⟨Nat.le_trans (Nat.le_max_left ..) lo,Nat.le_trans hi (Nat.min_le_left ..),
      j,hj,mod,Nat.le_trans (Nat.le_max_right ..) lo,Nat.le_trans hi (Nat.min_le_right ..)⟩
  · rintro ⟨pos,upper,j,hj,rem,lo,hi⟩
    exact List.mem_flatMap.mpr ⟨j,hj,(segment_mem (label_lt_step hp (labels j hj))).mpr
      ⟨Nat.max_le.mpr ⟨pos,lo⟩, Nat.le_min.mpr ⟨upper,hi⟩,rem⟩⟩

theorem lowSavedRuns_nodup {P T U S : Nat} {js : List Nat} (hp : 1 < P)
    (labels : ∀ j ∈ js, 0 < j) (nd : js.Nodup) (unique : ResidueUnique P js) :
    ((lowSavedRuns P T U S js).flatMap Series.vals).Nodup := by
  rw [lowSavedRuns,List.flatMap_map]
  apply PSR.distinct_flat nd
  · intro j hj
    exact Series.vals_nodup (Nat.mul_pos (labels j hj) (by omega))
  · intro a ha b hb x xa xb
    have ea := segment_mod_of_mem (label_lt_step hp (labels a ha)) xa
    have eb := segment_mod_of_mem (label_lt_step hp (labels b hb)) xb
    have eqA := Nat.mod_mul_left_mod x a P
    have eqB := Nat.mod_mul_left_mod x b P
    rw [ea] at eqA
    rw [eb] at eqB
    exact unique a ha b hb (eqA.trans eqB.symm)

theorem lowSavedRuns_step {P T U S : Nat} {js : List Nat} {a : Series}
    (h : a ∈ lowSavedRuns P T U S js) : ∃ j ∈ js, a.step=j*P := by
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp h
  exact ⟨j,hj,rfl⟩

def regularRuns (P T U lo hi : Nat) (js : List Nat) : List Series :=
  live (intervalRuns P T U lo hi js)

def returnRuns (P T U S D : Nat) (js : List Nat) : List Series :=
  live ((lowSavedRuns P T U S js).map (fun a => a.shift D))

theorem returnRuns_flat (P T U S D : Nat) (js : List Nat) :
    (returnRuns P T U S D js).flatMap Series.vals =
      ((lowSavedRuns P T U S js).flatMap Series.vals).map (·+D) := by
  rw [returnRuns,live_flat,List.flatMap_map,List.map_flatMap]
  simp only [Series.vals_shift]

theorem regularRuns_mem {P T U lo hi x : Nat} {js ts : List Nat}
    (hP : 1 < P) (Tpos : 0 < T) (labels : ∀ j ∈ js, 0 < j) (unique : ResidueUnique P js)
    (times : ∀ t, t ∈ ts ↔ T ≤ t ∧ t ≤ U ∧ t%P=1) :
    x ∈ (regularRuns P T U lo hi js).flatMap Series.vals ↔
      lo ≤ x ∧ x ≤ hi ∧ x ∉ saved ts js := by
  rw [regularRuns,live_flat,intervalRuns_mem (by omega) Tpos labels unique,
    saved_excluded hP labels times]

theorem shifted_iff {S D : Nat} {xs : List Nat} {C : Nat → Prop}
    (xsMem : ∀ x, x ∈ xs ↔ 1 ≤ x ∧ x ≤ S ∧ C x) (x : Nat) :
    x ∈ xs.map (·+D) ↔ D < x ∧ x ≤ D+S ∧ C (x-D) := by
  constructor
  · intro mem
    obtain ⟨k,hk,eq⟩ := List.mem_map.mp mem
    have ⟨lo,hi,cond⟩ := (xsMem k).mp hk
    have sub : x-D=k := by omega
    exact ⟨by omega,by omega,sub ▸ cond⟩
  · rintro ⟨lo,hi,cond⟩
    exact List.mem_map.mpr ⟨x-D,(xsMem _).mpr ⟨by omega,by omega,cond⟩,by omega⟩

theorem returnRuns_mem {P T U S D x : Nat} {js ts : List Nat} (hp : 1 < P)
    (labels : ∀ j ∈ js, 0 < j)
    (times : ∀ t, t ∈ ts ↔ T ≤ t ∧ t ≤ U ∧ t%P=1) :
    x ∈ (returnRuns P T U S D js).flatMap Series.vals ↔
      D < x ∧ x ≤ D+S ∧ (x-D) ∈ saved ts js := by
  rw [returnRuns_flat]
  apply shifted_iff
  intro x
  rw [lowSavedRuns_mem hp labels,saved_excluded hp labels times]

theorem ordinary_windows {n S D : Nat} {used sh left move right : List Nat}
    (sep : S ≤ D) (room : D+S ≤ n)
    (under : ∀ x ∈ used, x < D)
    (shND : sh.Nodup) (leftND : left.Nodup) (moveND : move.Nodup) (rightND : right.Nodup)
    (shMem : ∀ x, x ∈ sh ↔ 1 ≤ x ∧ x ≤ S ∧ x ∉ used)
    (leftMem : ∀ x, x ∈ left ↔ S+1 ≤ x ∧ x ≤ D ∧ x ∉ used)
    (moveMem : ∀ x, x ∈ move ↔ D < x ∧ x ≤ D+S ∧ (x-D) ∈ used)
    (rightMem : ∀ x, x ∈ right ↔ D+S+1 ≤ x ∧ x ≤ n ∧ x ∉ used) :
    (ordinary n used).Perm (sh ++ sh.map (·+D) ++ (left ++ move ++ right)) := by
  have shiftedMem := shifted_iff (D:=D) shMem
  have allND : (sh ++ sh.map (·+D) ++ (left ++ move ++ right)).Nodup := by
    rw [List.append_assoc]
    apply append_disjoint_nodup shND ?_ ?_
    · apply append_disjoint_nodup (add_map_nodup shND D) ?_ ?_
      · apply append_disjoint_nodup (append_disjoint_nodup leftND moveND ?_) rightND ?_
        · intro x hx hy
          have hl := ((leftMem x).mp hx).2.1
          have hm := ((moveMem x).mp hy).1
          omega
        · intro x hx hy
          have hr := ((rightMem x).mp hy).1
          rcases List.mem_append.mp hx with hl | hm
          · have h := ((leftMem x).mp hl).2.1
            omega
          · have h := ((moveMem x).mp hm).2.1
            omega
      · intro x hx hy
        obtain ⟨lo,hi,clean⟩ := (shiftedMem x).mp hx
        rcases List.mem_append.mp hy with inner | rr
        · rcases List.mem_append.mp inner with ll | mm
          · have h := ((leftMem x).mp ll).2.1
            omega
          · exact clean ((moveMem x).mp mm).2.2
        · have h := ((rightMem x).mp rr).1
          omega
    · intro x hx hy
      have short := ((shMem x).mp hx).2.1
      rcases List.mem_append.mp hy with hm | hy
      · have h := ((shiftedMem x).mp hm).1
        omega
      · rcases List.mem_append.mp hy with inner | rr
        · rcases List.mem_append.mp inner with ll | mm
          · have h := ((leftMem x).mp ll).1
            omega
          · have h := ((moveMem x).mp mm).1
            omega
        · have h := ((rightMem x).mp rr).1
          omega
  have sourceND : (ordinary n used).Nodup := (sizes_distinct n).sublist List.filter_sublist
  apply (List.perm_ext_iff_of_nodup sourceND allND).mpr
  intro x
  simp only [ordinary,List.mem_filter,mem_sizes,decide_eq_true_eq,List.mem_append,
    shMem,leftMem,moveMem,rightMem,shiftedMem]
  constructor
  · rintro ⟨⟨pos,bound⟩,clean⟩
    by_cases small : x ≤ S
    · exact Or.inl (Or.inl ⟨by omega,small,clean⟩)
    · by_cases mid : x ≤ D
      · exact Or.inr (Or.inl (Or.inl ⟨by omega,mid,clean⟩))
      · by_cases shifted : x ≤ D+S
        · by_cases used' : x-D ∈ used
          · exact Or.inr (Or.inl (Or.inr ⟨by omega,shifted,used'⟩))
          · exact Or.inl (Or.inr ⟨by omega,shifted,used'⟩)
        · exact Or.inr (Or.inr ⟨by omega,bound,clean⟩)
  · intro h
    rcases h with (hs | hm) | (outer | hr)
    · exact ⟨⟨by omega,by omega⟩,hs.2.2⟩
    · exact ⟨⟨by omega,by omega⟩,fun mem => by have := under x mem; omega⟩
    · rcases outer with hl | hx
      · exact ⟨⟨by omega,by omega⟩,hl.2.2⟩
      · exact ⟨⟨by omega,by omega⟩,fun mem => by have := under x mem; omega⟩
    · exact ⟨⟨by omega,hr.2.1⟩,hr.2.2⟩

end PSR.Band
