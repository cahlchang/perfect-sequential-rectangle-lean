import BandBoardsKinds

namespace PSR.Band

open PSR.Example

def Series.slice (a : Series) (offset count : Nat) : Series :=
  ⟨a.start+offset*a.step,a.step,count⟩

theorem Series.slice_zero (a : Series) : a.slice 0 a.count=a := by
  cases a
  simp [Series.slice]

theorem Series.vals_length (a : Series) : a.vals.length=a.count := by
  simp [Series.vals]

theorem Series.slice_mem {a : Series} {o k x : Nat} (fit : o+k ≤ a.count)
    (hx : x ∈ (a.slice o k).vals) : x ∈ a.vals := by
  obtain ⟨i,hi,eq⟩ := List.mem_map.mp hx
  have lt : i < k := List.mem_range.mp hi
  apply List.mem_map.mpr
  refine ⟨o+i,List.mem_range.mpr (by omega),?_⟩
  rw [← eq]
  change a.start+(o+i)*a.step=a.start+o*a.step+i*a.step
  rw [Nat.add_mul,Nat.add_assoc]

theorem Series.vals_add (a : Series) (o k l : Nat) :
    (a.slice o (k+l)).vals=(a.slice o k).vals++(a.slice (o+k) l).vals := by
  simp only [Series.vals,Series.slice,List.range_add,List.map_append,List.map_map]
  congr 1
  apply List.map_congr_left
  intro i _
  change a.start+o*a.step+(k+i)*a.step=a.start+(o+k)*a.step+i*a.step
  simp only [Nat.add_mul]
  ac_rfl

theorem Series.first_mem {a : Series} (h : 0 < a.count) : a.start ∈ a.vals :=
  List.mem_map.mpr ⟨0,List.mem_range.mpr h,by simp⟩

theorem Series.last_mem {a : Series} (h : 0 < a.count) :
    (a.start+(a.count-1)*a.step) ∈ a.vals :=
  List.mem_map.mpr ⟨a.count-1,List.mem_range.mpr (by omega),rfl⟩

def Series.full (a : Series) (b : Nat) : List Series :=
  (List.range (a.count/b)).map fun i => a.slice (i*b) b

def Series.rest (a : Series) (b : Nat) : Series :=
  a.slice (a.count/b*b) (a.count%b)

theorem Series.full_length (a : Series) (b : Nat) : (a.full b).length=a.count/b := by
  rw [Series.full,List.length_map,List.length_range]

private theorem full_vals_aux (a : Series) (b q : Nat) :
    ((List.range q).flatMap (fun i => (a.slice (i*b) b).vals))=(a.slice 0 (q*b)).vals := by
  induction q with
  | zero => simp [Series.slice,Series.vals]
  | succ q ih =>
    rw [List.range_succ,List.flatMap_append,List.flatMap_singleton,ih,
      Nat.add_mul,Nat.one_mul,Series.vals_add,Nat.zero_add]

theorem Series.parts_vals (a : Series) (b : Nat) :
    (a.full b).flatMap Series.vals ++ (a.rest b).vals=a.vals := by
  rw [Series.full,List.flatMap_map]
  change ((List.range (a.count/b)).flatMap (fun i => (a.slice (i*b) b).vals)) ++ (a.rest b).vals = _
  rw [full_vals_aux]
  unfold Series.rest
  have h := Series.vals_add a 0 (a.count/b*b) (a.count%b)
  rw [Nat.zero_add] at h
  rw [← h]
  have eq : a.count/b*b + a.count%b=a.count := by
    rw [Nat.mul_comm (a.count/b) b,Nat.add_comm,Nat.mod_add_div]
  rw [eq,Series.slice_zero]

theorem Series.full_props {a r : Series} {b : Nat} (h : r ∈ a.full b) :
    r.count=b ∧ r.step=a.step ∧ ∀ x ∈ r.vals, x ∈ a.vals := by
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp h
  have le := Nat.mul_le_mul_right b (show i+1 ≤ a.count/b from by
    have := List.mem_range.mp hi; omega)
  rw [Nat.add_mul,Nat.one_mul] at le
  exact ⟨rfl,rfl,fun _ hx => Series.slice_mem
    (Nat.le_trans le (Nat.div_mul_le_self a.count b)) hx⟩

theorem Series.rest_props {a : Series} {b : Nat} :
    (a.rest b).count=a.count%b ∧ (a.rest b).step=a.step ∧ ∀ x ∈ (a.rest b).vals, x ∈ a.vals := by
  refine ⟨rfl,rfl,?_⟩
  intro x hx
  apply Series.slice_mem (o:=a.count/b*b) (k:=a.count%b) _ hx
  rw [Nat.mul_comm (a.count/b) b,Nat.add_comm,Nat.mod_add_div]
  exact Nat.le_refl _

theorem sum_constant {α : Type} (xs : List α) (c : Nat) :
    (xs.map (fun _ => c)).sum=xs.length*c := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons,List.sum_cons,List.length_cons,ih,Nat.add_mul,Nat.one_mul]
    omega

theorem singleMany {xs : List Nat} {N : Nat} (hi : ∀ x ∈ xs, x ≤ N) (Nn : N ≤ n)
    (Ng : G ≤ N) : Nonempty (BoardBatch (xs.map sq) (xs.length*singleExtra N) 0) := by
  have b := BoardBatch.many xs (fun x => [sq x]) (fun _ => singleExtra N) (fun _ => 0)
    (fun x h => ⟨singleBatch (hi x h) Nn Ng⟩)
  have eq : xs.flatMap (fun x => [sq x])=xs.map sq := by
    simpa only [List.flatMap_map] using List.flatMap_singleton' (xs.map sq)
  rw [eq,sum_constant,sum_constant,Nat.mul_zero] at b
  exact b

def paired (xs : List Nat) : List Dim :=
  xs.map sq ++ xs.map (fun x => sq (x+4*G))

private theorem paired_append (xs ys : List Nat) :
    (paired xs++paired ys).Perm (paired (xs++ys)) := by
  simp only [paired,List.map_append,List.append_assoc]
  exact (List.perm_append_comm_assoc (xs.map fun x => sq (x+4*G)) (ys.map sq)
    (ys.map fun x => sq (x+4*G))).append_left (xs.map sq)

theorem paired_flat {α : Type} (xs : List α) (f : α → List Nat) :
    (xs.flatMap (fun a => paired (f a))).Perm (paired (xs.flatMap f)) := by
  induction xs with
  | nil => exact List.Perm.refl _
  | cons x xs ih =>
    rw [List.flatMap_cons,List.flatMap_cons]
    exact (ih.append_left (paired (f x))).trans (paired_append (f x) (xs.flatMap f))

def shortSingle : Nat := singleExtra (5*G)

private theorem short_room : 5*G ≤ n := by
  have h : 5*G ≤ E 1995071 := emono (a:=3) (by rw [e_eq]; decide) gapScale_upper
  exact Nat.le_trans h (Nat.le_trans (ele (by decide)) n_large)

private theorem mixed_short_full (a : Series) (count : a.count=mixLen)
    (hi : ∀ x ∈ a.vals, x ≤ s0) :
    Nonempty (BoardBatch (paired a.vals) (mixedExtra+(2*mixE)*shortSingle) 0) := by
  have pos : 0 < a.count := count.symm ▸ mixLen_pos
  have high := hi _ (Series.last_mem pos)
  rw [count] at high
  obtain ⟨mix⟩ := mixedBatch high
  let rest := a.slice mixCore (2*mixE)
  have rFit : mixCore+2*mixE ≤ a.count := by rw [mix_split,count]; exact Nat.le_refl _
  have size : rest.vals.length=2*mixE := Series.vals_length rest
  obtain ⟨tail⟩ := singleMany
    (xs:=rest.vals) (N:=5*G)
    (fun x m => by have h := hi x (Series.slice_mem rFit m); have g : s0 ≤ G := s0_le_gapScale; omega)
    short_room (by omega)
  rw [size] at tail
  have smallEq : smallItems (mixPattern a.start a.step) = (a.slice 0 mixCore).vals.map sq := by
    simp only [smallItems,mixPattern,mixCore,Series.vals,Series.slice,List.map_map,Nat.zero_mul,Nat.add_zero]
    rfl
  have largeEq : largeItems (mixPattern a.start a.step) = a.vals.map (fun x => sq (x+4*G)) := by
    simp only [largeItems,mixPattern,Series.vals,List.map_map,count,mixLen]
    rfl
  have aCut : (a.slice 0 mixCore).vals ++ rest.vals=a.vals := by
    change (a.slice 0 mixCore).vals ++ (a.slice mixCore (2*mixE)).vals=a.vals
    have h := Series.vals_add a 0 mixCore (2*mixE)
    rw [Nat.zero_add] at h
    rw [← h,mix_split,← count,Series.slice_zero]
  have perm : ((smallItems (mixPattern a.start a.step) ++ largeItems (mixPattern a.start a.step))
      ++ rest.vals.map sq).Perm (paired a.vals) := by
    rw [smallEq,largeEq,paired]
    have swap := (List.perm_append_comm (l₁ := a.vals.map (fun x => sq (x+4*G)))
        (l₂ := rest.vals.map sq)).append_left ((a.slice 0 mixCore).vals.map sq)
    have eq : (a.slice 0 mixCore).vals.map sq ++ rest.vals.map sq=a.vals.map sq := by
      rw [← List.map_append,aCut]
    have shaped : (((a.slice 0 mixCore).vals.map sq ++ a.vals.map (fun x => sq (x+4*G))) ++
        rest.vals.map sq).Perm
        (((a.slice 0 mixCore).vals.map sq ++ rest.vals.map sq) ++ a.vals.map (fun x => sq (x+4*G))) := by
      simpa only [List.append_assoc] using swap
    rwa [eq] at shaped
  exact ⟨(mix.join tail).move perm⟩

private theorem paired_single (xs : List Nat) (hi : ∀ x ∈ xs, x ≤ s0) :
    Nonempty (BoardBatch (paired xs) ((2*xs.length)*shortSingle) 0) := by
  have h : ∀ x ∈ xs ++ xs.map (·+4*G), x ≤ 5*G := by
    intro x hx
    rcases List.mem_append.mp hx with hk | hm
    · have q := hi x hk
      have g : s0 ≤ G := s0_le_gapScale
      omega
    · obtain ⟨k,hk,rfl⟩ := List.mem_map.mp hm
      have q := hi k hk
      have g : s0 ≤ G := s0_le_gapScale
      omega
  have pack := singleMany h short_room (by omega)
  rw [List.map_append,List.map_map,List.length_append,List.length_map,← Nat.two_mul] at pack
  exact pack

def shortExtra (a : Series) : Nat :=
  (a.count/mixLen)*(mixedExtra+(2*mixE)*shortSingle)+(2*(a.count%mixLen))*shortSingle

theorem shortSeries (a : Series) (hi : ∀ x ∈ a.vals, x ≤ s0) :
    Nonempty (BoardBatch (paired a.vals) (shortExtra a) 0) := by
  obtain ⟨full⟩ := BoardBatch.many (a.full mixLen) (fun r => paired r.vals)
    (fun _ => mixedExtra+(2*mixE)*shortSingle) (fun _ => 0)
    (fun r hr => mixed_short_full r (Series.full_props hr).1
      (fun x hx => hi x ((Series.full_props hr).2.2 x hx)))
  obtain ⟨tail⟩ := paired_single (a.rest mixLen).vals
    (fun x hx => hi x (Series.rest_props.2.2 x hx))
  rw [sum_constant,sum_constant,Nat.mul_zero,Series.full_length] at full
  rw [Series.vals_length] at tail
  let f := full.move (paired_flat (a.full mixLen) Series.vals)
  have e := (paired_append ((a.full mixLen).flatMap Series.vals) (a.rest mixLen).vals)
  rw [Series.parts_vals] at e
  exact ⟨(f.join tail).move e⟩

def longExtra (a : Series) : Nat :=
  (a.count/regLen)*regularExtra+(a.count%regLen)*singleExtra n

def longUnits (a : Series) : Nat := (a.count/regLen)*regularUnits

theorem longSeries (a : Series) (bounds : ∀ x ∈ a.vals, s0 < x ∧ x ≤ n)
    (step : a.step ≤ 2^411002) :
    Nonempty (BoardBatch (a.vals.map sq) (longExtra a) (longUnits a)) := by
  have each (r : Series) (hr : r ∈ a.full regLen) :
      Nonempty (BoardBatch (r.vals.map sq) regularExtra regularUnits) := by
    obtain ⟨count,same,mem⟩ := Series.full_props hr
    have first := bounds r.start (mem r.start (Series.first_mem (count.symm ▸ regLen_pos)))
    have b := regularBatch first.1 first.2 (same.symm ▸ step)
    have eq : regularItems r.start r.step=r.vals.map sq := by
      simp only [regularItems,Series.vals,count,List.map_map]
      rfl
    exact ⟨eq ▸ b⟩
  obtain ⟨full⟩ := BoardBatch.many (a.full regLen) (fun r => r.vals.map sq)
    (fun _ => regularExtra) (fun _ => regularUnits) each
  obtain ⟨tail⟩ := singleMany (xs:=(a.rest regLen).vals) (N:=n)
    (fun x h => (bounds x (Series.rest_props.2.2 x h)).2) (Nat.le_refl _) gap_le_n
  rw [sum_constant,sum_constant,Series.full_length] at full
  rw [Series.vals_length] at tail
  have eq : ((a.full regLen).flatMap (fun r => r.vals.map sq)) ++ (a.rest regLen).vals.map sq = a.vals.map sq := by
    rw [← List.map_flatMap,← List.map_append,Series.parts_vals]
  have combine := full.join tail
  rw [eq,Nat.add_zero] at combine
  exact ⟨combine⟩

end PSR.Band
