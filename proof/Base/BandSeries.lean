import BandSeriesAssemble

namespace PSR.Band

open PSR.Example ScaleStock

set_option exponentiation.threshold 2100000
set_option maxRecDepth 8192

def s0 : Nat := 1000*33*(2^33)*topT*L 188000

structure SeriesPartition {js : LabelList} (s : Scales js) where
  short : List Series
  long : List Series
  short_size : short.length ≤ 2^402525
  long_size : long.length ≤ 2^402525
  short_valid : ∀ a ∈ short, 0 < a.count ∧ 0 < a.step ∧ a.step ≤ 2^411002 ∧
    ∀ k ∈ a.vals, 1 ≤ k ∧ k ≤ s0
  long_valid : ∀ a ∈ long, 0 < a.count ∧ 0 < a.step ∧ a.step ≤ 2^411002 ∧
    ∀ k ∈ a.vals, s0 < k ∧ k ≤ n
  perm : (ordinary n (saved s.ts (stages.flatMap js))).Perm
    (short.flatMap Series.vals ++ (short.flatMap Series.vals).map (fun k => k+4*gapScale)
      ++ long.flatMap Series.vals)

theorem top_length_eq : topL = L 395000 := flowLength_eq 395000

theorem s0_le_gapScale : s0 ≤ gapScale := by
  unfold s0 gapScale
  rw [top_length_eq]
  exact Nat.mul_le_mul_left _ (length_le (by decide))

theorem s0_lower : E 1788065 ≤ s0 := by
  have constant : E 15 ≤ 1000*33 := by rw [e_eq]; decide
  have e33 : E 33 ≤ 2^33 := Nat.le_of_eq (e_eq _)
  exact ebelow (ebelow (ebelow constant e33) (Nat.le_refl topT))
    (length_lower (i:=188000) (by decide))

theorem s0_upper : s0 ≤ E 1788067 := by
  have constant : 1000*33 ≤ E 16 := by rw [e_eq]; decide
  have e33 : 2^33 ≤ E 33 := Nat.le_of_eq (e_eq _).symm
  have Lhi : L 188000 ≤ E 188018 := by
    unfold L
    rw [← e_eq 188000]
    exact emono (a:=18) (by rw [e_eq]; decide) (Nat.le_refl (E 188000))
  exact emono (emono (emono constant e33) (Nat.le_refl topT)) Lhi

theorem gapScale_lower : E 1995066 ≤ gapScale := by
  have constant : E 15 ≤ 1000*33 := by rw [e_eq]; decide
  have e33 : E 33 ≤ 2^33 := Nat.le_of_eq (e_eq _)
  have Llo : E 395018 ≤ L 395000 := by
    unfold L
    rw [← e_eq 395000]
    exact ebelow (a:=18) (by rw [e_eq]; decide) (Nat.le_refl (E 395000))
  unfold gapScale
  rw [top_length_eq]
  exact ebelow (ebelow (ebelow constant e33) (Nat.le_refl topT)) Llo

theorem gapScale_upper : gapScale ≤ E 1995068 := by
  have constant : 1000*33 ≤ E 16 := by rw [e_eq]; decide
  have e33 : 2^33 ≤ E 33 := Nat.le_of_eq (e_eq _).symm
  unfold gapScale
  rw [top_length_eq]
  exact emono (emono (emono constant e33) (Nat.le_refl topT)) (length_upper (by decide))

theorem n_large : E 2000000 ≤ n := by
  have mEq : multiplier = E (999999+1) := (e_eq _).symm
  unfold n count
  rw [mEq]
  calc
    E 2000000 = E (999999+1) * E (999999+1) := (emul (999999+1) (999999+1)).symm
    _ ≤ 3 * E (999999+1) * E (999999+1) :=
      Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_left _ (by decide))

theorem series_windows : s0 ≤ 4*gapScale ∧ 4*gapScale+s0 ≤ n := by
  have lower := s0_le_gapScale
  refine ⟨by omega,?_⟩
  calc
    4*gapScale+s0 ≤ 8*gapScale := by omega
    _ ≤ E 1995071 := emono (a:=3) (by rw [e_eq]; decide) gapScale_upper
    _ ≤ E 2000000 := ele (by decide)
    _ ≤ n := n_large

theorem series_saved_low {js : LabelList} (s : Scales js) :
    ∀ k ∈ saved s.ts (stages.flatMap js), k < 4*gapScale := by
  intro k hk
  obtain ⟨t,ht,mt⟩ := List.mem_flatMap.mp hk
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp mt
  have klt : j*t < E 1995033 := by rw [e_eq]; exact s.small t ht j hj
  have lg := Nat.le_trans (ele (show 1995033 ≤ 1995066 by decide)) gapScale_lower
  omega

theorem regular_size_bound {P T U lo hi : Nat} {js : List Nat}
    (p : P ≤ E 16001) (len : js.length ≤ E 7520)
    (labels : ∀ j ∈ js, j ≤ E 395001) : (regularRuns P T U lo hi js).length ≤ E 402523 := by
  have h := intervalRuns_length (P:=P) (T:=T) (U:=U) (lo:=lo) (hi:=hi) labels
  have bound : js.length*(E 395001*2) ≤ E 402522 := by
    rw [etwice]
    exact emono len (Nat.le_refl _)
  exact Nat.le_trans (live_length _)
    (Nat.le_trans h (eplus (Nat.le_trans p (ele (by decide))) bound))

theorem return_size_bound (P T U S D : Nat) (js : List Nat) :
    (returnRuns P T U S D js).length ≤ js.length := by
  have bound := live_length ((lowSavedRuns P T U S js).map (fun a => a.shift D))
  simpa only [returnRuns,lowSavedRuns,List.length_map] using bound

theorem series_step_bound {P t : Nat} {js : List Nat} (hp : 0 < P) (p : P ≤ E 16001)
    (pos : ∀ j ∈ js, 0 < j) (labels : ∀ j ∈ js, j ≤ E 395001)
    (form : t=P ∨ ∃ j ∈ js, t=j*P) : 0 < t ∧ t ≤ 2^411002 := by
  rw [← e_eq 411002]
  rcases form with rfl | ⟨j,hj,rfl⟩
  · exact ⟨hp,Nat.le_trans p (ele (by decide))⟩
  · exact ⟨Nat.mul_pos (pos j hj) hp,emono (labels j hj) p⟩

theorem seriesPartition {js : LabelList} (s : Scales js) (ex : Examples js) :
    Nonempty (SeriesPartition s) := by
  let J := stages.flatMap js
  let T : Nat := 2^1600000
  let U : Nat := 2^1600032
  let D := 4*gapScale
  let sh := regularRuns s.P T U 1 s0 J
  let left := regularRuns s.P T U (s0+1) D J
  let back := returnRuns s.P T U s0 D J
  let right := regularRuns s.P T U (D+s0+1) n J
  let long := left++back++right
  have ⟨nd,pos,len,cap,_⟩ := ex
  have cap' : ∀ j ∈ J, j ≤ E 395001 := fun j h => by rw [e_eq]; exact Nat.le_of_lt (cap j h)
  have p' : s.P ≤ E 16001 := by rw [e_eq]; exact s.hi
  have len' : J.length ≤ E 7520 := by rw [e_eq]; exact Nat.le_of_lt len
  have hp : 1 < s.P := s.prime.1
  have hp' : 0 < s.P := by omega
  have tpos : 0 < T := Nat.pow_pos (by decide)
  have order : T ≤ U := @Nat.pow_le_pow_right 2 (by decide) 1600000 1600032 (by decide)
  have unique := residues_of_safe s.usable
  have hReg {lo hi} (x : Nat) :
      x ∈ (regularRuns s.P T U lo hi J).flatMap Series.vals ↔
        lo ≤ x ∧ x ≤ hi ∧ x ∉ saved s.ts J := regularRuns_mem hp tpos pos unique s.mem
  have hBack (x : Nat) :
      x ∈ back.flatMap Series.vals ↔
        D < x ∧ x ≤ D+s0 ∧ (x-D) ∈ saved s.ts J :=
    returnRuns_mem hp pos s.mem
  have ndReg (lo hi : Nat) : ((regularRuns s.P T U lo hi J).flatMap Series.vals).Nodup := by
    rw [regularRuns,live_flat]
    exact intervalRuns_nodup hp' tpos order pos nd unique
  have ndBack : (back.flatMap Series.vals).Nodup := by
    change ((returnRuns s.P T U s0 D J).flatMap Series.vals).Nodup
    rw [returnRuns_flat]
    exact add_map_nodup (lowSavedRuns_nodup hp pos nd unique) D
  have countReg (lo hi : Nat) : (regularRuns s.P T U lo hi J).length ≤ E 402523 :=
    regular_size_bound p' len' cap'
  have countBack : back.length ≤ E 7520 :=
    Nat.le_trans (return_size_bound s.P T U s0 D J) len'
  have boundShort : sh.length ≤ 2^402525 := by
    rw [← e_eq]
    exact Nat.le_trans (countReg 1 s0) (ele (by decide))
  have boundLong : long.length ≤ 2^402525 := by
    change (left++back++right).length ≤ 2^402525
    rw [← e_eq 402525,List.length_append,List.length_append]
    have b := Nat.add_le_add (Nat.add_le_add (countReg (s0+1) D) countBack)
      (countReg (D+s0+1) n)
    apply Nat.le_trans b
    rw [Nat.add_right_comm,eadd]
    exact eplus (Nat.le_refl (E 402524)) (ele (show 7520 ≤ 402524 by decide))
  have stepReg {lo hi : Nat} {a : Series} (h : a ∈ regularRuns s.P T U lo hi J) :
      0 < a.count ∧ 0 < a.step ∧ a.step ≤ 2^411002 :=
    ⟨live_count h,series_step_bound hp' p' pos cap' (intervalRuns_step (List.mem_filter.mp h).1)⟩
  have stepBack {a : Series} (h : a ∈ back) :
      0 < a.count ∧ 0 < a.step ∧ a.step ≤ 2^411002 := by
    obtain ⟨b,hb,eq⟩ := List.mem_map.mp (List.mem_filter.mp h).1
    refine ⟨live_count h,series_step_bound hp' p' pos cap' (Or.inr ?_)⟩
    rw [← eq]
    change ∃ j ∈ J, b.step=j*s.P
    exact lowSavedRuns_step hb
  have split : (ordinary n (saved s.ts J)).Perm
      (sh.flatMap Series.vals ++ (sh.flatMap Series.vals).map (·+D) ++ (long.flatMap Series.vals)) := by
    simp only [long,List.flatMap_append]
    exact ordinary_windows series_windows.1 series_windows.2 (series_saved_low s)
      (ndReg 1 s0) (ndReg (s0+1) D) ndBack (ndReg (D+s0+1) n)
      hReg hReg hBack hReg
  refine ⟨⟨sh,long,boundShort,boundLong,?_,?_,split⟩⟩
  · intro a ha
    obtain ⟨c,p,b⟩ := stepReg ha
    refine ⟨c,p,b,?_⟩
    intro x hx
    have h := (hReg x).mp (List.mem_flatMap.mpr ⟨a,ha,hx⟩)
    exact ⟨h.1,h.2.1⟩
  · intro a ha
    rcases List.mem_append.mp ha with inLeft | inRight
    · rcases List.mem_append.mp inLeft with hl | hm
      · obtain ⟨c,p,b⟩ := stepReg hl
        refine ⟨c,p,b,?_⟩
        intro x hx
        have h := (hReg x).mp (List.mem_flatMap.mpr ⟨a,hl,hx⟩)
        have win := series_windows.2
        exact ⟨by omega,by omega⟩
      · obtain ⟨c,p,b⟩ := stepBack hm
        refine ⟨c,p,b,?_⟩
        intro x hx
        have h := (hBack x).mp (List.mem_flatMap.mpr ⟨a,hm,hx⟩)
        have win := series_windows
        change 4*gapScale < x ∧ x ≤ 4*gapScale+s0 ∧ _ at h
        exact ⟨by omega,by omega⟩
    · obtain ⟨c,p,b⟩ := stepReg inRight
      refine ⟨c,p,b,?_⟩
      intro x hx
      have h := (hReg x).mp (List.mem_flatMap.mpr ⟨a,inRight,hx⟩)
      exact ⟨by omega,h.2.1⟩

#print axioms seriesPartition

end PSR.Band
