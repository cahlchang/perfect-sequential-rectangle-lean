import BandBoardsChunks

namespace PSR.Band

open PSR.Example ScaleStock

set_option exponentiation.threshold 2100000
set_option maxRecDepth 8192

private theorem sum_add_map {α : Type} (xs : List α) (f g : α → Nat) :
    (xs.map fun a => f a+g a).sum=(xs.map f).sum+(xs.map g).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons,List.sum_cons,ih]
    omega

private theorem sum_mul_map {α : Type} (xs : List α) (f : α → Nat) (b : Nat) :
    (xs.map (fun a => f a*b)).sum=(xs.map f).sum*b := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons,List.sum_cons,ih,Nat.add_mul]

private theorem sum_le_map {α : Type} (xs : List α) {f g : α → Nat}
    (h : ∀ a ∈ xs, f a ≤ g a) : (xs.map f).sum ≤ (xs.map g).sum := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons x xs ih =>
    exact Nat.add_le_add (h x List.mem_cons_self) (ih (fun y hy => h y (List.mem_cons_of_mem x hy)))

private theorem values_count (xs : List Series) :
    (xs.flatMap Series.vals).length=(xs.map Series.count).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [List.flatMap_cons,List.length_append,List.map_cons,List.sum_cons,
      Series.vals_length,ih]

private theorem count_under {xs : List Series} {M : Nat}
    (nd : (xs.flatMap Series.vals).Nodup)
    (h : ∀ a ∈ xs, ∀ x ∈ a.vals, 1 ≤ x ∧ x ≤ M) :
    (xs.map Series.count).sum ≤ M := by
  rw [← values_count]
  have sub : xs.flatMap Series.vals ⊆ List.range' 1 M := by
    intro x hx
    obtain ⟨a,ha,mem⟩ := List.mem_flatMap.mp hx
    have q := h a ha x mem
    exact List.mem_range'_1.mpr ⟨q.1,by omega⟩
  exact Nat.le_trans (nd.length_le_of_subset sub) (by rw [List.length_range']; exact Nat.le_refl _)

private theorem sum_quotient {xs : List Series} {b c d : Nat}
    (size : (xs.map Series.count).sum ≤ E (c+d)) (den : E d ≤ b) :
    (xs.map (fun a => a.count/b)).sum ≤ E c := by
  have h : (xs.map (fun a => a.count/b)).sum*b ≤ (xs.map Series.count).sum := by
    rw [← sum_mul_map]
    exact sum_le_map _ (fun a _ => Nat.div_mul_le_self a.count b)
  apply Nat.le_of_mul_le_mul_right _ (epos d)
  rw [emul]
  exact Nat.le_trans (Nat.mul_le_mul_left _ den) (Nat.le_trans h size)

private theorem sum_remainder {xs : List Series} {b : Nat} (hb : 0 < b) :
    (xs.map (fun a => a.count%b)).sum ≤ xs.length*b := by
  rw [← sum_constant xs b]
  exact sum_le_map _ (fun a _ => Nat.le_of_lt (Nat.mod_lt _ hb))

private theorem shortSingle_hi : shortSingle ≤ E 3990143 := by
  unfold shortSingle singleExtra
  have e : 16*(5*G)*G=80*G^2 := by
    rw [Nat.pow_two]
    calc
      _ = (16*5)*(G*G) := by ac_rfl
      _ = _ := rfl
  rw [e]
  exact emono (a:=7) (by rw [e_eq]; decide) (esq gapScale_upper)

private theorem mixedPlus_hi : mixedExtra+(2*mixE)*shortSingle ≤ E 4196148 := by
  have mix : mixedExtra ≤ E 4196147 := by
    unfold mixedExtra
    exact emono (emono (a:=11) (by rw [e_eq]; decide) (Nat.le_refl (E 206000))) (esq gapScale_upper)
  have tail : (2*mixE)*shortSingle ≤ E 4196144 := by
    change (2*E 206000)*shortSingle ≤ _
    rw [twiceE]
    exact emono (Nat.le_refl _) shortSingle_hi
  exact eplus mix (Nat.le_trans tail (ele (by decide)))

private theorem regularExtra_hi : regularExtra ≤ E 4425079 := by
  have c : 400 ≤ E 9 := by rw [e_eq]; decide
  have k : 400*largeK ≤ E 430009 := emono c largeK_upper
  have a : 400*largeK*n ≤ E 2430011 := emono k n_upper
  have g : G ≤ E 1995068 := gapScale_upper
  change (400*largeK*n)*G ≤ E 4425079
  exact @emono (400*largeK*n) G 2430011 1995068 a g

private theorem regularUnits_hi : regularUnits ≤ E 430003 := by
  have p := epos 430000
  have h := Nat.mul_le_mul_left 4 largeK_upper
  have e : (8 : Nat) ≤ E 3 := Nat.le_of_eq (e_eq 3).symm
  have bound : regularUnits ≤ 8*E 430000 := by unfold regularUnits; omega
  exact Nat.le_trans bound (emono e (Nat.le_refl _))

private theorem longSingle_hi : singleExtra n ≤ E 3995074 := by
  unfold singleExtra
  exact emono (emono (a:=4) (by rw [e_eq]; decide) n_upper) gapScale_upper

private theorem short_cost_bound {xs : List Series}
    (total : (xs.map Series.count).sum ≤ s0) (count : xs.length ≤ E 402525) :
    (xs.map shortExtra).sum ≤ E 5572216 := by
  have full : (xs.map (fun a => a.count/mixLen)).sum ≤ E 1376067 :=
    sum_quotient (c:=1376067) (d:=412000) (Nat.le_trans total s0_upper) mixLen_lower
  have rest : (xs.map (fun a => a.count%mixLen)).sum ≤ E 814526 :=
    Nat.le_trans (sum_remainder mixLen_pos) (emono count mixLen_upper)
  have a : (xs.map (fun a => (a.count/mixLen)*(mixedExtra+(2*mixE)*shortSingle))).sum ≤ E 5572215 := by
    rw [sum_mul_map]
    exact emono full mixedPlus_hi
  have b : (xs.map (fun a => (2*(a.count%mixLen))*shortSingle)).sum ≤ E 4804670 := by
    rw [sum_mul_map]
    have e (r : Series) : 2*(r.count%mixLen)=r.count%mixLen*2 := by omega
    have eq : (xs.map (fun a => 2*(a.count%mixLen))).sum =
        (xs.map (fun a => a.count%mixLen)).sum*2 := by
      rw [← sum_mul_map,List.map_congr_left (fun r _ => e r)]
    rw [eq]
    have two : (xs.map (fun a => a.count%mixLen)).sum*2 ≤ E 814527 := by
      refine Nat.le_trans (Nat.mul_le_mul_right 2 rest) ?_
      exact Nat.le_of_eq (etwice 814526)
    exact emono two shortSingle_hi
  unfold shortExtra
  rw [sum_add_map]
  exact eplus a (Nat.le_trans b (ele (by decide)))

private theorem long_cost_bound {xs : List Series}
    (total : (xs.map Series.count).sum ≤ n) (count : xs.length ≤ E 402525) :
    (xs.map longExtra).sum ≤ E 5565084 ∧ (xs.map longUnits).sum ≤ E 1570100 := by
  have full : (xs.map (fun a => a.count/regLen)).sum ≤ E 1140004 :=
    sum_quotient (c:=1140004) (d:=859998) (Nat.le_trans total n_upper) regLen_lower
  have rest : (xs.map (fun a => a.count%regLen)).sum ≤ E 1262525 :=
    Nat.le_trans (sum_remainder regLen_pos) (emono count regLen_upper)
  have a : (xs.map (fun a => (a.count/regLen)*regularExtra)).sum ≤ E 5565083 := by
    rw [sum_mul_map]
    exact emono full regularExtra_hi
  have b : (xs.map (fun a => (a.count%regLen)*singleExtra n)).sum ≤ E 5257599 := by
    rw [sum_mul_map]
    exact emono rest longSingle_hi
  refine ⟨?_,?_⟩
  · unfold longExtra
    rw [sum_add_map]
    exact eplus a (Nat.le_trans b (ele (by decide)))
  · unfold longUnits
    rw [sum_mul_map]
    exact Nat.le_trans (emono full regularUnits_hi) (ele (show 1570007 ≤ 1570100 by decide))

theorem ordinaryBoards {js : LabelList} (s : Scales js) (ex : Examples js) :
    ∃ (bs : List Board) (holes : List Dim),
      (bs.flatMap Board.contents).Perm (inputs s.ts js ++ holes) ∧
      Shelves.Wide G (bs.map Board.size) ∧
      (∀ b ∈ bs.map Board.size, b.1+G ≤ E 2430010 ∧ b.2+G ≤ E 2430010) ∧
      Shelves.cost G (bs.map Board.size) ≤ area (inputs s.ts js)+E 5577600 ∧
      Rim.Zones holes (E 1570100) := by
  obtain ⟨p⟩ := seriesPartition s ex
  have ndOrd : (ordinary n (saved s.ts (stages.flatMap js))).Nodup :=
    (sizes_distinct n).sublist List.filter_sublist
  have nd := p.perm.nodup_iff.mp ndOrd
  have ns := (List.nodup_append.mp (List.nodup_append.mp nd).1).1
  have nl := (List.nodup_append.mp nd).2.1
  have sb := count_under ns (fun a ha => (p.short_valid a ha).2.2.2)
  have lb := count_under nl (fun a ha x hx =>
    ⟨by have h := ((p.long_valid a ha).2.2.2 x hx).1; omega,((p.long_valid a ha).2.2.2 x hx).2⟩)
  have sCount : p.short.length ≤ E 402525 := by rw [e_eq]; exact p.short_size
  have lCount : p.long.length ≤ E 402525 := by rw [e_eq]; exact p.long_size
  have sCost := short_cost_bound sb sCount
  have ⟨lCost,lUnits⟩ := long_cost_bound lb lCount
  obtain ⟨short⟩ := BoardBatch.many p.short (fun a => paired a.vals) shortExtra (fun _ => 0)
    (fun a ha => shortSeries a (fun x hx => (((p.short_valid a ha).2.2.2) x hx).2))
  obtain ⟨long⟩ := BoardBatch.many p.long (fun a => a.vals.map sq) longExtra longUnits
    (fun a ha => longSeries a (p.long_valid a ha).2.2.2 (p.long_valid a ha).2.2.1)
  rw [sum_constant,Nat.mul_zero] at short
  let short' := short.move (paired_flat p.short Series.vals)
  have equal : p.long.flatMap (fun a => a.vals.map sq) = (p.long.flatMap Series.vals).map sq := by
    rw [List.map_flatMap]
  rw [equal] at long
  have perm :
      (paired (p.short.flatMap Series.vals) ++ (p.long.flatMap Series.vals).map sq).Perm
        (inputs s.ts js) := by
    have h := (p.perm.map sq).symm
    simpa only [inputs,paired,List.map_append,List.map_map,Function.comp_def] using h
  have pack := (short'.join long).move perm
  have le : (p.short.map shortExtra).sum+(p.long.map longExtra).sum ≤ E 5577600 :=
    Nat.le_trans (eplus sCost (Nat.le_trans lCost (ele (by decide)))) (ele (by decide))
  have zone : 0+(p.long.map longUnits).sum ≤ E 1570100 := by rwa [Nat.zero_add]
  let out := pack.more le zone
  exact ⟨out.boards,out.holes,out.contents,out.wide,out.limits,out.cost,out.zones⟩

#print axioms ordinaryBoards

end PSR.Band
