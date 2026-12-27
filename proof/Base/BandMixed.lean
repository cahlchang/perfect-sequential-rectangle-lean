import Inventory

namespace PSR.Band

open ScaleGrid ScaleCollar Mixed

def smallItems (p : Pattern) : List Dim :=
  (List.range (p.e*(p.e-1))).map (fun i => sq (p.first+i*p.stride))

def largeItems (p : Pattern) : List Dim :=
  (List.range (p.e*(p.e+1))).map (fun i => sq (p.first+i*p.stride+4*p.margin))

private def mixPairs {α β : Type} (xs : List α) (ys : List β) : List (α × β) :=
  ys.flatMap fun b => xs.map fun a => (a,b)

private theorem mixPairs_mem {α β : Type} {xs : List α} {ys : List β} {a : α} {b : β} :
    (a,b) ∈ mixPairs xs ys ↔ a ∈ xs ∧ b ∈ ys := by
  constructor
  · intro h
    obtain ⟨c,hc,h⟩ := List.mem_flatMap.mp h
    obtain ⟨z,hz,eq⟩ := List.mem_map.mp h
    cases eq
    exact ⟨hz,hc⟩
  · rintro ⟨ha,hb⟩
    exact List.mem_flatMap.mpr ⟨b,hb,List.mem_map.mpr ⟨a,ha,rfl⟩⟩

private theorem mixPairs_nodup {α β : Type} {xs : List α} {ys : List β}
    (hx : xs.Nodup) (hy : ys.Nodup) : (mixPairs xs ys).Nodup := by
  apply PSR.distinct_flat hy
  · intro b _
    exact hx.map _ (fun a c ne eq => ne (congrArg Prod.fst eq))
  · intro a _ b _ z za zb
    obtain ⟨_,_,ea⟩ := List.mem_map.mp za
    obtain ⟨_,_,eb⟩ := List.mem_map.mp zb
    exact congrArg Prod.snd (ea.trans eb.symm)

private theorem mixed_index_perm {α : Type} {xs : List α} (nd : xs.Nodup)
    (f : α → Nat) (n : Nat) (injective : ∀ a ∈ xs, ∀ b ∈ xs, f a=f b → a=b)
    (range : ∀ a ∈ xs, f a < n) (hit : ∀ i < n, ∃ a ∈ xs, f a=i) :
    (xs.map f).Perm (List.range n) := by
  have nd' : (xs.map f).Nodup := by
    clear range hit n
    induction xs with
    | nil => exact List.nodup_nil
    | cons a xs ih =>
      obtain ⟨abs,tail⟩ := List.nodup_cons.mp nd
      apply List.nodup_cons.mpr
      refine ⟨?_,ih tail (fun a ha b hb => injective a (List.mem_cons_of_mem _ ha) b
        (List.mem_cons_of_mem _ hb))⟩
      · intro m
        obtain ⟨b,hb,e⟩ := List.mem_map.mp m
        exact abs ((injective b (List.mem_cons_of_mem _ hb) a List.mem_cons_self e) ▸ hb)
  apply (List.perm_ext_iff_of_nodup nd' List.nodup_range).mpr
  intro i
  constructor
  · intro h
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp h
    exact List.mem_range.mpr (range a ha)
  · intro h
    exact List.mem_map.mpr (hit i (List.mem_range.mp h))

private theorem finFlat {α : Type} (n : Nat) (f : Nat → List α) :
    (List.finRange n).flatMap (fun a => f a.val) = (List.range n).flatMap f := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih =>
    rw [List.finRange_succ,List.range_succ_eq_map,List.flatMap_cons,List.flatMap_cons,
      List.flatMap_map,List.flatMap_map]
    exact congrArg (f 0 ++ ·) (ih (fun i => f (i+1)))

private theorem flatMap_eq_on {α β : Type} {xs : List α} {f g : α → List β}
    (eq : ∀ x ∈ xs, f x=g x) : xs.flatMap f=xs.flatMap g := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.flatMap_cons,List.flatMap_cons,eq x List.mem_cons_self,
      ih (fun y hy => eq y (List.mem_cons_of_mem x hy))]

private theorem trimFlat {α : Type} (n : Nat) (f : Nat → List α)
    (zero : f 0=[]) (last : f (n+1)=[]) :
    (List.range (n+2)).flatMap f=(List.range n).flatMap (fun k => f (k+1)) := by
  rw [List.range_succ (n:=n+1),List.range_succ_eq_map,List.flatMap_append,List.flatMap_cons,
    List.flatMap_map,zero,List.nil_append,List.flatMap_cons,last,List.flatMap_nil,List.nil_append,List.append_nil]

private def smallPoints (p : Pattern) : List (Nat × Nat) :=
  mixPairs (List.range p.e) (List.range (p.e-1))

private theorem smallPoints_mem {p : Pattern} {a c : Nat} :
    (a,c) ∈ smallPoints p ↔ a < p.e ∧ c < p.e-1 := by
  rw [smallPoints,mixPairs_mem,List.mem_range,List.mem_range]

private theorem smallRanks {p : Pattern} (h : 0 < p.e) :
    ((smallPoints p).map (fun ac => smallIndex p ac.1 ac.2)).Perm (List.range (p.e*(p.e-1))) := by
  apply mixed_index_perm (mixPairs_nodup List.nodup_range List.nodup_range)
  · intro a ha b hb e
    have ra := smallIndex_decode p a.1 a.2 (smallPoints_mem.mp ha).1
    have rb := smallIndex_decode p b.1 b.2 (smallPoints_mem.mp hb).1
    rw [e] at ra
    exact Prod.ext (ra.1.symm.trans rb.1) (ra.2.symm.trans rb.2)
  · intro a ha
    obtain ⟨u,v⟩ := smallPoints_mem.mp ha
    have le := Nat.mul_le_mul_left p.e (show a.2+1 ≤ p.e-1 by omega)
    rw [Nat.mul_add,Nat.mul_one] at le
    unfold smallIndex
    omega
  · intro i hi
    obtain ⟨ha,hc,e⟩ := smallIndex_encode p i h hi
    exact ⟨(i%p.e,i/p.e),smallPoints_mem.mpr ⟨ha,hc⟩,e⟩

private theorem patches_small {p : Pattern} (h : 2 ≤ p.e) (ox oy : Int) :
    patches (p.e+2) (p.e+1) (patch p ox oy) =
      (smallPoints p).map (fun ac => smallSquare p ox oy ac.1 ac.2) := by
  unfold patches
  rw [finFlat (p.e+1) (fun j =>
    (List.finRange (p.e+2)).flatMap (fun i => patch p ox oy (i.val+1) (j+1)))]
  rw [show p.e+1=(p.e-1)+2 by omega]
  rw [trimFlat (p.e-1)]
  · rw [smallPoints,mixPairs,List.map_flatMap]
    apply flatMap_eq_on
    intro c hc
    have hc := List.mem_range.mp hc
    rw [finFlat (p.e+2) (fun i => patch p ox oy (i+1) (c+1+1))]
    rw [trimFlat p.e]
    · rw [List.map_map]
      refine (flatMap_eq_on (g:=fun a => [smallSquare p ox oy a c]) ?_).trans ?_
      · intro a ha
        have ha := List.mem_range.mp ha
        exact patch_inner p ox oy a c ha (by omega)
      · simp only [Function.comp_def]
        simpa only [List.flatMap_map] using
          (List.flatMap_singleton' ((List.range p.e).map (fun a => smallSquare p ox oy a c)))
    · simp [patch]
    · have outside : ¬(2 ≤ p.e+1+1 ∧ p.e+1+1 ≤ p.e+1 ∧
          2 ≤ c+1+1 ∧ c+1+1 ≤ p.e) := by omega
      rw [patch,ite_eq_right outside]
  · have e (i : Fin (p.e+2)) : patch p ox oy (i.val+1) (0+1)=[] := by simp [patch]
    exact List.flatMap_eq_nil_iff.mpr (fun i _ => e i)
  · have e (i : Fin (p.e+2)) :
        patch p ox oy (i.val+1) (p.e-1+1+1)=[] := by
      have outside : ¬(2 ≤ i.val+1 ∧ i.val+1 ≤ p.e+1 ∧
          2 ≤ p.e-1+1+1 ∧ p.e-1+1+1 ≤ p.e) := by omega
      rw [patch,ite_eq_right outside]
    exact List.flatMap_eq_nil_iff.mpr (fun i _ => e i)

private theorem smallPieces_perm {p : Pattern} (h : 2 ≤ p.e) (ox oy : Int) :
    ((patches (p.e+2) (p.e+1) (patch p ox oy)).map extent).Perm (smallItems p) := by
  rw [patches_small h ox oy,List.map_map,smallItems]
  have eq (a : Nat × Nat) : extent (smallSquare p ox oy a.1 a.2) =
      sq (p.first+smallIndex p a.1 a.2*p.stride) := by
    rw [smallSquare_extent,small_index]
    have cast : ((p.first+smallIndex p a.1 a.2*p.stride : Nat) : Int) =
        (p.first : Int)+step p*(smallIndex p a.1 a.2 : Int) := by
      simp only [step,Int.natCast_add,Int.natCast_mul]
      ac_rfl
    rw [← cast]
    rfl
  have perm := (smallRanks (p:=p) (by omega)).map (fun i => sq (p.first+i*p.stride))
  rw [List.map_map] at perm
  have eqFun : extent ∘ (fun a : Nat × Nat => smallSquare p ox oy a.1 a.2) =
      (fun i : Nat => sq (p.first+i*p.stride)) ∘ (fun a : Nat × Nat => smallIndex p a.1 a.2) :=
    funext eq
  rw [eqFun]
  exact perm

private abbrev CellPoint (p : Pattern) := Fin (p.e+3) × Fin (p.e+2)

private def interior (p : Pattern) (r : CellPoint p) : Bool :=
  decide (1 ≤ r.1.val ∧ r.1.val ≤ p.e+1 ∧ 1 ≤ r.2.val ∧ r.2.val ≤ p.e)

private def cellPoints (p : Pattern) : List (CellPoint p) :=
  mixPairs (List.finRange (p.e+3)) (List.finRange (p.e+2))

private def largeRank (p : Pattern) (z : CellPoint p) : Nat :=
  largeIndex p (z.1.val-1) (z.2.val-1)

private theorem largePoint_bounds {p : Pattern} {z : CellPoint p}
    (h : interior p z=true) : 1 ≤ z.1.val ∧ z.1.val ≤ p.e+1 ∧
      1 ≤ z.2.val ∧ z.2.val ≤ p.e :=
  of_decide_eq_true h

private theorem mixed_fin_nodup (n : Nat) : (List.finRange n).Nodup := by
  apply List.nodup_iff_eq_of_getElem_eq.mpr
  intro a b ha hb e
  simpa using congrArg Fin.val e

private theorem largeRanks {p : Pattern} (h : 0 < p.e) :
    (((cellPoints p).filter (interior p)).map (largeRank p)).Perm (List.range (p.e*(p.e+1))) := by
  apply mixed_index_perm
    ((mixPairs_nodup (mixed_fin_nodup (p.e+3)) (mixed_fin_nodup (p.e+2))).sublist List.filter_sublist)
  · intro a ha b hb e
    have ⟨a₁,a₂,a₃,a₄⟩ := largePoint_bounds (List.mem_filter.mp ha).2
    have ⟨b₁,b₂,b₃,b₄⟩ := largePoint_bounds (List.mem_filter.mp hb).2
    have da := largeIndex_decode p (a.1.val-1) (a.2.val-1) (by omega)
    have db := largeIndex_decode p (b.1.val-1) (b.2.val-1) (by omega)
    change largeIndex p (a.1.val-1) (a.2.val-1)=largeIndex p (b.1.val-1) (b.2.val-1) at e
    rw [e] at da
    have first := da.1.symm.trans db.1
    have second := da.2.symm.trans db.2
    exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))
  · intro a ha
    have ⟨a₁,a₂,a₃,a₄⟩ := largePoint_bounds (List.mem_filter.mp ha).2
    have le := Nat.mul_le_mul_left p.e (show a.1.val-1 ≤ p.e by omega)
    unfold largeRank largeIndex
    rw [Nat.mul_add,Nat.mul_one]
    omega
  · intro r hr
    obtain ⟨ha,hc,eq⟩ := largeIndex_encode p r h hr
    let z : CellPoint p := (⟨r/p.e+1,by omega⟩,⟨(p.e-1-r%p.e)+1,by omega⟩)
    refine ⟨z,List.mem_filter.mpr ⟨mixPairs_mem.mpr ⟨List.mem_finRange _,List.mem_finRange _⟩,?_⟩,?_⟩
    · unfold interior
      apply decide_eq_true
      change 1 ≤ r/p.e+1 ∧ r/p.e+1 ≤ p.e+1 ∧
        1 ≤ p.e-1-r%p.e+1 ∧ p.e-1-r%p.e+1 ≤ p.e
      exact ⟨Nat.succ_le_succ (Nat.zero_le _),Nat.succ_le_succ ha,
        Nat.succ_le_succ (Nat.zero_le _),hc⟩
    · simp only [largeRank,z,Nat.add_sub_cancel,eq]

private def mixGrid {p : Pattern} {s : Nat} (h : BlockBounds p s) : Grid (p.e+2) (p.e+1) :=
  board p (box (boardDims p)) (padding p) (padding p)
    (by have := h.order; omega) (numeric_walls h)

private theorem largeExtent {p : Pattern} {s : Nat} (h : BlockBounds p s)
    (z : CellPoint p) (hz : interior p z=true) :
    extent ((mixGrid h).cell z.1 z.2) = sq (p.first+largeRank p z*p.stride+4*p.margin) := by
  have ⟨a₁,a₂,c₁,c₂⟩ := largePoint_bounds hz
  have ha : z.1.val-1 ≤ p.e := by omega
  have hc : z.2.val-1 < p.e := by omega
  have eq := largeSquare_cell p (box (boardDims p)) (padding p) (padding p)
    (by have := h.order; omega) (numeric_walls h) (z.1.val-1) (z.2.val-1) ha hc
  have xEq : (⟨z.1.val-1+1,by omega⟩ : Fin (p.e+3))=z.1 := Fin.ext (by
    change z.1.val-1+1=z.1.val
    omega)
  have yEq : (⟨z.2.val-1+1,by omega⟩ : Fin (p.e+2))=z.2 := Fin.ext (by
    change z.2.val-1+1=z.2.val
    omega)
  rw [xEq,yEq] at eq
  unfold mixGrid
  rw [eq,extent_square,large_index p _ _ hc]
  have cast : ((p.first+largeRank p z*p.stride+4*p.margin : Nat) : Int) =
      4*(p.margin : Int)+(p.first : Int)+step p*(largeIndex p (z.1.val-1) (z.2.val-1) : Int) := by
    simp only [largeRank,step,Int.natCast_add,Int.natCast_mul]
    ac_rfl
  rw [← cast]
  rfl

theorem mixedItems {p : Pattern} {s : Nat} (bounds : BlockBounds p s) :
    ∃ holes : List Dim, Shelves.Wide p.margin holes ∧
      ((Example.Board.mixed p s bounds).contents).Perm (smallItems p ++ largeItems p ++ holes) := by
  let vals := fun z : CellPoint p => extent ((mixGrid bounds).cell z.1 z.2)
  let holes := ((cellPoints p).filter (fun z => !interior p z)).map vals
  refine ⟨holes,?_,?_⟩
  · intro b hb
    obtain ⟨z,_,rfl⟩ := List.mem_map.mp hb
    have h := block_cell_span bounds z.1 z.2
    exact ⟨h.1,h.2.2.1⟩
  · have corePerm : (((cellPoints p).filter (interior p)).map vals).Perm (largeItems p) := by
      have perm := (largeRanks (p:=p) (by have := bounds.order; omega)).map
        (fun i => sq (p.first+i*p.stride+4*p.margin))
      rw [List.map_map] at perm
      unfold largeItems
      rwa [List.map_congr_left (fun z hz => largeExtent bounds z (List.mem_filter.mp hz).2)]
    have split := (List.filter_append_perm (interior p) (cellPoints p)).symm.map vals
    rw [List.map_append] at split
    have grid_perm : ((mixGrid bounds).cells.map extent).Perm (largeItems p ++ holes) := by
      have e : (mixGrid bounds).cells.map extent = (cellPoints p).map vals := by
        simp only [Grid.cells,cellPoints,mixPairs,List.map_flatMap,List.map_map,vals]
        rfl
      rw [e]
      exact split.trans (corePerm.append_right holes)
    have small_perm := smallPieces_perm bounds.order (padding p) (padding p)
    change ((blockPieces bounds).map extent).Perm _
    rw [blockPieces,pieces,List.map_append]
    change ((mixGrid bounds).cells.map extent ++
      (patches (p.e+2) (p.e+1) (patch p (padding p) (padding p))).map extent).Perm _
    simpa only [List.append_assoc] using
      (grid_perm.append small_perm).trans (List.perm_append_comm :
        ((largeItems p ++ holes) ++ smallItems p).Perm (smallItems p ++ (largeItems p ++ holes)))

#print axioms mixedItems

end PSR.Band
