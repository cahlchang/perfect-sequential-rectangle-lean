import BandBoardsBase

namespace PSR.Band

open PSR.Example ScaleStock

set_option exponentiation.threshold 2100000
set_option maxRecDepth 8192

def singleExtra (N : Nat) := 16*N*G
def mixedExtra : Nat := 2000*mixE*G^2
def regularExtra : Nat := 400*largeK*n*G
def regularUnits : Nat := 4*largeK+4

private theorem expand_area (a b d : Nat) :
    (a+d)*(b+d)=a*b+(a*d+b*d+d*d) := by
  simp only [Nat.add_mul,Nat.mul_add]
  ac_rfl

private theorem regular_excess {K N g a d : Nat}
    (al : a ≤ K*N) (dl : d ≤ 17*g) (lower : g ≤ K*N) :
    a*d+a*d+d*d ≤ 400*K*N*g := by
  have cross := Nat.mul_le_mul al dl
  have diag := Nat.mul_le_mul dl (Nat.le_trans dl (Nat.mul_le_mul_left 17 lower))
  have f : (K*N)*(17*g)=17*(K*N*g) := by ac_rfl
  have e : (17*g)*(17*(K*N))=289*(K*N*g) := by
    calc
      _ = (17*17)*(K*N*g) := by ac_rfl
      _ = _ := rfl
  rw [f] at cross
  rw [e] at diag
  rw [show 400*K*N*g=400*(K*N*g) by ac_rfl]
  omega

private theorem zero_zones {rs : List Dim} (h : Shelves.Wide G rs) : Rim.Zones rs 0 :=
  Rim.free_zone (by simpa only [Rim.gap_top] using h)

def singleBatch {x N : Nat} (hx : x ≤ N) (hN : N ≤ n) (Ng : G ≤ N) :
    BoardBatch [sq x] (singleExtra N) 0 := by
  by_cases small : x ≤ G
  · let b := Board.small x x G small small
    have dims : b.size=sq (3*G) := rfl
    have lim : 3*G+G≤edgeLimit := by
      have h : 4*G ≤ E 1995070 := emono (a:=2) (by rw [e_eq]; decide) gapScale_upper
      exact Nat.le_trans (show 3*G+G ≤ E 1995070 by omega)
        (ele (show 1995070 ≤ 2430010 by decide))
    have cost : (3*G+G)*(3*G+G) ≤ area [sq x]+singleExtra N := by
      have le := Nat.mul_le_mul_right G (Nat.mul_le_mul_left 16 Ng)
      have f : (3*G+G)*(3*G+G)=16*G*G := by
        rw [show 3*G+G=4*G by omega,
          show (4*G)*(4*G)=(4*4)*G*G by ac_rfl]
      rw [f]
      exact Nat.le_trans le (Nat.le_add_left _ _)
    refine BoardBatch.one b (List.Perm.refl _) ?_ ?_ ?_
      (zero_zones (safe_margins small small))
    · rw [dims]; change G ≤ 3*G ∧ G ≤ 3*G; omega
    · rw [dims]; exact ⟨lim,lim⟩
    · rw [dims]; exact cost
  · let b := Board.plain (sq x)
    have lo : G ≤ x := by omega
    have lim : x+G ≤ edgeLimit :=
      Nat.le_trans (eplus (Nat.le_trans (Nat.le_trans hx hN) n_upper)
        (Nat.le_trans gap_le_n n_upper)) (ele (show 2000003 ≤ 2430010 by decide))
    have cost : (x+G)*(x+G) ≤ area [sq x]+singleExtra N := by
      rw [expand_area,area_sq,singleExtra]
      have a := Nat.mul_le_mul_right G hx
      have b := Nat.mul_le_mul_right G Ng
      rw [Nat.mul_assoc 16 N G]
      omega
    exact BoardBatch.one b (List.Perm.refl _) ⟨lo,lo⟩ ⟨lim,lim⟩ cost Rim.no_holes

def mixPattern (x t : Nat) : Mixed.Pattern := ⟨mixE,x,t,G⟩

theorem mix_bounds {x t : Nat} (high : x+(mixLen-1)*t ≤ s0) :
    Mixed.BlockBounds (mixPattern x t) s0 := by
  refine ⟨mix_order, ?_, Int.ofNat_lt.mpr mix_margin⟩
  have hi := Int.ofNat_le.mpr high
  have ca : ((mixLen-1 : Nat) : Int) = (mixLen : Int)-1 := Int.ofNat_sub (show 1 ≤ mixLen from mixLen_pos)
  rw [Int.natCast_add,Int.natCast_mul,ca] at hi
  simp only [mixLen,Int.natCast_add,Int.natCast_mul] at hi
  change (x : Int)+(t : Int)*((mixE : Int)*((mixE : Int)+1)-1) ≤ s0
  rw [Int.mul_comm (t : Int)]
  exact hi

theorem mixedBatch {x t : Nat} (high : x+(mixLen-1)*t ≤ s0) :
    Nonempty (BoardBatch (smallItems (mixPattern x t) ++ largeItems (mixPattern x t)) mixedExtra 0) := by
  let p := mixPattern x t
  have bounds := mix_bounds high
  let b := Board.mixed p s0 bounds
  obtain ⟨holes,w,contents⟩ := mixedItems bounds
  let a := 4*G*(mixE+1)
  let c := 4*G*mixE
  let d := 5*G
  have bx : b.size.1+G=a+d := by
    change 4*G*(mixE+1)+4*G+G=a+d
    dsimp [a,d]
    omega
  have byy : b.size.2+G=c+d := by
    change 4*G*mixE+4*G+G=c+d
    dsimp [c,d]
    omega
  have ⟨bxLim,byLim⟩ := Mixed.board_dims_upper bounds
  change b.size.1 < 10*mixE*G at bxLim
  change b.size.2 < 10*mixE*G at byLim
  have eg : G ≤ mixE*G := Nat.le_mul_of_pos_left _ (by have := mix_order; omega)
  have ten : 10*mixE*G ≤ E 2201072 :=
    emono (emono (a:=4) (by rw [e_eq]; decide) (Nat.le_refl (E 206000))) gapScale_upper
  have lim : 10*mixE*G+G ≤ edgeLimit :=
    Nat.le_trans (eplus ten (Nat.le_trans gapScale_upper (ele (by decide)))) (ele (by decide))
  have aw : G ≤ b.size.1 ∧ G ≤ b.size.2 := by
    change G ≤ a+4*G ∧ G ≤ c+4*G
    omega
  have base : a*c ≤ area (smallItems p++largeItems p) := by
    have each : ∀ y ∈ (List.range mixLen).map (fun i => x+i*t+4*G), 4*G ≤ y := by
      intro y hy
      obtain ⟨i,_,rfl⟩ := List.mem_map.mp hy
      omega
    have v := area_sq_lower _ each
    rw [List.length_map,List.length_range,List.map_map] at v
    change mixLen*(4*G)^2 ≤ area (largeItems p) at v
    have e : a*c=mixLen*(4*G)^2 := by
      unfold a c mixLen
      rw [Nat.pow_two]
      ac_rfl
    rw [e,Transfer.add_areas]
    exact Nat.le_trans v (Nat.le_add_left _ _)
  have cost : (b.size.1+G)*(b.size.2+G) ≤ area (smallItems p++largeItems p)+mixedExtra := by
    rw [bx,byy,expand_area]
    apply Nat.add_le_add base
    have al : a ≤ 10*mixE*G := by
      change a+4*G < _ at bxLim
      omega
    have cl : c ≤ 10*mixE*G := by
      change c+4*G < _ at byLim
      omega
    have dl : d ≤ 10*mixE*G := by
      dsimp [d]
      rw [Nat.mul_assoc]
      omega
    have r := Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_right d al) (Nat.mul_le_mul_right d cl))
      (Nat.mul_le_mul_right d dl)
    have e : (10*mixE*G)*d=50*(mixE*G^2) := by
      dsimp [d]
      rw [Nat.pow_two]
      calc
        _ = (10*5)*(mixE*(G*G)) := by ac_rfl
        _ = _ := rfl
    rw [e] at r
    unfold mixedExtra
    rw [Nat.mul_assoc 2000 mixE]
    omega
  exact ⟨BoardBatch.one b contents aw ⟨by omega,by omega⟩ cost (zero_zones w)⟩

private theorem stage_find_aux (x j : Nat) (lo : 188000 ≤ j)
    (start : Rim.gap 188000 ≤ x) (upper : x < Rim.gap (j+1)) :
    ∃ i, 188000 ≤ i ∧ i ≤ j ∧ Rim.gap i ≤ x ∧ x < Rim.gap (i+1) := by
  induction j using Nat.strongRecOn with
  | ind j ih =>
    by_cases le : Rim.gap j ≤ x
    · exact ⟨j,lo,Nat.le_refl _,le,upper⟩
    · have neq : j ≠ 188000 := fun e => le (e ▸ start)
      have gt : 188000 < j := by omega
      have eq : j-1+1=j := by omega
      have hi : x < Rim.gap (j-1+1) := by rw [eq]; omega
      obtain ⟨i,a,b,c,d⟩ := ih (j-1) (by omega) (by omega) hi
      exact ⟨i,a,by omega,c,d⟩

private theorem stage_find {x : Nat} (start : s0 ≤ x) (upper : x < G) :
    ∃ i ∈ stages, Rim.gap i ≤ x ∧ x < Rim.gap (i+1) := by
  have base : Rim.gap 188000 = s0 := by
    unfold Rim.gap Rim.base Rim.constant s0
    exact (Nat.mul_assoc _ _ _).symm
  have h : x < Rim.gap (394999+1) := by
    change x < Rim.gap 395000
    rwa [Rim.gap_top]
  obtain ⟨i,a,b,c,d⟩ := stage_find_aux x 394999 (by decide) (base.symm ▸ start) h
  refine ⟨i,?_ ,c,d⟩
  unfold stages
  exact List.mem_range'_1.mpr ⟨a,by omega⟩

private theorem mappedFin {α : Type} (n : Nat) (f : Nat → α) :
    (List.finRange n).map (fun x => f x.val)=(List.range n).map f := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih =>
    rw [List.finRange_succ,List.range_succ_eq_map,List.map_cons,List.map_cons,
      List.map_map,List.map_map]
    exact congrArg (f 0 :: ·) (ih (fun i => f (i+1)))

def regularItems (x t : Nat) : List Dim :=
  (List.range regLen).map (fun i => sq (x+i*t))

theorem uniform_items (x t : Nat) : Uniform.squareDims largeK x t=regularItems x t := by
  unfold Uniform.squareDims regularItems regLen
  rw [mappedFin (largeK*largeK) (fun i => sq (x+t*i)),Nat.pow_two]
  apply List.map_congr_left
  intro i _
  rw [Nat.mul_comm t i]

def regularBatch {x t : Nat} (lo : s0 < x) (hi : x ≤ n) (step : t ≤ 2^411002) :
    BoardBatch (regularItems x t) regularExtra regularUnits := by
  let tau := min x G
  have budget := regular_budget lo step
  let b := Board.regular largeK x t tau largeK_pos largeK_odd budget
  let holes := Uniform.collarDims largeK x t tau largeK_pos budget
  have zones : Rim.Zones holes regularUnits := by
    by_cases large : G ≤ x
    · exact (zero_zones (fun d h => Uniform.collar_above_gap largeK x t G largeK_pos large budget d h)).more
        (Nat.zero_le _)
    · obtain ⟨i,hi,a,c⟩ := stage_find (Nat.le_of_lt lo) (by omega : x < G)
      have eps := Rim.gap_step (i:=i) (by have h := (stage_bounds hi).1; omega)
      have localZ := Rim.small_zone hi (fun d h =>
        Uniform.collar_small_stage largeK x t G (Rim.gap i) (Rim.gap (i+1))
          largeK_pos (by omega) a c eps budget d h)
      have len : holes.length=regularUnits := by
        simp only [holes,Uniform.collarDims,List.length_map,Uniform.collar_count,regularUnits]
      exact localZ.more (Nat.le_of_eq len)
  have contents : b.contents.Perm (regularItems x t++holes) := by
    change (Uniform.squareDims largeK x t++holes).Perm _
    rw [uniform_items]
  let a := largeK*x
  let d := 16*tau+G
  have dims : b.size.1+G=a+d ∧ b.size.2+G=a+d := by
    change largeK*x+16*tau+G=a+d ∧ largeK*x+16*tau+G=a+d
    simp [a,d,Nat.add_assoc]
  have wide := Uniform.board_above_gap largeK x tau s0 G (Nat.le_of_lt lo) regular_wide
  have al : a ≤ largeK*n := Nat.mul_le_mul_left _ hi
  have dl : d ≤ 17*G := by
    have tl := Nat.min_le_right x G
    dsimp [d,tau] at *
    omega
  have Gkn : G ≤ largeK*n :=
    Nat.le_trans gap_le_n (Nat.le_mul_of_pos_left _ largeK_pos)
  have dimLimit : a+d ≤ edgeLimit := by
    apply Nat.le_trans (Nat.add_le_add al dl)
    have a₁ : largeK*n ≤ E 2430002 := emono largeK_upper n_upper
    have d₁ : 17*G ≤ E 1995073 := emono (a:=5) (by rw [e_eq]; decide) gapScale_upper
    exact Nat.le_trans (eplus a₁ (Nat.le_trans d₁ (ele (by decide)))) (ele (by decide))
  have base : a*a ≤ area (regularItems x t) := by
    have each : ∀ y ∈ (List.range regLen).map (fun i => x+i*t), x ≤ y := by
      intro y hy
      obtain ⟨i,_,rfl⟩ := List.mem_map.mp hy
      omega
    have v := area_sq_lower _ each
    rw [List.length_map,List.length_range,List.map_map] at v
    change regLen*x^2 ≤ area (regularItems x t) at v
    have e : a*a=regLen*x^2 := by unfold a regLen; rw [Nat.pow_two,Nat.pow_two]; ac_rfl
    simpa only [e] using v
  have cost : (b.size.1+G)*(b.size.2+G) ≤ area (regularItems x t)+regularExtra := by
    rw [dims.1,dims.2,expand_area]
    exact Nat.add_le_add base (regular_excess al dl Gkn)
  exact BoardBatch.one b contents ⟨Nat.le_of_lt wide.1,Nat.le_of_lt wide.2⟩
    ⟨dims.1.symm ▸ dimLimit,dims.2.symm ▸ dimLimit⟩ cost zones

end PSR.Band
