import PanelCut
import ShelfGaps

namespace PSR.Rim
open Spread Transfer

def base (i : Nat) := topT * L i
def constant : Nat := 1000 * 33 * (2^33)
def gap (i : Nat) := constant * base i
theorem gap_top : gap 395000 = Example.gapScale := by
  unfold gap constant base Example.gapScale topL
  rw [flowLength_eq,← Nat.mul_assoc]

theorem gap_alt (i : Nat) : gap i = 66000 * (E 1600032 * L i) := by
  have h : E 1600032 = 2^32 * topT := by
    change _ = 2^32 * E 1600000
    rw [← e_eq 32,emul]
  unfold gap base constant
  rw [h,Nat.mul_assoc (2^32),← Nat.mul_assoc 66000 (2^32)]

theorem base_pos {i : Nat} (lo : 188000 ≤ i) : 0 < base i :=
  Nat.mul_pos (epos _) (Nat.lt_of_lt_of_le (epos _) (length_lower lo))

theorem gap_pos {i : Nat} (lo : 188000 ≤ i) : 0 < gap i :=
  Nat.mul_pos (by decide) (base_pos lo)

theorem gap_le {i j : Nat} (h : i ≤ j) : gap i ≤ gap j :=
  Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (length_le h))

theorem base_le {i j : Nat} (h : i ≤ j) : base i ≤ base j := Nat.mul_le_mul_left _ (length_le h)

theorem step_length {i : Nat} (two : 2 ≤ i) : L (i+1) ≤ 3*L i := by
  unfold L
  rw [Nat.pow_succ,Nat.mul_comm _ 2,← Nat.mul_assoc,← Nat.mul_assoc]
  exact Nat.mul_le_mul_right _ (by omega)

theorem gap_step {i : Nat} (two : 2 ≤ i) : gap (i+1) ≤ 3*gap i := by
  unfold gap base
  exact Nat.le_trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (step_length two)))
    (Nat.le_of_eq (by ac_rfl))

/-- The second family of cuts acts in units of the shared product. -/
def ok (ts bad : List Nat) (i : Nat) (r : Dim) : Prop :=
  ∃ t ∈ ts, t ∉ bad ∧ Usable t (L i * t) r

theorem small_axis {q a i : Nat} (p : 0 < q) (high : q ≤ E (50001*31))
    (h : 6*(E 1600032 * L i) ≤ a*q) :
    3*(2*(E 50001*L i)) ≤ a := by
  apply Nat.le_of_mul_le_mul_right _ p
  apply Nat.le_trans _ h
  have e : 3*(2*(E 50001*L i)) * E (50001*31) = 6*(E 1600032 * L i) := by
    rw [show E 1600032 = E 50001 * E (50001*31) by rw [emul]]
    change _ = (3*2)*(E 50001 * E (50001*31) * L i)
    ac_rfl
  exact Nat.le_trans (Nat.mul_le_mul_left _ high) (Nat.le_of_eq e)

theorem in_units {x k q l : Nat} (d : k ∣ x) (hi : k ≤ E 50001) (bound : E 50001*l ≤ x) :
    q*k ∣ x*q ∧ l*(q*k) ≤ x*q := by
  constructor
  · rw [Nat.mul_comm q k]
    exact Nat.mul_dvd_mul d (Nat.dvd_refl _)
  · have v := Nat.le_trans (Nat.mul_le_mul_right l hi) bound
    rw [show l*(q*k) = k*l*q by ac_rfl]
    exact Nat.mul_le_mul_right _ v

theorem smaller {ps ts bad : List Nat} {i : Nat} {r : Dim}
    (good : Choices ts bad ps) (lo : 188000 ≤ i)
    (h : Slice 31 (6*(E 1600032*L i)) ps r) :
    ∃ ys, Cuts [r] ys ∧ ∀ y ∈ ys, ok ts bad i y := by
  obtain ⟨w,rh⟩ := r
  obtain ⟨x,y,qs,sub,len,wd,hd⟩ := h
  change qs.prod ∣ w at wd
  change qs.prod ∣ rh at hd
  obtain ⟨a,ha⟩ := wd
  obtain ⟨b,hb⟩ := hd
  rw [Nat.mul_comm] at ha hb
  subst w
  subst rh
  have below := fun p hp => (good.range p (sub.subset hp)).1
  have cap := eprod (a:=50001) (fun p hp => (good.range p (sub.subset hp)).2)
  rw [len] at cap
  have pos := Nat.lt_of_lt_of_le (epos _) (eprodLo below)
  obtain ⟨zs,sz,nd,co,u⟩ := good.options qs sub len
  have m : E (50001*(1+2)) ≤ E 50001 * L i := Nat.le_trans
    (ele (by decide : 50001*(1+2) ≤ 50001+188017)) (ebelow (Nat.le_refl _) (length_lower lo))
  obtain ⟨ys,cut,valid⟩ := panel (n:=1) (r:=(a,b)) sz nd co (fun p hp => (u p hp).1)
    m (small_axis pos cap x) (small_axis pos cap y)
  refine ⟨ys.map (zoom qs.prod),cut.enlarge pos,?_⟩
  intro d hd
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hd
  obtain ⟨lx,ly,list,sub',len',dx,dy⟩ := valid r hr
  obtain ⟨k,rfl⟩ := List.length_eq_one_iff.mp len'
  obtain ⟨band,mem,clean⟩ := u k (sub'.subset List.mem_cons_self)
  simp only [List.prod_singleton] at dx dy
  exact ⟨_,mem,clean,(in_units dx band.2 lx).1,(in_units dx band.2 lx).2,
    in_units dy band.2 ly⟩

theorem resolve_gap {ts bad : List Nat} {i : Nat} {r : Dim} (d : Deck ts)
    (few : bad.length ≤ E 1583175) (lo : 188000 ≤ i) (width : gap i ≤ r.1)
    (height : gap i ≤ r.2) :
    ∃ ys, Cuts [r] ys ∧ ∀ y ∈ ys, ok ts bad i y := by
  obtain ⟨ps,good⟩ := available d few
  have m : E (50001*(31+2)) ≤ 6*(E 1600032*L i) := by
    have v := ebelow (Nat.le_refl (E 1600032)) (length_lower lo)
    exact Nat.le_trans (Nat.le_trans (ele (by decide)) v) (by omega)
  have space : 33*(2*(6*(E 1600032*L i))) ≤ gap i := by
    rw [gap_alt];omega
  obtain ⟨xs,c,v⟩ := panel (n:=31) (r:=r) good.count good.separate good.co good.range m
    (Nat.le_trans space width) (Nat.le_trans space height)
  obtain ⟨ys,e,parts⟩ := splice (fun p hp => smaller good lo (v p hp))
  exact ⟨ys,c.follow e,parts⟩

#print axioms gap_alt
#print axioms smaller
#print axioms resolve_gap
end PSR.Rim
