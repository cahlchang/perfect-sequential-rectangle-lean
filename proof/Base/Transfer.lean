import Pads

namespace PSR.Transfer
open ScaleStock

/-- An exchange uses two rectangles from each side, all measured in a common unit. -/
def high (u h : Nat) (z : Dim) : List Dim :=
  [((h+z.1)*u,(h+z.2)*u),(h*u,h*u)]
def low (u h : Nat) (z : Dim) : List Dim :=
  [((h+z.1)*u,h*u),(h*u,(h+z.2)*u)]

theorem delta (u h : Nat) (z : Dim) :
    area (high u h z) = area (low u h z) + z.1*z.2*(u*u) := by
  have fact (b c : Nat) : b*u*(c*u) = b*c*(u*u) := by ac_rfl
  simp only [area, high, low, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    Nat.add_zero, fact]
  rw [← Nat.add_mul, ← Nat.add_mul, ← Nat.add_mul]
  congr 1
  simp only [Nat.add_mul, Nat.mul_add]
  omega

theorem add_areas (a b : List Dim) : area (a ++ b) = area a + area b := by
  simp [area]

theorem total_delta (u h : Nat) (zs : List Dim) :
    area (zs.flatMap (high u h)) = area (zs.flatMap (low u h)) + area zs * (u*u) := by
  induction zs with
  | nil => simp [area]
  | cons z zs ih =>
    have e : area (z::zs) = z.1*z.2 + area zs := rfl
    rw [List.flatMap_cons,List.flatMap_cons,add_areas,add_areas,delta,ih,e,Nat.add_mul]
    omega

theorem copies (h q : Nat) :
    area (List.replicate q (h,h)) = q*(h*h) := by
  induction q with
  | zero => simp [area]
  | succ q ih =>
    rw [List.replicate_succ, Nat.succ_mul, Nat.add_comm (q*(h*h)), ← ih]
    rfl

/-- Split z into full h by h blocks, full rows and a last row. No logarithm bound
is required. If a remainder is zero the signed change of that pair is zero. -/
theorem blocks (z h : Nat) (hh : 0 < h) :
    ∃ zs : List Dim, area zs = z ∧ zs.length = z/(h*h)+2 ∧
      ∀ b ∈ zs, b.1 ≤ h ∧ b.2 ≤ h := by
  let r := z % (h*h)
  let q := z / (h*h)
  have hr : r < h*h := Nat.mod_lt _ (Nat.mul_pos hh hh)
  have hq : r / h < h := (Nat.div_lt_iff_lt_mul hh).mpr hr
  have hm : r % h < h := Nat.mod_lt _ hh
  refine ⟨(r/h,h) :: (r%h,1) :: List.replicate q (h,h), ?_, ?_, ?_⟩
  · change r/h*h + (r%h*1 + area (List.replicate q (h,h))) = z
    rw [copies, Nat.mul_one, ← Nat.add_assoc, Nat.div_add_mod' r h]
    exact Nat.mod_add_div' z (h*h)
  · simp [q]
  · intro b hb
    simp only [List.mem_cons, List.mem_replicate] at hb
    rcases hb with rfl | rfl | ⟨_,rfl⟩ <;> simp <;> omega

def Legal (u a : Nat) (rs : List Dim) : Prop :=
  ∀ b ∈ rs, (u ∣ b.1 ∧ a ≤ b.1 ∧ b.1 ≤ 4*a) ∧ (u ∣ b.2 ∧ a ≤ b.2 ∧ b.2 ≤ 4*a)

theorem rectangle_bounds {h u a : Nat} {zs : List Dim}
    (lo : a ≤ h*u) (hi : h*u ≤ 2*a)
    (ok : ∀ b ∈ zs, b.1 ≤ h ∧ b.2 ≤ h) :
    Legal u a (zs.flatMap (high u h)) ∧ Legal u a (zs.flatMap (low u h)) := by
  have side (v : Nat) (hv : v ≤ h) : u ∣ (h+v)*u ∧ a ≤ (h+v)*u ∧ (h+v)*u ≤ 4*a := by
    refine ⟨Nat.dvd_mul_left _ _, ?_⟩
    have := Nat.mul_le_mul_right u hv
    rw [Nat.add_mul]
    omega
  have base : u ∣ h*u ∧ a ≤ h*u ∧ h*u ≤ 4*a := by simpa using side 0 (Nat.zero_le _)
  constructor
  · intro b hb
    obtain ⟨v,hv,hm⟩ := List.mem_flatMap.mp hb
    rcases List.mem_cons.mp hm with rfl|hm
    · exact ⟨side _ (ok v hv).1, side _ (ok v hv).2⟩
    · obtain rfl := List.mem_singleton.mp hm
      exact ⟨base,base⟩
  · intro b hb
    obtain ⟨v,hv,hm⟩ := List.mem_flatMap.mp hb
    rcases List.mem_cons.mp hm with rfl|hm
    · exact ⟨side _ (ok v hv).1,base⟩
    · obtain rfl := List.mem_singleton.mp hm
      exact ⟨base, side _ (ok v hv).2⟩

theorem twice (u h : Nat) (zs : List Dim) :
    (zs.flatMap (high u h)).length = 2*zs.length ∧
    (zs.flatMap (low u h)).length = 2*zs.length := by
  induction zs with
  | nil => simp
  | cons z zs ih =>
    rw [List.flatMap_cons,List.flatMap_cons,List.length_append,List.length_append, ih.1, ih.2]
    simp [high,low,Nat.mul_add,Nat.add_comm]

/-- K is the load bound in units of a². Each side needs at most 2(K+2) bays. -/
theorem transfer {u a X K : Nat} (pos : 0 < u) (small : u ≤ a)
    (multiple : u^2 ∣ X) (bound : X ≤ K*a^2) :
    ∃ first second, Legal u a first ∧ Legal u a second ∧
      first.length ≤ 2*(K+2) ∧ second.length = first.length ∧
      area first = area second + X := by
  obtain ⟨z,hz⟩ := multiple
  rw [Nat.pow_two, Nat.mul_comm] at hz
  let h := a/u+1
  have hp : 0 < h := Nat.zero_lt_succ _
  have lo : a ≤ h*u := by
    have := Nat.mod_lt a pos
    have := Nat.div_add_mod' a u
    unfold h
    rw [Nat.succ_mul]
    omega
  have hi : h*u ≤ 2*a := by
    have := Nat.div_mul_le_self a u
    unfold h
    rw [Nat.succ_mul]
    omega
  obtain ⟨zs,ar,len,ok⟩ := blocks z h hp
  have qbound : z/(h*h) ≤ K := by
    apply Nat.le_of_mul_le_mul_right _ (Nat.mul_pos hp hp)
    apply Nat.le_trans (Nat.div_mul_le_self z (h*h))
    apply Nat.le_of_mul_le_mul_right _ (Nat.mul_pos pos pos)
    calc
      _ = X := hz.symm
      _ ≤ K*a^2 := bound
      _ ≤ K*(h*u)^2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left lo _)
      _ = (K*(h*h))*(u*u) := by rw [Nat.pow_two]; ac_rfl
  obtain ⟨one,two⟩ := rectangle_bounds lo hi ok
  obtain ⟨f,s⟩ := twice u h zs
  exact ⟨_,_,one,two,by omega,s.trans f.symm, by rw [total_delta,ar,← hz]⟩

#print axioms transfer
end PSR.Transfer
