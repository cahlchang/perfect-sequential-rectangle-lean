import Contacts

namespace PSR.Rim
open Transfer ScaleStock
set_option exponentiation.threshold 7000
set_option maxRecDepth 4096

def shrinks (act : List Nat) (k : Key) := k.2=top ∧ k.1 ∈ act
instance (act : List Nat) (k : Key) : Decidable (shrinks act k) := by
  unfold shrinks;infer_instance

def shrink (act : List Nat) (k : Key) := if shrinks act k then E 1100 else 0
def site (act : List Nat) (k : Key) : Dim :=
  ((wide-shrink act k)*minimum k,wide*minimum k)
def sites (ts act : List Nat) := (book ts).map (site act)

def costCut (act : List Nat) (k : Key) := if k.2=top then credit act k.1 else 0
def fullSq (k : Key) := (wide*minimum k)^2

theorem reduced (act : List Nat) (k : Key) :
    shrink act k * wide * minimum k^2 = costCut act k := by
  obtain ⟨t,i⟩ := k
  by_cases h : i=top
  · subst i
    by_cases m : t ∈ act
    · simp only [costCut,credit,shrink,shrinks,m,and_self,ite_true,delta]
      change E 1100 * wide * _ = wide*E 1100*minimum (t,top)^2
      rw [Nat.mul_comm (E 1100)]
    · simp [costCut,credit,shrink,shrinks,m]
  · simp [costCut,shrink,shrinks,h]

theorem shrink_small (act : List Nat) (k : Key) : shrink act k ≤ E 1100 := by
  unfold shrink;split <;> omega

theorem thin_low : E 3450 ≤ thin := by unfold thin;rw [e_eq];omega
theorem thin_fit : thin ≤ wide := by
  unfold thin wide
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by decide))

theorem shrink_le (act : List Nat) (k : Key) : shrink act k ≤ thin :=
  Nat.le_trans (shrink_small act k) (Nat.le_trans (ele (by decide)) thin_low)

theorem site_total (act : List Nat) (k : Key) :
    (site act k).1*(site act k).2 + costCut act k = fullSq k := by
  have h := Nat.le_trans (shrink_le act k) thin_fit
  rw [← reduced,site,fullSq,Nat.mul_pow]
  change (wide-shrink act k)*minimum k*(wide*minimum k) + _ = _
  rw [show (wide-shrink act k)*minimum k*(wide*minimum k) =
    (wide-shrink act k)*wide*minimum k^2 by rw [Nat.pow_two];ac_rfl]
  rw [← Nat.add_mul,← Nat.add_mul,Nat.sub_add_cancel h,Nat.pow_two wide]

def across (act : List Nat) (k : Key) :=
  3*E 3414 - if shrinks act k then E 1064 else 0

def tall := 3*E 3564
def places (act : List Nat) (k : Key) := across act k * tall
def side (k : Key) := E 36 * minimum k
def slot (k : Key) := sq (side k)
def units (act : List Nat) (k : Key) := List.replicate (places act k) (slot k)
def allot := 2*(E 6700+2)
def block (k : Key) := List.replicate allot (slot k)
def reserve (g f : Key) : Bank := ⟨block g,block f⟩

theorem across_size (act : List Nat) (k : Key) :
    across act k * E 36 = thin-shrink act k := by
  have u : thin = 3*E 3450 := by rw [e_eq];rfl
  rw [across,Nat.sub_mul,Nat.mul_assoc,emul,u,shrink]
  split
  · rw [emul]
  · rw [Nat.zero_mul]

theorem tall_size : tall * E 36 = wide := by
  rw [tall,Nat.mul_assoc,emul,e_eq,wide]

theorem count_min (act : List Nat) (k : Key) : E 6978 ≤ places act k := by
  have x : E 3414 ≤ across act k := by
    have le := ele (by decide : 1064 ≤ 3414)
    unfold across;split <;> omega
  have y : E 3564 ≤ tall := by unfold tall;omega
  exact ebelow x y

theorem expense : allot ≤ E 6702 := by
  have le : 2 ≤ E 6700 := Nat.le_trans (show 2 ≤ E 1 by rw [e_eq];decide) (ele (by decide))
  have h := Nat.mul_le_mul_left 2 (eplus (Nat.le_refl _) le)
  rw [twiceE] at h
  exact h

theorem space {ks : List Key} (h : ∀ k : Key, ks.count k ≤ E 214)
    (act : List Nat) (k : Key) : ks.count k * allot ≤ places act k :=
  Nat.le_trans (emono (h k) expense) (Nat.le_trans (ele (by decide)) (count_min act k))

theorem multiple_side (k : Key) : k.1 ∣ side k :=
  Nat.dvd_trans (Nat.dvd_mul_left ..) (Nat.dvd_mul_left ..)

theorem side_ge (k : Key) : minimum k ≤ side k := Nat.le_mul_of_pos_left _ (epos _)
theorem slot_ok (k : Key) (n : Nat) : scaleJob k (List.replicate n (slot k)) := by
  intro r hr
  obtain ⟨_,rfl⟩ := List.mem_replicate.mp hr
  exact ⟨multiple_side k,side_ge k,multiple_side k,side_ge k⟩

#print axioms site_total
#print axioms space
end PSR.Rim
