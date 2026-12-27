import Pads
import Counting

namespace PSR
open ScaleGrid ScaleStock ScaleReserve

theorem area_perm {x y : List Dim} (p : x.Perm y) : area x = area y := by
  unfold area
  induction p with
  | nil => rfl
  | cons _ _ ih => simp [ih]
  | swap => simp only [List.map_cons, List.sum_cons]; omega
  | trans _ _ a b => exact a.trans b

theorem Fills.area_eq {d : Dim} {xs : List Dim} (p : Fills (box d) xs) :
    area xs = d.1 * d.2 := by
  obtain ⟨rs, perm, cov⟩ := p
  rw [← area_perm perm, area]
  simpa only [List.map_map, Function.comp_def, extent] using exact_area_list cov

theorem initial_good (d cap : Nat) : Good d (initialParts d cap) := by
  intro r hr
  obtain ⟨m, _, hm⟩ := List.mem_flatMap.mp hr
  exact m.split_spec.2.2 r (List.mem_append.mpr (.inr hm))

def rear (d A B : Nat) : Dim := ((A-B)*L d,A*L d)
def face (d A B : Nat) : Dim := (B*L d,A*L d)

def FitsBand (d A B : Nat) (jobs : List Dim) : Prop :=
  Large d jobs ∧ area jobs = A*B*L d^2

structure Flexible (d A B : Nat) (stock : List Dim) : Prop where
  good : Good d stock
  total : area stock = (A*L d)^2
  count : stock.length ≤ A^2*d^2
  change : ∀ jobs, FitsBand d A B jobs → Refines (rear d A B :: jobs) stock

theorem band_ok {d A B : Nat} (pos : 0 < B) (le : B ≤ A) :
    FitsBand d A B [face d A B] := by
  constructor
  · intro x hx
    obtain rfl := List.mem_singleton.mp hx
    exact ⟨Nat.le_mul_of_pos_left _ pos, Nat.le_mul_of_pos_left _ (Nat.lt_of_lt_of_le pos le)⟩
  · simp only [area, face, List.map_singleton, List.sum_singleton, Nat.pow_two]
    ac_rfl

theorem band_cut {d A B : Nat} (le : B ≤ A) :
    Refines [sq (A*L d)] [rear d A B, face d A B] := by
  have h := horizontal (A*L d) ((A-B)*L d) (B*L d)
  rw [← Nat.add_mul, Nat.sub_add_cancel le] at h
  exact h

theorem band_decompose {d A B : Nat} {jobs : List Dim} (ok : FitsBand d A B jobs) :
    ∃ l, Good d l ∧ Refines jobs l ∧ area l = A*B*L d^2 ∧ l.length ≤ A*B*d^2 := by
  obtain ⟨l,g,r,e⟩ := large_parts ok.1
  have eq := e.trans ok.2
  refine ⟨l,g,r,eq,parts_length_bound g ?_⟩
  rw [eq, L, Nat.mul_pow, Nat.mul_assoc (A*B)]
  exact Nat.le_refl _

/-- The stock is fixed before the list of destinations is quantified. -/
theorem flexible_stock {d A B : Nat} (hd : 2 ≤ d) (pos : 0 < B) (le : B ≤ A)
    (a3 : 3 ∣ A) (b3 : 3 ∣ B)
    (slots : 4*d*(d+1)*((32*d+16)*(A*B*d^2)) ≤ ((A-B)/3)*(A/3)) :
    ∃ stock, Flexible d A B stock := by
  obtain ⟨pad,gp,hp⟩ := pad_all hd slots
  have pa : (A/3)*3 = A := Nat.div_mul_cancel a3
  have pb : ((A-B)/3)*3 = A-B := Nat.div_mul_cancel (Nat.dvd_sub a3 b3)
  rw [← Nat.mul_assoc, pb, ← Nat.mul_assoc, pa] at hp
  have ok := band_ok (d := d) pos le
  obtain ⟨first,gf,_,ef,cf⟩ := band_decompose ok
  let cap := (32*d+16)*(A*B*d^2)
  let stock := (initialParts d cap ++ first) ++ pad
  have good : Good d stock := ((initial_good _ _).join gf).join gp
  have change : ∀ jobs, FitsBand d A B jobs → Refines (rear d A B :: jobs) stock := by
    intro jobs fits
    obtain ⟨second,gs,rs,es,cs⟩ := band_decompose fits
    have ex := real_exchange gf gs cf cs (ef.trans es.symm)
    refine (hp.append rs).trans ((Refines.perm ?_).trans (ex.right pad))
    rw [List.append_assoc, List.append_assoc]
    exact List.perm_append_comm.append_left _
  have total := ((band_cut le).trans (change _ ok)).run (fills_box _)
  have eq : area stock = (A*L d)^2 := (Fills.area_eq total).trans (Nat.pow_two _).symm
  refine ⟨stock,good,eq,parts_length_bound good ?_,change⟩
  rw [eq, Nat.mul_pow, L, Nat.mul_pow, Nat.mul_assoc (A^2)]
  exact Nat.le_refl _

def wide : Nat := 3*2^3600
def thin : Nat := 3*2^3450

set_option exponentiation.threshold 4000 in
theorem stock_stage (d : Nat) (lo : 188000 ≤ d) (hi : d ≤ 395000) :
    ∃ stock, Flexible d wide thin stock := by
  apply flexible_stock (by omega) _ _ _ _ (exchange_slots_bound d lo hi)
  · exact Nat.mul_pos (by decide) (Nat.pow_pos (by decide))
  · exact Nat.mul_le_mul_left 3 (Nat.pow_le_pow_right (n:=2) (by decide)
      (show (3450 : Nat) ≤ 3600 by decide))
  · exact Nat.dvd_mul_right _ _
  · exact Nat.dvd_mul_right _ _

#print axioms Fills.area_eq
#print axioms flexible_stock
#print axioms stock_stage
end PSR
