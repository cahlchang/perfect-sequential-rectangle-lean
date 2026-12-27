import TablesA
import TablesB
import TablesC
import Markers

namespace PSR.Catalogue
open ScaleFingerprint

abbrev Entry := Nat × List Tile

def catalogue : List Entry := [
  (277,row277), (353,row353), (373,row373), (419,row419),
  (283,row283), (379,row379), (337,row337), (383,row383),
  (431,row431), (433,row433), (317,row317), (509,row509),
  (463,row463), (479,row479), (457,row457), (577,row577),
  (439,row439), (601,row601), (569,row569), (587,row587),
  (503,row503), (547,row547), (467,row467), (491,row491)]

theorem verified {r : Entry} (h : r ∈ catalogue) : Checked r.1 r.2 := by
  simp [catalogue] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact valid277
  · exact valid353
  · exact valid373
  · exact valid419
  · exact valid283
  · exact valid379
  · exact valid337
  · exact valid383
  · exact valid431
  · exact valid433
  · exact valid317
  · exact valid509
  · exact valid463
  · exact valid479
  · exact valid457
  · exact valid577
  · exact valid439
  · exact valid601
  · exact valid569
  · exact valid587
  · exact valid503
  · exact valid547
  · exact valid467
  · exact valid491

def tiny (w : Nat) : Bool := decide (2 ≤ w ∧ w < 610) &&
  (List.range 25).all (fun d => decide (d < 2 ∨ w % d ≠ 0))

theorem tiny_prime {w : Nat} (h : tiny w = true) : Prime w := by
  simp only [tiny,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,List.mem_range] at h
  obtain ⟨⟨p,q⟩,test⟩ := h
  refine ⟨p,?_⟩
  intro d hd lo divides
  have m := Nat.mod_eq_zero_of_dvd divides
  have big : 25 ≤ d := by
    by_cases lt : d < 25
    · have := test d lt; omega
    · omega
  obtain ⟨b,eq⟩ := divides
  have pb : 2 ≤ b := by
    by_cases z : b = 0
    · rw [z,Nat.mul_zero] at eq;omega
    by_cases o : b = 1
    · rw [o,Nat.mul_one] at eq;omega
    omega
  have lt : b < 25 := by
    have := Nat.mul_le_mul_right b big
    omega
  have y := test b lt
  have dvd : b ∣ w := ⟨d,eq.trans (Nat.mul_comm _ _)⟩
  have := Nat.mod_eq_zero_of_dvd dvd
  omega

theorem primes : (catalogue.map Prod.fst).Nodup ∧
    ∀ w ∈ catalogue.map Prod.fst, Prime w ∧ w < 610 := by
  have every : ((catalogue.map Prod.fst).all tiny) = true := by decide +kernel
  refine ⟨by decide +kernel,?_⟩
  intro w hw
  have h := List.all_eq_true.mp every w hw
  refine ⟨tiny_prime h,?_⟩
  simp only [tiny,Bool.and_eq_true,decide_eq_true_eq] at h
  exact h.1.2

theorem actual_row {r : Entry} (hr : r ∈ catalogue) {k : Nat} (pk : 0 < k) :
    Refines [sq (r.1*k)] (((sides r.2).map fun j => j*k).map sq) := by
  have cut := (verified hr).2.2.2.scaled pk
  simpa only [List.map_cons,List.map_nil,List.map_map,Function.comp_def,zoom,sq] using cut

theorem one_row {r : Entry} {s t : Nat} (hr : r ∈ catalogue)
    (hs : s ∈ sides r.2) (free : ¬r.1 ∣ t) : ¬r.1 ∣ t*s := by
  obtain ⟨pos,lt⟩ := (verified hr).2.2.1 s hs
  have prime := (primes.2 _ (List.mem_map.mpr ⟨r,hr,rfl⟩)).1
  exact Markers.not_in_product prime free (fun dv => (Nat.not_le_of_gt lt) (Nat.le_of_dvd pos dv))

/-- Clearing the two row denominators recovers the row width and product.
The within-row product test is a separate arithmetic obligation. -/
theorem recover_row {r v : Entry} {s t u y : Nat} (hr : r ∈ catalogue) (hv : v ∈ catalogue)
    (hs : s ∈ sides r.2) (free : ¬r.1 ∣ t) (eq : t*s*v.1 = u*y*r.1) :
    r.1 = v.1 ∧ t*s = u*y := by
  have p := (primes.2 _ (List.mem_map.mpr ⟨r,hr,rfl⟩)).1
  have q := (primes.2 _ (List.mem_map.mpr ⟨v,hv,rfl⟩)).1
  have dvd : r.1 ∣ v.1 := by
    by_cases hd : r.1 ∣ v.1
    · exact hd
    · exact False.elim (Markers.not_in_product p (one_row hr hs free) hd
        ⟨u*y,eq.trans (Nat.mul_comm ..)⟩)
  have pos := q.1
  have le := Nat.le_of_dvd (show 0 < v.1 by omega) dvd
  have same : r.1 = v.1 := by
    by_cases h : r.1 = v.1
    · exact h
    · exact False.elim (q.2 _ (by omega) p.1 dvd)
  rw [same] at eq
  exact ⟨same,Nat.eq_of_mul_eq_mul_right (by omega) eq⟩

#print axioms primes
#print axioms verified
#print axioms actual_row
#print axioms recover_row
end PSR.Catalogue
