import BandBinomial
import Fingerprint

namespace PSR.Band

open ScaleFingerprint

theorem prime_pos {p : Nat} (hp : Prime p) : 0 < p := by
  have := hp.1
  omega

theorem prime_dvd_mul {p a b : Nat} (hp : Prime p) (h : p ∣ a*b) :
    p ∣ a ∨ p ∣ b := by
  by_cases hb : p ∣ b
  · exact Or.inr hb
  · apply Or.inl
    have cop : Nat.Coprime p b := by
      let g := Nat.gcd p b
      change g = 1
      have gp : g ∣ p := Nat.gcd_dvd_left p b
      have gb : g ∣ b := Nat.gcd_dvd_right p b
      have pos := Nat.pos_of_dvd_of_pos gp (prime_pos hp)
      have le := Nat.le_of_dvd (prime_pos hp) gp
      have ne : g ≠ p := fun eq => hb (eq ▸ gb)
      apply Classical.byContradiction
      intro bad
      exact hp.2 g (by omega) (by omega) gp
    exact cop.dvd_of_dvd_mul_right h

theorem prime_eq_of_dvd {p q : Nat} (hp : Prime p) (hq : Prime q) (h : p ∣ q) :
    p = q := by
  have le := Nat.le_of_dvd (prime_pos hq) h
  apply Classical.byContradiction
  intro ne
  exact hq.2 p (by omega) hp.1 h

theorem prime_factor {n : Nat} (hn : 2 ≤ n) : ∃ p, Prime p ∧ p ∣ n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases hp : Prime n
    · exact ⟨n, hp, Nat.dvd_refl n⟩
    have ex : ∃ d < n, 2 ≤ d ∧ d ∣ n := by
      apply Classical.byContradiction
      intro bad
      exact hp ⟨hn, fun d hd htwo dvd => bad ⟨d, hd, htwo, dvd⟩⟩
    obtain ⟨d, hd, htwo, dvd⟩ := ex
    obtain ⟨p, hp, hpd⟩ := ih d hd htwo
    exact ⟨p, hp, Nat.dvd_trans hpd dvd⟩

def valuation (p n : Nat) : Nat :=
  if h : 2 ≤ p ∧ 0 < n ∧ p ∣ n then valuation p (n/p) + 1 else 0
termination_by n
decreasing_by exact Nat.div_lt_self h.2.1 (by have := h.1; omega)

theorem power_dvd_iff_le_valuation {p : Nat} (hp : 2 ≤ p) {n : Nat} (hn : 0 < n)
    (k : Nat) : p^k ∣ n ↔ k ≤ valuation p n := by
  induction k generalizing n with
  | zero => simp
  | succ k ih =>
    rw [valuation]
    by_cases h : p ∣ n
    · have pos : 0 < n/p := by
        apply Nat.div_pos
        · exact Nat.le_of_dvd hn h
        · omega
      rw [dite_eq_left ⟨hp, hn, h⟩, Nat.pow_succ', ← Nat.dvd_div_iff_mul_dvd h, ih pos]
      omega
    · rw [dite_eq_right (fun e => h e.2.2)]
      constructor
      · intro dvd
        rw [Nat.pow_succ'] at dvd
        exact False.elim (h (Nat.dvd_trans (Nat.dvd_mul_right p _) dvd))
      · omega

theorem valuation_decompose {p n : Nat} (hp : 2 ≤ p) (hn : 0 < n) :
    ∃ q, 0 < q ∧ n = p^(valuation p n)*q ∧ ¬ p ∣ q := by
  have h := (power_dvd_iff_le_valuation hp hn _).2 (Nat.le_refl _)
  refine ⟨n/p^(valuation p n), ?_, ?_, ?_⟩
  · apply Nat.div_pos (Nat.le_of_dvd hn h)
    exact Nat.pow_pos (by omega)
  · exact (Nat.mul_div_cancel' h).symm
  · intro dvd
    have bad := (Nat.dvd_div_iff_mul_dvd h).1 dvd
    rw [← Nat.pow_succ] at bad
    have le := (power_dvd_iff_le_valuation hp hn _).1 bad
    omega

theorem valuation_of_decompose {p n k q : Nat} (hp : 2 ≤ p) (hn : 0 < n)
    (eq : n = p^k*q) (hq : ¬ p ∣ q) : valuation p n = k := by
  have lo := (power_dvd_iff_le_valuation hp hn k).1 ⟨q, eq⟩
  have hi : ¬ k+1 ≤ valuation p n := by
    intro le
    have dvd := (power_dvd_iff_le_valuation hp hn (k+1)).2 le
    rw [eq, Nat.pow_succ] at dvd
    exact hq ((Nat.mul_dvd_mul_iff_left (Nat.pow_pos (by omega : 0 < p))).1 dvd)
  omega

theorem valuation_mul {p a b : Nat} (hp : Prime p) (ha : 0 < a) (hb : 0 < b) :
    valuation p (a*b) = valuation p a + valuation p b := by
  obtain ⟨r, _, ar, hr⟩ := valuation_decompose hp.1 ha
  obtain ⟨s, _, bs, hs⟩ := valuation_decompose hp.1 hb
  apply valuation_of_decompose hp.1 (Nat.mul_pos ha hb) (q:=r*s)
  · calc
      a*b = (p^(valuation p a)*r)*(p^(valuation p b)*s) := by
        conv => lhs; rw [ar, bs]
      _ = p^(valuation p a + valuation p b)*(r*s) := by rw [Nat.pow_add]; ac_rfl
  · intro dvd
    exact (prime_dvd_mul hp dvd).elim hr hs

theorem valuation_one {p : Nat} (hp : 2 ≤ p) : valuation p 1 = 0 := by
  apply valuation_of_decompose hp (by decide) (q:=1)
  · simp
  · intro h
    have := Nat.le_of_dvd (by decide : 0 < 1) h
    omega

theorem valuation_self {p : Nat} (hp : 2 ≤ p) : valuation p p = 1 := by
  apply valuation_of_decompose hp (by omega) (q:=1)
  · simp
  · intro h
    have := Nat.le_of_dvd (by decide : 0 < 1) h
    omega

theorem valuation_pow {p : Nat} (hp : Prime p) (k : Nat) :
    valuation p (p^k) = k := by
  induction k with
  | zero => simpa using valuation_one hp.1
  | succ k ih =>
    rw [Nat.pow_succ, valuation_mul hp (Nat.pow_pos (prime_pos hp)) (prime_pos hp),
      ih, valuation_self hp.1]

theorem dvd_of_valuation_le {a b : Nat} (ha : 0 < a) (hb : 0 < b)
    (hle : ∀ p, Prime p → valuation p a ≤ valuation p b) : a ∣ b := by
  induction a using Nat.strongRecOn generalizing b with
  | ind a ih =>
    by_cases one : a = 1
    · simp [one]
    obtain ⟨p, hp, hd⟩ := prime_factor (n:=a) (by omega)
    obtain ⟨r, eq⟩ := hd
    have rPos : 0 < r := Nat.pos_of_mul_pos_left (eq ▸ ha)
    have hbDvd : p ∣ b := by
      rw [← Nat.pow_one p]
      exact (power_dvd_iff_le_valuation hp.1 hb 1).2
        (Nat.le_trans ((power_dvd_iff_le_valuation hp.1 ha 1).1 (by simpa using (show p ∣ a from ⟨r, eq⟩))) (hle p hp))
    obtain ⟨s, es⟩ := hbDvd
    have sPos : 0 < s := Nat.pos_of_mul_pos_left (es ▸ hb)
    have rLt : r < a := by
      have lo := Nat.mul_le_mul_right r hp.1
      omega
    rw [eq, es]
    apply Nat.mul_dvd_mul_left
    apply ih r rLt rPos sPos
    intro q hq
    have h := hle q hq
    rw [eq, es, valuation_mul hq (prime_pos hp) rPos,
      valuation_mul hq (prime_pos hp) sPos] at h
    omega

end PSR.Band
