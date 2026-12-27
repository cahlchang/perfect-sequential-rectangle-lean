import Sieve
import BandProduct

namespace PSR.Band
open Spread ScaleIterated
set_option exponentiation.threshold 1610000
variable {js : LabelList} {s : Scales js}

theorem Scales.odd (s : Scales js) : s.P%2=1 := by
  have g : 2 < s.P := Nat.lt_of_le_of_lt
    (Nat.pow_le_pow_right (by decide : 0 < 2) (show 1 ≤ 16000 by decide)) s.lo
  have h := s.prime.2 2 g (by decide)
  rw [Nat.dvd_iff_mod_eq_zero] at h
  omega

theorem Scales.bounds (s : Scales js) {t : Nat} (h : t ∈ s.ts) :
    topT ≤ t ∧ t ≤ E 1600032 := by
  unfold topT
  rw [powTwo_eq,e_eq]
  exact ⟨((s.mem t).mp h).1,((s.mem t).mp h).2.1⟩

def ProductNet.deck (v : ProductNet s) : Deck s.ts where
  P := s.P
  positive := Nat.lt_of_lt_of_le (by decide) s.prime.1
  odd := s.odd
  Q := v.Q
  enough := by rw [v.q_length,e_eq]
  distinct := v.q_nodup
  primes := by
    intro p hp
    obtain ⟨a,b,c⟩ := v.q_band p hp
    refine ⟨a,?_,?_⟩
    · rw [e_eq];exact Nat.le_of_lt b
    · rw [← twiceE 50000,e_eq];exact c
  terms := v.vs.map (fun x => (v.word x.1,v.t x))
  order := by
    intro z hz
    obtain ⟨x,_,rfl⟩ := List.mem_map.mp hz
    exact v.word_length _
  size := by rw [List.length_map,v.vs_length,e_eq]
  legal := by
    intro z hz
    obtain ⟨x,_,rfl⟩ := List.mem_map.mp hz
    exact v.t_mem _
  repetitions := by
    intro t
    rw [List.filter_map,List.length_map,e_eq]
    exact v.fiber_bound t
  runs := by
    intro w len sub
    obtain ⟨x,rfl⟩ := v.word_hit w len sub
    refine ⟨v.z0 x,?_,?_⟩
    · obtain ⟨p,_,h⟩ := v.last_at x 0 (Nat.two_pow_pos _)
      simp only [Nat.zero_mul,Nat.add_zero] at h
      rw [← h]
      exact (v.last_band _ p).2.2.symm
    · intro i hi
      rw [e_eq] at hi
      obtain ⟨p,_,atp⟩ := v.last_at x i hi
      obtain ⟨a,b,_⟩ := v.last_band x p
      rw [← atp]
      refine ⟨⟨?_,?_⟩,?_⟩
      · rw [e_eq];exact a
      · rw [← twiceE 50000,e_eq];exact b
      · refine List.mem_map.mpr ⟨(x,p),v.vs_mem _,?_⟩
        rw [v.word_prod];rfl

#print axioms ProductNet.deck
end PSR.Band
