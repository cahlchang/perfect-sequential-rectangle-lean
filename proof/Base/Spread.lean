import Aggregate

namespace PSR.Spread

abbrev Word := List Nat
def mass (r : Nat) (w : Word) := r^(31 - w.length)
def price (r : Nat) (ws : List Word) := tally ws (mass r)

def tails (p : Nat) : List Word → List Word
  | [] => []
  | []::ws => tails p ws
  | (a::w)::ws => if a = p then w::tails p ws else tails p ws

theorem price_cons (r : Nat) (w : Word) (ws : List Word) :
    price r (w::ws) = mass r w + price r ws := tally.cons ..

theorem extend {r a : Nat} (hr : 0 < r) (w : Word) :
    mass r w ≤ r * mass r (a::w) := by
  unfold mass
  rw [Nat.mul_comm,← Nat.pow_succ,List.length_cons]
  exact Nat.pow_le_pow_right hr (by omega)

theorem average {r : Nat} {qs : List Nat} (hr : 0 < r) (nd : qs.Nodup)
    (ws : List Word) :
    tally qs (fun p => price r (tails p ws)) ≤ r * price r ws := by
  induction ws with
  | nil =>
    have zero : price r [] = 0 := rfl
    simp only [tails,zero,tally.zero,Nat.mul_zero,Nat.le_refl]
  | cons w ws ih =>
    rw [price_cons,Nat.mul_add]
    cases w with
    | nil =>
      simp only [tails]
      exact Nat.le_trans ih (Nat.le_add_left ..)
    | cons a w =>
      have t (p : Nat) : price r (tails p ((a::w)::ws)) =
          (if a = p then mass r w else 0) + price r (tails p ws) := by
        by_cases h : a=p <;> simp [tails,h,price_cons]
      simp only [t,tally.plus]
      exact Nat.add_le_add (Nat.le_trans (tally.only nd a _) (extend hr w)) ih

theorem hits (r : Nat) (ws : List Word) :
    ws.count [] * r^31 ≤ price r ws := by
  induction ws with
  | nil => simp [price,tally]
  | cons w ws ih =>
    rw [price_cons]
    cases w with
    | nil =>
      rw [List.count_cons_self,Nat.succ_mul,Nat.add_comm]
      exact Nat.add_le_add_left ih _
    | cons a w =>
      rw [List.count_cons_of_ne (by simp)]
      exact Nat.le_trans ih (Nat.le_add_left ..)

theorem hits_tail (a : Nat) (w : Word) (ws : List Word) :
    ws.count (a::w) = (tails a ws).count w := by
  induction ws with
  | nil => rfl
  | cons v vs ih =>
    cases v with
    | nil => simp [tails,ih]
    | cons u v =>
      by_cases h : u=a
      · subst u; by_cases e : v=w
        · subst v; simp [tails,ih]
        · rw [List.count_cons_of_ne (by simp [e]),tails,ite_eq_left rfl,
            List.count_cons_of_ne e,ih]
      · rw [List.count_cons_of_ne (by simp [h]),tails,ite_eq_right h,ih]

/-- We retain both unmatched words and tails whose heads were hit. The total price
grows by at most two at every choice, including the two positions later dropped. -/
theorem select {r : Nat} (hr : 0 < r) (m : Nat) {qs : List Nat} (ws : List Word)
    (nd : qs.Nodup) (room : r+m ≤ qs.length) :
    ∃ ps : List Nat, ps.Nodup ∧ ps.length = m ∧ (∀ p ∈ ps, p ∈ qs) ∧
      ∀ w : Word, w.Sublist ps → ws.count w * r^31 ≤ 2^m * price r ws := by
  induction m generalizing ws qs with
  | zero =>
    refine ⟨[],List.nodup_nil,rfl,by simp,?_⟩
    intro w hw
    have e := List.sublist_nil.mp hw
    subst w
    simpa using hits r ws
  | succ m ih =>
    obtain ⟨p,hp,low⟩ := tally.light (by omega : 0 < qs.length)
      (Nat.le_trans (average hr nd ws) (Nat.mul_le_mul_right _ (by omega : r ≤ qs.length)))
    have len := List.length_erase_of_mem hp
    obtain ⟨ps,hn,hl,hs,hc⟩ := ih (ws++tails p ws) (nd.erase p) (by omega)
    have hn' : p ∉ ps := fun h => nd.not_mem_erase (hs p h)
    refine ⟨p::ps,List.nodup_cons.mpr ⟨hn',hn⟩,by simp [hl],?_,?_⟩
    · intro q hq
      rcases List.mem_cons.mp hq with rfl|h
      · exact hp
      · exact List.mem_of_mem_erase (hs _ h)
    · intro w hw
      obtain ⟨v,sub,le⟩ : ∃ v : Word, v.Sublist ps ∧ ws.count w ≤ (ws++tails p ws).count v := by
        rcases List.sublist_cons_iff.mp hw with h|⟨v,rfl,h⟩
        · exact ⟨w,h,by rw [List.count_append];omega⟩
        · exact ⟨v,h,by rw [hits_tail,List.count_append];omega⟩
      have pr : price r (ws++tails p ws) ≤ 2*price r ws := by
        unfold price at *
        rw [tally.append]
        omega
      refine Nat.le_trans (Nat.mul_le_mul_right _ le) (Nat.le_trans (hc v sub) ?_)
      rw [Nat.pow_succ,Nat.mul_assoc]
      exact Nat.mul_le_mul_left _ pr

theorem unit_price (r : Nat) (ws : List Word) (h : ∀ w ∈ ws, w.length = 31) :
    price r ws = ws.length := by
  have eq : price r ws = tally ws (fun _ => 1) := by
    apply tally.congr
    intro w hw
    simp [mass,h w hw]
  rw [eq,tally.const,Nat.mul_one]

#print axioms average
#print axioms select
end PSR.Spread
