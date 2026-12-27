import Fingerprint

namespace PSR.Markers
open ScaleFingerprint

/-- Factor out a prime only from a positive length. -/
def Fact (p a k : Nat) : Prop := ∃ v, a = p^k*v ∧ ¬ p ∣ v

theorem fact_exists {p a : Nat} (hp : Prime p) (ha : 0 < a) : ∃ k, Fact p a k := by
  induction a using Nat.strongRecOn with
  | ind a ih =>
    by_cases hd : p ∣ a
    · obtain ⟨b,e⟩ := hd
      have hb : 0 < b := by
        apply Classical.byContradiction; intro bad
        have z : b = 0 := by omega
        simp [z] at e
        omega
      have lt : b < a := by
        have ge := Nat.mul_le_mul_right b hp.1
        omega
      obtain ⟨k,v,ev,neg⟩ := ih b lt hb
      exact ⟨k+1,v,by rw [e,ev,Nat.pow_succ]; ac_rfl,neg⟩
    · exact ⟨0,a,by simp,hd⟩

theorem lower {p a i j : Nat} (hp : Prime p) (f : Fact p a i) (g : Fact p a j) :
    i ≤ j := by
  obtain ⟨u,hu,_⟩ := f
  obtain ⟨v,hv,nv⟩ := g
  apply Classical.byContradiction; intro bad
  have eq : i = j + ((i-j-1)+1) := by omega
  rw [eq,Nat.pow_add,Nat.pow_succ, Nat.mul_assoc] at hu
  have pp : 0 < p := by have := hp.1; omega
  have vv := Nat.eq_of_mul_eq_mul_left (Nat.pow_pos (n:=j) pp) (hv.symm.trans hu)
  exact nv ⟨p^(i-j-1)*u,by rw [vv]; ac_rfl⟩

noncomputable def val (p a : Nat) : Nat :=
  open Classical in if h : Prime p ∧ 0 < a then Classical.choose (fact_exists h.1 h.2) else 0

theorem represents {p a : Nat} (hp : Prime p) (ha : 0 < a) : Fact p a (val p a) := by
  unfold val
  rw [dite_eq_left (And.intro hp ha)]
  exact Classical.choose_spec (fact_exists hp ha)

theorem unique {p a i : Nat} (hp : Prime p) (ha : 0 < a) (f : Fact p a i) : val p a = i :=
  Nat.le_antisymm (lower hp (represents hp ha) f) (lower hp f (represents hp ha))

theorem not_in_product {p a b : Nat} (hp : Prime p) (x : ¬p ∣ a) (y : ¬p ∣ b) :
    ¬p ∣ a*b := by
  have h : Nat.Coprime p b := by
    have l := Nat.gcd_dvd_left p b
    have r := Nat.gcd_dvd_right p b
    have u := hp.1
    have pos := Nat.pos_of_dvd_of_pos l (show 0 < p by omega)
    have le := Nat.le_of_dvd (show 0 < p by omega) l
    have neq : Nat.gcd p b ≠ p := fun eq => y (eq ▸ r)
    change Nat.gcd p b = 1
    apply Classical.byContradiction; intro hn
    exact hp.2 _ (by omega) (by omega) l
  exact fun d => x (h.dvd_of_dvd_mul_right d)

theorem val_mul {p a b : Nat} (hp : Prime p) (ha : 0 < a) (hb : 0 < b) :
    val p (a*b) = val p a + val p b := by
  obtain ⟨u,hu,x⟩ := represents hp ha
  obtain ⟨v,hv,y⟩ := represents hp hb
  apply unique hp (Nat.mul_pos ha hb)
  refine ⟨u*v, ?_,not_in_product hp x y⟩
  rw [Nat.pow_add]
  calc
    _ = (p ^ val p a * u) * (p ^ val p b * v) :=
      (congrArg (· * b) hu).trans (congrArg ((p ^ val p a * u) * ·) hv)
    _ = _ := by ac_rfl

def Family (ms : List Nat) := ∀ p ∈ ms, Prime p
noncomputable def weight (ms : List Nat) (a : Nat) := (ms.map (fun p => val p a)).sum

theorem weight_mul {ms : List Nat} {a b : Nat} (ok : Family ms) (ha : 0 < a) (hb : 0 < b) :
    weight ms (a*b) = weight ms a + weight ms b := by
  induction ms with
  | nil => rfl
  | cons p ps ih =>
    have e := ih (fun q hq => ok q (List.mem_cons_of_mem _ hq))
    have u := val_mul (ok _ List.mem_cons_self) ha hb
    simp only [weight,List.map_cons,List.sum_cons] at *
    omega

theorem weight_free {ms : List Nat} {a : Nat} (ok : Family ms) (ha : 0 < a)
    (absent : ∀ p ∈ ms, ¬p ∣ a) : weight ms a = 0 := by
  induction ms with
  | nil => rfl
  | cons p ps ih =>
    have z : val p a = 0 := unique (ok p List.mem_cons_self) ha
      ⟨a,by simp,absent p List.mem_cons_self⟩
    have e := ih (fun q hq => ok q (List.mem_cons_of_mem _ hq))
      (fun q hq => absent q (List.mem_cons_of_mem _ hq))
    unfold weight at e ⊢
    simp [z,e]

theorem weight_mark {ms : List Nat} {m : Nat} (ok : Family ms) (dist : ms.Nodup)
    (mem : m ∈ ms) : weight ms m = 1 := by
  have pm := ok m mem
  have pos : 0 < m := by have := pm.1; omega
  have diff (q : Nat) (pq : Prime q) (ne : q ≠ m) : ¬ q ∣ m :=
    fun h => pm.2 q (by have := Nat.le_of_dvd pos h; omega) pq.1 h
  induction ms with
  | nil => simp at mem
  | cons p ps ih =>
    have prime := ok p List.mem_cons_self
    have good : Family ps := fun q hq => ok q (List.mem_cons_of_mem _ hq)
    obtain ⟨absent,ds⟩ := List.nodup_cons.mp dist
    have eq : weight (p :: ps) m = val p m + weight ps m := rfl
    rw [eq]
    rcases List.mem_cons.mp mem with same|rest
    · subst p
      have v : val m m = 1 := unique pm pos
        ⟨1, by simp, fun h => by have := Nat.le_of_dvd (by decide : 0 < 1) h; have := pm.1;omega⟩
      rw [v, weight_free good pos (fun q hq => diff q (good _ hq) (fun e => absent (e ▸ hq)))]
    · have v : val p m = 0 := unique prime pos
        ⟨m,by simp,diff p prime (fun e => absent (e.symm ▸ rest))⟩
      rw [v,ih good ds rest]

/-- The local relation allows a skipped stage, even for an all-zero word. -/
def Trace (ms : List Nat) (R s bit : Nat) : Prop :=
  ∃ a b m : Nat, 0 < a ∧ 0 < b ∧
    (∀ p ∈ ms, ¬p ∣ a ∧ ¬p ∣ b) ∧
    ((bit = 0 ∧ m = 1) ∨ (bit = 1 ∧ m ∈ ms)) ∧ R*a = s*(b*m)

theorem account {ms : List Nat} {R s bit : Nat} (ok : Family ms) (nd : ms.Nodup)
    (pr : 0 < R) (ps : 0 < s) (h : Trace ms R s bit) :
    weight ms R = weight ms s + bit := by
  obtain ⟨a,b,m,pa,pb,clean,flag,e⟩ := h
  have pm : 0 < m ∧ weight ms m = bit := by
    rcases flag with ⟨rfl,rfl⟩|⟨rfl,mem⟩
    · exact ⟨by decide,weight_free ok (by decide) (fun p hp d => by
        have := (ok _ hp).1; have := Nat.le_of_dvd (by decide : 0 < 1) d; omega)⟩
    · exact ⟨by have := (ok _ mem).1;omega,weight_mark ok nd mem⟩
  have v := congrArg (weight ms) e
  rw [weight_mul ok pr pa,weight_mul ok ps (Nat.mul_pos pb pm.1),weight_mul ok pb pm.1,
    weight_free ok pa (fun p hp => (clean p hp).1),
    weight_free ok pb (fun p hp => (clean p hp).2),pm.2] at v
  omega

#print axioms account
end PSR.Markers
