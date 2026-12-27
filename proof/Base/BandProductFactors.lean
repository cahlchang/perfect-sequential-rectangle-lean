import BandIndex

namespace PSR.Band

open ScaleCube ScalePairFlow ScaleExchange ScaleIterated ScaleFingerprint

theorem coprime_prime_of_not_dvd {p a : Nat} (hp : Prime p) (h : ¬p ∣ a) :
    Nat.Coprime p a := by
  have left := Nat.gcd_dvd_left p a
  have right := Nat.gcd_dvd_right p a
  have pp := prime_pos hp
  have gp := Nat.pos_of_dvd_of_pos left pp
  have gle := Nat.le_of_dvd pp left
  have ne : Nat.gcd p a ≠ p := fun e => h (e ▸ right)
  change Nat.gcd p a = 1
  apply Classical.byContradiction
  intro neq
  exact hp.2 _ (by omega) (by omega) left

def bezoutOfCoprime {a b : Nat} (h : Nat.Coprime a b) : BezoutPair (a : Int) (b : Int) where
  leftCoeff := (Nat.extendedGcd a b).coeffA
  rightCoeff := (Nat.extendedGcd a b).coeffB
  eq_one := by rw [← Nat.extendedGcd_bezout, h.gcd_eq_one]; rfl

def indexedValue {d : Nat} (Q : List Nat) (len : Q.length=2^(d+1)) (x : Point d) : Nat :=
  Q[pointRank d x]'(len ▸ pointRank_lt d x)

theorem indexedValue_mem {d : Nat} (Q : List Nat) (len : Q.length=2^(d+1)) (x : Point d) :
    indexedValue Q len x ∈ Q := List.mem_of_getElem rfl

theorem indexedValue_inj {d : Nat} {Q : List Nat} (len : Q.length=2^(d+1)) (nd : Q.Nodup)
    {x y : Point d} (eq : indexedValue Q len x = indexedValue Q len y) : x=y := by
  apply pointRank_inj d
  exact nd.eq_of_getElem_eq (len ▸ pointRank_lt d x) (len ▸ pointRank_lt d y) eq

theorem indexedValue_hit {d : Nat} {Q : List Nat} (len : Q.length=2^(d+1)) {q : Nat}
    (mem : q ∈ Q) : ∃ x : Point d, indexedValue Q len x = q := by
  obtain ⟨i, hi, eq⟩ := List.mem_iff_getElem.mp mem
  obtain ⟨x, hx⟩ := pointRank_hit d i (len ▸ hi)
  exact ⟨x, by simp only [indexedValue, hx, eq]⟩

def primeFactors {d B : Nat} (Q : List Nat) (len : Q.length=2^(d+1)) (nd : Q.Nodup)
    (props : ∀ p ∈ Q, Prime p ∧ p ≤ B) : FactorList d B where
  value v a := indexedValue Q len (v,a)
  positive v a := prime_pos (props _ (indexedValue_mem Q len (v,a))).1
  bounded v a := (props _ (indexedValue_mem Q len (v,a))).2
  pair v := by
    let a := indexedValue Q len (v,false)
    let b := indexedValue Q len (v,true)
    have pa := (props _ (indexedValue_mem Q len (v,false))).1
    have pb := (props _ (indexedValue_mem Q len (v,true))).1
    have neq : a ≠ b := by
      intro e
      have h := congrArg Prod.snd (indexedValue_inj len nd e)
      cases h
    exact bezoutOfCoprime (coprime_prime_of_not_dvd pa (fun dv => neq (prime_eq_of_dvd pa pb dv)))

def tailBase (P Y q : Nat) : Nat :=
  Y + (((Nat.extendedGcd q P).coeffA - (Y : Int)) % (P : Int)).toNat

theorem tailBase_bounds {P : Nat} (hP : 0 < P) (Y q : Nat) :
    Y ≤ tailBase P Y q ∧ tailBase P Y q < Y+P := by
  let a := (Nat.extendedGcd q P).coeffA - (Y : Int)
  have lt := Int.emod_lt_of_pos a (show (0 : Int) < (P : Int) from by omega)
  change Y ≤ Y+(a % (P : Int)).toNat ∧ Y+(a % (P : Int)).toNat < Y+P
  omega

theorem tailBase_dvd {P q : Nat} (hP : 0 < P) (co : Nat.Coprime q P) (Y : Nat) :
    (P : Int) ∣ (q : Int)*(tailBase P Y q : Int)-1 := by
  let a := (Nat.extendedGcd q P).coeffA
  let b := (Nat.extendedGcd q P).coeffB
  let u := a-(Y : Int)
  let k := u/(P : Int)
  have bz := Nat.extendedGcd_bezout q P
  rw [co.gcd_eq_one] at bz
  change (1 : Int) = (q : Int)*a+(P : Int)*b at bz
  have rem := Int.emod_add_mul_ediv u (P : Int)
  have rn := Int.emod_nonneg u (show (P : Int) ≠ 0 from by omega)
  have castRem : ((u % (P : Int)).toNat : Int) = u % (P : Int) := by omega
  have shift : (tailBase P Y q : Int) = a + (P : Int)*(-k) := by
    change ((Y+(u % (P : Int)).toNat : Nat) : Int) = _
    rw [Int.natCast_add, castRem, Int.mul_neg]
    change u % (P : Int) + (P : Int)*k = u at rem
    have hu : u=a-(Y : Int) := rfl
    omega
  refine ⟨(q : Int)*(-k)-b, ?_⟩
  rw [shift, Int.mul_add, Int.mul_sub,
    show (q : Int)*((P : Int)*(-k))=(P : Int)*((q : Int)*(-k)) by ac_rfl]
  omega

def tailAt (P Y q h : Nat) : Nat := tailBase P Y q + h*P

theorem tailAt_dvd {P q : Nat} (hP : 0 < P) (co : Nat.Coprime q P) (Y h : Nat) :
    (P : Int) ∣ (q : Int)*(tailAt P Y q h : Int)-1 := by
  obtain ⟨c, eq⟩ := tailBase_dvd hP co Y
  refine ⟨c+(q : Int)*(h : Int), ?_⟩
  simp only [tailAt, Int.natCast_add, Int.natCast_mul, Int.mul_add]
  rw [show (q : Int)*((h : Int)*(P : Int))=(P : Int)*((q : Int)*(h : Int)) by ac_rfl]
  omega

theorem tailAt_coprime {P q : Nat} (hp : Prime P) (co : Nat.Coprime q P) (Y h : Nat) :
    Nat.Coprime P (tailAt P Y q h) := by
  apply coprime_prime_of_not_dvd hp
  intro dv
  have big : (P : Int) ∣ (q : Int)*(tailAt P Y q h : Int) := by
    rw [← Int.natCast_mul, Int.natCast_dvd_natCast]
    exact Nat.dvd_mul_left_of_dvd dv q
  have little := tailAt_dvd (prime_pos hp) co Y h
  have one : (P : Int) ∣ (1 : Int) := by
    have eq : (q : Int)*(tailAt P Y q h : Int)-((q : Int)*(tailAt P Y q h : Int)-1)=1 := by omega
    rw [← eq]
    exact Int.dvd_sub big little
  have natOne : P ∣ 1 := Int.natCast_dvd_natCast.mp (by exact one)
  have le := Nat.le_of_dvd Nat.zero_lt_one natOne
  have large := hp.1
  omega

theorem tailAt_bounds {P Y q h Z : Nat} (hp : 0 < P) (hh : h < Z) (fit : Z*P ≤ Y) :
    Y ≤ tailAt P Y q h ∧ tailAt P Y q h ≤ 2*Y := by
  have ⟨zl,zu⟩ := tailBase_bounds hp Y q
  have step := Nat.mul_le_mul_right P (show h+1 ≤ Z from by omega)
  rw [Nat.add_mul, Nat.one_mul] at step
  unfold tailAt
  omega

theorem tailAt_inj {P Y q h k : Nat} (hp : 0 < P) (e : tailAt P Y q h=tailAt P Y q k) : h=k := by
  exact Nat.eq_of_mul_eq_mul_right hp (Nat.add_left_cancel e)

theorem tailAt_pair {P q : Nat} (hp : Prime P) (co : Nat.Coprime q P) (Y h : Nat) :
    Nat.Coprime (tailAt P Y q h) (tailAt P Y q (h+1)) := by
  have e : tailAt P Y q (h+1)=P+tailAt P Y q h := by
    simp only [tailAt, Nat.add_mul, Nat.one_mul]
    omega
  change Nat.gcd (tailAt P Y q h) (tailAt P Y q (h+1)) = 1
  rw [e, Nat.gcd_add_self_right]
  exact (tailAt_coprime hp co Y h).symm

def tailFactors {l B P Y q : Nat} (hp : Prime P) (co : Nat.Coprime q P)
    (Ypos : 0 < Y) (fit : 2^(l+1)*P ≤ Y) (cap : 2*Y ≤ B) : FactorList l B where
  value v a := tailAt P Y q (pointRank l (v,a))
  positive v a := Nat.lt_of_lt_of_le Ypos
    (tailAt_bounds (prime_pos hp) (pointRank_lt l (v,a)) fit).1
  bounded v a := Nat.le_trans
    (tailAt_bounds (prime_pos hp) (pointRank_lt l (v,a)) fit).2 cap
  pair v := by
    have h := tailAt_pair hp co Y (2*cubeRank l v)
    change Nat.Coprime (tailAt P Y q (2*cubeRank l v+0)) (tailAt P Y q (2*cubeRank l v+1)) at h
    exact bezoutOfCoprime h

theorem mod_one_of_dvd_sub {P t : Nat} (hp : 1 < P) (ht : 0 < t)
    (hd : (P : Int) ∣ (t : Int)-1) : t%P=1 := by
  have hd' : P ∣ t-1 := Int.natCast_dvd_natCast.mp (by
    rw [Int.ofNat_sub (show 1 ≤ t from ht), Int.natCast_one]
    exact hd)
  obtain ⟨k,eq⟩ := hd'
  have e : t = k*P+1 := by rw [Nat.mul_comm]; omega
  rw [e, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hp]

end PSR.Band
