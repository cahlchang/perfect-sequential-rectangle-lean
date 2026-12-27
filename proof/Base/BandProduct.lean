import BandProductWords

namespace PSR.Band

open ScaleCube ScalePairFlow ScaleNetwork ScaleIterated ScaleFiberBalance ScaleFingerprint

structure ProductNet {js : LabelList} (s : Scales js) where
  d : Nat
  l : Nat
  d_eq : d=49981
  l_eq : l=33996
  Q : List Nat
  q_nodup : Q.Nodup
  q_length : Q.length=2^49982
  q_band : ∀ p ∈ Q, Prime p ∧ 2^50000 < p ∧ p ≤ 2*2^50000
  f : FactorList d topFactorCap
  last : PrimePoint d 31 → FactorList l topFactorCap
  word : PrimePoint d 31 → List Nat
  word_length : ∀ x, (word x).length=31
  word_prod : ∀ x, (word x).prod=scale f 31 x
  word_mem : ∀ x, ∀ p ∈ word x, p ∈ Q
  word_hit : ∀ qs : List Nat, qs.length=31 → (∀ p ∈ qs, p ∈ Q) → ∃ x, word x=qs
  word_injective : ∀ x y, word x=word y → x=y
  z0 : PrimePoint d 31 → Nat
  z0_band : ∀ x, 2^50000 ≤ z0 x ∧ z0 x < 2^50000+s.P
  last_progression : ∀ x (p : Point l), (last x).value p.1 p.2 = z0 x+pointRank l p*s.P
  last_at : ∀ x h, h < 2^33997 → ∃ p : Point l,
    pointRank l p=h ∧ (last x).value p.1 p.2=z0 x+h*s.P
  last_band : ∀ x (p : Point l),
    2^50000 ≤ (last x).value p.1 p.2 ∧ (last x).value p.1 p.2 ≤ 2*2^50000 ∧
      Nat.Coprime s.P ((last x).value p.1 p.2)
  vs : List (TopVertex d l)
  vs_nodup : vs.Nodup
  vs_mem : ∀ x, x ∈ vs
  vs_length : vs.length=2^1583439
  vs_sum : ∀ u : TopVertex d l → Int,
    (vs.map u).sum=primeSum d 31 (fun x => whole l (fun v a => u (x,v,a)))
  t_mem : ∀ x, finalScale f last x ∈ s.ts
  fiber_bound : ∀ y, (vs.filter (fun x => decide (finalScale f last x=y))).length ≤ 2^186

def ProductNet.t {js : LabelList} {s : Scales js} (v : ProductNet s) (x : TopVertex v.d v.l) : Nat :=
  finalScale v.f v.last x

theorem ProductNet.scale_hit {js : LabelList} {s : Scales js} (v : ProductNet s)
    (qs : List Nat) (len : qs.length=31) (mem : ∀ p ∈ qs, p ∈ v.Q) :
    ∃ x, scale v.f 31 x=qs.prod := by
  obtain ⟨x,h⟩ := v.word_hit qs len mem
  exact ⟨x, (v.word_prod x).symm.trans (congrArg List.prod h)⟩

theorem ProductNet.topT_le {js : LabelList} {s : Scales js} (v : ProductNet s)
    (x : TopVertex v.d v.l) : topT ≤ v.t x := by
  change powTwo 1600000 ≤ v.t x
  rw [powTwo_eq]
  exact ((s.mem _).mp (v.t_mem x)).1

theorem scale_coprime {d B P : Nat} {f : FactorList d B}
    (h : ∀ p : Point d, Nat.Coprime P (f.value p.1 p.2)) (k : Nat) (x : PrimePoint d k) :
    Nat.Coprime P (scale f k x) := by
  induction k with
  | zero => simp [scale]
  | succ k ih =>
    obtain ⟨x,p⟩ := x
    exact (ih x).mul_right (h p)

private theorem product_bounds {d l B Y k : Nat} {f : FactorList d B}
    {last : PrimePoint d k → FactorList l B}
    (base : B=2*Y) (qlo : ∀ p : Point d, Y ≤ f.value p.1 p.2)
    (zlo : ∀ x (p : Point l), Y ≤ (last x).value p.1 p.2)
    (x : LiftVertex (PrimePoint d k) l) :
    Y^(k+1) ≤ finalScale f last x ∧ finalScale f last x ≤ (2*Y)^(k+1) := by
  have lower := Nat.mul_le_mul (scale_lower qlo k x.1) (zlo x.1 x.2)
  have upper := Nat.mul_le_mul (scale_limits f k x.1).2 ((last x.1).bounded x.2.1 x.2.2)
  have high : finalScale f last x ≤ B^(k+1) := by
    simpa only [Nat.pow_succ, finalScale] using upper
  have e : B^(k+1)=(2*Y)^(k+1) := congrArg (fun b => b^(k+1)) base
  exact ⟨by simpa only [Nat.pow_succ, finalScale] using lower, e ▸ high⟩

set_option exponentiation.threshold 1700000 in
private theorem product_from_primes {js : LabelList} (s : Scales js) {d l Y : Nat}
    (hd : d=49981) (hl : l=33996) (Yeq : Y=2^50000) (Ybig : 1 < Y)
    (Q : List Nat) (nd : Q.Nodup) (len : Q.length=2^(d+1))
    (band : ∀ p ∈ Q, Prime p ∧ Y < p ∧ p ≤ 2*Y)
    (Psmall : s.P ≤ Y) (cap : topFactorCap=2*Y) (fit : 2^(l+1)*s.P ≤ Y)
    (minScale : Y^32=2^1600000) (maxScale : (2*Y)^32=2^1600032) :
    Nonempty (ProductNet s) := by
  have Ypos : 0 < Y := by omega
  have props : ∀ p ∈ Q, Prime p ∧ p ≤ topFactorCap := by
    rw [cap]
    exact fun p hp => ⟨(band p hp).1,(band p hp).2.2⟩
  let f := primeFactors Q len nd props
  have qMem (p : Point d) : f.value p.1 p.2 ∈ Q := indexedValue_mem Q len p
  have qInj (p q : Point d) (e : f.value p.1 p.2=f.value q.1 q.2) : p=q :=
    indexedValue_inj len nd e
  have qHit (q : Nat) (hq : q ∈ Q) : ∃ p : Point d, f.value p.1 p.2=q :=
    indexedValue_hit len hq
  have qlo (p : Point d) : Y ≤ f.value p.1 p.2 := Nat.le_of_lt (band _ (qMem p)).2.1
  have coprimeF (p : Point d) : Nat.Coprime s.P (f.value p.1 p.2) := by
    have good := band _ (qMem p)
    apply coprime_prime_of_not_dvd s.prime
    intro div
    have equal := prime_eq_of_dvd s.prime good.1 div
    omega
  let q (x : PrimePoint d 31) : Nat := scale f 31 x
  have co (x : PrimePoint d 31) : Nat.Coprime (q x) s.P := (scale_coprime coprimeF 31 x).symm
  let last (x : PrimePoint d 31) : FactorList l topFactorCap :=
    tailFactors s.prime (co x) Ypos fit (Nat.le_of_eq cap.symm)
  have zBounds (x : PrimePoint d 31) (p : Point l) :
      Y ≤ (last x).value p.1 p.2 ∧ (last x).value p.1 p.2 ≤ 2*Y :=
    tailAt_bounds (prime_pos s.prime) (pointRank_lt l p) fit
  have zInj (x : PrimePoint d 31) (p r : Point l)
      (same : (last x).value p.1 p.2=(last x).value r.1 r.2) : p=r :=
    pointRank_inj l (tailAt_inj (prime_pos s.prime) same)
  have modulus (x : TopVertex d l) : finalScale f last x % s.P=1 := by
    have pos : 0 < finalScale f last x :=
      Nat.mul_pos (scale_limits f 31 x.1).1 ((last x.1).positive x.2.1 x.2.2)
    have dvd := tailAt_dvd (prime_pos s.prime) (co x.1) Y (pointRank l x.2)
    exact mod_one_of_dvd_sub s.prime.1 pos dvd
  have tsMem (x : TopVertex d l) : finalScale f last x ∈ s.ts := by
    have ⟨lo,hi⟩ := product_bounds cap qlo (fun x p => (zBounds x p).1) x
    rw [minScale] at lo
    rw [maxScale] at hi
    exact (s.mem _).mpr ⟨lo,hi,modulus x⟩
  have len_exp : d+1=49982 := by omega
  have last_exp : l+1=33997 := by omega
  have total_exp : (d+1)*31+(l+1)=1583439 := by omega
  have fiber (y : Nat) :
      ((topList d l).filter (fun x => decide (finalScale f last x=y))).length ≤ 2^186 := by
    have h := product_fiber_bound (k:=31) Ybig (by decide) nd
      (fun p hp => ⟨(band p hp).1,Nat.le_of_lt (band p hp).2.1⟩)
      qMem qInj zInj cap (topList d l) (topList_nodup d l) y
    have c : (64 : Nat)^31 = 2^186 := by
      change (2^6)^31=2^186
      rw [← Nat.pow_mul]
    rw [c] at h
    exact h
  refine ⟨{
    d := d
    l := l
    d_eq := hd
    l_eq := hl
    Q := Q
    q_nodup := nd
    q_length := by rwa [len_exp] at len
    q_band := by rwa [← Yeq]
    f := f
    last := last
    word := factorWord f 31
    word_length := factorWord_length f 31
    word_prod := factorWord_prod f 31
    word_mem := factorWord_mem qMem 31
    word_hit := factorWord_hit qHit 31
    word_injective := fun _ _ => factorWord_inj qInj 31
    z0 := tailBase s.P Y ∘ q
    z0_band := ?_
    last_progression := fun _ _ => rfl
    last_at := ?_
    last_band := ?_
    vs := topList d l
    vs_nodup := topList_nodup d l
    vs_mem := topList_mem d l
    vs_length := (topList_length d l).trans (congrArg (fun e : Nat => (2 : Nat)^e) total_exp)
    vs_sum := topList_sum d l
    t_mem := tsMem
    fiber_bound := fiber
  }⟩
  · intro x
    rw [← Yeq]
    exact tailBase_bounds (prime_pos s.prime) Y (q x)
  · intro x h hh
    obtain ⟨p,hp⟩ := pointRank_hit l h (by rwa [last_exp])
    refine ⟨p,hp,?_⟩
    change tailBase s.P Y (q x)+pointRank l p*s.P=tailBase s.P Y (q x)+h*s.P
    rw [hp]
  · intro x p
    rw [← Yeq]
    exact ⟨(zBounds x p).1,(zBounds x p).2,
      tailAt_coprime s.prime (co x) Y (pointRank l p)⟩

set_option maxRecDepth 8192 in
set_option exponentiation.threshold 1700000 in
theorem productNet {js : LabelList} (s : Scales js) : Nonempty (ProductNet s) := by
  obtain ⟨ps,nd,count,band⟩ := band50000
  let Q := ps.take (2^49982)
  have sub : List.Sublist Q ps := List.take_sublist _ _
  have len : Q.length=2^(49981+1) := by
    change (ps.take (2^49982)).length=2^49982
    rw [List.length_take, Nat.min_eq_left count]
  have Ybig : 1 < (2 : Nat)^50000 :=
    (Nat.pow_lt_pow_iff_right (by decide : 1 < (2 : Nat))).mpr (show 0 < 50000 by decide)
  have Psmall : s.P ≤ 2^50000 :=
    Nat.le_trans s.hi (@Nat.pow_le_pow_right 2 (by decide) 16001 50000 (by decide))
  have cap : topFactorCap=2*2^50000 := by
    change powTwo 50001=2*2^50000
    rw [powTwo_eq, show (50001 : Nat)=50000+1 by decide, Nat.pow_succ, Nat.mul_comm]
  have fit : 2^(33996+1)*s.P ≤ 2^50000 := by
    apply Nat.le_trans (Nat.mul_le_mul_left (2^(33996+1)) s.hi)
    rw [← Nat.pow_add]
    exact @Nat.pow_le_pow_right 2 (by decide) (33996+1+16001) 50000 (by decide)
  have minScale : ((2 : Nat)^50000)^32=2^1600000 := by
    rw [← Nat.pow_mul]
  have maxScale : (2*2^50000 : Nat)^32=2^1600032 := by
    rw [Nat.mul_comm, ← Nat.pow_succ, ← Nat.pow_mul]
  exact @product_from_primes js s 49981 33996 (2^50000) rfl rfl rfl Ybig Q
    (nd.sublist sub) len (fun p h => band p (sub.subset h)) Psmall cap fit minScale maxScale

#print axioms productNet

end PSR.Band
