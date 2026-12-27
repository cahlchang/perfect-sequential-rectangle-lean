import BandProductFactors

namespace PSR.Band

open ScaleCube ScalePairFlow ScaleNetwork ScaleIterated ScaleFingerprint

def factorWord {d B : Nat} (f : FactorList d B) : (k : Nat) → PrimePoint d k → List Nat
  | 0, _ => []
  | k+1, (x,v,a) => f.value v a :: factorWord f k x

theorem factorWord_length {d B : Nat} (f : FactorList d B) (k : Nat) (x : PrimePoint d k) :
    (factorWord f k x).length=k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    obtain ⟨x,v,a⟩ := x
    rw [factorWord, List.length_cons, ih]

theorem factorWord_prod {d B : Nat} (f : FactorList d B) (k : Nat) (x : PrimePoint d k) :
    (factorWord f k x).prod=scale f k x := by
  induction k with
  | zero => rfl
  | succ k ih =>
    obtain ⟨x,v,a⟩ := x
    rw [factorWord, List.prod_cons, ih, scale, Nat.mul_comm]

theorem factorWord_mem {d B : Nat} {f : FactorList d B} {Q : List Nat}
    (mem : ∀ p : Point d, f.value p.1 p.2 ∈ Q) (k : Nat) (x : PrimePoint d k) :
    ∀ p ∈ factorWord f k x, p ∈ Q := by
  induction k with
  | zero => simp [factorWord]
  | succ k ih =>
    obtain ⟨x,v,a⟩ := x
    intro p hp
    rw [factorWord, List.mem_cons] at hp
    rcases hp with e | hp
    · exact e ▸ mem (v,a)
    · exact ih x p hp

theorem factorWord_hit {d B : Nat} {f : FactorList d B} {Q : List Nat}
    (hit : ∀ q ∈ Q, ∃ p : Point d, f.value p.1 p.2=q)
    (k : Nat) (qs : List Nat) (len : qs.length=k) (mem : ∀ p ∈ qs, p ∈ Q) :
    ∃ x : PrimePoint d k, factorWord f k x=qs := by
  induction k generalizing qs with
  | zero => exact ⟨(), (List.length_eq_zero_iff.mp len).symm⟩
  | succ k ih =>
    cases qs with
    | nil => simp at len
    | cons q qs =>
      have len' : qs.length=k := Nat.succ.inj len
      obtain ⟨r, eq⟩ := hit q (mem q List.mem_cons_self)
      obtain ⟨x, ex⟩ := ih qs len' (fun p hp => mem p (List.mem_cons_of_mem q hp))
      exact ⟨(x,r), by simp only [factorWord,eq,ex]⟩

theorem factorWord_inj {d B : Nat} {f : FactorList d B}
    (inj : ∀ p q : Point d, f.value p.1 p.2=f.value q.1 q.2 → p=q)
    (k : Nat) {x y : PrimePoint d k} (e : factorWord f k x=factorWord f k y) : x=y := by
  induction k with
  | zero => cases x; cases y; rfl
  | succ k ih =>
    obtain ⟨x,p⟩ := x
    obtain ⟨y,q⟩ := y
    have parts : f.value p.1 p.2=f.value q.1 q.2 ∧ factorWord f k x=factorWord f k y :=
      List.cons.inj e
    exact Prod.ext (ih parts.2) (inj p q parts.1)

def words (Q : List Nat) : Nat → List (List Nat)
  | 0 => [[]]
  | k+1 => (productList Q (words Q k)).map fun (p,qs) => p :: qs

theorem words_length (Q : List Nat) (k : Nat) : (words Q k).length=Q.length^k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [words, List.length_map, length_productList, ih, Nat.pow_succ, Nat.mul_comm]

theorem mem_words {Q w : List Nat} {k : Nat} (ln : w.length=k)
    (mem : ∀ p ∈ w, p ∈ Q) : w ∈ words Q k := by
  induction k generalizing w with
  | zero =>
    rw [List.length_eq_zero_iff.mp ln]
    exact List.mem_cons_self
  | succ k ih =>
    cases w with
    | nil => simp at ln
    | cons p w =>
      have hQ := mem p List.mem_cons_self
      have hw := ih (Nat.succ.inj ln) (fun q hq => mem q (List.mem_cons_of_mem p hq))
      exact List.mem_map.mpr ⟨(p,w), mem_productList.mpr ⟨hQ,hw⟩, rfl⟩

theorem scale_lower {d B Y : Nat} {f : FactorList d B}
    (lower : ∀ p : Point d, Y ≤ f.value p.1 p.2) (k : Nat) (x : PrimePoint d k) :
    Y^k ≤ scale f k x := by
  induction k with
  | zero => exact Nat.le_refl 1
  | succ k ih =>
    obtain ⟨x,p⟩ := x
    rw [Nat.pow_succ, scale]
    exact Nat.mul_le_mul (ih x) (lower p)

def dividingPrimes (Q : List Nat) (y : Nat) : List Nat := Q.filter fun p => decide (p ∣ y)

theorem dividingPrimes_mem {Q : List Nat} {p y : Nat} :
    p ∈ dividingPrimes Q y ↔ p ∈ Q ∧ p ∣ y := by
  rw [dividingPrimes, List.mem_filter, decide_eq_true_eq]

theorem fewer_divisors {Q : List Nat} {Y y : Nat} (Ybig : 1 < Y) (pos : 0 < y)
    (upper : y ≤ (2*Y)^32) (nd : Q.Nodup) (pr : ∀ p ∈ Q, Prime p ∧ Y ≤ p) :
    (dividingPrimes Q y).length ≤ 64 := by
  let S := dividingPrimes Q y
  have facts (p : Nat) (hp : p ∈ S) : (Prime p ∧ Y ≤ p) ∧ p ∣ y := by
    obtain ⟨mem, dv⟩ := dividingPrimes_mem.mp hp
    exact ⟨pr p mem, dv⟩
  have prodDvd : S.prod ∣ y := prod_dvd_of_distinct_primes (nd.sublist List.filter_sublist)
    (fun p h => ⟨(facts p h).1.1,(facts p h).2⟩)
  have prodLower := power_le_prod_of_le (fun p h => (facts p h).1.2)
  have yUpper : (2*Y)^32 ≤ Y^64 := by
    have e : (Y^2)^32=Y^64 := by rw [← Nat.pow_mul]
    rw [← e]
    apply Nat.pow_le_pow_left
    rw [Nat.pow_two]
    exact Nat.mul_le_mul_right _ (by omega)
  have powLe := Nat.le_trans prodLower (Nat.le_trans (Nat.le_of_dvd pos prodDvd)
    (Nat.le_trans upper yUpper))
  exact (Nat.pow_le_pow_iff_right Ybig).mp powLe

theorem fiber_word_inj {d B l k : Nat} {f : FactorList d B}
    {last : PrimePoint d k → FactorList l B}
    (qInj : ∀ p q : Point d, f.value p.1 p.2=f.value q.1 q.2 → p=q)
    (zInj : ∀ x : PrimePoint d k, ∀ p q : Point l,
      (last x).value p.1 p.2=(last x).value q.1 q.2 → p=q)
    {u v : LiftVertex (PrimePoint d k) l}
    (same : finalScale f last u=finalScale f last v)
    (wordEq : factorWord f k u.1=factorWord f k v.1) : u=v := by
  obtain ⟨u,p⟩ := u
  obtain ⟨v,q⟩ := v
  have e : u=v := factorWord_inj qInj k wordEq
  subst v
  exact Prod.ext rfl (zInj u p q (Nat.eq_of_mul_eq_mul_left (scale_limits f k u).1 same))

theorem product_fiber_bound {d B l k Y : Nat} {Q : List Nat} {f : FactorList d B}
    {last : PrimePoint d k → FactorList l B} (Ybig : 1 < Y) (kBound : k+1 ≤ 32)
    (nd : Q.Nodup) (pr : ∀ p ∈ Q, Prime p ∧ Y ≤ p)
    (qMem : ∀ p : Point d, f.value p.1 p.2 ∈ Q)
    (qInj : ∀ p q : Point d, f.value p.1 p.2=f.value q.1 q.2 → p=q)
    (zInj : ∀ x : PrimePoint d k, ∀ p q : Point l,
      (last x).value p.1 p.2=(last x).value q.1 q.2 → p=q)
    (base : B=2*Y)
    (vs : List (LiftVertex (PrimePoint d k) l)) (vsNodup : vs.Nodup) (y : Nat) :
    (vs.filter fun x => decide (finalScale f last x=y)).length ≤ 64^k := by
  let fiber := vs.filter fun x => decide (finalScale f last x=y)
  change fiber.length ≤ 64^k
  by_cases h : fiber=[]
  · simp [h]
  · obtain ⟨u,hu⟩ := List.exists_mem_of_ne_nil fiber h
    have eq_of_mem (x : LiftVertex (PrimePoint d k) l) (mem : x ∈ fiber) :
        finalScale f last x=y := of_decide_eq_true (List.mem_filter.mp mem).2
    have yinfo : 0 < y ∧ y ≤ (2*Y)^32 := by
      rw [← eq_of_mem u hu]
      obtain ⟨pos,ub⟩ := scale_limits f k u.1
      refine ⟨Nat.mul_pos pos ((last u.1).positive u.2.1 u.2.2), ?_⟩
      have le := Nat.mul_le_mul ub ((last u.1).bounded u.2.1 u.2.2)
      change finalScale f last u ≤ B^k*B at le
      rw [← Nat.pow_succ] at le
      conv at le => rhs; rw [base]
      exact Nat.le_trans le (Nat.pow_le_pow_right (by omega) kBound)
    let wordAt : LiftVertex (PrimePoint d k) l → List Nat := fun u => factorWord f k u.1
    have mapNodup : (fiber.map wordAt).Nodup :=
      map_nodup_injOn (vsNodup.sublist List.filter_sublist)
        (fun a ha b hb eq => fiber_word_inj qInj zInj ((eq_of_mem a ha).trans (eq_of_mem b hb).symm) eq)
    have incl : fiber.map wordAt ⊆ words (dividingPrimes Q y) k := by
      intro w mem
      obtain ⟨x,hx,rfl⟩ := List.mem_map.mp mem
      apply mem_words (factorWord_length f k x.1)
      intro p hp
      have dv : p ∣ scale f k x.1 := by
        rw [← factorWord_prod]
        exact mem_dvd_prod hp
      refine dividingPrimes_mem.mpr ⟨factorWord_mem qMem k x.1 p hp, ?_⟩
      rw [← eq_of_mem x hx]
      exact Nat.dvd_mul_right_of_dvd dv _
    have lengthBound := mapNodup.length_le_of_subset incl
    rw [List.length_map,words_length] at lengthBound
    exact Nat.le_trans lengthBound (Nat.pow_le_pow_left (fewer_divisors Ybig yinfo.1 yinfo.2 nd pr) k)

end PSR.Band
