import TerminalRows

namespace PSR.EndRows
open Catalogue Euclidean Words Example Identity ScaleFingerprint Markers

structure Test (a b d : Nat) (js : List Job) : Prop where
  prime : Prime (a+b)
  big : 524288 < a+b
  pos : 0 < d
  raw : js.map Prod.fst = children a b
  bound : js.length ≤ 160
  valid : js.all (good d) = true
  clean : separated js = true

def branch (p d : Nat) (js : List Job) : Tree :=
  ⟨p*d, fun _ => (js.flatMap (leaves p d)).map Leaf.value⟩

theorem ends_in {p d : Nat} {js : List Job} {x : Leaf}
    (memberx : x ∈ js.flatMap (leaves p d)) :
    ∃ j ∈ js, ∃ s ∈ lengths j, x = Leaf.mk p (row j) j.1 s (s * scale d j) := by
  obtain ⟨j,hj,h⟩ := List.mem_flatMap.mp memberx
  obtain ⟨s,hs,rfl⟩ := List.mem_map.mp h
  exact ⟨j,hj,s,hs,rfl⟩

theorem base_zero (i : Nat) : digit 0 i = 0 := by
  induction i with
  | zero => rfl
  | succ i ih => exact ih

theorem cannot_dvd {p a : Nat} (h : 524288 < p) (u : 0 < a) (v : a < 524288) :
    ¬p ∣ a := fun dvd => (by have := Nat.le_of_dvd u dvd;omega)

theorem coprime_of_free {p n : Nat} (hp : Prime p) (h : ¬p ∣ n) : Nat.Coprime p n := by
  have l := Nat.gcd_dvd_left p n
  have r := Nat.gcd_dvd_right p n
  have u := hp.1
  have pos := Nat.pos_of_dvd_of_pos l (show 0 < p by omega)
  have le := Nat.le_of_dvd (show 0 < p by omega) l
  have neq : Nat.gcd p n ≠ p := fun eq => h (eq ▸ r)
  change Nat.gcd p n = 1
  apply Classical.byContradiction;intro hn
  exact hp.2 _ (by omega) (by omega) l

theorem skip {p d : Nat} {j : Job} {s : Nat} (hp : Prime p) (big : 524288 < p)
    (ok : good d j = true) (hs : s ∈ lengths j) : ¬p ∣ j.1*s := by
  have g := unpack ok
  have b := side_info hs
  have l := (width_info j).2
  exact not_in_product hp (cannot_dvd big g.1 g.2.1) (cannot_dvd big b.1 (by omega))

theorem skip_width {p : Nat} (big : 524288 < p) (j : Job) : ¬p ∣ width j := by
  obtain ⟨q,e⟩ := width_info j
  have := q.1
  exact cannot_dvd big (by omega) (by omega)

variable {a b d : Nat} {js : List Job}

theorem terminal_cut (cert : Test a b d js) :
    Cuts [sq ((a+b)*d)] (((js.flatMap (leaves (a+b) d)).map Leaf.value).map sq) := by
  have c := (Cuts.marked a b).enlarge cert.pos
  have e : ((children a b).map sq).map (zoom d) = js.map (fun j => sq (j.1*d)) := by
    rw [← cert.raw,List.map_map,List.map_map]
    rfl
  rw [e] at c
  exact c.follow (lay cert.pos cert.valid)

theorem terminal_local (cert : Test a b d js) {x : Leaf}
    (hx : x ∈ js.flatMap (leaves (a+b) d)) : Local ((a+b)*d) (fun _ => 1) x := by
  obtain ⟨j,hj,s,hs,rfl⟩ := ends_in hx
  have h := List.all_eq_true.mp cert.valid _ hj
  refine ⟨Nat.lt_trans (by decide) cert.big,Nat.zero_lt_one,member j,hs,(unpack h).2.2.2,?_⟩
  change (a+b)*d*(1*(j.1*s)) = s*scale d j*((a+b)*width j)
  rw [Nat.one_mul]
  calc
    _ = (a+b)*s*(j.1*d) := by ac_rfl
    _ = _ := by rw [← (scaling h cert.pos).1]; ac_rfl

theorem terminal_compatible (cert : Test a b d js) {x y : Leaf}
    (hx : x ∈ js.flatMap (leaves (a+b) d)) (hy : y ∈ js.flatMap (leaves (a+b) d)) :
    Compatible (fun _ => 1) x y := by
  obtain ⟨j,hj,s,hs,rfl⟩ := ends_in hx
  obtain ⟨k,_,t,_,rfl⟩ := ends_in hy
  change Nat.Coprime (a+b) (1*(j.1*s)*width k)
  rw [Nat.one_mul]
  exact coprime_of_free cert.prime (not_in_product cert.prime
    (skip cert.prime cert.big (List.all_eq_true.mp cert.valid _ hj) hs)
    (skip_width cert.big k))

theorem terminal_distinct (cert : Test a b d js) :
    ((js.flatMap (leaves (a+b) d)).map Leaf.value).Nodup :=
  Identity.distinct (Nat.mul_pos (Nat.lt_trans (by decide) cert.big) cert.pos)
    (fun _ hx => terminal_local cert hx)
    (fun _ hx _ hy => terminal_compatible cert hx hy)
    (unique_keys cert.valid cert.clean)

def Pool (P : Nat → List Nat) (p : Nat) :=
  ∀ i < 30, ∀ q ∈ P i, Prime q ∧ 524288 < q ∧ q ≠ p

theorem terminal_exposes (cert : Test a b d js) {x : Leaf}
    (hx : x ∈ js.flatMap (leaves (a+b) d))
    {P : Nat → List Nat} (pool : Pool P (a+b)) {i : Nat} (hi : i < 30) :
    Exposes (P i) (fun _ => 1) x (digit 0 i) := by
  obtain ⟨j,hj,s,hs,rfl⟩ := ends_in hx
  have ok := List.all_eq_true.mp cert.valid _ hj
  have p := cert.big
  have pos : 0 < a+b := by omega
  refine ⟨?_,a+b,1,pos,(Nat.mul_one _).symm,?_,Or.inl ⟨base_zero i,rfl⟩⟩
  · exact Nat.mul_pos Nat.zero_lt_one (Nat.mul_pos (unpack ok).1 (side_info hs).1)
  · intro q hq
    obtain ⟨prime,big,ne⟩ := pool i hi q hq
    have m : ¬q ∣ a+b := by
      intro dv
      have le := Nat.le_of_dvd pos dv
      exact cert.prime.2 q (by omega) prime.1 dv
    change (¬q ∣ 1*(j.1*s)) ∧ (¬q ∣ (a+b)*width j)
    rw [Nat.one_mul]
    exact ⟨skip prime big ok hs,not_in_product prime m (skip_width big j)⟩

theorem terminal_entry (cert : Test a b d js) (small : (a+b)*d < 2^395001)
    {seen : List Nat} (fresh : ∃ r, (∀ s ∈ seen, ¬r ∣ s) ∧ ∀ j ∈ js, r ∣ d / width j)
    {P : Nat → List Nat} (pool : Pool P (a+b)) :
    EntryData P seen (branch (a+b) d js) 0 := by
  refine ⟨fun _ => 1,js.flatMap (leaves (a+b) d),rfl,terminal_cut cert,
    fun _ h => terminal_local cert h,fun _ h _ g => terminal_compatible cert h g,
    unique_keys cert.valid cert.clean,?_,?_,?_,fun _ hx _ hi => terminal_exposes cert hx pool hi⟩
  · obtain ⟨r,old,all⟩ := fresh
    intro x hx
    obtain ⟨j,hj,s,_,rfl⟩ := ends_in hx
    obtain ⟨k,e⟩ := all _ hj
    refine ⟨r,old,s*(j.1*k),?_⟩
    change s*(j.1*(d/width j)) = r*(s*(j.1*k))
    rw [e]
    ac_rfl
  · intro x hx
    obtain ⟨j,hj,s,hs,rfl⟩ := ends_in hx
    have ok := List.all_eq_true.mp cert.valid _ hj
    obtain ⟨e,pos⟩ := scaling ok cert.pos
    have ht := (unpack ok).2.1
    have hl := cert.big
    have z := side_info hs
    have le := Nat.mul_le_mul_right d (show j.1 ≤ a+b by omega)
    change 0 < s * scale d j ∧ s * scale d j < 2^395001
    exact ⟨Nat.mul_pos z.1 pos, Nat.lt_trans (Nat.mul_lt_mul_of_pos_right z.2 pos)
      (e.symm ▸ Nat.lt_of_le_of_lt le small)⟩
  · rw [total]
    exact Nat.le_trans (Nat.mul_le_mul_right 27 cert.bound) (by decide)

#print axioms terminal_cut
#print axioms terminal_local
#print axioms terminal_compatible
#print axioms terminal_distinct
#print axioms terminal_exposes
#print axioms terminal_entry
end PSR.EndRows
