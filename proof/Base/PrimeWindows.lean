import Sieve

namespace PSR.Spread
open Residues

theorem odd_triple {a p : Nat} (hp : 0 < p) (ha : Nat.Coprime a p) (odd : a%2=1) :
    [a,a+p,a+p+p].Nodup ∧ CoprimeList [a,a+p,a+p+p] := by
  have two : Nat.Coprime a 2 := by
    unfold Nat.Coprime
    rw [Nat.gcd_comm,Nat.gcd_rec,odd,Nat.gcd_one_left]
  have hi := ha.mul_right two
  have ab : Nat.Coprime a (a+p) := by
    unfold Nat.Coprime; rw [Nat.gcd_self_add_right];exact ha
  have ac : Nat.Coprime a (a+p+p) := by
    unfold Nat.Coprime; rw [Nat.add_assoc,Nat.gcd_self_add_right,← Nat.mul_two];exact hi
  have bc : Nat.Coprime (a+p) (a+p+p) := by
    unfold Nat.Coprime; rw [Nat.gcd_self_add_right,Nat.gcd_add_self_left];exact ha
  exact ⟨by simp;omega,Fresh.triple ab ac bc⟩

structure Choices (ts bad : List Nat) (ps : List Nat) : Prop where
  count : ps.length = 33
  separate : ps.Nodup
  co : CoprimeList ps
  range : ∀ p ∈ ps, Band p
  options : ∀ w : Word, w.Sublist ps → w.length = 31 →
      ∃ zs : List Nat, zs.length = 3 ∧ zs.Nodup ∧ CoprimeList zs ∧
        ∀ k ∈ zs, Band k ∧ w.prod*k ∈ ts ∧ w.prod*k ∉ bad

theorem good_trio {ts bad : List Nat} {w : Word} (d : Deck ts)
    (len : w.length = 31) (sub : ∀ x ∈ w, x ∈ d.Q)
    (rare : ((d.terms.filter (fun z => decide (z.2 ∈ bad))).map Prod.fst).count w ≤ E 33983) :
    ∃ zs : List Nat, zs.length = 3 ∧ zs.Nodup ∧ CoprimeList zs ∧
      ∀ k ∈ zs, Band k ∧ w.prod*k ∈ ts ∧ w.prod*k ∉ bad := by
  let dirty := d.terms.filter (fun z => decide (z.2 ∈ bad))
  let focus := dirty.filter (fun u => decide (u.1 = w))
  have small : (focus.map Prod.snd).length ≤ E 33983 := by
    rw [List.length_map]
    exact Nat.le_trans (Nat.le_of_eq (filter_word dirty w)) rare
  have l : 0 < w.prod := Nat.lt_of_lt_of_le (epos (50000*w.length))
    (eprodLo (fun x hx => (d.primes x (sub x hx)).2.1))
  obtain ⟨z,free,avail⟩ := d.runs w len sub
  obtain ⟨i,hi,no⟩ := skip_block l d.positive small
  have room : 4*i+4 ≤ E 33997 := by
    have more := Nat.mul_le_mul_left 4 hi
    have te : 4*E 33995 = E 33997 := by
      rw [show 4=E 2 by rw [e_eq],emul]
    rw [← te]
    omega
  obtain ⟨j,lo,up,odd⟩ : ∃ j, 4*i ≤ j ∧ j ≤ 4*i+1 ∧ (z+j*d.P)%2=1 := by
    by_cases h : (z+4*i*d.P)%2 = 1
    · exact ⟨4*i,by omega,by omega,h⟩
    · have p := d.odd
      refine ⟨4*i+1,by omega,by omega,?_⟩
      rw [Nat.succ_mul]
      omega
  have cop : Nat.Coprime (z+j*d.P) d.P := by
    unfold Nat.Coprime;rw [Nat.gcd_add_mul_right_left];exact free
  obtain ⟨nd,co⟩ := odd_triple d.positive cop odd
  let a := z+j*d.P
  refine ⟨[a,a+d.P,a+d.P+d.P],rfl,nd,co,?_⟩
  intro k hk
  obtain ⟨h,lh,hh,rfl⟩ : ∃ h, 4*i ≤ h ∧ h < 4*i+4 ∧ k = z+h*d.P := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hk
    rcases hk with rfl|rfl|rfl
    · exact ⟨j,lo,by omega,rfl⟩
    · exact ⟨j+1,by omega,by omega,by unfold a;rw [Nat.succ_mul,Nat.add_assoc]⟩
    · exact ⟨j+1+1,by omega,by omega,by unfold a;simp only [Nat.succ_mul,Nat.add_assoc]⟩
  obtain ⟨band,mem⟩ := avail h (Nat.lt_of_lt_of_le hh room)
  refine ⟨band,d.legal _ mem,?_⟩
  intro fail
  apply no h lh hh
  have hit : (w,w.prod*(z+h*d.P)) ∈ dirty := List.mem_filter.mpr ⟨mem,decide_eq_true fail⟩
  exact List.mem_map.mpr ⟨_,List.mem_filter.mpr ⟨hit,by simp⟩,rfl⟩

theorem available {ts bad : List Nat} (d : Deck ts) (size : bad.length ≤ E 1583175) :
    ∃ ps, Choices ts bad ps := by
  obtain ⟨ps,nd,n,sub,light⟩ := projected d size
  refine ⟨ps,n,nd,?_,fun p hp => (d.primes p (sub _ hp)).2,?_⟩
  · intro p hp q hq ne
    have x := (d.primes p (sub _ hp)).1
    have y := (d.primes q (sub _ hq)).1
    exact (EndRows.coprime_of_free y (Routes.avoids x y ne)).symm
  · intro w hw len
    exact good_trio d len (fun _ hx => sub _ (hw.subset hx)) (light _ hw)

theorem remove_pair {ps : List Nat} (nd : ps.Nodup) (n : Nat) (len : ps.length = n+2)
    (p q : Nat) : ∃ w, List.Sublist w ps ∧ w.length = n ∧
      ∀ r ∈ w, r ∈ ps ∧ r ≠ p ∧ r ≠ q := by
  let rs := (ps.erase p).erase q
  have cap : n ≤ rs.length := by
    have l := List.le_length_erase (l:=ps) (a:=p)
    have m := List.le_length_erase (l:=ps.erase p) (a:=q)
    unfold rs;omega
  have sub : rs.Sublist ps := List.erase_sublist.trans List.erase_sublist
  refine ⟨rs.take n,(List.take_sublist ..).trans sub,by rw [List.length_take,Nat.min_eq_left cap],?_⟩
  intro r hr
  have h := (nd.erase p).mem_erase_iff.mp (show r ∈ rs from List.mem_of_mem_take hr)
  have g := nd.mem_erase_iff.mp h.2
  exact ⟨g.2,g.1,h.1⟩

#print axioms available
#print axioms remove_pair
end PSR.Spread
