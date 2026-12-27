import Invoices

namespace PSR.Rim
open Transfer ScaleStock Spread

abbrev Patch := Nat × Dim

def budget (i : Nat) := E 1588205 * base i ^ 2
def ceiling (i : Nat) := E 5030 * base i ^ 2
def allowance (i : Nat) := E 5031 * base i ^ 2

def load (ps : List Patch) (i : Nat) :=
  tally ps (fun p => if p.1=i then p.2.1*p.2.2 else 0)

def crowded (ts : List Nat) (a : Account) (i : Nat) :=
  ts.filter (fun t => decide (ceiling i ≤ area (a (t,i))))

structure SoundPatch (p : Patch) : Prop where
  level : p.1 ∈ stages
  lowerX : gap p.1 ≤ p.2.1
  lowerY : gap p.1 ≤ p.2.2
  upperX : p.2.1 ≤ 6*gap p.1
  upperY : p.2.2 ≤ 6*gap p.1

theorem load_total (ps : List Patch) (valid : ∀ p ∈ ps, SoundPatch p) :
    tally stages (load ps) = area (ps.map Prod.snd) := by
  unfold load
  rw [tally.swap]
  change _ = tally (ps.map Prod.snd) (fun r => r.1*r.2)
  rw [tally.map]
  apply tally.congr
  intro p hp
  rw [tally.single (show stages.Nodup from Example.range_unique ..),ite_eq_left (valid p hp).level]

theorem patch_area {p : Patch} (h : SoundPatch p) :
    p.2.1*p.2.2 ≤ ceiling p.1 := by
  have c : 6*constant ≤ E 52 := by rw [e_eq];decide
  have b : (6*constant)^2 ≤ E 5030 := Nat.le_trans (esq c) (ele (by decide))
  refine Nat.le_trans (Nat.mul_le_mul h.upperX h.upperY) ?_
  rw [gap,← Nat.mul_assoc 6 constant,← Nat.pow_two,Nat.mul_pow]
  exact Nat.mul_le_mul_right _ b

theorem filter_bill {α : Type} (p : α → Bool) (l : List α) (f : α → Nat) :
    tally (l.filter p) f ≤ tally l f := by
  induction l with
  | nil => exact Nat.le_refl _
  | cons x l ih =>
    rw [List.filter_cons,tally.cons]
    split
    · rw [tally.cons];exact Nat.add_le_add_left ih _
    · exact Nat.le_trans ih (Nat.le_add_left ..)

theorem not_full {ts : List Nat} {i : Nat} {a : Account} (lo : 188000 ≤ i)
    (ok : invoice ts a i ≤ budget i) :
    (crowded ts a i).length ≤ E 1583175 := by
  have small : (crowded ts a i).length * ceiling i ≤ budget i := by
    refine Nat.le_trans (tally.lower (f:=fun t => area (a (t,i))) ?_) ?_
    · intro t ht
      exact of_decide_eq_true (List.mem_filter.mp ht).2
    · exact Nat.le_trans (filter_bill _ _ _) ok
  have pos : 0 < ceiling i := Nat.mul_pos (epos _) (Nat.pow_pos (base_pos lo))
  apply Nat.le_of_mul_le_mul_right _ pos
  rw [ceiling,← Nat.mul_assoc (E 1583175),emul]
  exact small

structure Assigned (ts : List Nat) (ps : List Patch) (a : Account) : Prop where
  partition : Cuts (ps.map Prod.snd) ((book ts).flatMap a)
  real : ∀ k, scaleJob k (a k)
  stage : ∀ j, invoice ts a j = load ps j
  limited : ∀ k, area (a k) ≤ allowance k.2

theorem load_c {p : Patch} {ps : List Patch} (j : Nat) :
    load (p::ps) j = (if p.1=j then p.2.1*p.2.2 else 0) + load ps j := tally.cons ..

theorem assign {active ts : List Nat} (d : Deck active) (incl : active ⊆ ts) (nd : ts.Nodup) (ps : List Patch)
    (valid : ∀ p ∈ ps, SoundPatch p) (bound : ∀ i ∈ stages, load ps i ≤ budget i) :
    ∃ a, Assigned ts ps a ∧ (∀ k, a k ≠ [] → k.1 ∈ active) := by
  induction ps with
  | nil =>
    refine ⟨fun _ => [],⟨.order (by simp),(fun _ _ h => nomatch h),?_,?_⟩,by simp⟩
    · intro j;simp [invoice,area,tally.zero,load]
    · intro k;exact Nat.zero_le _
  | cons p ps ih =>
    have h := valid p List.mem_cons_self
    have small (j : Nat) (hj : j ∈ stages) : load ps j ≤ budget j := by
      have u := bound j hj
      rw [load_c] at u
      exact Nat.le_trans (Nat.le_add_left ..) u
    obtain ⟨a,prev,live⟩ := ih (fun q hq => valid q (.tail _ hq)) small
    have lo := (stage_bounds h.level).1
    have few : (crowded ts a p.1).length ≤ E 1583175 :=
      not_full lo (by rw [prev.stage];exact small _ h.level)
    obtain ⟨ys,c,leg⟩ := resolve_gap d few lo h.lowerX h.lowerY
    obtain ⟨b,pp,paid,tot,safe⟩ := sorting nd h.level incl leg
    have sum := (c.sound.run (fills_box _)).area_eq
    refine ⟨combine b a,⟨?_,fun k => (paid k).join (prev.real k),?_,?_⟩,?_⟩
    · exact ((c.follow (.order pp)).join prev.partition).follow (.order (group_lists _ b a))
    · intro j
      rw [combine_eq,tot,prev.stage,sum,load_c]
    · intro k
      rw [combine,add_areas]
      by_cases z : b k = []
      · rw [z,show area [] = 0 from rfl,Nat.zero_add]
        exact prev.limited k
      obtain ⟨inside,miss,level⟩ := safe k z
      have first : area (b k) ≤ ceiling k.2 := by
        have t := at_most (a:=b) (k:=k) (incl inside)
        rw [tot,level,ite_eq_left rfl,sum] at t
        rw [level]
        exact Nat.le_trans t (patch_area h)
      have other : area (a k) ≤ ceiling k.2 := by
        apply Nat.le_of_not_lt
        intro bad
        apply miss
        refine List.mem_filter.mpr ⟨incl inside,decide_eq_true ?_⟩
        have := Nat.le_of_lt bad
        rw [← level]
        exact this
      refine Nat.le_trans (Nat.add_le_add first other) (Nat.le_of_eq ?_)
      rw [ceiling,← Nat.add_mul,eadd];rfl
    · intro k hk
      by_cases h : b k = []
      · exact live k (fun e => hk (by simp [combine,h,e]))
      · exact (safe k h).1

theorem amount {ts : List Nat} {a : Account} {ps : List Patch} (h : Assigned ts ps a)
    (valid : ∀ p ∈ ps, SoundPatch p) :
    area ((book ts).flatMap a) = area (ps.map Prod.snd) := by
  rw [cost_total,← load_total ps valid]
  exact tally.congr (fun i _ => h.stage i)

#print axioms not_full
#print axioms assign
#print axioms amount
end PSR.Rim
