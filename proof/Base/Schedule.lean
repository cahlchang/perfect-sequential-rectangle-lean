import Words

namespace PSR.Words
open ScaleStock Example

structure Built (P : Nat → List Nat) (seen : List Nat) (ts : List Tree)
    (prior : List (Tree × Nat)) : Prop where
  count : prior.length = ts.length
  codes : ∀ z ∈ prior, Coded 30 P z
  cut : Refines (ts.map fun t => sq t.size) ((prior.flatMap counted).map sq)
  sizes : Small (prior.flatMap counted)
  unique : (prior.flatMap counted ++ seen).Nodup
  bound : (prior.flatMap counted).length ≤ ts.length*childBound

theorem schedule {P : Nat → List Nat} {seen : List Nat}
    (m : Marks P) (ok : seen.Nodup) {ts : List Tree} (all : ∀ t ∈ ts, Prepared P seen t)
    (few : ts.length ≤ 2^30) : ∃ prior, Built P seen ts prior := by
  induction ts with
  | nil =>
    exact ⟨[],rfl,by simp,Refines.refl [],fun _ h => by simp at h,ok,by simp⟩
  | cons t ts ih =>
    rw [List.length_cons] at few
    obtain ⟨prior,b⟩ := ih (fun r hr => all _ (List.mem_cons_of_mem _ hr)) (by omega)
    have prep := all t List.mem_cons_self
    obtain ⟨v,hv,avoid⟩ := choose_word t prior b.codes (give_code m prep)
      (by rw [b.count];omega)
    refine ⟨(t,v)::prior,?_,?_,?_,?_,?_,?_⟩
    · simp [b.count]
    · intro z hz
      rcases List.mem_cons.mp hz with rfl|mem
      · exact give_code m prep v hv
      · exact b.codes z mem
    · rw [List.flatMap_cons, List.map_append]
      exact (prep.split v hv).append b.cut
    · intro k hk
      rw [List.flatMap_cons] at hk
      exact (List.mem_append.mp hk).elim (prep.good v hv k) (b.sizes k)
    · rw [List.flatMap_cons,List.append_assoc,List.nodup_append]
      refine ⟨prep.unique v hv,b.unique,?_⟩
      rintro x hx y hy rfl
      rcases List.mem_append.mp hy with mem|earlier
      · obtain ⟨z,hz,tile⟩ := List.mem_flatMap.mp mem
        exact avoid z hz ⟨x,hx,tile⟩
      · exact prep.clear v hv x hx earlier
    · rw [List.flatMap_cons,List.length_append,List.length_cons,Nat.succ_mul,Nat.add_comm]
      exact Nat.add_le_add b.bound (prep.count v hv)

theorem at_most : 2^30 * childBound ≤ limit := by
  unfold childBound limit
  decide +kernel

/-- Local input left before assigning words. It need not promise disjointness
between two different coarse squares. The order and even equal coarse sizes are allowed. -/
def PrepareTask : Prop :=
  ∀ (d : Nat), 188000 ≤ d → d ≤ 395000 →
    ∀ r : Dim, Allowed d r.1 → Allowed d r.2 →
    ∀ seen : List Nat, seen.Nodup → Small seen → seen.length < 2^7520 →
    ∃ (P : Nat → List Nat) (ts : List Tree), Marks P ∧ ts.length ≤ 2^30 ∧
      Refines [r] (ts.map fun t => sq t.size) ∧ ∀ t ∈ ts, Prepared P seen t

theorem piece_of_prepare (prepare : PrepareTask) : PieceTask := by
  intro d lo hi r ax ay seen nd old cap
  obtain ⟨P,ts,m,few,coarse,each⟩ := prepare d lo hi r ax ay seen nd old cap
  obtain ⟨prior,b⟩ := schedule m nd each few
  exact ⟨_,coarse.trans b.cut,b.unique,b.sizes,
    Nat.le_trans b.bound (Nat.le_trans (Nat.mul_le_mul_right _ few) at_most)⟩

theorem inside_of_prepare (prepare : PrepareTask) : InternalTask :=
  inside_of_piece (piece_of_prepare prepare)

#print axioms schedule
#print axioms inside_of_prepare
end PSR.Words
