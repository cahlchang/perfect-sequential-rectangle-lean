import QuotientCost

namespace PSR.Charges
open Example Euclidean

def signed (t j n : Nat) : List Ticket :=
  (List.range n).map (fun k => (t,j,true,k)) ++ (List.range n).map (fun k => (t,j,false,k))

def space (y J : Nat) := (List.range' 1 y).flatMap (fun t =>
  (List.range' 1 J).flatMap (fun j => signed t j (y/(t*j))))

theorem in_range {t y : Nat} (p : 0 < t) (le : t ≤ y) : t ∈ List.range' 1 y :=
  List.mem_range'.mpr ⟨t-1,by omega,by omega⟩

theorem in_space {y J x : Nat} {e : Ticket} (h : Valid y J x e) : e ∈ space y J := by
  rcases e with ⟨t,j,b,k⟩
  obtain ⟨p,l,q,m,n,_⟩ := h
  refine List.mem_flatMap.mpr ⟨t,in_range p l,List.mem_flatMap.mpr ⟨j,in_range q m,?_⟩⟩
  cases b
  · exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨k,List.mem_range.mpr n,rfl⟩))
  · exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨k,List.mem_range.mpr n,rfl⟩))

theorem signed_length (t j n : Nat) : (signed t j n).length = 2*n := by
  simp [signed,Nat.two_mul]

theorem space_length (y J : Nat) : (space y J).length = 2*buckets y J := by
  have h (t : Nat) :
      ((List.range' 1 J).flatMap (fun j => signed t j (y/(t*j)))).length =
      2*cost J (fun j => y/(t*j)) := by
    rw [List.length_flatMap]
    simp only [signed_length]
    exact linear 0 J 2 _
  rw [space,List.length_flatMap]
  simp only [h]
  exact linear 0 y 2 _

theorem inject {l : List Ticket} (nd : l.Nodup) (u : List Ticket) (sub : ∀ x ∈ l, x ∈ u) :
    l.length ≤ u.length := by
  induction l generalizing u with
  | nil => exact Nat.zero_le _
  | cons a l ih =>
    obtain ⟨no,rest⟩ := List.nodup_cons.mp nd
    have ha := sub a List.mem_cons_self
    have z := ih rest (u.erase a) (fun x hx => List.mem_erase_of_ne
      (fun (h : x = a) => no (h ▸ hx)) |>.mpr (sub x (List.mem_cons_of_mem _ hx)))
    have pos := List.length_pos_of_mem ha
    rw [List.length_erase_of_mem ha] at z
    rw [List.length_cons]
    omega

def fee (y J x : Nat) := min J (run y x).length

theorem combined {y J : Nat} (l : List Nat) (nd : l.Nodup) (lt : ∀ x ∈ l, x < y) :
    ∃ es : List Ticket, es.Nodup ∧ (l.map (fee y J)).sum ≤ es.length ∧
      ∀ e ∈ es, ∃ x ∈ l, Valid y J x e := by
  induction l with
  | nil => exact ⟨[],List.nodup_nil,Nat.le_refl _,by simp⟩
  | cons x l ih =>
    obtain ⟨no,rest⟩ := List.nodup_cons.mp nd
    have px := lt x List.mem_cons_self
    obtain ⟨es,n,a,u⟩ := billed px J
    obtain ⟨fs,m,b,v⟩ := ih rest (fun z hz => lt z (List.mem_cons_of_mem _ hz))
    refine ⟨es++fs,?_,?_,?_⟩
    · rw [List.nodup_append]
      refine ⟨n,m,?_⟩
      rintro e he _ hf rfl
      obtain ⟨z,hz,p⟩ := v e hf
      have eq := only_one px (lt z (List.mem_cons_of_mem _ hz)) (u e he) p
      exact no (eq.symm ▸ hz)
    · rw [List.map_cons,List.sum_cons,List.length_append]
      exact Nat.add_le_add a b
    · intro e he
      rcases List.mem_append.mp he with h|h
      · exact ⟨x,List.mem_cons_self,u e h⟩
      · obtain ⟨z,hz,p⟩ := v e h
        exact ⟨z,List.mem_cons_of_mem x hz,p⟩

theorem total_fee {y J : Nat} (l : List Nat) (nd : l.Nodup) (lt : ∀ x ∈ l, x < y) :
    (l.map (fee y J)).sum ≤ 2*buckets y J := by
  obtain ⟨es,n,le,ok⟩ := combined (J:=J) l nd lt
  rw [← space_length]
  apply Nat.le_trans le (inject n _ ?_)
  intro e he
  obtain ⟨_,_,p⟩ := ok e he
  exact in_space p

#print axioms in_space
#print axioms space_length
#print axioms inject
#print axioms combined
#print axioms total_fee
end PSR.Charges
