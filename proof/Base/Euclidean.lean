import Cuts

namespace PSR.Euclidean
open ScaleStock

/-- Multiplicity and order, including the final exact division. -/
def run (a b : Nat) : List Nat :=
  if _h : b = 0 then [] else List.replicate (a/b) b ++ run b (a%b)
termination_by b
decreasing_by exact Nat.mod_lt _ (Nat.pos_of_ne_zero _h)

theorem flip (v : Bool) (a b : Nat) : orient v b a = orient (!v) a b := by
  cases v <;> rfl

theorem equal_strips (v : Bool) (b q : Nat) :
    Refines [orient v b (q*b)] ((List.replicate q b).map sq) := by
  have h := cut_strips v b (List.replicate q b)
  rw [List.sum_replicate_nat] at h
  cases v <;> simpa [strips,orient,sq] using h

theorem rectangle (a b : Nat) (v : Bool) :
    Refines [orient v b a] ((run a b).map sq) := by
  induction b using Nat.strongRecOn generalizing a v with
  | ind b ih =>
    rw [run]
    split
    · subst b
      rw [flip]
      exact zero_strip _ _
    · rename_i nz
      have c := cut_two v b (a/b*b) (a%b)
      rw [Nat.div_add_mod',flip v (a%b) b] at c
      rw [List.map_append]
      exact c.trans ((equal_strips v _ _).append
        (ih _ (Nat.mod_lt a (Nat.pos_of_ne_zero nz)) b (!v)))

theorem lengths {a b s : Nat} (h : s ∈ run a b) : 0 < s ∧ s ≤ b := by
  induction b using Nat.strongRecOn generalizing a with
  | ind b ih =>
    rw [run] at h
    split at h
    · simp at h
    · rename_i ne
      have pos := Nat.pos_of_ne_zero ne
      rcases List.mem_append.mp h with u|v
      · obtain ⟨_,rfl⟩ := List.mem_replicate.mp u
        exact ⟨pos,Nat.le_refl _⟩
      · have lt := Nat.mod_lt a pos
        obtain ⟨p,q⟩ := ih _ lt v
        exact ⟨p,Nat.le_trans q (Nat.le_of_lt lt)⟩

def children (a b : Nat) := a :: b :: (run b a ++ run b a)

theorem marked_split (a b : Nat) :
    Refines [sq (a+b)] ((children a b).map sq) := by
  have four := (horizontal (a+b) a b).trans ((vertical a a b).append (vertical b a b))
  have rotate : Refines [sq a,(a,b),(b,a),sq b] [sq a,sq b,(a,b),(b,a)] :=
    Refines.perm ((List.perm_append_singleton (sq b) [(a,b),(b,a)]).cons (sq a))
  have both := (rectangle b a true).append (rectangle b a false)
  rw [children,List.map_cons,List.map_cons,List.map_append]
  exact four.trans (rotate.trans (both.left [sq a,sq b]))

theorem children_bound {a b k : Nat} (p : 0 < a) (q : a < b) (mem : k ∈ children a b) :
    0 < k ∧ k ≤ b := by
  simp only [children,List.mem_cons,List.mem_append,or_self] at mem
  rcases mem with rfl|rfl|h
  · omega
  · omega
  · obtain ⟨x,y⟩ := lengths h
    omega

/-- The split into a and b has no requirement that the two Euclidean
runs have distinct labels. That is the role of the later refinements. -/
theorem coarse (a b y : Nat) (v : Bool) :
    Refines [orient v y (a+b)] ((run y a ++ run y b).map sq) := by
  have cut := cut_two v y a b
  rw [flip v a y,flip v b y] at cut
  rw [List.map_append]
  exact cut.trans ((rectangle y a (!v)).append (rectangle y b (!v)))

#print axioms rectangle
#print axioms marked_split
#print axioms children_bound
#print axioms coarse
end PSR.Euclidean
