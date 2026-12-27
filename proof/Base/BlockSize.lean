import Compartments

namespace PSR.Rim
open Transfer ScaleStock Band

theorem width_bound {a b : Nat} (h : b ≤ E 32 * a) :
    5 * max a b ≤ E 36 * a := by
  have p := Nat.max_le.mpr ⟨Nat.le_mul_of_pos_left a (epos 32),h⟩
  have e : 5*E 32 ≤ E 36 := by rw [e_eq,e_eq];decide
  refine Nat.le_trans (Nat.mul_le_mul_left _ p) ?_
  rw [← Nat.mul_assoc]
  exact Nat.mul_le_mul_right _ e

theorem large_blocks {k f : Key} (x : minimum f ≤ E 32 * minimum k)
    (y : minimum k ≤ E 32 * minimum f) :
    Reserved (reserve k f) k f := by
  have z (g : Key) (m : Nat) (h : m ≤ side g) : All g.1 m (block g) := by
    intro r hr
    obtain ⟨_,rfl⟩ := List.mem_replicate.mp hr
    exact ⟨multiple_side g,h,multiple_side g,h⟩
  have ok (g : Key) : allot ≤ (block g).length := by
    rw [block,List.length_replicate];exact Nat.le_refl _
  refine ⟨z k _ (width_bound x),z f _ ?_,ok k,ok f⟩
  rw [span,Nat.max_comm]
  exact width_bound y

theorem high_blocks {js : LabelList} {s : Scales js} {g f : Key} (l : g ∈ book s.ts)
    (r : f ∈ book s.ts) (gl : g.2=top) (fr : f.2=top) : Reserved (reserve g f) g f := by
  have b (k : Key) (mem : k ∈ book s.ts) (hi : k.2=top) :
      base top ≤ minimum k ∧ minimum k ≤ E 32 * base top := by
    obtain ⟨t,i⟩ := k
    change i=top at hi
    subst i
    exact base_small (s:=s) ((keyed _).mp mem).1
  obtain ⟨a,c⟩ := b _ l gl
  obtain ⟨d,e⟩ := b _ r fr
  exact large_blocks (Nat.le_trans e (Nat.mul_le_mul_left _ a))
    (Nat.le_trans c (Nat.mul_le_mul_left _ d))

theorem low_blocks {ts : List Nat} {k : Key} (h : k ∈ keys lows ts) :
    Reserved (reserve k (up k)) k (up k) := by
  have lf := (in_lows.mp ((keyed _).mp h).2).1
  have b := step_length (by omega : 2 ≤ k.2)
  apply large_blocks
  · change L (k.2+1) * k.1 ≤ E 32 * (L k.2 * k.1)
    rw [← Nat.mul_assoc]
    exact Nat.mul_le_mul_right _ (Nat.le_trans b
      (Nat.mul_le_mul_right _ (by rw [e_eq];decide)))
  · exact Nat.le_trans (Nat.mul_le_mul_right _ (length_le (Nat.le_succ k.2)))
      (Nat.le_mul_of_pos_left _ (epos _))

def forward (a : Account) (k : Key) :=
  (reserve k (up k)).order k (up k) (rise a k) k.1

def carries (ts : List Nat) (a : Account) := (keys lows ts).map (forward a)

theorem valid_carries {js : LabelList} {s : Scales js} {act : ProductNet s}
    {a : Account} {rs : List Dim} (r : Routed act rs a) :
    Valid (book s.ts) (carries s.ts a) := by
  intro e he
  obtain ⟨k,hk,rfl⟩ := List.mem_map.mp he
  obtain ⟨x,y,b,c⟩ := low_blocks hk
  exact ⟨⟨carry_edge (s:=s) hk r.valid r.limited,x,y,b,c⟩,both_keys hk⟩

#print axioms high_blocks
#print axioms valid_carries
end PSR.Rim
