import Cuts
import Lengths

namespace PSR

open ScaleStock ScaleReserve

def L (d : Nat) := d * 2^d

def Good (d : Nat) (xs : List Dim) : Prop :=
  ∀ x ∈ xs, Allowed d x.1 ∧ Allowed d x.2

def Large (d : Nat) (xs : List Dim) : Prop :=
  ∀ x ∈ xs, L d ≤ x.1 ∧ L d ≤ x.2

theorem Good.join {d : Nat} {a b : List Dim} (x : Good d a) (y : Good d b) :
    Good d (a ++ b) := by
  intro u h
  exact (List.mem_append.mp h).elim (x u) (y u)

theorem large_box {d w h : Nat} (hw : L d ≤ w) (hh : L d ≤ h) :
    ∃ z, Good d z ∧ Refines [(w,h)] z ∧ area z = w*h := by
  obtain ⟨xs,rfl,ox⟩ := lengths_exist d w hw
  obtain ⟨ys,rfl,oy⟩ := lengths_exist d h hh
  exact ⟨cart xs ys,cart_allowed ox oy,cut_cart _ _,cart_area _ _⟩

theorem large_parts {d : Nat} {targets : List Dim} (ok : Large d targets) :
    ∃ z, Good d z ∧ Refines targets z ∧ area z = area targets := by
  induction targets with
  | nil => exact ⟨[], fun _ h => by simp at h, Refines.refl _, rfl⟩
  | cons r rs ih =>
    obtain ⟨hw,hh⟩ := ok r List.mem_cons_self
    obtain ⟨a,ga,ra,ea⟩ := large_box hw hh
    obtain ⟨b,gb,rb,eb⟩ := ih (fun t ht => ok t (List.mem_cons_of_mem _ ht))
    refine ⟨a ++ b, ga.join gb, ra.append rb, ?_⟩
    unfold area at *
    rw [List.map_append, List.sum_append, ea, eb]
    rfl

theorem allowed_max {d a : Nat} (h : Allowed d a) : a+a ≤ 3 * 2^d := by
  rcases h with rfl | ⟨j,hj,rfl⟩
  · omega
  · have h := Nat.pow_le_pow_right (n := 2) (by decide) (show j+1 ≤ d by omega)
    rw [Nat.pow_succ] at h
    omega

theorem short_parts {d : Nat} (hd : 2 ≤ d) (m : Move d) :
    (chunk m).1 ≤ 2 * L d ∧ (chunk m).2 ≤ 2 * L d ∧
    ∃ ys : List Nat, ys.sum = (chunk m).2 ∧ ∀ y ∈ ys, Allowed d y := by
  have fixOK := indexedLength_allowed d m.fixed.val (Nat.le_of_lt_succ m.fixed.isLt)
  have active : Allowed d (2^d + 2^m.level.val) := .inr ⟨_, m.level.isLt, rfl⟩
  have hf := allowed_max fixOK
  have hm := allowed_max active
  have hm' : 2*2^d ≤ L d := Nat.mul_le_mul_right (2^d) hd
  unfold chunk
  cases hv : m.vertical
  · simp only [orient, Bool.false_eq_true, ite_false]
    refine ⟨by omega, by omega, [indexedLength d m.fixed], by simp, ?_⟩
    simpa using fixOK
  · simp only [orient, ite_true]
    refine ⟨by omega, by omega, [2^d + 2^m.level.val,2^d + 2^m.level.val], by simp, ?_⟩
    simpa using active

/-- Isolate the lower left rectangle, then split the right gap and top gap. -/
theorem corner_cut {w h a b : Nat} (hw : a ≤ w) (hh : b ≤ h) :
    Refines [(w,h)] [(a,b),(w-a,b),(w,h-b)] := by
  have cut := vertical w b (h-b)
  rw [Nat.add_sub_of_le hh] at cut
  have side := horizontal b a (w-a)
  rw [Nat.add_sub_of_le hw] at side
  exact cut.trans (side.right [(w,h-b)])

def bay (d : Nat) : Dim := sq (3*L d)

theorem one_bay {d : Nat} (hd : 2 ≤ d) (m : Move d) :
    ∃ pad, Good d pad ∧ Refines [bay d] (chunk m :: pad) := by
  obtain ⟨hw,hh,ys,hys,oy⟩ := short_parts hd m
  obtain ⟨xs,hxs,ox⟩ := lengths_exist d (3*L d-(chunk m).1)
    (show L d ≤ _ by omega)
  have right := cut_cart xs ys
  rw [hxs, hys] at right
  obtain ⟨p,good,top,_⟩ := large_box (d:=d) (w:=3*L d) (h:=3*L d-(chunk m).2) (by omega) (by omega)
  have split1 := corner_cut (w:=3*L d) (h:=3*L d) (a:=(chunk m).1) (b:=(chunk m).2)
    (by omega) (by omega)
  have gp : Good d (cart xs ys) := cart_allowed ox oy
  exact ⟨cart xs ys ++ p, gp.join good,
    split1.trans ((right.append top).left [chunk m])⟩

theorem pad_bays {d : Nat} (hd : 2 ≤ d) (ms : List (Move d)) (k : Nat)
    (room : ms.length ≤ k) :
    ∃ pad, Good d pad ∧ Refines (List.replicate k (bay d)) (ms.map chunk ++ pad) := by
  induction k generalizing ms with
  | zero =>
    have en : ms = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst ms
    exact ⟨[],fun _ h => by simp at h,Refines.refl _⟩
  | succ k ih =>
    rw [List.replicate_succ]
    cases ms with
    | nil =>
      obtain ⟨p,gp,rp,_⟩ := large_box (d:=d) (w:=3*L d) (h:=3*L d) (by omega) (by omega)
      obtain ⟨q,gq,rq⟩ := ih [] (by simp)
      exact ⟨p ++ q,gp.join gq,rp.append rq⟩
    | cons m rest =>
      obtain ⟨p,gp,rp⟩ := one_bay hd m
      obtain ⟨q,gq,rq⟩ := ih rest (by simpa using room)
      refine ⟨p ++ q,gp.join gq,(rp.append rq).trans (Refines.perm ?_)⟩
      simp only [List.map_cons,List.cons_append,List.perm_cons]
      exact List.perm_append_comm_assoc _ _ _

theorem uniform_grid (x y k : Nat) :
    Refines [(x*k,y*k)] (List.replicate (x*y) (sq k)) := by
  have base := cut_cart (List.replicate x k) (List.replicate y k)
  rw [List.sum_replicate_nat,List.sum_replicate_nat] at base
  have eq : cart (List.replicate x k) (List.replicate y k) =
      List.replicate (x*y) (sq k) := by
    clear base
    induction x with
    | zero => simp [cart]
    | succ x ih =>
      unfold cart at *
      rw [List.replicate_succ, List.flatMap_cons, List.map_replicate, ih, Nat.succ_mul,
        Nat.add_comm, ← List.replicate_append_replicate]
      rfl
  rw [eq] at base
  exact base

theorem pad_all {d p x y : Nat} (hd : 2 ≤ d)
    (enough : 4*d*(d+1)*((32*d+16)*p) ≤ x*y) :
    ∃ pad, Good d pad ∧ Refines [(x*(3*L d), y*(3*L d))]
      (supports d ((32*d+16)*p) ++ pad) := by
  have room : (reserve d ((32*d+16)*p)).flatten.length ≤ x*y := by
    rw [reserve_places]
    exact enough
  obtain ⟨pad,gp,pr⟩ := pad_bays hd _ _ room
  exact ⟨pad,gp,(uniform_grid _ _ _).trans pr⟩

#print axioms large_parts
#print axioms pad_all
end PSR
