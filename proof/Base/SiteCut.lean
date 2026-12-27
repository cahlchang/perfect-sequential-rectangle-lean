import Compartments

namespace PSR.Rim
open Transfer ScaleStock
set_option exponentiation.threshold 7000
set_option maxRecDepth 4096

theorem copies_eq {α : Type} (n m : Nat) (x : α) :
    List.replicate (n+m) x = List.replicate n x ++ List.replicate m x := by
  induction n with
  | zero => simp
  | succ n ih => rw [Nat.succ_add,List.replicate_succ,ih,List.replicate_succ,List.cons_append]

theorem cart_repeat (n m a : Nat) :
    cart (List.replicate n a) (List.replicate m a) = List.replicate (n*m) (sq a) := by
  induction n with
  | zero => simp [cart]
  | succ n ih =>
    rw [List.replicate_succ,Nat.succ_mul,Nat.add_comm,copies_eq]
    change ((List.replicate m a).map (fun h => (a,h))) ++ cart (List.replicate n a)
      (List.replicate m a) = _
    rw [ih,List.map_replicate];rfl

theorem slot_sum (n : Nat) (k : Key) :
    area (List.replicate n (slot k)) = n * (side k)^2 := by
  simp only [area,List.map_replicate,List.sum_replicate_nat,slot,sq,Nat.pow_two]

def rearPiece (k : Key) := zoom k.1 (rear k.2 wide thin)
def stripe (act : List Nat) (k : Key) : Dim :=
  ((thin-shrink act k)*minimum k,wide*minimum k)

theorem split_site (act : List Nat) (k : Key) :
    Cuts [site act k] [rearPiece k,stripe act k] := by
  let x := (wide-thin)*minimum k
  let y := (thin-shrink act k)*minimum k
  let h := wide * minimum k
  have e : site act k = (x+y,h) := by
    have v : wide-shrink act k = wide-thin+(thin-shrink act k) := by
      have := thin_fit
      have := shrink_le act k
      omega
    unfold site x y h
    rw [← Nat.add_mul,v]
  have a : rearPiece k = (x,h) := by
    simp only [rearPiece,zoom,rear,x,h,minimum,Nat.mul_assoc]
  have r := Cuts.strip false h [x,y]
  rw [e,a]
  simp only [orient,List.sum_cons,List.sum_nil,Nat.add_zero,Bool.false_eq_true,ite_false,strips,List.map_cons,List.map_nil] at r
  exact r

theorem fill_slots (act : List Nat) (k : Key) : Cuts [stripe act k] (units act k) := by
  have z := Cuts.grid (List.replicate (across act k) (side k)) (List.replicate tall (side k))
  rw [cart_repeat,List.sum_replicate_nat,List.sum_replicate_nat] at z
  have h : ∀ n, n*side k = n*E 36*minimum k := fun n => (Nat.mul_assoc ..).symm
  rw [h,h tall,across_size,tall_size] at z
  exact z

theorem full_strip (act : List Nat) (k : Key) :
    Cuts [site act k] (rearPiece k :: units act k) :=
  (split_site act k).follow
    ((Cuts.order (List.Perm.refl [rearPiece k])).join (fill_slots act k))

theorem quota_eq (k : Key) : quota k = wide*thin*minimum k^2 := by
  unfold quota minimum
  rw [Nat.mul_pow,Nat.mul_assoc (wide*thin),Nat.pow_two k.1]

theorem unit_area (act : List Nat) (k : Key) :
    area (units act k) + costCut act k = quota k := by
  have ar := ((fill_slots act k).sound.run (fills_box _)).area_eq
  rw [ar,← reduced,quota_eq]
  change (thin-shrink act k)*minimum k*(wide*minimum k) + _ = _
  have h : (thin-shrink act k)*minimum k*(wide*minimum k) =
      (thin-shrink act k)*wide*minimum k^2 := by
    rw [Nat.pow_two];ac_rfl
  rw [h,← Nat.add_mul,← Nat.add_mul,Nat.sub_add_cancel (shrink_le act k),Nat.mul_comm thin wide]

def leftOver (act : List Nat) (uses : List Key) (k : Key) : List Dim :=
  List.replicate (places act k - (uses.count k)*allot) (slot k)

#print axioms full_strip
#print axioms unit_area
end PSR.Rim
