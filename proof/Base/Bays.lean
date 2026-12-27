import Transfer
import Flexible

namespace PSR.Transfer
open ScaleStock

def Usable (t m : Nat) (r : Dim) :=
  t ∣ r.1 ∧ m ≤ r.1 ∧ t ∣ r.2 ∧ m ≤ r.2
def All (t m : Nat) (l : List Dim) := ∀ r ∈ l, Usable t m r

theorem All.join {t m : Nat} {a b : List Dim} (ha : All t m a) (hb : All t m b) :
    All t m (a++b) := fun x hx => (List.mem_append.mp hx).elim (ha x) (hb x)

theorem legal_use {t m a u : Nat} {xs : List Dim} (ok : Legal u a xs)
    (unit : t ∣ u) (short : m ≤ a) : All t m xs := by
  intro r hr
  obtain ⟨⟨dx,lx,_⟩,dy,ly,_⟩ := ok r hr
  exact ⟨Nat.dvd_trans unit dx, Nat.le_trans short lx, Nat.dvd_trans unit dy,
         Nat.le_trans short ly⟩

theorem swap_middle (a b c d : List Dim) :
    Refines ((a++b)++(c++d)) ((a++c)++(b++d)) := by
  simp only [← List.append_assoc]
  apply Refines.right
  rw [List.append_assoc,List.append_assoc]
  exact Refines.left (Refines.perm List.perm_append_comm) _

theorem swap_inner (a b c d : List Dim) :
    Refines ((a++b)++(c++d)) ((a++d)++(c++b)) := by
  refine ((Refines.perm List.perm_append_comm).left (a++b)).trans ?_
  refine (swap_middle a b d c).trans ?_
  exact (Refines.perm List.perm_append_comm).left _

theorem take_bays {t m a u : Nat} {bays xs : List Dim} (unit : t ∣ u) (size : m ≤ a)
    (space : All t (5*a) bays) (ok : Legal u a xs) (cap : xs.length ≤ bays.length) :
    ∃ rem, All t m rem ∧ area bays = area rem + area xs ∧ Refines bays (rem++xs) := by
  induction xs generalizing bays with
  | nil =>
    refine ⟨bays,?_,by simp [area],by simp only [List.append_nil]; exact Refines.refl _⟩
    intro r hr
    obtain ⟨dx,hx,dy,hy⟩ := space _ hr
    exact ⟨dx,by omega,dy,by omega⟩
  | cons r xs ih =>
    cases bays with
    | nil => simp at cap
    | cons b bays =>
      obtain ⟨rem,ar,er,pr⟩ := ih (fun x hx => space x (List.mem_cons_of_mem _ hx))
        (fun x hx => ok x (List.mem_cons_of_mem _ hx)) (by simpa using cap)
      obtain ⟨dx,lx,dy,ly⟩ := space _ List.mem_cons_self
      obtain ⟨⟨px,ax,bx⟩,py,ay,by'⟩ := ok _ List.mem_cons_self
      let rest := [(b.1-r.1,r.2),(b.1,b.2-r.2)]
      have cr : Refines [b] (rest++[r]) :=
        (corner_cut (w:=b.1) (h:=b.2) (a:=r.1) (b:=r.2) (by omega) (by omega)).trans
          (Refines.perm (List.perm_append_singleton ..).symm)
      have ce : area rest + area [r] = b.1*b.2 := by
        rw [← add_areas]
        exact (cr.run (fills_box _)).area_eq
      have q : All t m rest := by
        intro s hs
        have tx := Nat.dvd_trans unit px
        have ty := Nat.dvd_trans unit py
        rcases List.mem_cons.mp hs with rfl|h
        · exact ⟨Nat.dvd_sub dx tx, by dsimp; omega, ty, by dsimp; omega⟩
        · obtain rfl := List.mem_singleton.mp h
          exact ⟨dx,by dsimp; omega, Nat.dvd_sub dy ty,by dsimp; omega⟩
      refine ⟨rest++rem, q.join ar, ?_, (cr.append pr).trans (swap_middle rest [r] rem xs)⟩
      change b.1*b.2 + area bays = area (rest++rem) + (r.1*r.2 + area xs)
      have e : area [r] = r.1*r.2 := by simp [area]
      rw [add_areas]
      omega

theorem switch_bays {a t s u m n X K : Nat} {l r : List Dim}
    (tu : t ∣ u) (su : s ∣ u) (hu : 0 < u) (ua : u ≤ a) (ma : m ≤ a) (na : n ≤ a)
    (ls : All t (5*a) l) (rs : All s (5*a) r)
    (lc : 2*(K+2) ≤ l.length) (rc : 2*(K+2) ≤ r.length)
    (mult : u^2 ∣ X) (bound : X ≤ K*a^2) :
    ∃ l' r', All t m l' ∧ All s n r' ∧ area l = area l' + X ∧
      area r' = area r + X ∧ Refines (l++r) (l'++r') := by
  obtain ⟨f,g,lf,lg,count,eq,delta⟩ := transfer hu ua mult bound
  obtain ⟨l0, hl,el,pl⟩ := take_bays tu ma ls lf (Nat.le_trans count lc)
  obtain ⟨r0, hr,er,pr⟩ := take_bays su na rs lg (by omega)
  refine ⟨l0++g,r0++f,hl.join (legal_use lg tu ma), hr.join (legal_use lf su na),?_,?_,
          (pl.append pr).trans (swap_inner l0 f r0 g)⟩ <;> rw [add_areas] <;> omega

theorem divide_jobs {t d : Nat} {xs : List Dim} (pos : 0 < t) (ok : All t (L d*t) xs) :
    ∃ ys, Large d ys ∧ ys.map (zoom t) = xs ∧ area xs = area ys * (t*t) := by
  induction xs with
  | nil => exact ⟨[],fun _ h => by simp at h, rfl,by simp [area]⟩
  | cons r xs ih =>
    obtain ⟨ys,good,eq,ar⟩ := ih (fun x hx => ok x (List.mem_cons_of_mem _ hx))
    obtain ⟨dx,ax,dy,ay⟩ := ok r List.mem_cons_self
    let p := (r.1/t,r.2/t)
    have ex : p.1*t = r.1 := Nat.div_mul_cancel dx
    have ey : p.2*t = r.2 := Nat.div_mul_cancel dy
    refine ⟨p::ys, ?_, by simp only [List.map_cons,eq,zoom,ex,ey],?_⟩
    · intro v hv
      rcases List.mem_cons.mp hv with rfl|mem
      · exact ⟨Nat.le_of_mul_le_mul_right (by rw [ex];exact ax) pos,
               Nat.le_of_mul_le_mul_right (by rw [ey];exact ay) pos⟩
      · exact good v mem
    · change r.1*r.2 + area xs = (p.1*p.2 + area ys)*(t*t)
      rw [ar,Nat.add_mul,← ex,← ey]
      congr 1
      ac_rfl

#print axioms switch_bays
#print axioms divide_jobs
end PSR.Transfer
