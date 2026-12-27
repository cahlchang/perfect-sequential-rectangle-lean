import Bays
import Bounds

namespace PSR.Shelves
open ScaleStock

def width (g : Nat) (xs : List Dim) : Nat := (xs.map fun b => b.1 + g).sum
def cost (g : Nat) (xs : List Dim) : Nat := (xs.map fun b => (b.1+g)*(b.2+g)).sum
def Wide (g : Nat) (xs : List Dim) : Prop := ∀ b ∈ xs, g ≤ b.1 ∧ g ≤ b.2
def Desc (xs : List Dim) := xs.Pairwise fun a b => b.2 ≤ a.2
def Below (g h : Nat) (xs : List Dim) := ∀ b ∈ xs, b.2+g ≤ h

theorem Wide.append {g : Nat} {a b : List Dim} (ha : Wide g a) (hb : Wide g b) :
    Wide g (a++b) := fun x hx => (List.mem_append.mp hx).elim (ha x) (hb x)

theorem cut_shelf {g h w : Nat} {b : Dim} (bw : b.1+g ≤ w)
    (bh : b.2+g ≤ h) (gx : g ≤ b.1) :
    ∃ gaps, Wide g gaps ∧ Refines [(w,h)] (b::gaps) := by
  have side := horizontal h b.1 (w-b.1)
  rw [Nat.add_sub_of_le (by omega : b.1 ≤ w)] at side
  have top := vertical b.1 b.2 (h-b.2)
  rw [Nat.add_sub_of_le (by omega : b.2 ≤ h)] at top
  refine ⟨[(b.1,h-b.2),(w-b.1,h)],?_,side.trans (top.right _)⟩
  intro r hr
  simp at hr
  rcases hr with rfl|rfl <;> dsimp <;> omega

/-- The last board's right strip runs to the outer wall. -/
theorem lay_row {g w h : Nat} {xs : List Dim} (ne : xs ≠ []) (low : Wide g xs)
    (fit : width g xs ≤ w) (height : Below g h xs) :
    ∃ gaps, Wide g gaps ∧ Refines [(w,h)] (xs++gaps) := by
  induction xs generalizing w with
  | nil => contradiction
  | cons x xs ih =>
    have h0 := height x List.mem_cons_self
    have x0 := (low x List.mem_cons_self).1
    change x.1+g+width g xs ≤ w at fit
    by_cases last : xs = []
    · subst xs
      exact cut_shelf (b:=x) (by omega) h0 x0
    obtain ⟨l,a,u⟩ := cut_shelf (Nat.le_refl _) h0 x0
    obtain ⟨r,b,v⟩ := ih (w:=w-(x.1+g)) last
      (fun s hs => low _ (List.mem_cons_of_mem _ hs)) (by omega)
      (fun s hs => height _ (List.mem_cons_of_mem _ hs))
    have p := horizontal h (x.1+g) (w-(x.1+g))
    rw [Nat.add_sub_of_le (show x.1+g ≤ w by omega)] at p
    exact ⟨l++r,a.append b,p.trans ((u.append v).trans (Transfer.swap_middle [x] l xs r))⟩

/-- Take an initial segment. Either the list ends or the first omitted board
would cross the wall. -/
theorem take_row (xs : List Dim) (w g : Nat) :
    ∃ as' rs, xs = as'++rs ∧ width g as' ≤ w ∧
      ∀ b bs, rs = b::bs → w < width g as' + (b.1+g) := by
  induction xs generalizing w with
  | nil => exact ⟨[],[],rfl,Nat.zero_le _,by simp⟩
  | cons x xs ih =>
    by_cases hx : x.1+g ≤ w
    · obtain ⟨a,r,eq,u,v⟩ := ih (w-(x.1+g))
      refine ⟨x::a,r,by rw [eq];rfl,?_,?_⟩
      · change x.1+g+width g a ≤ w
        omega
      · intro b bs h
        have := v b bs h
        change w < x.1+g+width g a+(b.1+g)
        omega
    · refine ⟨[],x::xs,rfl,Nat.zero_le _,?_⟩
      rintro b bs he
      obtain ⟨rfl,rfl⟩ := List.cons.inj he
      exact Nat.lt_of_lt_of_le (Nat.lt_of_not_le hx) (Nat.le_add_left ..)

theorem min_cost {g h : Nat} {xs : List Dim} (minH : ∀ b ∈ xs, h ≤ b.2+g) :
    width g xs * h ≤ cost g xs := by
  induction xs with
  | nil => simp [width,cost]
  | cons b bs ih =>
    change (b.1+g + width g bs)*h ≤ (b.1+g)*(b.2+g)+cost g bs
    rw [Nat.add_mul]
    exact Nat.add_le_add (Nat.mul_le_mul_left _ (minH _ List.mem_cons_self))
      (ih (fun v hv => minH _ (List.mem_cons_of_mem _ hv)))

theorem cost_append (g : Nat) (a b : List Dim) : cost g (a++b) = cost g a + cost g b := by
  simp [cost]

theorem remaining {D H W g h a S U : Nat} (widthOK : D < W) (heightOK : h+g ≤ H)
    (budget : S+U ≤ (H-g-h)*(W-D)) (paid : (W-D)*a ≤ S) :
    a+g ≤ H-h ∧ U ≤ (H-h-g-a)*(W-D) := by
  rw [Nat.mul_comm] at paid
  have enough : a ≤ H-g-h := Nat.le_of_mul_le_mul_right
    (Nat.le_trans paid (Nat.le_trans (Nat.le_add_right _ U) budget)) (by omega)
  have eq : H-g-h = a+(H-h-g-a) := by omega
  rw [eq,Nat.add_mul] at budget
  omega

theorem fill {g D W H h : Nat} {xs : List Dim}
    (widthOK : D < W) (gapOK : g ≤ D) (heightOK : h+g ≤ H)
    (order : Desc xs) (size : Wide g xs) (cap : ∀ r ∈ xs, r.1+g ≤ D)
    (high : Below g h xs) (budget : cost g xs ≤ (H-g-h)*(W-D)) :
    ∃ gaps, Wide g gaps ∧ Refines [(W,H)] (xs++gaps) := by
  induction len : xs.length using Nat.strongRecOn generalizing xs H h with
  | ind n ih =>
    by_cases nil : xs = []
    · subst xs
      refine ⟨[(W,H)],?_,Refines.refl _⟩
      intro x hx
      obtain rfl := List.mem_singleton.mp hx
      dsimp; omega
    obtain ⟨row,rest,e,fit,next⟩ := take_row xs W g
    subst xs
    have rowNE : row ≠ [] := by
      intro he
      subst row
      cases rest with
      | nil => exact nil rfl
      | cons b bs =>
        have := next b bs rfl
        have := cap b List.mem_cons_self
        simp [width] at *
        omega
    obtain ⟨r,gr,cut⟩ := lay_row rowNE (fun x hx => size x (List.mem_append.mpr (.inl hx)))
      fit (h:=h) (fun x hx => high x (List.mem_append.mpr (.inl hx)))
    obtain ⟨u,gu,more⟩ : ∃ u, Wide g u ∧ Refines [(W,H-h)] (rest++u) := by
      cases rest with
      | nil =>
        refine ⟨[(W,H-h)],?_, Refines.refl _⟩
        intro x hx
        obtain rfl := List.mem_singleton.mp hx
        dsimp; omega
      | cons b bs =>
        obtain ⟨_,desc,across⟩ := List.pairwise_append.mp order
        have full := next b bs rfl
        have side := cap b (List.mem_append.mpr (.inr List.mem_cons_self))
        have lower : (W-D)*(b.2+g) ≤ cost g row :=
          Nat.le_trans (Nat.mul_le_mul_right _ (show W-D ≤ width g row by omega))
            (min_cost (fun x hx => Nat.add_le_add_right (across x hx b List.mem_cons_self) _))
        rw [cost_append] at budget
        obtain ⟨top,room⟩ := remaining widthOK heightOK budget lower
        have shorter : (b::bs).length < n := by
          rw [List.length_append] at len
          have := List.length_pos_iff.mpr rowNE
          omega
        apply ih _ shorter top desc
          (fun x hx => size _ (List.mem_append.mpr (.inr hx)))
          (fun x hx => cap _ (List.mem_append.mpr (.inr hx))) _ room rfl
        intro x hx
        rcases List.mem_cons.mp hx with rfl|hx
        · exact Nat.le_refl _
        · exact Nat.add_le_add_right ((List.pairwise_cons.mp desc).1 x hx) _
    have p := vertical W h (H-h)
    rw [Nat.add_sub_of_le (show h ≤ H by omega)] at p
    exact ⟨r++u,gr.append gu,p.trans ((cut.append more).trans (Transfer.swap_middle _ _ _ _))⟩

#print axioms fill
end PSR.Shelves
