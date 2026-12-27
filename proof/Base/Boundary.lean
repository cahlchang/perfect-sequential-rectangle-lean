import Target

namespace PSR
open ScaleGrid

/-- Any ordered coordinate line into which the integers embed. Neither
completeness nor a decision procedure for comparisons on the line is needed. -/
structure Axis (X : Type) [LE X] where
  ofInt : Int → X
  compare : ∀ x y : X, x ≤ y ∨ y ≤ x
  chain : ∀ {x y z : X}, x ≤ y → y ≤ z → x ≤ z
  embed : ∀ {i j : Int}, ofInt i ≤ ofInt j ↔ i ≤ j

def integerAxis : Axis Int := ⟨id, Int.le_total, Int.le_trans, Iff.rfl⟩

namespace Axis
variable {X : Type} [LE X] (a : Axis X)

def closed (b : Rect) (x y : X) : Prop :=
  a.ofInt b.left ≤ x ∧ x ≤ a.ofInt b.right ∧ a.ofInt b.bottom ≤ y ∧ y ≤ a.ofInt b.top

def interior (b : Rect) (x y : X) : Prop :=
  ¬x ≤ a.ofInt b.left ∧ ¬a.ofInt b.right ≤ x ∧ ¬y ≤ a.ofInt b.bottom ∧ ¬a.ofInt b.top ≤ y

theorem closed_mono {r b : Rect} (fit : inside r b) {x y : X}
    (p : a.closed r x y) : a.closed b x y :=
  ⟨a.chain (a.embed.mpr fit.1) p.1, a.chain p.2.1 (a.embed.mpr fit.2.1),
    a.chain (a.embed.mpr fit.2.2.1) p.2.2.1, a.chain p.2.2.2 (a.embed.mpr fit.2.2.2)⟩

theorem disjoint {r b : Rect} (sep : apart r b) (x y : X) :
    ¬ (a.interior r x y ∧ a.interior b x y) := by
  rintro ⟨⟨l,r',d,u⟩,⟨l',r'',d',u'⟩⟩
  rcases sep with h|h|h|h
  · exact r' (a.chain (a.embed.mpr h) ((a.compare _ _).resolve_left l'))
  · exact r'' (a.chain (a.embed.mpr h) ((a.compare _ _).resolve_left l))
  · exact u (a.chain (a.embed.mpr h) ((a.compare _ _).resolve_left d'))
  · exact u' (a.chain (a.embed.mpr h) ((a.compare _ _).resolve_left d))

/-- In particular a point at the far endpoint belongs to the last closed cell. -/
theorem closed_cell (n : Nat) (hn : 0 < n) (x : X) (low : a.ofInt 0 ≤ x)
    (high : x ≤ a.ofInt n) :
    ∃ i : Int, 0 ≤ i ∧ i < n ∧ a.ofInt i ≤ x ∧ x ≤ a.ofInt (i+1) := by
  induction n with
  | zero => omega
  | succ n ih =>
    rcases a.compare (a.ofInt n) x with h|h
    · exact ⟨n,by omega,by omega,h,by simpa using high⟩
    · by_cases small : n=0
      · exact ⟨0,by omega,by omega,low,by simpa [small] using high⟩
      · obtain ⟨i,lo,hi,u,v⟩ := ih (by omega) h
        exact ⟨i,lo,by omega,u,v⟩

theorem find_tile {x y : Int} {rs : List Rect}
    (count : sumAt (fun b => cellAt b x y) rs ≠ 0) : ∃ r ∈ rs, cellAt r x y = 1 := by
  induction rs with
  | nil => exact (count rfl).elim
  | cons b rs ih =>
    by_cases h : cellAt b x y = 1
    · exact ⟨b,List.mem_cons_self,h⟩
    · have h0 : cellAt b x y = 0 := by unfold cellAt at *; split <;> simp_all
      obtain ⟨r,mem,hit⟩ := ih (by simpa only [sumAt,h0,Int.zero_add] using count)
      exact ⟨r,List.mem_cons_of_mem _ mem,hit⟩

theorem closed_union {w h n : Nat} {p : Nat → Int × Int} (wp : 0 < w) (hp : 0 < h)
    (cov : exact (frame w h) (tiles n p)) (x y : X) :
    a.closed (frame w h) x y ↔ ∃ k, (1 ≤ k ∧ k ≤ n) ∧ a.closed (square (p k) k) x y := by
  constructor
  · intro z
    obtain ⟨i,il,ih,ix,xi⟩ := a.closed_cell w wp x z.1 z.2.1
    obtain ⟨j,jl,jh,jy,yj⟩ := a.closed_cell h hp y z.2.2.1 z.2.2.2
    have h1 : cellAt (frame w h) i j = 1 := cell_eq_one.mpr ⟨il,ih,jl,jh⟩
    obtain ⟨r,mem,hit⟩ := find_tile (x:=i) (y:=j) (rs:=tiles n p) (by rw [cov,h1];decide)
    obtain ⟨k,hk,rfl⟩ := List.mem_map.mp mem
    obtain ⟨l,r,b,t⟩ := cell_eq_one.mp hit
    exact ⟨k,mem_sizes.mp hk,a.chain (a.embed.mpr l) ix,a.chain xi (a.embed.mpr (by omega)),
      a.chain (a.embed.mpr b) jy,a.chain yj (a.embed.mpr (by omega))⟩
  · rintro ⟨k,hk,z⟩
    exact a.closed_mono ((fits_of_exact cov).1 k hk) z

end Axis

/-- A single placement with all five properties, valid on any such line. -/
def FullRectangle (n w h : Nat) : Prop :=
  2 ≤ n ∧ 0 < h ∧ h < w ∧ w*h = squareSum n ∧
  ∃ p : Nat → Int × Int, Fits n w h p ∧ exact (frame w h) (tiles n p) ∧
    ∀ (X : Type) [LE X] (a : Axis X) (x y : X),
      (a.closed (frame w h) x y ↔ ∃ k, (1 ≤ k ∧ k ≤ n) ∧ a.closed (square (p k) k) x y) ∧
      ∀ k j, (1 ≤ k ∧ k ≤ n) → (1 ≤ j ∧ j ≤ n) → k ≠ j →
        ¬ (a.interior (square (p k) k) x y ∧ a.interior (square (p j) j) x y)

namespace Example
theorem closed_equivalence : FullRectangle n w h ↔ MainClaim := by
  constructor
  · rintro ⟨_,_,_,_,p,f,c,_⟩
    exact ⟨p,f,c⟩
  · rintro ⟨p,f,c⟩
    obtain ⟨a,b,d⟩ := nondegenerate
    refine ⟨a,b,d,frame_area,p,f,c,?_⟩
    intro X _ line x y
    exact ⟨line.closed_union (Nat.lt_trans b d) b c x y,
      fun k j hk hj ne => line.disjoint (f.2 k j hk hj ne) x y⟩

end Example
#print axioms Axis.closed_union
#print axioms Axis.disjoint
#print axioms Example.closed_equivalence
end PSR
