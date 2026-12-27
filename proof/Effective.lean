import RealRectangle

/- This extension uses the same stock and every previously verified demand.
There is no recutting and no transfer of any cell on an order of net zero. -/
namespace PSR.Placed
open ScaleGrid ScaleStock Transfer Rim Example CellTransfer

private theorem keep_large {t m a : Nat} {xs : List Dim}
    (small : m ≤ a) (ok : All t (5*a) xs) : All t m xs := by
  intro r hr
  obtain ⟨l,x,s,y⟩ := ok _ hr
  exact ⟨l,by omega,s,by omega⟩

/-- Use the very same two lists, preserving order and coordinates. -/
def Receipt.idle (q : Receipt) (zero : q.request.z = 0) : Receipt where
  request := q.request
  west := q.west
  east := q.east
  first := q.west
  second := q.east
  valid := q.valid
  sourceL := q.sourceL
  sourceR := q.sourceR
  localCut := .order (.refl _)
  useL := by
    rw [q.sourceL]
    exact keep_large (Nat.le_max_left _ _) q.valid.l
  useR := by
    rw [q.sourceR]
    exact keep_large (Nat.le_max_right _ _) q.valid.r
  sub := by rw [zero,Int.sub_zero]
  add := by rw [zero,Int.add_zero]

def Receipt.trim (q : Receipt) : Receipt :=
  if h : q.request.z = 0 then q.idle h else q

theorem Receipt.trim_request (q : Receipt) : q.trim.request = q.request := by
  unfold trim
  split <;> rfl

theorem Receipt.trim_source (q : Receipt) : q.trim.before = q.before := by
  unfold trim
  split <;> rfl

def Sent (q : Receipt) (x y : Int) := hits q.west x y * hits q.second x y
def Back (q : Receipt) (x y : Int) := hits q.east x y * hits q.first x y

def Changes (q : Receipt) :=
  ∃ x y : Int, 0 ≤ x ∧ x < (w : Int) ∧ 0 ≤ y ∧ y < (h : Int) ∧
    (Sent q x y = 1 ∨ Back q x y = 1)

def Effective (q : Receipt) : Prop :=
  (q.request.z = 0 → q.first = q.west ∧ q.second = q.east ∧
    ∀ x y, Sent q x y = 0 ∧ Back q x y = 0) ∧
  (Changes q ↔ q.request.z ≠ 0) ∧
  (0 < q.request.z → ∃ x y : Int, Sent q x y = 1) ∧
  (q.request.z < 0 → ∃ x y : Int, Back q x y = 1)

private theorem some_hit {a b : List Rect}
    (positive : 0 < traffic w h a b)
    (binary : ∀ x y, hits a x y * hits b x y = 0 ∨ hits a x y * hits b x y = 1) :
    ∃ x y, hits a x y * hits b x y = 1 := by
  apply Classical.byContradiction
  intro none
  have vanish : (fun x y => hits a x y * hits b x y) = fun _ _ => 0 := by
    funext x y
    exact (binary x y).resolve_right (fun u => none ⟨x,y,u⟩)
  have zeros (n : Nat) : prefixSum (fun _ => 0) 0 n = 0 := by
    induction n with
    | zero => rfl
    | succ n ih => rw [prefixSum,ih,Int.add_zero]
  rw [traffic,vanish] at positive
  simp only [boxSum,zeros] at positive
  exact Int.lt_irrefl _ positive

private theorem one_order {q : Receipt} {qs : List Receipt} (mem : q ∈ qs) (x y : Int) :
    Sent q x y + Back q x y ≤ movements x y qs := by
  have low (b : Receipt) : 0 ≤ Sent b x y + Back b x y :=
    Int.add_nonneg (Int.mul_nonneg (nonneg ..) (nonneg ..))
      (Int.mul_nonneg (nonneg ..) (nonneg ..))
  have weak (rs : List Receipt) : 0 ≤ movements x y rs := by
    induction rs with
    | nil => exact Int.le_refl _
    | cons b bs ih => exact Int.add_nonneg (low b) ih
  induction qs with
  | nil => simp at mem
  | cons a as' ih =>
    rw [movements]
    rcases List.mem_cons.mp mem with e|t
    · subst a
      exact Int.le_add_of_nonneg_right (weak _)
    exact Int.le_trans (ih t) (Int.le_add_of_nonneg_left (low a))

variable {js : LabelList} {p : Plan js}

namespace WorkSite
variable (v : WorkSite p)

def trim : WorkSite p :=
  { v with
    qs := v.qs.map Receipt.trim
    assigned := by simpa only [List.flatMap_map,Function.comp_def,Receipt.trim_source] using v.assigned
    bills := by simpa only [List.map_map,Function.comp_def,Receipt.trim_request] using v.bills }

theorem trim_keeps {q : Receipt} (mem : q ∈ v.trim.qs) (z : q.request.z = 0) :
    q.first = q.west ∧ q.second = q.east := by
  obtain ⟨r,_,rfl⟩ := List.mem_map.mp mem
  rw [Receipt.trim_request] at z
  rw [Receipt.trim,dite_eq_left z]
  exact ⟨rfl,rfl⟩

theorem effective (q : Receipt) (mem : q ∈ v.trim.qs) : Effective q := by
  have eq := (v.trim.measured q mem).1
  have bits := (v.trim.measured q mem).2
  have same (z : q.request.z = 0) : q.first = q.west ∧ q.second = q.east ∧
      ∀ x y, Sent q x y = 0 ∧ Back q x y = 0 := by
    obtain ⟨a,b⟩ := v.trim_keeps mem z
    refine ⟨a,b,?_⟩
    intro x y
    rw [Sent,Back,a,b]
    have cap := v.trim.cap q mem x y
    rw [Receipt.before,total_append] at cap
    have l := nonneg q.west x y
    have r := nonneg q.east x y
    rcases (show hits q.west x y = 0 ∨ hits q.east x y = 0 by omega) with h|h <;>
      rw [h,Int.zero_mul,Int.mul_zero] <;> exact ⟨rfl,rfl⟩
  have forward (z : 0 < q.request.z) : ∃ x y, Sent q x y = 1 := by
    have b := traffic_nonneg w h q.east q.first
    exact some_hit (a:=q.west) (b:=q.second) (by omega) (fun x y => (bits x y).1)
  have reverse (z : q.request.z < 0) : ∃ x y, Back q x y = 1 := by
    have f := traffic_nonneg w h q.west q.second
    exact some_hit (a:=q.east) (b:=q.first) (by omega) (fun x y => (bits x y).2.1)
  have occurs (x y : Int) (hit : Sent q x y = 1 ∨ Back q x y = 1) : Changes q := by
    have used := Int.le_trans (one_order mem x y) (v.trim.once x y).2
    have a : 0 ≤ Sent q x y := Int.mul_nonneg (nonneg ..) (nonneg ..)
    have b : 0 ≤ Back q x y := Int.mul_nonneg (nonneg ..) (nonneg ..)
    have one := cell_le_one (frame w h) x y
    have inside := cell_eq_one.mp (show cellAt (frame w h) x y = 1 by omega)
    exact ⟨x,y,inside.1,inside.2.1,inside.2.2.1,inside.2.2.2,hit⟩
  refine ⟨same,⟨?_,?_⟩,forward,reverse⟩
  · rintro ⟨x,y,_,_,_,_,hm⟩ z
    obtain ⟨a,b⟩ := (same z).2.2 x y
    omega
  · intro ne
    rcases (show 0 < q.request.z ∨ q.request.z < 0 by omega) with pos|neg
    · obtain ⟨x,y,hl⟩ := forward pos
      exact occurs x y (.inl hl)
    · obtain ⟨x,y,hr⟩ := reverse neg
      exact occurs x y (.inr hr)

#print axioms effective
end WorkSite
end PSR.Placed

namespace PSR.Placed
open ScaleGrid Transfer ScaleStock Rim Example

/-- A certificate in which a request is active exactly when a unit cell
changes sides. Equal-area accounting entries keep their two lists intact. -/
def EffectiveTrace (pos : Nat → Int × Int) : Prop :=
  ∃ (S : StockList) (js : LabelList) (p : Plan js) (v : WorkSite p),
    Ready stages S ∧ CutLabels stages S js ∧
    (∀ q ∈ v.qs, Measured q ∧ Effective q) ∧
    (∀ x y : Int, 0 ≤ movements x y v.qs ∧ movements x y v.qs ≤ cellAt (frame w h) x y) ∧
    (∃ q ∈ v.qs, Moved q ∧ Passed q) ∧
    ProperCover w h (v.boards ++ v.gaps) ∧
    ProperCover w h (v.loose ++ (v.stock ++ v.gaps)) ∧
    ProperCover w h v.start ∧
    (∀ mask, ProperCover w h (v.state mask) ∧ Positive (v.state mask) ∧
      ∀ r ∈ v.state mask, inside r (frame w h)) ∧
    ProperCover w h (v.loose ++ v.result) ∧
    ∃ made : List Rect, OnSite v.result made ∧
      (made.map extent).Perm ((saved p.ts (stages.flatMap js)).map sq) ∧
      (v.loose ++ made).Perm (tiles n pos) ∧
      OnSite [frame w h] (tiles n pos)

theorem with_effective_transfers :
    ∃ pos, EffectiveTrace pos ∧ exact (frame w h) (tiles n pos) := by
  obtain ⟨S,stock⟩ := stock_exists
  obtain ⟨js,labels,small,bounded⟩ := Fixed.interior S stock
  have ex : Examples js := ⟨labels.once,labels.positive,small,bounded,sums_match stock labels⟩
  obtain ⟨p,original,q,hq,paid⟩ := moving_shelf ex
  let v := original.trim
  have used : q ∈ v.qs := by
    have z : q.request.z ≠ 0 := Int.ne_of_gt paid.2.2.1
    have ok : q.trim = q := dite_eq_right z
    exact List.mem_map.mpr ⟨q,hq,ok⟩
  obtain ⟨made,trace,dims,pos,all⟩ := complete_here v stock labels
  have before := v.shelf.follow (v.opened.join (.order (.refl _)))
  rw [List.append_assoc] at before
  have chain : OnSite [frame w h] (tiles n pos) :=
    ((v.occupied.follow v.exchanged).follow
      ((OnSite.order (.refl _)).join trace)).follow (.order all)
  exact ⟨pos,⟨S,js,p,v,stock,labels,
    fun r hr => ⟨v.measured r hr,original.effective r hr⟩,v.once,
    ⟨q,used,paid,v.passes q used paid⟩,
    WorkSite.frame_cover v.shelf,
    WorkSite.frame_cover before,v.start_ok,v.throughout,v.finish_ok,
    made,trace,dims,all,chain⟩,(WorkSite.frame_cover chain).1⟩

#print axioms with_effective_transfers
end PSR.Placed

namespace PSR
open Example ScaleGrid RealCut
set_option exponentiation.threshold 2000000

private theorem twice_the_height (j : Nat) :
    2 * height (2^(j+1)) = 2^(j+1) * (2*count (2^(j+1)) + 1) := by
  unfold height
  apply Nat.mul_div_cancel'
  have e : 2 ∣ 2^(j+1) := by
    rw [Nat.pow_succ]
    exact Nat.dvd_mul_left _ _
  exact Nat.dvd_trans e (Nat.dvd_mul_right _ _)

/-- A self-contained statement using real points represented by Dedekind
cuts. Every endpoint is constructed by embedding an integer into this line. -/
theorem rectangle_with_effective_transfers :
    ∃ m n W H : Nat,
      m = 2^1000000 ∧ n = 3*m*m ∧ W = m*(n+1) ∧ 2*H = m*(2*n+1) ∧
      2 ≤ n ∧ 0 < H ∧ H < W ∧ 6*(W*H) = n*(n+1)*(2*n+1) ∧
    ∃ x y : Nat → Int,
      Placed.EffectiveTrace (fun k => (x k,y k)) ∧
      (∀ k, 1 ≤ k ∧ k ≤ n →
        0 ≤ x k ∧ x k + (k:Int) ≤ W ∧ 0 ≤ y k ∧ y k + (k:Int) ≤ H) ∧
      (∀ i j, (1 ≤ i ∧ i ≤ n) → (1 ≤ j ∧ j ≤ n) → i ≠ j →
        x i + (i:Int) ≤ x j ∨ x j + (j:Int) ≤ x i ∨
        y i + (i:Int) ≤ y j ∨ y j + (j:Int) ≤ y i) ∧
      ∀ u v : RealCut,
        ((endpoint 0 ≤ u ∧ u ≤ endpoint W ∧ endpoint 0 ≤ v ∧ v ≤ endpoint H) ↔
          ∃ k, (1 ≤ k ∧ k ≤ n) ∧
            endpoint (x k) ≤ u ∧ u ≤ endpoint (x k + k) ∧
            endpoint (y k) ≤ v ∧ v ≤ endpoint (y k + k)) ∧
        (∀ i j, (1 ≤ i ∧ i ≤ n) → (1 ≤ j ∧ j ≤ n) → i ≠ j →
          ¬ ((endpoint (x i) < u ∧ u < endpoint (x i + i) ∧
              endpoint (y i) < v ∧ v < endpoint (y i + i)) ∧
             (endpoint (x j) < u ∧ u < endpoint (x j + j) ∧
              endpoint (y j) < v ∧ v < endpoint (y j + j)))) := by
  obtain ⟨p,trace,cov⟩ := Placed.with_effective_transfers
  obtain ⟨many,hp,nonsquare⟩ := nondegenerate
  have inside := fits_of_exact cov
  have area := frame_area
  refine ⟨multiplier,n,w,h,rfl,rfl,rfl,twice_the_height 999999,many,hp,nonsquare,
    (congrArg (fun a => 6*a) area).trans (six_mul_squareSum _),
    fun i => (p i).1,fun i => (p i).2,trace,inside.1,inside.2,?_⟩
  intro u v
  exact ⟨axis.closed_union (Nat.lt_trans hp nonsquare) hp cov u v,
    fun i j hi hj ne => axis.disjoint (inside.2 i j hi hj ne) u v⟩

#print axioms rectangle_with_effective_transfers
#check rectangle_with_effective_transfers
end PSR
