import Stack

namespace PSR.Fixed
open Routes

structure Frame (s x y z : Nat) (rs : List Round) : Prop where
  first : shape Round.a s rs
  second : shape Round.b s rs
  third : shape Round.c s rs
  checked : Regular (rs.flatMap Round.pool)
  left : Interval x 562651 (rs.flatMap Round.a)
  center : Interval y 597049 (rs.flatMap Round.b)
  right : Interval z 632081 (rs.flatMap Round.c)

theorem blank (x : Nat) : Interval x x [] := ⟨List.nodup_nil,by simp⟩

theorem finish : Frame 90 562651 597049 632081 [] :=
  ⟨rfl,rfl,rfl,(fun _ h => nomatch h),blank _,blank _,blank _⟩

theorem prependFrame {s x y z x' y' z' : Nat} {rs : List Round}
    (a : Row s x x') (b : Row s y y') (c : Row s z z')
    (f : Frame 90 x' y' z' rs)
    (step : x ≤ x' ∧ x' ≤ 562651 ∧ y ≤ y' ∧ y' ≤ 597049 ∧ z ≤ z' ∧ z' ≤ 632081) :
    Frame s x y z (⟨a.ps,b.ps,c.ps⟩::rs) := by
  obtain ⟨la,ha,lb,hb,lc,hc⟩ := step
  exact ⟨⟨a.count,f.first⟩,⟨b.count,f.second⟩,⟨c.count,f.third⟩,
    reg_join (one_round a b c) f.checked, a.sorted.join f.left la ha,
    b.sorted.join f.center lb hb, c.sorted.join f.right lc hc⟩

abbrev Whole (rs : List Round) := Frame 1 527753 562651 597049 rs

theorem ordered {rs : List Round} (f : Whole rs) : Interval 527753 632081 (raw rs) :=
  f.left.join (f.center.join f.right (by decide) (by decide)) (by decide) (by decide)

theorem markOK {rs : List Round} (f : Whole rs) : Words.Marks (pools rs) :=
  marks f.checked ((weave rs).symm.nodup (ordered f).nd)

theorem allLevels {rs : List Round} {pick : Round → List Nat} {d : Nat}
    (n : rs.length = 30) (f : Whole rs) (ok : Fits pick) (b : Batch 90 d)
    (sz : shape pick 1 rs) (h : asc 650000 632081 b.ps = true) :
    ∃ U, Tables 30 1 (total rs pick b.ps d) (pools rs) U := by
  have nd := ((weave rs).symm.append_right b.ps).nodup
      ((ordered f).join (asc_ok h) (by decide) (by decide)).nd
  obtain ⟨U,t,_⟩ := stack ok b.count b.tests (by decide : 1 ≤ 90) sz f.checked nd
  rw [n] at t
  exact ⟨U,t⟩

#print axioms prependFrame
#print axioms markOK
#print axioms allLevels
end PSR.Fixed
