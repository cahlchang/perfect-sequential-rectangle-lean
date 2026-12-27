import ForwardShift

namespace PSR.Rim
open Transfer ScaleNetwork ScaleIterated

theorem without_repetitions {X : Type} (xs : List X) : ∃ ys : List X,
    ys.Nodup ∧ ∀ x, x ∈ ys ↔ x ∈ xs := by
  classical
  induction xs with
  | nil => exact ⟨[],.nil,fun _ => Iff.rfl⟩
  | cons x xs ih =>
    obtain ⟨ys,nd,mem⟩ := ih
    by_cases h : x ∈ ys
    · refine ⟨ys,nd,?_⟩
      intro y
      rw [List.mem_cons,← mem]
      exact ⟨Or.inr,fun t => t.elim (fun eq => eq.symm ▸ h) id⟩
    · exact ⟨x::ys,List.nodup_cons.mpr ⟨h,nd⟩,fun _ => by rw [List.mem_cons,List.mem_cons,mem]⟩

variable {X Y : Type}
def calls (es : List Y) (g f : Y → Key) : List Key :=
  es.flatMap (fun e => [g e, f e])

theorem call_count (es : List Y) (g f : Y → Key) (k : Key) :
    (calls es g f).count k = (es.map g).count k + (es.map f).count k := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    change ([g e, f e] ++ calls es g f).count k = _
    simp only [List.count_append,ih,List.map_cons,List.count_cons,List.count_nil]
    omega

theorem call_sub {es : List Y} {g f : Y → Key} {ks : List Key}
    (ok : ∀ e ∈ es, g e ∈ ks ∧ f e ∈ ks) : calls es g f ⊆ ks := by
  intro k h
  obtain ⟨e,he,mem⟩ := List.mem_flatMap.mp h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl
  · exact (ok e he).1
  · exact (ok e he).2

theorem contact {graph : Graph X Y} {es : List Y} (nd : es.Nodup)
    (label : X → Key) (k : Key) (xs : List X)
    (same : ∀ x, x ∈ xs ↔ label x=k) (edge : Y → X)
    (member : ∀ e, e ∈ graph.incident (edge e)) :
    (es.map (fun y => label (edge y))).count k ≤ (xs.flatMap graph.incident).length := by
  rw [List.count_eq_length_filter,List.filter_map,List.length_map]
  apply List.Nodup.length_le_of_subset (List.filter_sublist.nodup nd)
  intro e he
  have t : label (edge e) = k := eq_of_beq (List.mem_filter.mp he).2
  exact List.mem_flatMap.mpr ⟨edge e,(same _).mpr t,member e⟩

abbrev net (m : Demand) := finalGraph m.d 31 m.l
abbrev Edges (m : Demand) := List (TopEdge m.d m.l)
def srcKey (m : Demand) (e : TopEdge m.d m.l) := m.label ((net m).src e)
def dstKey (m : Demand) (e : TopEdge m.d m.l) := m.label ((net m).dst e)
def raised (ts : List Nat) := calls (keys lows ts) id up
def ends (m : Demand) (es : Edges m) := calls es (srcKey m) (dstKey m)

theorem raised_count {ts : List Nat} (nd : ts.Nodup) (k : Key) :
    (raised ts).count k ≤ 2 := by
  have d : (keys lows ts).Nodup := unique_keys (show lows.Nodup from Example.range_unique ..) nd
  have u : ∀ ys : List Key, ys.Nodup → (ys.map up).Nodup := by
    intro ys h
    induction ys with
    | nil => exact .nil
    | cons a ys ih =>
      obtain ⟨ne,r⟩ := List.nodup_cons.mp h
      refine List.nodup_cons.mpr ⟨?_,ih r⟩
      intro m
      obtain ⟨b,hb,e⟩ := List.mem_map.mp m
      have eq : b=a := by
        cases b;cases a;simp [up] at e;exact Prod.ext e.1 e.2
      exact ne (eq ▸ hb)
  rw [raised,call_count,List.map_id,d.count,(u _ d).count]
  split <;> split <;> decide

variable {ts act : List Nat} {a : Account} {m : Demand}
theorem list_edges (v : Venue ts act a m) : ∃ es : Edges m, es.Nodup ∧ ∀ e, e ∈ es := by
  obtain ⟨es,nd,mem⟩ := without_repetitions (v.all.flatMap (net m).incident)
  refine ⟨es,nd,?_⟩
  intro e
  exact (mem e).mpr (List.mem_flatMap.mpr ⟨(net m).src e,v.full _,
    ((net m).incident_iff _ e).mpr (.inl rfl)⟩)

theorem ends_count (v : Venue ts act a m) {es : Edges m} (nd : es.Nodup) (k : Key) :
    (ends m es).count k ≤ E 213 := by
  have b := merged_degree (net m) (v.grouped k) (degree m) (v.size k)
  have l := contact (graph:=net m) nd m.label k (v.grouped k) (v.same k) (net m).src
    (fun e => ((net m).incident_iff _ e).mpr (.inl rfl))
  have r := contact (graph:=net m) nd m.label k (v.grouped k) (v.same k) (net m).dst
    (fun e => ((net m).incident_iff _ e).mpr (.inr rfl))
  rw [ends,call_count]
  rw [← e_eq 212] at b
  exact eplus (Nat.le_trans l b) (Nat.le_trans r b)

theorem total_count (v : Venue ts act a m) (n : ts.Nodup) {es : Edges m}
    (nd : es.Nodup) (k : Key) : (raised ts++ends m es).count k ≤ E 214 := by
  have h : 2 ≤ E 213 := Nat.le_trans (show 2 ≤ E 1 by rw [e_eq];decide) (ele (by decide))
  rw [List.count_append]
  exact eplus (Nat.le_trans (raised_count n k) h) (ends_count v nd k)

#print axioms list_edges
#print axioms total_count
end PSR.Rim
