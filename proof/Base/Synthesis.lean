import Nine
import Conclusion

namespace PSR.Example

/-- What remains to specialize the construction. The hypotheses give
integer cut data and capacity bounds. The conclusion uses a single placement
on every ordered coordinate line, including closed outer edges and corners. -/
theorem rectangle_of_data (grids : Nine.GridData) (plans : GlobalData) :
    FullRectangle n w h :=
  conditional_rectangle (Nine.local_data grids) plans

theorem closed_iff_packed :
    FullRectangle n w h ↔ ∃ p : Nat → Int × Int, Fits n w h p :=
  closed_equivalence.trans packing_equivalence

#print axioms rectangle_of_data
#print axioms closed_iff_packed
#check rectangle_of_data
#check closed_iff_packed
end PSR.Example
