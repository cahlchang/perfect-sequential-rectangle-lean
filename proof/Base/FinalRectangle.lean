import VerifiedTables
import ShelfTransfer

namespace PSR

/-- The concrete example. The same placement works on every ordered axis
containing the ordered integers. There are no proof obligations as inputs. -/
theorem perfect_sequential_rectangle :
    FullRectangle Example.n Example.w Example.h :=
  Fixed.assemble Rim.allShelves

#print axioms Fixed.interior
#print axioms Rim.exterior
#print axioms perfect_sequential_rectangle
#check perfect_sequential_rectangle
end PSR
