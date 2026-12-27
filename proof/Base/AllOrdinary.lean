import Frames
import RegularA01
import RegularA06
import RegularA11
import RegularA16
import RegularA21
import RegularA26
import RegularB01
import RegularB06
import RegularB11
import RegularB16
import RegularB21
import RegularB26
import RegularC01
import RegularC06
import RegularC11
import RegularC16
import RegularC21
import RegularC26

namespace PSR.Fixed.Data

set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

def rows : List Round := [
  ⟨regularA01.ps, regularB01.ps, regularC01.ps⟩,
  ⟨regularA02.ps, regularB02.ps, regularC02.ps⟩,
  ⟨regularA03.ps, regularB03.ps, regularC03.ps⟩,
  ⟨regularA04.ps, regularB04.ps, regularC04.ps⟩,
  ⟨regularA05.ps, regularB05.ps, regularC05.ps⟩,
  ⟨regularA06.ps, regularB06.ps, regularC06.ps⟩,
  ⟨regularA07.ps, regularB07.ps, regularC07.ps⟩,
  ⟨regularA08.ps, regularB08.ps, regularC08.ps⟩,
  ⟨regularA09.ps, regularB09.ps, regularC09.ps⟩,
  ⟨regularA10.ps, regularB10.ps, regularC10.ps⟩,
  ⟨regularA11.ps, regularB11.ps, regularC11.ps⟩,
  ⟨regularA12.ps, regularB12.ps, regularC12.ps⟩,
  ⟨regularA13.ps, regularB13.ps, regularC13.ps⟩,
  ⟨regularA14.ps, regularB14.ps, regularC14.ps⟩,
  ⟨regularA15.ps, regularB15.ps, regularC15.ps⟩,
  ⟨regularA16.ps, regularB16.ps, regularC16.ps⟩,
  ⟨regularA17.ps, regularB17.ps, regularC17.ps⟩,
  ⟨regularA18.ps, regularB18.ps, regularC18.ps⟩,
  ⟨regularA19.ps, regularB19.ps, regularC19.ps⟩,
  ⟨regularA20.ps, regularB20.ps, regularC20.ps⟩,
  ⟨regularA21.ps, regularB21.ps, regularC21.ps⟩,
  ⟨regularA22.ps, regularB22.ps, regularC22.ps⟩,
  ⟨regularA23.ps, regularB23.ps, regularC23.ps⟩,
  ⟨regularA24.ps, regularB24.ps, regularC24.ps⟩,
  ⟨regularA25.ps, regularB25.ps, regularC25.ps⟩,
  ⟨regularA26.ps, regularB26.ps, regularC26.ps⟩,
  ⟨regularA27.ps, regularB27.ps, regularC27.ps⟩,
  ⟨regularA28.ps, regularB28.ps, regularC28.ps⟩,
  ⟨regularA29.ps, regularB29.ps, regularC29.ps⟩,
  ⟨regularA30.ps, regularB30.ps, regularC30.ps⟩]

theorem complete : Whole rows :=
  (prependFrame regularA01 regularB01 regularC01
  (prependFrame regularA02 regularB02 regularC02
  (prependFrame regularA03 regularB03 regularC03
  (prependFrame regularA04 regularB04 regularC04
  (prependFrame regularA05 regularB05 regularC05
  (prependFrame regularA06 regularB06 regularC06
  (prependFrame regularA07 regularB07 regularC07
  (prependFrame regularA08 regularB08 regularC08
  (prependFrame regularA09 regularB09 regularC09
  (prependFrame regularA10 regularB10 regularC10
  (prependFrame regularA11 regularB11 regularC11
  (prependFrame regularA12 regularB12 regularC12
  (prependFrame regularA13 regularB13 regularC13
  (prependFrame regularA14 regularB14 regularC14
  (prependFrame regularA15 regularB15 regularC15
  (prependFrame regularA16 regularB16 regularC16
  (prependFrame regularA17 regularB17 regularC17
  (prependFrame regularA18 regularB18 regularC18
  (prependFrame regularA19 regularB19 regularC19
  (prependFrame regularA20 regularB20 regularC20
  (prependFrame regularA21 regularB21 regularC21
  (prependFrame regularA22 regularB22 regularC22
  (prependFrame regularA23 regularB23 regularC23
  (prependFrame regularA24 regularB24 regularC24
  (prependFrame regularA25 regularB25 regularC25
  (prependFrame regularA26 regularB26 regularC26
  (prependFrame regularA27 regularB27 regularC27
  (prependFrame regularA28 regularB28 regularC28
  (prependFrame regularA29 regularB29 regularC29
  (prependFrame regularA30 regularB30 regularC30 finish
  (by decide))
  (by decide))
  (by decide))
  (by decide))
  (by decide))
  (by decide))
  (by decide))
  (by decide))
  (by decide))
  (by decide))
  (by decide))
  (by decide))
  (by decide))
  (by decide))
  (by decide))
  (by decide))
  (by decide))
  (by decide))
  (by decide))
  (by decide))
  (by decide))
  (by decide))
  (by decide))
  (by decide))
  (by decide))
  (by decide))
  (by decide))
  (by decide))
  (by decide))
  (by decide))

theorem row_count : rows.length = 30 := rfl
theorem symbols : Words.Marks (pools rows) := markOK complete

#print axioms complete
#print axioms symbols
end PSR.Fixed.Data
