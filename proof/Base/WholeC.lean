import AllOrdinary
import EndC00
import EndC10
import EndC20
import EndC30
import EndC40
import EndC50
import EndC60
import EndC70
import EndC80

namespace PSR.Fixed.Data
open Routes
set_option maxRecDepth 16000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 200000

def terminalC : Batch 90 baseC :=
  ((((((((endC00.join endC10).join endC20).join endC30).join endC40).join endC50).join endC60).join endC70).join endC80)

def amountC := total rows Round.c terminalC.ps baseC
theorem tablesC : ∃ U, Tables 30 1 amountC (pools rows) U :=
  allLevels row_count complete fitC terminalC complete.third (by decide +kernel)

theorem amountC_bound : 0 < amountC ∧ amountC ≤ 2^54100 := by decide +kernel

#print axioms tablesC
#print axioms amountC_bound
end PSR.Fixed.Data
