import AllOrdinary
import EndB00
import EndB10
import EndB20
import EndB30
import EndB40
import EndB50
import EndB60
import EndB70
import EndB80

namespace PSR.Fixed.Data
open Routes
set_option maxRecDepth 16000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 200000

def terminalB : Batch 90 baseB :=
  ((((((((endB00.join endB10).join endB20).join endB30).join endB40).join endB50).join endB60).join endB70).join endB80)

def amountB := total rows Round.b terminalB.ps baseB
theorem tablesB : ∃ U, Tables 30 1 amountB (pools rows) U :=
  allLevels row_count complete fitB terminalB complete.second (by decide +kernel)

theorem amountB_bound : 0 < amountB ∧ amountB ≤ 2^54100 := by decide +kernel

#print axioms tablesB
#print axioms amountB_bound
end PSR.Fixed.Data
