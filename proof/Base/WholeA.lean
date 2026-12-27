import AllOrdinary
import EndA00
import EndA10
import EndA20
import EndA30
import EndA40
import EndA50
import EndA60
import EndA70
import EndA80

namespace PSR.Fixed.Data
open Routes
set_option maxRecDepth 16000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 200000

def terminalA : Batch 90 baseA :=
  ((((((((endA00.join endA10).join endA20).join endA30).join endA40).join endA50).join endA60).join endA70).join endA80)

def amountA := total rows Round.a terminalA.ps baseA
theorem tablesA : ∃ U, Tables 30 1 amountA (pools rows) U :=
  allLevels row_count complete fitA terminalA complete.first (by decide +kernel)

theorem amountA_bound : 0 < amountA ∧ amountA ≤ 2^54100 := by decide +kernel

#print axioms tablesA
#print axioms amountA_bound
end PSR.Fixed.Data
