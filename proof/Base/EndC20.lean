import Blocks

namespace PSR.Fixed.Data
set_option maxRecDepth 12288
set_option maxHeartbeats 8000000

def endC20part0 : Batch 1 baseC :=
  batchOf 2 [
  (636731,242211,640229791671609963694108025629500644581470859086004288)] rfl (by decide +kernel)
def endC20part1 : Batch 1 baseC :=
  batchOf 2 [
  (636739,268448,40974706663261600845700226906221828786343315689602814016)] rfl (by decide +kernel)
def endC20part2 : Batch 1 baseC :=
  batchOf 2 [
  (636763,186165,40974706670403797858778307136390363193468789147090060352)] rfl (by decide +kernel)
def endC20part3 : Batch 1 baseC :=
  batchOf 2 [
  (636809,197007,2622381226905069076643167349141756626595154737903237104704)] rfl (by decide +kernel)
def endC20part4 : Batch 1 baseC :=
  batchOf 2 [
  (636817,168442,40974706662523672294679755158830437038020095680375424064)] rfl (by decide +kernel)
def endC20part5 : Batch 1 baseC :=
  batchOf 2 [
  (636851,276312,40974706670391607583351819411384488148262809358672400448)] rfl (by decide +kernel)
def endC20part6 : Batch 1 baseC :=
  batchOf 2 [
  (636863,269901,640229791601168304263729105820952343102080917537034304)] rfl (by decide +kernel)
def endC20part7 : Batch 1 baseC :=
  batchOf 2 [
  (636877,144470,40974706662853872289667985010911530594738811631520986176)] rfl (by decide +kernel)
def endC20part8 : Batch 1 baseC :=
  batchOf 2 [
  (636967,263769,40974706670393048874857693894493981439099809987406598208)] rfl (by decide +kernel)
def endC20part9 : Batch 1 baseC :=
  batchOf 2 [
  (636983,287344,40974706670403795040811523195315132077914229587422548032)] rfl (by decide +kernel)
def endC20 : Batch 10 baseC := (((((((((endC20part0.join endC20part1).join endC20part2).join endC20part3).join endC20part4).join endC20part5).join endC20part6).join endC20part7).join endC20part8).join endC20part9)
#print axioms endC20
end PSR.Fixed.Data
