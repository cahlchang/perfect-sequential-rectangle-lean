import Blocks

namespace PSR.Fixed.Data
set_option maxRecDepth 12288
set_option maxHeartbeats 8000000

def endA10part0 : Batch 1 baseA :=
  batchOf 0 [
  (632299,278678,2622380906837392621059035633152683083733064523285077758016)] rfl (by decide +kernel)
def endA10part1 : Batch 1 baseA :=
  batchOf 0 [
  (632321,282982,2622380906339078412671939617611069221105748705789424242752)] rfl (by decide +kernel)
def endA10part2 : Batch 1 baseA :=
  batchOf 0 [
  (632327,143429,2622380906615372577523528104939421069414051946615013651520)] rfl (by decide +kernel)
def endA10part3 : Batch 1 baseA :=
  batchOf 0 [
  (632347,193510,40974701665860519633394709481392675592988381089542734912)] rfl (by decide +kernel)
def endA10part4 : Batch 1 baseA :=
  batchOf 0 [
  (632363,134697,40974701665957336501459579411402293663140535479618778176)] rfl (by decide +kernel)
def endA10part5 : Batch 1 baseA :=
  batchOf 0 [
  (632381,187019,40974701665957280380908141817729672663316177848455169088)] rfl (by decide +kernel)
def endA10part6 : Batch 1 baseA :=
  batchOf 0 [
  (632393,165341,40974701661783962570114306754906357980216120427155817536)] rfl (by decide +kernel)
def endA10part7 : Batch 1 baseA :=
  batchOf 0 [
  (632447,133886,640229713529048028704850899716780819355745697195373632)] rfl (by decide +kernel)
def endA10part8 : Batch 1 baseA :=
  batchOf 0 [
  (632459,144176,40974701669327891371551730299424358206994024362380899392)] rfl (by decide +kernel)
def endA10part9 : Batch 1 baseA :=
  batchOf 0 [
  (632473,193785,40974701665859005276027876466459177672907718090323166272)] rfl (by decide +kernel)
def endA10 : Batch 10 baseA := (((((((((endA10part0.join endA10part1).join endA10part2).join endA10part3).join endA10part4).join endA10part5).join endA10part6).join endA10part7).join endA10part8).join endA10part9)
#print axioms endA10
end PSR.Fixed.Data
