import Blocks

namespace PSR.Fixed.Data
set_option maxRecDepth 12288
set_option maxHeartbeats 8000000

def endA40part0 : Batch 1 baseA :=
  batchOf 0 [
  (633067,192025,640229713459368506964478212072392558628183966889837632)] rfl (by decide +kernel)
def endA40part1 : Batch 1 baseA :=
  batchOf 0 [
  (633079,169973,640229713459548856613382590973626448327516723610158144)] rfl (by decide +kernel)
def endA40part2 : Batch 1 baseA :=
  batchOf 0 [
  (633151,149571,2622380906329674542243094131069100338931459772823386731584)] rfl (by decide +kernel)
def endA40part3 : Batch 1 baseA :=
  batchOf 0 [
  (633161,166183,2622380906335815609271574559046300072880603519759811871808)] rfl (by decide +kernel)
def endA40part4 : Batch 1 baseA :=
  batchOf 0 [
  (633197,149884,167832378037522975578228486956942575391236528096936410231872)] rfl (by decide +kernel)
def endA40part5 : Batch 1 baseA :=
  batchOf 0 [
  (633221,241667,640229713465571926164044548561685387613398621440966720)] rfl (by decide +kernel)
def endA40part6 : Batch 1 baseA :=
  batchOf 0 [
  (633257,239841,40974701662185710405441042110227565582264707506707103808)] rfl (by decide +kernel)
def endA40part7 : Batch 1 baseA :=
  batchOf 0 [
  (633263,228188,2622380906624529423570875876500236874399828194771664928832)] rfl (by decide +kernel)
def endA40part8 : Batch 1 baseA :=
  batchOf 0 [
  (633271,262954,40974701669321532180751085705736207464268626270129229888)] rfl (by decide +kernel)
def endA40part9 : Batch 1 baseA :=
  batchOf 0 [
  (633317,166991,2622380906330719403166503381399376442222361355241230959680)] rfl (by decide +kernel)
def endA40 : Batch 10 baseA := (((((((((endA40part0.join endA40part1).join endA40part2).join endA40part3).join endA40part4).join endA40part5).join endA40part6).join endA40part7).join endA40part8).join endA40part9)
#print axioms endA40
end PSR.Fixed.Data
