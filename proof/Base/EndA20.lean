import Blocks

namespace PSR.Fixed.Data
set_option maxRecDepth 12288
set_option maxHeartbeats 8000000

def endA20part0 : Batch 1 baseA :=
  batchOf 0 [
  (632483,143134,40974701662592967636928600070780766712955861680559240256)] rfl (by decide +kernel)
def endA20part1 : Batch 1 baseA :=
  batchOf 0 [
  (632503,174854,640229713529238685358658952628501832215902384258286656)] rfl (by decide +kernel)
def endA20part2 : Batch 1 baseA :=
  batchOf 0 [
  (632557,260969,640229713465291959534726593491013704912881010279190592)] rfl (by decide +kernel)
def endA20part3 : Batch 1 baseA :=
  batchOf 0 [
  (632591,231310,640229713529048031620292290148789913187745708080398400)] rfl (by decide +kernel)
def endA20part4 : Batch 1 baseA :=
  batchOf 0 [
  (632677,137779,40974701665859722304144920865840740440389339794005570624)] rfl (by decide +kernel)
def endA20part5 : Batch 1 baseA :=
  batchOf 0 [
  (632699,192937,640229713529139139661156045920666041077549675636622400)] rfl (by decide +kernel)
def endA20part6 : Batch 1 baseA :=
  batchOf 0 [
  (632717,262169,640229713583057668584329435740313580031167425354666048)] rfl (by decide +kernel)
def endA20part7 : Batch 1 baseA :=
  batchOf 0 [
  (632743,223709,167832378037517878607256264109565827959325995501415731593280)] rfl (by decide +kernel)
def endA20part8 : Batch 1 baseA :=
  batchOf 0 [
  (632747,137129,2622380906624528175220722432022114585873557128533514400832)] rfl (by decide +kernel)
def endA20part9 : Batch 1 baseA :=
  batchOf 0 [
  (632839,132261,2622380906335816405837655790375024947791734044583390098496)] rfl (by decide +kernel)
def endA20 : Batch 10 baseA := (((((((((endA20part0.join endA20part1).join endA20part2).join endA20part3).join endA20part4).join endA20part5).join endA20part6).join endA20part7).join endA20part8).join endA20part9)
#print axioms endA20
end PSR.Fixed.Data
