import Blocks

namespace PSR.Fixed.Data
set_option maxRecDepth 12288
set_option maxHeartbeats 8000000

def endA70part0 : Batch 1 baseA :=
  batchOf 0 [
  (633803,259914,40974701665957436232902009472217453740555333626595905600)] rfl (by decide +kernel)
def endA70part1 : Batch 1 baseA :=
  batchOf 0 [
  (633833,149879,40974701661783869993538263888409139525845802048603567168)] rfl (by decide +kernel)
def endA70part2 : Batch 1 baseA :=
  batchOf 0 [
  (633877,276514,640229713529140585552806754772026658438020697132437568)] rfl (by decide +kernel)
def endA70part3 : Batch 1 baseA :=
  batchOf 0 [
  (633883,170892,640229713459449316425006795568660801182738877040034880)] rfl (by decide +kernel)
def endA70part4 : Batch 1 baseA :=
  batchOf 0 [
  (633923,177083,640229713583148779183158003996666396004699026162189376)] rfl (by decide +kernel)
def endA70part5 : Batch 1 baseA :=
  batchOf 0 [
  (633931,184310,40974701662593061459204204794365694227221600246146565184)] rfl (by decide +kernel)
def endA70part6 : Batch 1 baseA :=
  batchOf 0 [
  (633937,167341,640229713465280389556556221255700571041369307526464576)] rfl (by decide +kernel)
def endA70part7 : Batch 1 baseA :=
  batchOf 0 [
  (633943,280012,40974701665871264294085973856627606558377733250690912320)] rfl (by decide +kernel)
def endA70part8 : Batch 1 baseA :=
  batchOf 0 [
  (634003,170255,640229713465375944744297311271361678017949304900289600)] rfl (by decide +kernel)
def endA70part9 : Batch 1 baseA :=
  batchOf 0 [
  (634061,279556,640229713459449494167648751445885826906534382745489472)] rfl (by decide +kernel)
def endA70 : Batch 10 baseA := (((((((((endA70part0.join endA70part1).join endA70part2).join endA70part3).join endA70part4).join endA70part5).join endA70part6).join endA70part7).join endA70part8).join endA70part9)
#print axioms endA70
end PSR.Fixed.Data
