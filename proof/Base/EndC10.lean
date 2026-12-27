import Blocks

namespace PSR.Fixed.Data
set_option maxRecDepth 12288
set_option maxHeartbeats 8000000

def endC10part0 : Batch 1 baseC :=
  batchOf 2 [
  (636421,143478,40974706667033251760610254355120360526452666215765914688)] rfl (by decide +kernel)
def endC10part1 : Batch 1 baseC :=
  batchOf 2 [
  (636469,229678,640229791601920137046201414522038337039630049261158464)] rfl (by decide +kernel)
def endC10part2 : Batch 1 baseC :=
  batchOf 2 [
  (636473,260925,640229791724959932238326970835542060367614852527820864)] rfl (by decide +kernel)
def endC10part3 : Batch 1 baseC :=
  batchOf 2 [
  (636499,134903,2622381226474808529100857563755402307847783451261161976896)] rfl (by decide +kernel)
def endC10part4 : Batch 1 baseC :=
  batchOf 2 [
  (636541,232461,40974706670397453366741491907398221503816684649943433280)] rfl (by decide +kernel)
def endC10part5 : Batch 1 baseC :=
  batchOf 2 [
  (636547,188850,40974706666935188105763087937237153165629311606306407488)] rfl (by decide +kernel)
def endC10part6 : Batch 1 baseC :=
  batchOf 2 [
  (636553,185066,40974706670392276472146855755820633506298840440035640384)] rfl (by decide +kernel)
def endC10part7 : Batch 1 baseC :=
  batchOf 2 [
  (636619,233607,640229791601263490809076286069112713430196264068218944)] rfl (by decide +kernel)
def endC10part8 : Batch 1 baseC :=
  batchOf 2 [
  (636653,261001,640229791607283484109728031400637853337647052839194688)] rfl (by decide +kernel)
def endC10part9 : Batch 1 baseC :=
  batchOf 2 [
  (636719,170356,2622381226474808685147366991183396376391232293384575255616)] rfl (by decide +kernel)
def endC10 : Batch 10 baseC := (((((((((endC10part0.join endC10part1).join endC10part2).join endC10part3).join endC10part4).join endC10part5).join endC10part6).join endC10part7).join endC10part8).join endC10part9)
#print axioms endC10
end PSR.Fixed.Data
