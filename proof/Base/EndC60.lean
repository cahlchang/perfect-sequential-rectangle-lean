import Blocks

namespace PSR.Fixed.Data
set_option maxRecDepth 12288
set_option maxHeartbeats 8000000

def endC60part0 : Batch 1 baseC :=
  batchOf 2 [
  (637723,176320,640229791670951808014550874153577153532627627750196288)] rfl (by decide +kernel)
def endC60part1 : Batch 1 baseC :=
  batchOf 2 [
  (637729,178242,40974706663263181229435810531116201427621695818511156288)] rfl (by decide +kernel)
def endC60part2 : Batch 1 baseC :=
  batchOf 2 [
  (637781,149579,2622381226684621014401747788282029710968362414005062743104)] rfl (by decide +kernel)
def endC60part3 : Batch 1 baseC :=
  batchOf 2 [
  (637783,249068,640229791724868821634582542683186999322458829411844160)] rfl (by decide +kernel)
def endC60part4 : Batch 1 baseC :=
  batchOf 2 [
  (637817,132280,2622381226448706602872432715955989465294897753886686196800)] rfl (by decide +kernel)
def endC60part5 : Batch 1 baseC :=
  batchOf 2 [
  (637829,169358,640229791601167930143537683097929895079386655987336256)] rfl (by decide +kernel)
def endC60part6 : Batch 1 baseC :=
  batchOf 2 [
  (637831,195574,2622381226423434686831042594449741485108758822017347126336)] rfl (by decide +kernel)
def endC60part7 : Batch 1 baseC :=
  batchOf 2 [
  (637841,236573,40974706662493408846637171551254999446785759194606764096)] rfl (by decide +kernel)
def endC60part8 : Batch 1 baseC :=
  batchOf 2 [
  (637873,285122,40974706662480763683385929217677679008470386718488203328)] rfl (by decide +kernel)
def endC60part9 : Batch 1 baseC :=
  batchOf 2 [
  (637883,178817,40974706666983026629422575311019207941747914491314570304)] rfl (by decide +kernel)
def endC60 : Batch 10 baseC := (((((((((endC60part0.join endC60part1).join endC60part2).join endC60part3).join endC60part4).join endC60part5).join endC60part6).join endC60part7).join endC60part8).join endC60part9)
#print axioms endC60
end PSR.Fixed.Data
