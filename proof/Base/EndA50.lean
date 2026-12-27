import Blocks

namespace PSR.Fixed.Data
set_option maxRecDepth 12288
set_option maxHeartbeats 8000000

def endA50part0 : Batch 1 baseA :=
  batchOf 0 [
  (633337,268505,640229713529046766115155921642322916473503092844793920)] rfl (by decide +kernel)
def endA50part1 : Batch 1 baseA :=
  batchOf 0 [
  (633383,131662,167832378037526237541382989865961798209472549298931157185600)] rfl (by decide +kernel)
def endA50part2 : Batch 1 baseA :=
  batchOf 0 [
  (633401,267158,640229713460098677718850290925530024041948360969556032)] rfl (by decide +kernel)
def endA50part3 : Batch 1 baseA :=
  batchOf 0 [
  (633407,133737,40974701661399024206671946133900088509043012924327605312)] rfl (by decide +kernel)
def endA50part4 : Batch 1 baseA :=
  batchOf 0 [
  (633427,264983,640229713529798787401516657718847539271368021418971200)] rfl (by decide +kernel)
def endA50part5 : Batch 1 baseA :=
  batchOf 0 [
  (633449,262404,40974701661497131344071373399774768992933268579741339712)] rfl (by decide +kernel)
def endA50part6 : Batch 1 baseA :=
  batchOf 0 [
  (633461,143260,40974701662184957521352971503244665659878410356747678784)] rfl (by decide +kernel)
def endA50part7 : Batch 1 baseA :=
  batchOf 0 [
  (633469,147005,2622380906330311557152597869481357427377907645319789950016)] rfl (by decide +kernel)
def endA50part8 : Batch 1 baseA :=
  batchOf 0 [
  (633487,136392,40974701661446963295909561344832363947281405107863827520)] rfl (by decide +kernel)
def endA50part9 : Batch 1 baseA :=
  batchOf 0 [
  (633569,225389,40974701661404947981903769354675823958957293221154684992)] rfl (by decide +kernel)
def endA50 : Batch 10 baseA := (((((((((endA50part0.join endA50part1).join endA50part2).join endA50part3).join endA50part4).join endA50part5).join endA50part6).join endA50part7).join endA50part8).join endA50part9)
#print axioms endA50
end PSR.Fixed.Data
