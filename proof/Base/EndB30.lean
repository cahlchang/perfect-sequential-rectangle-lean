import Blocks

namespace PSR.Fixed.Data
set_option maxRecDepth 12288
set_option maxHeartbeats 8000000

def endB30part0 : Batch 1 baseB :=
  batchOf 1 [
  (634687,196635,2622381013222803748406157653068240971383337141297840948288)] rfl (by decide +kernel)
def endB30part1 : Batch 1 baseB :=
  batchOf 1 [
  (634703,232133,2622381013630547978997839225817389049109078806215513899072)] rfl (by decide +kernel)
def endB30part2 : Batch 1 baseB :=
  batchOf 1 [
  (634709,276896,640229739554017698031117394025717852416415424766349376)] rfl (by decide +kernel)
def endB30part3 : Batch 1 baseB :=
  batchOf 1 [
  (634727,225782,40974703328425672861806154599035620600362169864594948160)] rfl (by decide +kernel)
def endB30part4 : Batch 1 baseB :=
  batchOf 1 [
  (634747,229732,2622381013630543554339650525113168720851605128851241861184)] rfl (by decide +kernel)
def endB30part5 : Batch 1 baseB :=
  batchOf 1 [
  (634793,131523,167832384858985427152459659238528932973136616436374670685248)] rfl (by decide +kernel)
def endB30part6 : Batch 1 baseB :=
  batchOf 1 [
  (634817,167631,40974703329210241590939925794357512974650927426998371392)] rfl (by decide +kernel)
def endB30part7 : Batch 1 baseB :=
  batchOf 1 [
  (634841,142740,2622381013216381662826138317756585111487301510872737002560)] rfl (by decide +kernel)
def endB30part8 : Batch 1 baseB :=
  batchOf 1 [
  (634853,133202,40974703328803990490869581772906795425909709997879604288)] rfl (by decide +kernel)
def endB30part9 : Batch 1 baseB :=
  batchOf 1 [
  (634871,143505,40974703328425673050044006344771724151912315613564122176)] rfl (by decide +kernel)
def endB30 : Batch 10 baseB := (((((((((endB30part0.join endB30part1).join endB30part2).join endB30part3).join endB30part4).join endB30part5).join endB30part6).join endB30part7).join endB30part8).join endB30part9)
#print axioms endB30
end PSR.Fixed.Data
