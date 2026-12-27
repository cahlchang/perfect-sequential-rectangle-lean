import Blocks

namespace PSR.Fixed.Data
set_option maxRecDepth 12288
set_option maxHeartbeats 8000000

def endA60part0 : Batch 1 baseA :=
  batchOf 0 [
  (633571,147037,2622380906332560497607437762465802335620263653707927008320)] rfl (by decide +kernel)
def endA60part1 : Batch 1 baseA :=
  batchOf 0 [
  (633583,241629,40974701661401164607075052460030682443430626220262293568)] rfl (by decide +kernel)
def endA60part2 : Batch 1 baseA :=
  batchOf 0 [
  (633613,166378,2622380906836245587946134058139467556439156903485550888000)] rfl (by decide +kernel)
def endA60part3 : Batch 1 baseA :=
  batchOf 0 [
  (633623,234071,640229713460121200965422460193585399841513868519047232)] rfl (by decide +kernel)
def endA60part4 : Batch 1 baseA :=
  batchOf 0 [
  (633629,167177,40974701661404779912773126745079138853639328268030313536)] rfl (by decide +kernel)
def endA60part5 : Batch 1 baseA :=
  batchOf 0 [
  (633757,194079,40974701661783964105775055034225442151159601102206829632)] rfl (by decide +kernel)
def endA60part6 : Batch 1 baseA :=
  batchOf 0 [
  (633767,142894,40974701661778136851515842447799222637389571935122502720)] rfl (by decide +kernel)
def endA60part7 : Batch 1 baseA :=
  batchOf 0 [
  (633781,166300,40974701661404849925997697084574965449931461953258259520)] rfl (by decide +kernel)
def endA60part8 : Batch 1 baseA :=
  batchOf 0 [
  (633791,240902,640229713529798653435104628602204456403140631590862912)] rfl (by decide +kernel)
def endA60part9 : Batch 1 baseA :=
  batchOf 0 [
  (633799,240923,640229713529811029710819882480782579637742464323813440)] rfl (by decide +kernel)
def endA60 : Batch 10 baseA := (((((((((endA60part0.join endA60part1).join endA60part2).join endA60part3).join endA60part4).join endA60part5).join endA60part6).join endA60part7).join endA60part8).join endA60part9)
#print axioms endA60
end PSR.Fixed.Data
