import Blocks

namespace PSR.Fixed.Data
set_option maxRecDepth 12288
set_option maxHeartbeats 8000000

def endA00part0 : Batch 1 baseA :=
  batchOf 0 [
  (632101,134587,40974701665957244125430784342888790340165039121139512384)] rfl (by decide +kernel)
def endA00part1 : Batch 1 baseA :=
  batchOf 0 [
  (632117,227320,640229713529046588361187973117513432350317906034720832)] rfl (by decide +kernel)
def endA00part2 : Batch 1 baseA :=
  batchOf 0 [
  (632147,259019,640229713465372968957235744152087333717276427364339776)] rfl (by decide +kernel)
def endA00part3 : Batch 1 baseA :=
  batchOf 0 [
  (632189,146795,2622380906354169919182261180447005394092177586123782239296)] rfl (by decide +kernel)
def endA00part4 : Batch 1 baseA :=
  batchOf 0 [
  (632209,224196,2622380906836210513580780824350819339400615639862255059008)] rfl (by decide +kernel)
def endA00part5 : Batch 1 baseA :=
  batchOf 0 [
  (632227,174653,640229713465304402058870165883887135551099826241274944)] rfl (by decide +kernel)
def endA00part6 : Batch 1 baseA :=
  batchOf 0 [
  (632251,265331,640229713529790036025954364081432282392880500724207680)] rfl (by decide +kernel)
def endA00part7 : Batch 1 baseA :=
  batchOf 0 [
  (632257,224650,40974701665871265559149186388887771534209434658825338944)] rfl (by decide +kernel)
def endA00part8 : Batch 1 baseA :=
  batchOf 0 [
  (632273,169727,640229713459450803617925389135936221046310351032026176)] rfl (by decide +kernel)
def endA00part9 : Batch 1 baseA :=
  batchOf 0 [
  (632297,247769,2622380906836579639645883014681733555082697039203302375488)] rfl (by decide +kernel)
def endA00 : Batch 10 baseA := (((((((((endA00part0.join endA00part1).join endA00part2).join endA00part3).join endA00part4).join endA00part5).join endA00part6).join endA00part7).join endA00part8).join endA00part9)
#print axioms endA00
end PSR.Fixed.Data
