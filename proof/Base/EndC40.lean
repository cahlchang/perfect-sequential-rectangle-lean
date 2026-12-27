import Blocks

namespace PSR.Fixed.Data
set_option maxRecDepth 12288
set_option maxHeartbeats 8000000

def endC40part0 : Batch 1 baseC :=
  batchOf 2 [
  (637319,176195,640229791607115557584831030144052579706373727735252032)] rfl (by decide +kernel)
def endC40part1 : Batch 1 baseC :=
  batchOf 2 [
  (637337,235627,640229791670881750887579660057999513936600374681043008)] rfl (by decide +kernel)
def endC40part2 : Batch 1 baseC :=
  batchOf 2 [
  (637339,133735,2622381226905842963974576424691900685893744822604538065984)] rfl (by decide +kernel)
def endC40part3 : Batch 1 baseC :=
  batchOf 2 [
  (637349,176048,640229791613462512454931035981320474954358456093508672)] rfl (by decide +kernel)
def endC40part4 : Batch 1 baseC :=
  batchOf 2 [
  (637379,281862,2622381226905441998068200543634487508089361028578289979456)] rfl (by decide +kernel)
def endC40part5 : Batch 1 baseC :=
  batchOf 2 [
  (637421,166625,40974706666935648568712507686023187291466434226652709952)] rfl (by decide +kernel)
def endC40part6 : Batch 1 baseC :=
  batchOf 2 [
  (637423,285959,2622381226474810028193883480260598952194084868354292387904)] rfl (by decide +kernel)
def endC40part7 : Batch 1 baseC :=
  batchOf 2 [
  (637447,171338,40974706662624038376915834421704925795931931329272480832)] rfl (by decide +kernel)
def endC40part8 : Batch 1 baseC :=
  batchOf 2 [
  (637459,233976,640229791601360223860318850629593620458411702563668032)] rfl (by decide +kernel)
def endC40part9 : Batch 1 baseC :=
  batchOf 2 [
  (637471,137567,640229791670857780796415823384060149765952554760418368)] rfl (by decide +kernel)
def endC40 : Batch 10 baseC := (((((((((endC40part0.join endC40part1).join endC40part2).join endC40part3).join endC40part4).join endC40part5).join endC40part6).join endC40part7).join endC40part8).join endC40part9)
#print axioms endC40
end PSR.Fixed.Data
