import Blocks

namespace PSR.Fixed.Data
set_option maxRecDepth 12288
set_option maxHeartbeats 8000000

def endC50part0 : Batch 1 baseC :=
  batchOf 2 [
  (637489,171319,640229791601191942266900157293889562305692717279347776)] rfl (by decide +kernel)
def endC50part1 : Batch 1 baseC :=
  batchOf 2 [
  (637499,177794,640229791602703286318974806781624924482729040003728448)] rfl (by decide +kernel)
def endC50part2 : Batch 1 baseC :=
  batchOf 2 [
  (637519,134905,40974706662522173007906749114851786568894828949673096256)] rfl (by decide +kernel)
def endC50part3 : Batch 1 baseC :=
  batchOf 2 [
  (637531,245985,2622381226474827152538823062882719653747631567581502242880)] rfl (by decide +kernel)
def endC50part4 : Batch 1 baseC :=
  batchOf 2 [
  (637543,135836,2622381226423435483249826071217482687833240265928944399424)] rfl (by decide +kernel)
def endC50part5 : Batch 1 baseC :=
  batchOf 2 [
  (637601,241631,2622381226474810825329615757199323214709618353922723807296)] rfl (by decide +kernel)
def endC50part6 : Batch 1 baseC :=
  batchOf 2 [
  (637603,168287,40974706662487054307298891110943045099234847565726090304)] rfl (by decide +kernel)
def endC50part7 : Batch 1 baseC :=
  batchOf 2 [
  (637627,143312,2622381226905842965116383597589697079144841870595311547456)] rfl (by decide +kernel)
def endC50part8 : Batch 1 baseC :=
  batchOf 2 [
  (637709,133791,2622381226422796316916854049115827822146131304504872678464)] rfl (by decide +kernel)
def endC50part9 : Batch 1 baseC :=
  batchOf 2 [
  (637717,175105,40974706666934932964792567144558917071530448643160015936)] rfl (by decide +kernel)
def endC50 : Batch 10 baseC := (((((((((endC50part0.join endC50part1).join endC50part2).join endC50part3).join endC50part4).join endC50part5).join endC50part6).join endC50part7).join endC50part8).join endC50part9)
#print axioms endC50
end PSR.Fixed.Data
