import Blocks

namespace PSR.Fixed.Data
set_option maxRecDepth 12288
set_option maxHeartbeats 8000000

def endB40part0 : Batch 1 baseB :=
  batchOf 1 [
  (634903,275626,40974703334713139389274193684200421651431476119262531648)] rfl (by decide +kernel)
def endB40part1 : Batch 1 baseB :=
  batchOf 1 [
  (634927,229132,640229739554108788823443124579612782044502158482112576)] rfl (by decide +kernel)
def endB40part2 : Batch 1 baseB :=
  batchOf 1 [
  (634937,143716,40974703328803286431651917291737979988362910537957520448)] rfl (by decide +kernel)
def endB40part3 : Batch 1 baseB :=
  batchOf 1 [
  (634969,171782,40974703328442797153390061766929362029811471100376515648)] rfl (by decide +kernel)
def endB40part4 : Batch 1 baseB :=
  batchOf 1 [
  (635021,193819,40974703337978754399578846940268331370010372196981572672)] rfl (by decide +kernel)
def endB40part5 : Batch 1 baseB :=
  batchOf 1 [
  (635051,194340,40974703328522495535545006708295852651269487752133510208)] rfl (by decide +kernel)
def endB40part6 : Batch 1 baseB :=
  batchOf 1 [
  (635057,233372,640229739555553032297697061833989749818099691778244672)] rfl (by decide +kernel)
def endB40part7 : Batch 1 baseB :=
  batchOf 1 [
  (635119,169881,2622381013222803649610156446537518795608469104938163897408)] rfl (by decide +kernel)
def endB40part8 : Batch 1 baseB :=
  batchOf 1 [
  (635197,275011,40974703328436431746743345344235263142564468665656348736)] rfl (by decide +kernel)
def endB40part9 : Batch 1 baseB :=
  batchOf 1 [
  (635207,196683,2622381013069461484894717915164870445967093508809196864576)] rfl (by decide +kernel)
def endB40 : Batch 10 baseB := (((((((((endB40part0.join endB40part1).join endB40part2).join endB40part3).join endB40part4).join endB40part5).join endB40part6).join endB40part7).join endB40part8).join endB40part9)
#print axioms endB40
end PSR.Fixed.Data
