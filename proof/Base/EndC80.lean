import Blocks

namespace PSR.Fixed.Data
set_option maxRecDepth 12288
set_option maxHeartbeats 8000000

def endC80part0 : Batch 1 baseC :=
  batchOf 2 [
  (638269,135251,40974706670397436038009164824785878210055199472503239744)] rfl (by decide +kernel)
def endC80part1 : Batch 1 baseC :=
  batchOf 2 [
  (638303,264284,40974706670397453927297282634675488029485563229841395776)] rfl (by decide +kernel)
def endC80part2 : Batch 1 baseC :=
  batchOf 2 [
  (638359,276227,40974706662854052070981862064062289459931526343600181312)] rfl (by decide +kernel)
def endC80part3 : Batch 1 baseC :=
  batchOf 2 [
  (638371,149351,40974706662474783924365794004280289455311229380341281856)] rfl (by decide +kernel)
def endC80part4 : Batch 1 baseC :=
  batchOf 2 [
  (638423,193642,40974706662872518536000066072697695473683982961756111936)] rfl (by decide +kernel)
def endC80part5 : Batch 1 baseC :=
  batchOf 2 [
  (638431,139385,40974706663668894267436801582247482586848254312870589504)] rfl (by decide +kernel)
def endC80part6 : Batch 1 baseC :=
  batchOf 2 [
  (638459,177823,40974706663261613200687516245781574549261375166207755328)] rfl (by decide +kernel)
def endC80part7 : Batch 1 baseC :=
  batchOf 2 [
  (638489,176328,40974706662624038420945822180153739929076126011694777408)] rfl (by decide +kernel)
def endC80part8 : Batch 1 baseC :=
  batchOf 2 [
  (638501,175335,40974706666983823959002618044598464959321521234756240448)] rfl (by decide +kernel)
def endC80part9 : Batch 1 baseC :=
  batchOf 2 [
  (638581,149762,40974706666934908138412948356659903854815300149148136512)] rfl (by decide +kernel)
def endC80 : Batch 10 baseC := (((((((((endC80part0.join endC80part1).join endC80part2).join endC80part3).join endC80part4).join endC80part5).join endC80part6).join endC80part7).join endC80part8).join endC80part9)
#print axioms endC80
end PSR.Fixed.Data
