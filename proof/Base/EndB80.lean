import Blocks

namespace PSR.Fixed.Data
set_option maxRecDepth 12288
set_option maxHeartbeats 8000000

def endB80part0 : Batch 1 baseB :=
  batchOf 1 [
  (635959,241879,40974703334714485825743281249954608397489531745218854976)] rfl (by decide +kernel)
def endB80part1 : Batch 1 baseB :=
  batchOf 1 [
  (635969,193104,40974703328472303304079517967532144805001214176476562496)] rfl (by decide +kernel)
def endB80part2 : Batch 1 baseB :=
  batchOf 1 [
  (635981,174513,40974703328425675682792220500005547020910467391472796736)] rfl (by decide +kernel)
def endB80part3 : Batch 1 baseB :=
  batchOf 1 [
  (635983,177837,40974703328821908399096147938907435232060142964061505088)] rfl (by decide +kernel)
def endB80part4 : Batch 1 baseB :=
  batchOf 1 [
  (635989,185228,2622381013422026409301281799240296533473957891060040500288)] rfl (by decide +kernel)
def endB80part5 : Batch 1 baseB :=
  batchOf 1 [
  (636017,145503,40974703328522492911648234570642716987447588266526918208)] rfl (by decide +kernel)
def endB80part6 : Batch 1 baseB :=
  batchOf 1 [
  (636023,169019,2622381013043557266798952931107413813016901618911972426816)] rfl (by decide +kernel)
def endB80part7 : Batch 1 baseB :=
  batchOf 1 [
  (636043,132860,2622381013214444621726178903429491225068989153579357975616)] rfl (by decide +kernel)
def endB80part8 : Batch 1 baseB :=
  batchOf 1 [
  (636061,197641,40974703331505963138951980512611357087246116926433821760)] rfl (by decide +kernel)
def endB80part9 : Batch 1 baseB :=
  batchOf 1 [
  (636109,234024,40974703334718882743322874358713734392334185381863915584)] rfl (by decide +kernel)
def endB80 : Batch 10 baseB := (((((((((endB80part0.join endB80part1).join endB80part2).join endB80part3).join endB80part4).join endB80part5).join endB80part6).join endB80part7).join endB80part8).join endB80part9)
#print axioms endB80
end PSR.Fixed.Data
