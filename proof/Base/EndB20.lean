import Blocks

namespace PSR.Fixed.Data
set_option maxRecDepth 12288
set_option maxHeartbeats 8000000

def endB20part0 : Batch 1 baseB :=
  batchOf 1 [
  (634531,196736,40974703328803990819135502575445940382379974534099403840)] rfl (by decide +kernel)
def endB20part1 : Batch 1 baseB :=
  batchOf 1 [
  (634567,239812,2622381013630554303201836971498874768262020714366077239360)] rfl (by decide +kernel)
def endB20part2 : Batch 1 baseB :=
  batchOf 1 [
  (634577,241456,40974703337977219116719389927547674710659071166023467072)] rfl (by decide +kernel)
def endB20part3 : Batch 1 baseB :=
  batchOf 1 [
  (634603,138401,2622381013421777928809389771230773931377094539745469412416)] rfl (by decide +kernel)
def endB20part4 : Batch 1 baseB :=
  batchOf 1 [
  (634609,286834,40974703331458575491309207756696604346585732117571637312)] rfl (by decide +kernel)
def endB20part5 : Batch 1 baseB :=
  batchOf 1 [
  (634643,246170,640229739554040221965033724870761031801784256233209920)] rfl (by decide +kernel)
def endB20part6 : Batch 1 baseB :=
  batchOf 1 [
  (634649,166135,167832384872364242484175678717612293487584065234825883419712)] rfl (by decide +kernel)
def endB20part7 : Batch 1 baseB :=
  batchOf 1 [
  (634651,171204,640229739554027821745366274000491583401636660794098752)] rfl (by decide +kernel)
def endB20part8 : Batch 1 baseB :=
  batchOf 1 [
  (634679,168274,640229739506721148691884599965158769975032966040257600)] rfl (by decide +kernel)
def endB20part9 : Batch 1 baseB :=
  batchOf 1 [
  (634681,172084,2622381013213631919794417947702068135511999694069188265024)] rfl (by decide +kernel)
def endB20 : Batch 10 baseB := (((((((((endB20part0.join endB20part1).join endB20part2).join endB20part3).join endB20part4).join endB20part5).join endB20part6).join endB20part7).join endB20part8).join endB20part9)
#print axioms endB20
end PSR.Fixed.Data
