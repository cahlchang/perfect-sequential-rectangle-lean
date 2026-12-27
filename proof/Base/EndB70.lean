import Blocks

namespace PSR.Fixed.Data
set_option maxRecDepth 12288
set_option maxHeartbeats 8000000

def endB70part0 : Batch 1 baseB :=
  batchOf 1 [
  (635809,236009,640229739512552230121936665801963534571873173090893888)] rfl (by decide +kernel)
def endB70part1 : Batch 1 baseB :=
  batchOf 1 [
  (635813,192509,2622381013222805094842585340433042304385371257123988079680)] rfl (by decide +kernel)
def endB70part2 : Batch 1 baseB :=
  batchOf 1 [
  (635821,243307,10003589679791052020097023746431319632580747492065344)] rfl (by decide +kernel)
def endB70part3 : Batch 1 baseB :=
  batchOf 1 [
  (635849,132905,2622381013422822784680474038637252417904073976825983808576)] rfl (by decide +kernel)
def endB70part4 : Batch 1 baseB :=
  batchOf 1 [
  (635867,133362,2622381013216333097860983064474802463399884159316618392640)] rfl (by decide +kernel)
def endB70part5 : Batch 1 baseB :=
  batchOf 1 [
  (635893,166224,40974703331504439355963775226952383949107268453797200960)] rfl (by decide +kernel)
def endB70part6 : Batch 1 baseB :=
  batchOf 1 [
  (635909,185827,640229739512644807040332355243089932400942858891199552)] rfl (by decide +kernel)
def endB70part7 : Batch 1 baseB :=
  batchOf 1 [
  (635917,276896,40974703328436456598378727766305218170827498536000622656)] rfl (by decide +kernel)
def endB70part8 : Batch 1 baseB :=
  batchOf 1 [
  (635923,139314,40974703328522411572577830789376361103573785304568443968)] rfl (by decide +kernel)
def endB70part9 : Batch 1 baseB :=
  batchOf 1 [
  (635939,131736,10741272631830776535663197615943185927920057915945697799058496)] rfl (by decide +kernel)
def endB70 : Batch 10 baseB := (((((((((endB70part0.join endB70part1).join endB70part2).join endB70part3).join endB70part4).join endB70part5).join endB70part6).join endB70part7).join endB70part8).join endB70part9)
#print axioms endB70
end PSR.Fixed.Data
