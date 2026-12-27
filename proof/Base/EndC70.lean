import Blocks

namespace PSR.Fixed.Data
set_option maxRecDepth 12288
set_option maxHeartbeats 8000000

def endC70part0 : Batch 1 baseC :=
  batchOf 2 [
  (637909,136004,2622381226399577986217939473277408845017222689358629319744)] rfl (by decide +kernel)
def endC70part1 : Batch 1 baseC :=
  batchOf 2 [
  (637933,280965,40974706666947180847361756589763978412748873275396919360)] rfl (by decide +kernel)
def endC70part2 : Batch 1 baseC :=
  batchOf 2 [
  (637937,198591,2622381226690140847382190614571438904530882721302922691648)] rfl (by decide +kernel)
def endC70part3 : Batch 1 baseC :=
  batchOf 2 [
  (638023,138296,40974706663668975438195611160095745780000694912231158848)] rfl (by decide +kernel)
def endC70part4 : Batch 1 baseC :=
  batchOf 2 [
  (638059,133172,2622381226404684934841106737555322150247670697511637496896)] rfl (by decide +kernel)
def endC70part5 : Batch 1 baseC :=
  batchOf 2 [
  (638147,266733,40974706663260942762388672056359923240931592471201189952)] rfl (by decide +kernel)
def endC70part6 : Batch 1 baseC :=
  batchOf 2 [
  (638159,137856,40974706670397453733039804084554153329919550420666037312)] rfl (by decide +kernel)
def endC70part7 : Batch 1 baseC :=
  batchOf 2 [
  (638161,263208,40974706662866144500307758155164522461438468293690396736)] rfl (by decide +kernel)
def endC70part8 : Batch 1 baseC :=
  batchOf 2 [
  (638179,281826,40974706670392253929080737426358917220538908694900969536)] rfl (by decide +kernel)
def endC70part9 : Batch 1 baseC :=
  batchOf 2 [
  (638263,169058,2622381226448792619134781010286234712496135195338515678272)] rfl (by decide +kernel)
def endC70 : Batch 10 baseC := (((((((((endC70part0.join endC70part1).join endC70part2).join endC70part3).join endC70part4).join endC70part5).join endC70part6).join endC70part7).join endC70part8).join endC70part9)
#print axioms endC70
end PSR.Fixed.Data
