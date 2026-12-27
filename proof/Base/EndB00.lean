import Blocks

namespace PSR.Fixed.Data
set_option maxRecDepth 12288
set_option maxHeartbeats 8000000

def endB00part0 : Batch 1 baseB :=
  batchOf 1 [
  (632267,191900,2622381013630589699535252801622243363752614431818819077184)] rfl (by decide +kernel)
def endB00part1 : Batch 1 baseB :=
  batchOf 1 [
  (632351,147379,2622381013630590151454055537347383029370304841348104336448)] rfl (by decide +kernel)
def endB00part2 : Batch 1 baseB :=
  batchOf 1 [
  (632353,277397,2622381013630691309809100511732720365323761418654766403648)] rfl (by decide +kernel)
def endB00part3 : Batch 1 baseB :=
  batchOf 1 [
  (632521,173746,40974703337977960946900462989182503899127088763350549568)] rfl (by decide +kernel)
def endB00part4 : Batch 1 baseB :=
  batchOf 1 [
  (633559,166358,167832384872355475348242366155419737436525572076698152993856)] rfl (by decide +kernel)
def endB00part5 : Batch 1 baseB :=
  batchOf 1 [
  (633823,241744,40974703337977220562913932526123951175645839648442286144)] rfl (by decide +kernel)
def endB00part6 : Batch 1 baseB :=
  batchOf 1 [
  (633991,234149,40974703337977410965151490386666834720381069267424018496)] rfl (by decide +kernel)
def endB00part7 : Batch 1 baseB :=
  batchOf 1 [
  (634013,170290,40974703337978754580353114059066356798957658389155677248)] rfl (by decide +kernel)
def endB00part8 : Batch 1 baseB :=
  batchOf 1 [
  (634157,232266,40974703337978754583221252691017077569917205342815551552)] rfl (by decide +kernel)
def endB00part9 : Batch 1 baseB :=
  batchOf 1 [
  (634169,269347,2622381013630554313325237473597034871817014587718035836992)] rfl (by decide +kernel)
def endB00 : Batch 10 baseB := (((((((((endB00part0.join endB00part1).join endB00part2).join endB00part3).join endB00part4).join endB00part5).join endB00part6).join endB00part7).join endB00part8).join endB00part9)
#print axioms endB00
end PSR.Fixed.Data
