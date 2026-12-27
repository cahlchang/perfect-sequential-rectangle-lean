import Blocks

namespace PSR.Fixed.Data
set_option maxRecDepth 12288
set_option maxHeartbeats 8000000

def endB60part0 : Batch 1 baseB :=
  batchOf 1 [
  (635441,184047,2622381013422415503616071854101758847334024618230237135936)] rfl (by decide +kernel)
def endB60part1 : Batch 1 baseB :=
  batchOf 1 [
  (635507,142792,2622381013219540820330725442525217407174945641118776439872)] rfl (by decide +kernel)
def endB60part2 : Batch 1 baseB :=
  batchOf 1 [
  (635519,266730,640229739604901396723912341679866052336314004302467136)] rfl (by decide +kernel)
def endB60part3 : Batch 1 baseB :=
  batchOf 1 [
  (635563,188138,40974703331463154792223910815707137891653242916807148608)] rfl (by decide +kernel)
def endB60part4 : Batch 1 baseB :=
  batchOf 1 [
  (635567,179057,2622381013422010082867203568851469703817237925646282261568)] rfl (by decide +kernel)
def endB60part5 : Batch 1 baseB :=
  batchOf 1 [
  (635599,150994,2622381013043506357542694823154450638576923493973413344320)] rfl (by decide +kernel)
def endB60part6 : Batch 1 baseB :=
  batchOf 1 [
  (635617,175678,10003589679791229925670865176474595127338717895722048)] rfl (by decide +kernel)
def endB60part7 : Batch 1 baseB :=
  batchOf 1 [
  (635689,245866,640229739512646336986657894789634464817107640487510080)] rfl (by decide +kernel)
def endB60part8 : Batch 1 baseB :=
  batchOf 1 [
  (635707,132940,2622381013630640375576690758921687272039466986321246958656)] rfl (by decide +kernel)
def endB60part9 : Batch 1 baseB :=
  batchOf 1 [
  (635711,175746,10003589679791049503739624808284158949647880699249728)] rfl (by decide +kernel)
def endB60 : Batch 10 baseB := (((((((((endB60part0.join endB60part1).join endB60part2).join endB60part3).join endB60part4).join endB60part5).join endB60part6).join endB60part7).join endB60part8).join endB60part9)
#print axioms endB60
end PSR.Fixed.Data
