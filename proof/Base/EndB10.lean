import Blocks

namespace PSR.Fixed.Data
set_option maxRecDepth 12288
set_option maxHeartbeats 8000000

def endB10part0 : Batch 1 baseB :=
  batchOf 1 [
  (634177,274366,167832384872355883357379446580471336835804394790825863745600)] rfl (by decide +kernel)
def endB10part1 : Batch 1 baseB :=
  batchOf 1 [
  (634301,136561,40974703328803344063672227973306287155082990573397750848)] rfl (by decide +kernel)
def endB10part2 : Batch 1 baseB :=
  batchOf 1 [
  (634327,174174,40974703328803286432505334456974967783494694701879002176)] rfl (by decide +kernel)
def endB10part3 : Batch 1 baseB :=
  batchOf 1 [
  (634367,170398,40974703331469357942549279050994891205841936558890157120)] rfl (by decide +kernel)
def endB10part4 : Batch 1 baseB :=
  batchOf 1 [
  (634373,183716,2622381013025433890243309170529266544188850571281310975040)] rfl (by decide +kernel)
def endB10part5 : Batch 1 baseB :=
  batchOf 1 [
  (634397,224389,2622381013095575458914100887319513088933463567838397104192)] rfl (by decide +kernel)
def endB10part6 : Batch 1 baseB :=
  batchOf 1 [
  (634471,143470,2622381013630691285997501429208336048127783327788368671808)] rfl (by decide +kernel)
def endB10part7 : Batch 1 baseB :=
  batchOf 1 [
  (634493,133147,167832384872354838480429647226605661689021857072989761188928)] rfl (by decide +kernel)
def endB10part8 : Batch 1 baseB :=
  batchOf 1 [
  (634511,261931,640229739604901373818180950494289488673331154107240512)] rfl (by decide +kernel)
def endB10part9 : Batch 1 baseB :=
  batchOf 1 [
  (634519,267804,640229739518921550452111815646133291040456914782654528)] rfl (by decide +kernel)
def endB10 : Batch 10 baseB := (((((((((endB10part0.join endB10part1).join endB10part2).join endB10part3).join endB10part4).join endB10part5).join endB10part6).join endB10part7).join endB10part8).join endB10part9)
#print axioms endB10
end PSR.Fixed.Data
