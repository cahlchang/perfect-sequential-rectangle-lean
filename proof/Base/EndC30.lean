import Blocks

namespace PSR.Fixed.Data
set_option maxRecDepth 12288
set_option maxHeartbeats 8000000

def endC30part0 : Batch 1 baseC :=
  batchOf 2 [
  (637001,184526,2622381226906250906444600119678022406820532571541658960960)] rfl (by decide +kernel)
def endC30part1 : Batch 1 baseC :=
  batchOf 2 [
  (637079,197518,40974706662522888965030117020279381654930159796987921472)] rfl (by decide +kernel)
def endC30part2 : Batch 1 baseC :=
  batchOf 2 [
  (637097,288088,2622381226448712979843004167477244592061350234640771518528)] rfl (by decide +kernel)
def endC30part3 : Batch 1 baseC :=
  batchOf 2 [
  (637139,276251,40974706666982378537230386719198282103937530783670014016)] rfl (by decide +kernel)
def endC30part4 : Batch 1 baseC :=
  batchOf 2 [
  (637163,148837,40974706662859876717715539161813133757251259496971646016)] rfl (by decide +kernel)
def endC30part5 : Batch 1 baseC :=
  batchOf 2 [
  (637171,143224,40974706662859783975730700271962846031564485413845611584)] rfl (by decide +kernel)
def endC30part6 : Batch 1 baseC :=
  batchOf 2 [
  (637201,226481,40974706662476285835387953145166381197436085999006941248)] rfl (by decide +kernel)
def endC30part7 : Batch 1 baseC :=
  batchOf 2 [
  (637271,150815,2622381226404684955855252134145391202681019590206994789440)] rfl (by decide +kernel)
def endC30part8 : Batch 1 baseC :=
  batchOf 2 [
  (637283,132490,2622381226422659335479287306617445955622136159093504619584)] rfl (by decide +kernel)
def endC30part9 : Batch 1 baseC :=
  batchOf 2 [
  (637291,178116,640229791670951784109905739385754908572636658331026496)] rfl (by decide +kernel)
def endC30 : Batch 10 baseC := (((((((((endC30part0.join endC30part1).join endC30part2).join endC30part3).join endC30part4).join endC30part5).join endC30part6).join endC30part7).join endC30part8).join endC30part9)
#print axioms endC30
end PSR.Fixed.Data
