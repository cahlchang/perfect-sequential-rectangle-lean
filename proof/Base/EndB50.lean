import Blocks

namespace PSR.Fixed.Data
set_option maxRecDepth 12288
set_option maxHeartbeats 8000000

def endB50part0 : Batch 1 baseB :=
  batchOf 1 [
  (635249,139641,40974703328472278437592113649133675655889578481728631872)] rfl (by decide +kernel)
def endB50part1 : Batch 1 baseB :=
  batchOf 1 [
  (635267,174854,40974703329210530126327512570854016212660043297606075456)] rfl (by decide +kernel)
def endB50part2 : Batch 1 baseB :=
  batchOf 1 [
  (635309,277437,40974703331504522591485242780813639209602627988749357120)] rfl (by decide +kernel)
def endB50part3 : Batch 1 baseB :=
  batchOf 1 [
  (635333,170243,40974703337977971250697538245103832389351111947951801408)] rfl (by decide +kernel)
def endB50part4 : Batch 1 baseB :=
  batchOf 1 [
  (635339,225735,2622381013422417071461143361337537175460385824736293716032)] rfl (by decide +kernel)
def endB50part5 : Batch 1 baseB :=
  batchOf 1 [
  (635347,136767,2622381013095570183370711101711325425517362783929875051584)] rfl (by decide +kernel)
def endB50part6 : Batch 1 baseB :=
  batchOf 1 [
  (635351,194795,40974703331504428503406525477762786451196040734302569536)] rfl (by decide +kernel)
def endB50part7 : Batch 1 baseB :=
  batchOf 1 [
  (635389,175513,10003589679791049194797961725461915052083341594461248)] rfl (by decide +kernel)
def endB50part8 : Batch 1 baseB :=
  batchOf 1 [
  (635413,177447,40974703334719162662066561748258142182625688409566348352)] rfl (by decide +kernel)
def endB50part9 : Batch 1 baseB :=
  batchOf 1 [
  (635431,284590,40974703334718871125877469414470215592169167435883941952)] rfl (by decide +kernel)
def endB50 : Batch 10 baseB := (((((((((endB50part0.join endB50part1).join endB50part2).join endB50part3).join endB50part4).join endB50part5).join endB50part6).join endB50part7).join endB50part8).join endB50part9)
#print axioms endB50
end PSR.Fixed.Data
