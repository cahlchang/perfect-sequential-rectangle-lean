import Blocks

namespace PSR.Fixed.Data
set_option maxRecDepth 12288
set_option maxHeartbeats 8000000

def endA80part0 : Batch 1 baseA :=
  batchOf 0 [
  (634079,149822,2622380906330311556959052732449596118537345912546219275328)] rfl (by decide +kernel)
def endA80part1 : Batch 1 baseA :=
  batchOf 0 [
  (634097,228636,640229713460108800745233123513314177966595399884505152)] rfl (by decide +kernel)
def endA80part2 : Batch 1 baseA :=
  batchOf 0 [
  (634187,150586,2622380906354982702125839987124250717615089456197348373568)] rfl (by decide +kernel)
def endA80part3 : Batch 1 baseA :=
  batchOf 0 [
  (634199,187627,640229713460121221045941206238514953464849256125858880)] rfl (by decide +kernel)
def endA80part4 : Batch 1 baseA :=
  batchOf 0 [
  (634223,148602,40974701661411116521908685436601266852766254663412757568)] rfl (by decide +kernel)
def endA80part5 : Batch 1 baseA :=
  batchOf 0 [
  (634237,285736,2622380906335815613450901841815268490486159046963834458176)] rfl (by decide +kernel)
def endA80part6 : Batch 1 baseA :=
  batchOf 0 [
  (634241,185422,40974701669315633228154879661862510492551886787198354496)] rfl (by decide +kernel)
def endA80part7 : Batch 1 baseA :=
  batchOf 0 [
  (634247,244758,2622380906836984587182558284213340482052520507927534239808)] rfl (by decide +kernel)
def endA80part8 : Batch 1 baseA :=
  batchOf 0 [
  (634261,174618,640229713529058526952385564209830712063955657239299136)] rfl (by decide +kernel)
def endA80part9 : Batch 1 baseA :=
  batchOf 0 [
  (634273,142569,2622380906836296458482123529579934877611766229545521525824)] rfl (by decide +kernel)
def endA80 : Batch 10 baseA := (((((((((endA80part0.join endA80part1).join endA80part2).join endA80part3).join endA80part4).join endA80part5).join endA80part6).join endA80part7).join endA80part8).join endA80part9)
#print axioms endA80
end PSR.Fixed.Data
