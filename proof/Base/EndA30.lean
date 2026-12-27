import Blocks

namespace PSR.Fixed.Data
set_option maxRecDepth 12288
set_option maxHeartbeats 8000000

def endA30part0 : Batch 1 baseA :=
  batchOf 0 [
  (632857,226981,40974701666008249628760932332188716490360381939227590720)] rfl (by decide +kernel)
def endA30part1 : Batch 1 baseA :=
  batchOf 0 [
  (632881,168204,2622380906405950010317262761079106130983767532917550744640)] rfl (by decide +kernel)
def endA30part2 : Batch 1 baseA :=
  batchOf 0 [
  (632897,134389,40974701661400367969796634145262201829748142915232740416)] rfl (by decide +kernel)
def endA30part3 : Batch 1 baseA :=
  batchOf 0 [
  (632911,173799,40974701662185029065078652300535566272504651105284654144)] rfl (by decide +kernel)
def endA30part4 : Batch 1 baseA :=
  batchOf 0 [
  (632941,187119,40974701662592991468612572507488730140307964807075628096)] rfl (by decide +kernel)
def endA30part5 : Batch 1 baseA :=
  batchOf 0 [
  (632977,148416,2622380906618156982130265661176750638460073438804917367872)] rfl (by decide +kernel)
def endA30part6 : Batch 1 baseA :=
  batchOf 0 [
  (632993,137842,40974701661404849002255538467471132944622373631762117696)] rfl (by decide +kernel)
def endA30part7 : Batch 1 baseA :=
  batchOf 0 [
  (633001,188037,40974701669327903630898886979776709719373898844192408640)] rfl (by decide +kernel)
def endA30part8 : Batch 1 baseA :=
  batchOf 0 [
  (633013,191674,40974701669315597161610382785232674485084171759738455104)] rfl (by decide +kernel)
def endA30part9 : Batch 1 baseA :=
  batchOf 0 [
  (633037,231218,40974701669316337430137056482437165010364573021026418752)] rfl (by decide +kernel)
def endA30 : Batch 10 baseA := (((((((((endA30part0.join endA30part1).join endA30part2).join endA30part3).join endA30part4).join endA30part5).join endA30part6).join endA30part7).join endA30part8).join endA30part9)
#print axioms endA30
end PSR.Fixed.Data
