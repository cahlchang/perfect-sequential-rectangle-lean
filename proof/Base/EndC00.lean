import Blocks

namespace PSR.Fixed.Data
set_option maxRecDepth 12288
set_option maxHeartbeats 8000000

def endC00part0 : Batch 1 baseC :=
  batchOf 2 [
  (634741,231860,40974706666940915721828326417692356383661546859854331968)] rfl (by decide +kernel)
def endC00part1 : Batch 1 baseC :=
  batchOf 2 [
  (636193,243524,640229791619827738358578795808740629846570030371700800)] rfl (by decide +kernel)
def endC00part2 : Batch 1 baseC :=
  batchOf 2 [
  (636263,198295,2622381226398781610269433382696288981889387065152018875456)] rfl (by decide +kernel)
def endC00part3 : Batch 1 baseC :=
  batchOf 2 [
  (636283,177637,40974706663260945862561466621867277905380749004628821056)] rfl (by decide +kernel)
def endC00part4 : Batch 1 baseC :=
  batchOf 2 [
  (636287,184987,40974706670397465863312991797623065834907801486085882944)] rfl (by decide +kernel)
def endC00part5 : Batch 1 baseC :=
  batchOf 2 [
  (636301,186031,640229791607091939862502300715448921606779989020148800)] rfl (by decide +kernel)
def endC00part6 : Batch 1 baseC :=
  batchOf 2 [
  (636343,286718,2622381226686884937489128848535160923429763183912629899328)] rfl (by decide +kernel)
def endC00part7 : Batch 1 baseC :=
  batchOf 2 [
  (636353,279272,40974706667033351474927237571519933708439909468098072640)] rfl (by decide +kernel)
def endC00part8 : Batch 1 baseC :=
  batchOf 2 [
  (636359,193282,640229791601919953799660930698909528017408020978369600)] rfl (by decide +kernel)
def endC00part9 : Batch 1 baseC :=
  batchOf 2 [
  (636409,176332,40974706670392276477912166179875427214729088528021455936)] rfl (by decide +kernel)
def endC00 : Batch 10 baseC := (((((((((endC00part0.join endC00part1).join endC00part2).join endC00part3).join endC00part4).join endC00part5).join endC00part6).join endC00part7).join endC00part8).join endC00part9)
#print axioms endC00
end PSR.Fixed.Data
