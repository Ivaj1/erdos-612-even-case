import CliffModes
namespace E612.Cliff
set_option maxHeartbeats 3200000
set_option linter.unusedVariables false
variable {r x y b p q w m u v k f g l a j z h d s t e i n o : Int}

def gap (r b : Int) := min (4431*r+22*b) (4419*r-141*b)
def stop (r b : Int) := max (5251*r) (5379*r-132*b)
def clip (r b : Int) := min (8500*r) (7921*r-308*b)
def run (x l h : Int) := min x h-min x l

def low (r b x : Int) :=
  run x (231*r-46*b) (1041*r+26*b)+run x (1604*r-66*b) (2337*r+9*b)+
  run x (3026*r-86*b) (3751*r)
def mass (r b x : Int) :=
  2320*(min x (3751*r)+run x (4013*r-145*b) (gap r b)+run x (4419*r-141*b) (5251*r))+
  365*(low r b x+run x (4871*r-137*b) (5251*r))
def fee (r b x : Int) :=
  2420*min x (1530*r)+1630*run x (1530*r) (2940*r)+840*run x (2940*r) (3751*r)+
  1960*run x (3751*r) (4419*r-141*b)+1100*run x (4419*r-141*b) (4871*r-137*b)+
  50*run x (4871*r-137*b) (5251*r)+1960*run x (5251*r) (stop r b)+
  1000*run x (stop r b) (clip r b)

theorem feeFull (h : Shift r b) :
    fee r b (8500*r)=
      2420*(1530*r)+1630*(1410*r)+840*(811*r)+1960*(668*r-141*b)+1100*(452*r+4*b)+
      50*(380*r+137*b)+1960*(stop r b-5251*r)+1000*(clip r b-stop r b) := by
  unfold Shift at h;unfold fee run stop clip;omega

theorem massFull (h : Shift r b) :
    mass r b (8500*r)=
     2320*((3751+832)*r+141*b+gap r b-(4013*r-145*b))+
     365*((810+733+725+380)*r+(72+75+86+137)*b) := by
  unfold Shift at h;unfold mass low run gap;omega

theorem feeEarly (h : Shift r b) (hx : x≤3751*r) :
    fee r b x=2420*min x (1530*r)+1630*run x (1530*r) (2940*r)+840*(x-min x (2940*r)) := by
  unfold Shift at h;unfold fee run stop clip;omega
theorem feeLate (h : Shift r b) (hx : 3751*r≤x) :
    fee r b x=2420*(1530*r)+1630*(1410*r)+840*(811*r)+
      1960*run x (3751*r) (4419*r-141*b)+1100*run x (4419*r-141*b) (4871*r-137*b)+
      50*run x (4871*r-137*b) (5251*r)+1960*run x (5251*r) (stop r b)+
      1000*run x (stop r b) (clip r b) := by
  unfold Shift at h;unfold fee run;omega
theorem massEarly (h : Shift r b) (hx : x≤3751*r) :
    mass r b x=2320*x+365*low r b x := by
  unfold Shift at h;unfold mass run gap;omega
theorem massLate (h : Shift r b) (hx : 3751*r≤x) :
    mass r b x=2320*(3751*r+run x (4013*r-145*b) (gap r b)+run x (4419*r-141*b) (5251*r))+
      365*((810+733+725)*r+(72+75+86)*b+run x (4871*r-137*b) (5251*r)) := by
  unfold Shift at h;unfold mass low run;omega
end E612.Cliff
