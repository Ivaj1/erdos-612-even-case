import Crossing
/-! Tests of two explicit examples. The kernel checks each displayed identity. -/
namespace E612.Spine.Examples
open E612.Obstruction
set_option maxRecDepth 32000
set_option maxHeartbeats 4000000
abbrev Label := Int × Int × Int

def outer : List Label :=
  List.replicate 81 (13,14,1) ++ List.replicate 16 (12,14,1)
def center : List Label :=
  List.replicate 3 (10,15,1) ++
  List.replicate 2 (9,16,1) ++
  List.replicate 1 (8,17,1) ++
  List.replicate 2 (8,18,1) ++
  List.replicate 9 (11,14,2) ++
  List.replicate 1 (8,16,2) ++
  List.replicate 7 (9,15,2) ++
  List.replicate 4 (8,16,2) ++
  List.replicate 1 (7,17,2) ++
  List.replicate 10 (8,15,3) ++
  List.replicate 3 (7,16,3) ++
  List.replicate 11 (7,15,4) ++
  List.replicate 1 (6,16,4) ++
  List.replicate 4 (6,15,5) ++
  List.replicate 2 (5,16,4) ++
  List.replicate 4 (6,15,5) ++
  List.replicate 1 (5,16,5)

def marked (x L : Int) : Bool :=
  decide (x+L+9<2800 ∧ 2*x+L<5391 ∧ x+2*L<5391)

def piece (x L b p q w : Int) : Bool :=
  let y := 5391+p-x-L
  let z := L+q-p
  decide (0<x ∧ 0<L ∧ 0<y ∧ 0<z ∧ 0<b ∧ 0<p ∧ 0<q ∧ 0<w ∧
    cnt L b+cnt x p≤400 ∧ cnt x p+cnt y q≤400 ∧ cnt y q+cnt z w≤400)

def check : List Label → Int → Int → Int → Int → Int → Int → Int → Bool
  | [],x,L,b,X,Z,c,V => decide (x=X ∧ L=Z ∧ b=c ∧ V=0)
  | (p,q,w)::t,x,L,b,X,Z,c,V =>
      piece x L b p q w && marked (x+w-q) (L+q-p) &&
      check t (x+w-q) (L+q-p) w X Z c (V-12*(200*(p+q+w-27)+9-q))

theorem halves :
    2*(2690:Int)+12=5392 ∧ marked 2690 12=false ∧
    piece 2690 12 1 13 14 1=true ∧ marked 2677 13=true ∧
    check outer.tail 2677 13 1 1429 125 1 186240=true ∧
    check center 1429 125 1 616 602 5 (-141732)=true ∧
    piece 616 602 5 4 18 4=true ∧ marked 602 616=true ∧
    center.length=66 ∧ outer.length=97 := by decide +kernel

theorem fees : 12*(200*((4:Int)+18+4-27)+9-18)+2*(-141732) = -285972 ∧
    2*(2044+186240)-285972=(90596:Int) := by decide

def incoming : Rat :=
  let e := E612.Charges.edge 200 2690 13 2702 14
  (e/2+E612.Charges.half 200 2702 14 13+E612.Charges.U 200 13 1) /
    E612.Charges.rate 200

theorem singleFee : incoming=(2001869:Rat)/871 := by decide +kernel

def pressure : Rat :=
  let f := fun x:Rat => -x-475*199*199/(15*199+4*x+8)
  4*(1429-125)+599*(f 1429-f 125)/4
theorem bothFail : pressure=(8911120359454:Rat)/30420537 ∧
    2*(incoming+186240-pressure)+(69:Rat)/100*(2*pressure-285972)<0 ∧
    0<2*(incoming+186240)-285972 := by decide +kernel

theorem eachSeparate {F : Int → Int} {M : Int} (h : InnerLaw F 200 M) (p : 0<M) :
    (2001869+871*186240)*M < 871*(4*(1429-125)*M+4*599*(F 1429-F 125)) := by
  have t := lanes (t:=1) (by exact .inl ⟨rfl,rfl⟩) h
  simp only [Int.mul_one] at t
  omega

def line : List Label :=
  [(13,14,1),(15,13,1),(13,14,1),(13,14,1),(11,15,1),(12,14,1),(10,15,2),
   (8,16,2),(7,16,3),(7,15,4),(6,15,5),(5,15,6),(4,15,7),(3,15,8),(2,16,8),
   (2,15,10),(1,14,12)] ++ List.replicate 5 (1,14,13)

def m16 (x L : Int) : Bool := decide (0<x ∧ 0<L ∧ x+L+9<224 ∧ x+L+max x L<423)
def pairs : List Label → Int → Int → Int → Int → Bool
  | [],x,L,_,v => m16 x L && decide (x=3 ∧ L=187 ∧ v=0)
  | (p,q,w)::t,x,L,b,v =>
    let z := L+q-p
    let y := 423+p-x-L
    m16 x L && decide (0<p ∧ 0<q ∧ 0<w ∧ 0<y ∧
      q*x+p*y≤32*p*q ∧ q*z+w*y≤32*q*w ∧ (b=0 ∨ p*L+b*x≤32*p*b)) &&
    pairs t (x+w-q) z w (v-12*(16*(p+q+w-27)+9-q))

theorem obstruction : pairs line 186 3 0 (-1092)=true ∧
    E612.Mixed.reserve 16 186 3+(-1092)+E612.Mixed.reserve 16 187 3= -548 ∧
    135+295>32*15+(11-15)*cnt 135 11 := by decide +kernel

end E612.Spine.Examples
