import AspenIntegral
namespace E612.Aspen
set_option maxHeartbeats 6000000
set_option maxRecDepth 12000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
open E612.Myrtle
variable {r L x y z R p q w i j k l u a b A B m v g h e f c X Y Z
  D H K M N J F V W C U S I T d s t n o : Int}


structure Span where
  left : Int
  right : Int
  deriving Repr

def Span.clip (d : Span) (a c : Int) : Span :=
  if a<0 then ⟨max d.left ((-c)/(-a)),d.right⟩ else
  if 0<a then ⟨d.left,min d.right (c/a+1)⟩ else
  if c<0 then ⟨0,0⟩ else d

def Span.keep (d : Span) (a b c : Int) :=
  if b<0 then d.clip (2*a-b) (2*c-120000*b) else d.clip a c
def Span.both (s : Span) (a b c d e f : Int) :=
  if 0<b ∧ e<0 then s.clip (b*d-e*a) (b*f-e*c) else s
def Span.trim (s : Span) (a b c i v : Int) :=
  if 0<b then s.clip (50*a-i*b) (50*c+v*b) else s

structure Dir where
  p : Int
  q : Int
  w : Int
  deriving Repr

def eligible (p q w : Int) : Bool :=
  0<speed p q w && (p+q+w>25 || 11≤q) && (p+q+w>24 || 13≤q)
def dirs : List Dir := (List.range 15).flatMap fun iq=>
  (List.range (15-iq)).flatMap fun ip=>
    (List.range (15-iq-ip)).filterMap fun (iw:Nat)=>
      let p:Int:=ip+1;let q:Int:=iq+10;let w:Int:=iw+1
      if eligible p q w then some ⟨p,q,w⟩ else none

def need (p q w k : Int) :=
  max (-45000*bill p q w) (300*k*speed p q w+3000*(q-w-4*(q-p)-15*bill p q w))
def charge (p q w k : Int) := -((-need p q w k)/speed p q w)
def reachX (p q w : Int) : Span :=
  let a:=q-p;let b:=q-2*p;let c:=budget p q w
  let d:= -w;let e:=q-2*w;let f:=budget w q p
  let o:Span:=⟨0,56000⟩
  let s:=(o.keep a b c).keep d e f
  (s.both a b c d e f).both d e f a b c

structure Strip where
  span : Span
  height : Int
  deriving Repr
def project (p q w k l b : Int) (m : Span) : Span :=
  let v:=100*l-10*b+1
  let i:=10+k
  let o:=reachX p q w
  let s:Span:=⟨max m.left o.left,min m.right o.right⟩
  let t:=s.trim 1 2 120000 i v
  let u:=t.trim (q-p) (q-2*p) (budget p q w) i v
  u.trim (-w) (q-2*w) (budget w q p) i v

def pick (k l b : Int) (m : Span) (d : Dir) : Option Strip :=
  let g:=charge d.p d.q d.w k
  if 0<g then
    let s:=project d.p d.q d.w k l b m
    if s.left<s.right then some ⟨s,g⟩ else none
  else none
def planks (k l b : Int) (m : Span) : List Strip :=
  let v:=dirs.filterMap (pick k l b m)
  if b≤110000 then ⟨m,300*k-1000⟩::v else v
def row (b : Int) :=
  planks 13 0 b ⟨0,14000⟩ ++ planks 10 420 b ⟨14000,28000⟩ ++ planks 6 1540 b ⟨28000,56000⟩

def addStrip (x : Strip) : List Strip → List Strip
  | [] => [x]
  | y::ys => if y.height<x.height then x::y::ys else
    if y.span.left≤x.span.left ∧ x.span.right≤y.span.right then y::ys else y::addStrip x ys
def order (b : Int) := (row b).foldr addStrip []
def high : List Strip → Int
  | [] => 0
  | t::ts => max t.height (high ts)
def weigh (a b : Int) : List Strip → Int
  | [] => 0
  | t::ts =>
    if b≤a then 0 else
    let x:=max a t.span.left
    let y:=min b t.span.right
    if x<y then (y-x)*high (t::ts)+weigh a x ts+weigh y b ts else weigh a b ts

def due (b : Int) := weigh 0 56000 (order b)
def next (b : Int) := 182500+(-due b)/3000
def iteration : Nat → Int
  | 0 => 0
  | n+1 => next (iteration n)

end E612.Aspen
