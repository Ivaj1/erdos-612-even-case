import Odd.StripFaces
/-! An integer decision tree for the bounded slope checks. Left and right
subtrees may share code. A malformed hint can only make a check fail. -/
namespace E612.Odd.Cross.Strip.Mesh
set_option maxHeartbeats 3200000
def H (s : Params) := 3*s.r-1

def bump (l u k v q : ℕ) := max (2*u*q-3*l*l)
  (2*u*q+3*(q-l)*(if l≤q then v else k)-(3*q*q+3*(l-q)*k))

def noAt (s : Params) (l u q e x z : ℕ) : Bool :=
  let pos := x+z+2*q*unit
  let neg := 3*s.t*unit
  decide (H s*(u*(pos-neg))+unit*e < H s*(q*x+l*(neg-pos)))

def away (s : Params) (a b c : Point) (l u k v q : ℕ) :=
  let e := bump l u k v q
  noAt s l u q e a.x a.z && noAt s l u q e b.x b.z && noAt s l u q e c.x c.z

def swap (a : Point) : Point := ⟨a.z,a.x,a.h⟩

def err1 (p q w : ℕ) := max (p*(2*q)-3*p*p) (2*p*q+3*w*q-(3*q*q+3*w*p))
def err3 (p q w : ℕ) :=
  let m := p+w
  max (3*(q*p+m*q)-(3*(q*q+m*p)+m*q)) (3*(q*w+m*q)-(3*(q*q+m*w)+m*q))

def dualAt (s : Params) (p q w i j k : ℕ) (a : Point) : Bool :=
  let m := i*p+j*w+k*(p+w)
  let e := i*err1 p q w+j*err1 w q p+k*err3 p q w
  decide (H s*(m*(a.x+a.z+2*q*unit))+unit*e <
    H s*(m*(3*s.t*unit)+q*((i+k)*a.x+(j+k)*a.z)))

def separate (s : Params) (a b c : Point) (p q w data : ℕ) : Bool :=
  let i := data%2^48
  let j := data/2^48%2^48
  let k := data/2^96%2^48
  dualAt s p q w i j k a && dualAt s p q w i j k b && dualAt s p q w i j k c

def tree (s : Params) (a b c : Point) (t : Tail) (q : ℕ) :
    ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | 0,_,_,_,_,_ => false
  | fuel+1,l,u,k,v,n =>
    let tag := n%8
    if tag=0 then decide (test s t l q k)
    else if tag=1 then away s a b c l u k v q
    else if tag=2 then away s (swap a) (swap b) (swap c) k v l u q
    else if tag=3 then (l==u && k==v) &&
      ((l+k==q && decide (2*q≤3*s.t)) || separate s a b c l q k (n/8))
    else
      let m := n/8%64
      let d := n/512%1024
      let left := n/524288
      let right := left/2^d
      if tag=4 then tree s a b c t q fuel l m k v left &&
        tree s a b c t q fuel (m+1) u k v right
      else tree s a b c t q fuel l u k m left &&
        tree s a b c t q fuel l u (m+1) v right

def rows (s : Params) (a b c : Point) (t : Tail) : ℕ → ℕ → ℕ → Bool
  | 0,_,_ => false
  | fuel+1,q,n =>
    if n=0 then decide (s.stop≤q) || decide (test s t 1 q 1)
    else tree s a b c t q 24 1 (s.stop-1) 1 (s.stop-1) (n/2048) &&
      rows s a b c t fuel (q+1) (n/2048/2^(n%2048))

def checked (s : Params) (n hint : ℕ) : Bool :=
  let a := unpack n
  let b := unpack (n/(base^3))
  let c := unpack (n/(base^6))
  rows s a b c (tri a b c) 62 6 hint
end E612.Odd.Cross.Strip.Mesh
