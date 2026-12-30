import MarshAxis
namespace E612.Marsh
open Large
set_option maxHeartbeats 7000000
set_option maxRecDepth 6000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

variable {r t p q w x y z b u g i n k R H P W D A L E F M V J C B a s d j m v l o : Int}

theorem bothEnds (g : Lane.tests r t p q w x b)
    (e : Lane.tests r t p q w (x-(n-1)*(q-w)) (b+(n-1)*(q-p)))
    (lo : 0≤i) (hi : i<n) :
    Lane.tests r t p q w (x-i*(q-w)) (b+i*(q-p)) := by
  unfold Lane.tests at *
  dsimp only at *
  obtain ⟨g0,g1,g2,g3,g4,g5,g6,g7,g8,g9⟩:=g
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9⟩:=e
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · have :=blend (x:=(x-0*(q-w))-1) (y:=((x-1*(q-w))-1)-((x-0*(q-w))-1)) (n:=n-1) lo (by omega) (by grind) (by grind)
    grind
  · have :=blend (x:=r*p-(x-0*(q-w))) (y:=(r*p-(x-1*(q-w)))-(r*p-(x-0*(q-w)))) (n:=n-1) lo (by omega) (by grind) (by grind)
    grind
  · have :=blend (x:=2*(t*(3*r-1))-(x-0*(q-w))) (y:=(2*(t*(3*r-1))-(x-1*(q-w)))-(2*(t*(3*r-1))-(x-0*(q-w)))) (n:=n-1) lo (by omega) (by grind) (by grind)
    grind
  · have :=blend (x:=(b+q-p+0*(q-p))-1) (y:=((b+q-p+1*(q-p))-1)-((b+q-p+0*(q-p))-1)) (n:=n-1) lo (by omega) (by grind) (by grind)
    grind
  · have :=blend (x:=r*w-(b+q-p+0*(q-p))) (y:=(r*w-(b+q-p+1*(q-p)))-(r*w-(b+q-p+0*(q-p)))) (n:=n-1) lo (by omega) (by grind) (by grind)
    grind
  · have :=blend (x:=2*(t*(3*r-1))-(b+q-p+0*(q-p))) (y:=(2*(t*(3*r-1))-(b+q-p+1*(q-p)))-(2*(t*(3*r-1))-(b+q-p+0*(q-p)))) (n:=n-1) lo (by omega) (by grind) (by grind)
    grind
  · have :=blend (x:=(t*(3*r-1)+p-x-b+0*(p-w))-1) (y:=((t*(3*r-1)+p-x-b+1*(p-w))-1)-((t*(3*r-1)+p-x-b+0*(p-w))-1)) (n:=n-1) lo (by omega) (by grind) (by grind)
    grind
  · have :=blend (x:=2*(t*(3*r-1))-(t*(3*r-1)+p-x-b+0*(p-w))) (y:=(2*(t*(3*r-1))-(t*(3*r-1)+p-x-b+1*(p-w)))-(2*(t*(3*r-1))-(t*(3*r-1)+p-x-b+0*(p-w)))) (n:=n-1) lo (by omega) (by grind) (by grind)
    grind
  · have :=blend (x:=2*r*p*q-q*((x-0*(q-w))+p-1)-p*(t*(3*r-1)+p-x-b+0*(p-w))) (y:=(2*r*p*q-q*((x-1*(q-w))+p-1)-p*(t*(3*r-1)+p-x-b+1*(p-w)))-(2*r*p*q-q*((x-0*(q-w))+p-1)-p*(t*(3*r-1)+p-x-b+0*(p-w)))) (n:=n-1) lo (by omega) (by grind) (by grind)
    grind
  · have :=blend (x:=2*r*w*q-q*((b+q-p+0*(q-p))+w-1)-w*(t*(3*r-1)+p-x-b+0*(p-w))) (y:=(2*r*w*q-q*((b+q-p+1*(q-p))+w-1)-w*(t*(3*r-1)+p-x-b+1*(p-w)))-(2*r*w*q-q*((b+q-p+0*(q-p))+w-1)-w*(t*(3*r-1)+p-x-b+0*(p-w)))) (n:=n-1) lo (by omega) (by grind) (by grind)
    grind

structure Row where
  p : Int
  q : Int
  w : Int
  n : Int

def Row.dx (a : Row) := a.n*(a.q-a.w)
def Row.dy (a : Row) := a.n*(a.q-a.p)
def Row.loss (a : Row) (t : Int) := a.n*(3*t-a.p-a.q-a.w)
def Row.ready (a : Row) (r t x b : Int) :=
  1≤a.p ∧ 1≤a.q ∧ 1≤a.w ∧ 1≤a.n ∧ Lane.tests r t a.p a.q a.w x b ∧
  Lane.tests r t a.p a.q a.w (x-(a.n-1)*(a.q-a.w)) (b+(a.n-1)*(a.q-a.p))

theorem row {a : Row} (h : a.ready r t x b) :
    Walk r t x b (x-a.dx) (b+a.dy) (-(a.loss t)) := by
  obtain ⟨e,f,g,h,j,k⟩:=h
  rw [show -(a.loss t)=a.n*(a.p+a.q+a.w-3*t) by unfold Row.loss;grind]
  exact Lane.series e f g h rfl rfl (fun i l d=>bothEnds j k l d)

def ready (r t x b : Int) : List Row → Prop
  | [] => True
  | a::l => a.ready r t x b ∧ ready r t (x-a.dx) (b+a.dy) l

def span : List Row → Int
  | [] => 0
  | a::l => a.dx+a.dy+span l

def total (t : Int) : List Row → Int
  | [] => 0
  | a::l => a.loss t+total t l

theorem chain {xs : List Row} (w : xs≠[]) (e : ready r t x b xs)
    (f : x-b=span xs) : ∃ y, Walk r t x b y y (-(total t xs)) := by
  induction xs generalizing x b with
  | nil => contradiction
  | cons a l ih =>
    rw [ready] at e
    rw [span] at f
    rw [total]
    have c:=row e.1
    by_cases h : l=[]
    · subst l
      rw [span] at f
      rw [total,Int.add_zero]
      rw [show b+a.dy=x-a.dx by omega] at c
      exact ⟨_,c⟩
    obtain ⟨y,v⟩:=ih h e.2 (by omega)
    rw [show -(a.loss t+total t l)=-(a.loss t)+ -(total t l) by omega]
    exact ⟨y,c.join v⟩

theorem close {xs : List Row} (w : xs≠[]) (e : ready r t (D+H) H xs)
    (f : D=span xs) (z : g=total t xs)
    (hr : 360≤r) (ht : 11≤t) (hp : 2≤P) (hh : 1≤H) (hb : H≤r)
    (l : 2*(D+H)+(P-1)*k=t*(3*r-1)+1-H)
    (a : 0≤t*(3*r-1)+1-3*H-2*D)
    (v : t*(3*r-1)+1-D-2*H≤(2*r-H)*P)
    (u : t*(3*r-1)-H+P≤2*r*P)
    (y : (2*P+1-3*t)*(t*(3*r-1)+1-3*H-2*D)≤(P-1)*(t-4+2*g)) :
    Counter r t := by
  obtain ⟨o,h⟩:=chain w e (by omega)
  rw [←z] at h
  have tt:=Int.mul_le_mul_of_nonneg_right ht (show 0≤3*r-1 by omega)
  have setup : Seat.Setup r t P H (t*(3*r-1)+1-H) := by constructor <;> omega
  have eq : t*(3*r-1)+1-3*H-2*D=(P-1)*k := by omega
  rw [eq] at a y
  have k0 : 0≤k := Int.le_of_mul_le_mul_left (by rw [Int.mul_zero];exact a) (show 0<P-1 by omega)
  have yy : (2*P+1-3*t)*k≤t-4+2*g := by
    apply Int.le_of_mul_le_mul_left _ (show 0<P-1 by omega)
    grind
  exact Lane.close setup k0 l (by omega) (by omega) h
end E612.Marsh
