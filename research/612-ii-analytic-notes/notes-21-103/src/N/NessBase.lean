import BurrEnd
namespace E612.Ness
set_option maxHeartbeats 3200000
set_option linter.unusedVariables false
variable {r x y b p q w m u v k f g l a j z h d s t e i n o : Int}
variable {A B C D E F L R X Y Z U V I J K M N P Q W : Int}
variable {θ : Int}

def Shift (r b : Int) := 1000000000≤r ∧ -14*r≤b
def Price (r b θ : Int) := (θ=51 ∧ b≤3*r) ∨ (θ=37 ∧ 3*r≤b)
def cap (θ : Int) := if θ=51 then (40040000:Int) else 35480000
def Floor (r b x h : Int) :=
  0≤x ∧ x≤8500*r ∧ 49000*r-5*x≤h+1000*b ∧
  215000*r-14*x≤5*(h+1000*b) ∧ 25000*r≤h+1000*b
def Touch (r b x h : Int) :=
  h+1000*b≤49000*r-5*x ∨ 5*(h+1000*b)≤215000*r-14*x ∨
    h+1000*b≤25000*r

structure Cut (r b x y : Int) : Prop where
  phase : Shift r b
  low : Floor r b x (2*x+15*y)
  pos : 0≤y

structure Fit (r b x y p q w : Int)  : Prop extends Cut r b x y where
  hp : 1≤p
  hw : 1≤w
  hq : 11≤q
  top : p+q+w≤30
  first : q=11 → 29≤p+q+w
  second : q≤13 → 28≤p+q+w
  left : q*(x+y)≤p*(x+2*y+1000*r*(2*q-27))+100*r
  right : q*y≤w*(x+2*y+1000*r*(2*q-27))+100*r
  tight : p+q+w≤27 →
    q*(x+y)≤p*(x+2*y+1000*r*(2*q-27))+10*r ∧
    q*y≤w*(x+2*y+1000*r*(2*q-27))+10*r



def Pay (θ f g p q w : Int) :=
  f*(2*q-p-w)≤1000*(θ*(p+q+w-27)-2*(q-w)+13*(q-p)) ∧
  1000*θ*(27-p-q-w)≤g*(2*q-p-w)

def plane (c k : Int) := (c=49 ∧ k=5000) ∨ (c=43 ∧ k=2800) ∨ (c=25 ∧ k=0)
def bend (r b x : Int) := 11*(49000*r-5*x-1000*b)≤37*x-54000*r+2500*r ∧
   11*(215000*r-14*x-5000*b)≤5*(37*x-54000*r+2500*r) ∧
   11*(25000*r-1000*b)≤37*x-54000*r+2500*r

def grade (r b : Int) : Int := if b≤-7*r then 4000 else if b≤-r then 3500 else 3000

def diff (F : Int → Int) (x : Int) := F (x+1)-F x

structure Rule (r b θ : Int) where
  fee : Int → Int
  mass : Int → Int
  shift : Shift r b
  rate : Price r b θ
  unit : ∀ x, 0≤x → x<8500*r →
     -11000≤diff fee x ∧ diff fee x≤grade r b ∧ 0≤diff mass x ∧ diff mass x≤16000 ∧
     (r<b → 5251*r≤x → diff fee x≤1000) ∧ (bend r b x → diff fee x≤0)
  small : ∀ k j y p q w, 0<k → Fit (k*r) (k*b) (k*j) y p q w →
     Pay θ (diff fee j) (diff mass j) p q w
  whole : ∀ c k, plane c k → ∃ W : Int → Int,
    (∀ x, 0≤x → x<8500*r → -diff fee x≤diff W x ∧ diff mass x-k≤diff W x) ∧
    1000000*(c*r-b)+W (8500*r)-W 0 ≤ cap θ*r

def scalar := ∀ r b θ, Shift r b → Price r b θ → Nonempty (Rule r b θ)

theorem peak (Q : Rule r b θ) (u : 0≤x) (v : x≤8500*r) (e : Touch r b x h) :
    1000*h+Q.fee x-Q.fee (8500*r)+Q.mass x-Q.mass 0≤cap θ*r := by
  obtain ⟨a,k,m,le⟩ : ∃ a k, plane a k ∧ 1000*h≤1000000*(a*r-b)-k*x := by
    rcases e with e|e|e
    · exact ⟨49,5000,Or.inl ⟨rfl,rfl⟩,by omega⟩
    · exact ⟨43,2800,Or.inr (Or.inl ⟨rfl,rfl⟩),by omega⟩
    exact ⟨25,0,Or.inr (Or.inr ⟨rfl,rfl⟩),by omega⟩
  obtain ⟨W,t,f⟩:=Q.whole a k m
  have g:=Burr.cumulative (fun j=>Q.mass j-W j) (s:=1) (t:=k) u (by
    intro i p q
    have :=(t i p (by omega)).2;unfold diff at this;omega)
  have l:=Burr.cumulative (fun j=>Q.fee j+W j) (s:= -1) (t:=0) v (by
    intro i p q
    have :=(t i (by omega) q).1;unfold diff at this;omega)
  grind
end E612.Ness
