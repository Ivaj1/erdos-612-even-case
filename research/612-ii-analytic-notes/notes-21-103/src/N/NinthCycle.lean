import NinthLedger
namespace E612.Ninth
open E612.Cycle
set_option maxHeartbeats 3400000
variable {n : Nat}
variable {r : Int} {a u : Seq}
theorem all {φ : Price} (s : Word r a u) (h : Covered r a u φ) (d : Period n a) (c : Period n u) :
    0≤sum n (E r a u) := by
  have d' (i k : Nat) : a (i+n+k)=a (i+k) := by rw [show i+n+k=i+k+n by omega,d]
  have c' (i k : Nat) : u (i+n+k)=u (i+k) := by rw [show i+n+k=i+k+n by omega,c]
  have m : Period n (mark r a) := by intro i; unfold mark; rw [d',d]
  have m' (i k : Nat) : mark r a (i+n+k)=mark r a (i+k) := by rw [show i+n+k=i+k+n by omega,m]
  have ep : Period n (E r a u) := by intro i; unfold E; rw [d',c',d',c']
  have ep' (i k : Nat) : E r a u (i+n+k)=E r a u (i+k) := by rw [show i+n+k=i+k+n by omega,ep]
  have lp : Period n (left r a u) := by
    intro i; unfold left; simp only [d',c',d i]; have := m i; grind
  have vp : Period n (lev φ r a) := by intro i; unfold lev; simp only [d',d i]; have := m i; grind
  have np : Period n (near r a u) := by intro i; unfold near; simp only [ep i]; have := m i; have := m' i 3; grind
  have fp : Period n (far r a u) := by intro i; unfold far; simp only [ep']; have := m i; have := m' i 3; grind
  have payAll := le n (pay s h)
  have useAll := le n (allocation s)
  rw [sub,rotate vp 3,add,add,add] at payAll
  rw [add,add,add,rotate lp 3,rotate np 2,rotate fp 1,rotate ep 2] at useAll
  grind

def body (a u : Seq) (r : Int) (i : Nat) := U r (a (i+1)) (u (i+1))
def back (a u : Seq) (r : Int) (i : Nat) := half r (a (i+1)) (u (i+1)) (a i)
def front (a u : Seq) (r : Int) (i : Nat) := half r (a (i+1)) (u (i+1)) (a (i+2))

theorem halves (s : Word r a u) (d : Period n a) (c : Period n u) :
    sum n (E r a u)=sum n (body a u r) := by
  have h : Period n (back a u r) := by
    intro i
    unfold back
    rw [show i+n+1=i+1+n by omega,d,c,d]
  have j : body a u r = fun i => back a u r i+front a u r i := by
    funext i
    exact (mass (s.triple i) s.hr (s.hu i)).symm
  change sum n (fun i => front a u r i+back a u r (i+1))=_
  rw [j,add,add,rotate h 1]; grind

def widths (a : Seq) (i : Nat) : Rat := a i

theorem identity (s : Word r a u) (d : Period n a) :
    sum n (body a u r)=2*(1+eps r)*(3-eps r)*(sum n (widths a)-(n:Rat)*8*r) := by
  have h : Period n (widths a) := by intro i; unfold widths; rw [d]
  have eq : body a u r=fun i => 2*(1+eps r)*
      (widths a i+widths a (i+1)+widths a (i+2)-(24*(r:Rat)-8)-eps r*widths a (i+1)) := by
    funext i
    have := congrArg (fun l : Int => (l:Rat)) (s.triple i)
    unfold body U X widths
    grind
  rw [eq,mul,sub,sub,add,add,const,mul,rotate h 1,rotate h 2]
  have k := (scaling s.hr).2.1
  have := congrArg (fun l => l*(n:Rat)) k
  have := congrArg (fun l => l*(n:Rat)*eps r) k
  grind

theorem from_price {φ : Price} (s : Word r a u) (h : Covered r a u φ) (d : Period n a) (c : Period n u) :
    (n:Rat)*8*r≤sum n (widths a) := by
  have h0 := all s h d c
  rw [halves s d c,identity s d] at h0
  obtain ⟨e,k,_⟩ := scaling s.hr
  have := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr s.hr) (Rat.le_of_lt e)
  have p := Rat.mul_pos (show 0<2*(1+eps r) by grind) (show 0<3-eps r by grind)
  have := Rat.le_of_mul_le_mul_left (a:=0) (b:=sum n (widths a)-(n:Rat)*8*r)
    (by grind) p
  grind


theorem mean {φ : Price} (bill : transfer r φ) (s : Word r a u) (d : Period n a) (c : Period n u) :
    (n:Rat)*8*r≤sum n (widths a) := from_price s (covered s bill) d c
end E612.Ninth
