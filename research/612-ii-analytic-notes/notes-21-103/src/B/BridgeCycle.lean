import BridgeWindow
namespace E612.Bridge
open Harbor
open E612.Cycle
open scoped Classical
set_option maxHeartbeats 4500000
set_option linter.unusedVariables false
variable {T r L x y z R p q w : Int} {a u : Harbor.Seq} {M : Nat → Prop} {n : Nat} {g : Nat → Rat}

theorem totalPaid (s : Word T r a u) (w : Apart M) (bc : Covers T r a M)
    (m : Period n M) (gp : Period n g) (h : Terms T r a u M g) (d : Period n a) (c : Period n u) :
    0≤sum n (E T r a u) := by
  have d' (i k : Nat) : a (i+n+k)=a (i+k) := by rw [show i+n+k=i+k+n by omega,d]
  have c' (i k : Nat) : u (i+n+k)=u (i+k) := by rw [show i+n+k=i+k+n by omega,c]
  have m' (i k : Nat) : M (i+n+k)=M (i+k) := by rw [show i+n+k=i+k+n by omega,m]
  have ep : Period n (E T r a u) := by intro i; unfold E; rw [d',c',d',c']
  have ep' (i k : Nat) : E T r a u (i+n+k)=E T r a u (i+k) := by rw [show i+n+k=i+k+n by omega,ep]
  have lp : Period n (payL M T r a u) := by
    intro i; unfold payL; simp only [d',c',d i]; have := m i; grind
  have vp : Period n (amount M r g) := by intro i; unfold amount; rw [gp];have := m i;grind
  have np : Period n (payN M T r a u) := by intro i; unfold payN; simp only [ep i]; have := m i; have := m' i 3; grind
  have fp : Period n (payD M T r a u) := by intro i; unfold payD; simp only [ep']; have := m i; have := m' i 3; grind
  have payAll := le n (settle s h)
  have useAll := le n (assign w bc s)
  rw [sub,rotate vp 3,add,add,add] at payAll
  rw [add,add,add,rotate lp 3,rotate np 2,rotate fp 1,rotate ep 2] at useAll
  grind

theorem fromTerms (s : Word T r a u) (w : Apart M) (bc : Covers T r a M)
    (m : Period n M) (gp : Period n g) (h : Terms T r a u M g) (d : Period n a) (c : Period n u) :
    (n:Rat)*T*r≤sum n (widths a) := by
  have h0 := totalPaid s w bc m gp h d c
  rw [halves s d c,Harbor.identity s d] at h0
  obtain ⟨e,k,_⟩ := scaling s.hr
  have := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr s.hr) (Rat.le_of_lt e)
  have p := Rat.mul_pos (show 0<2*(1+eps r) by grind) (show 0<3-eps r by grind)
  have := Rat.le_of_mul_le_mul_left (a:=0) (b:=sum n (widths a)-(n:Rat)*T*r)
    (by grind) p
  grind



theorem fromWide (s : Word T r a u) (gp : Period n g) (h : Terms T r a u (wide T r a) g)
    (d : Period n a) (c : Period n u) : (n:Rat)*T*r≤sum n (widths a) := by
  obtain ⟨w,bc,m⟩ := widen s d
  exact fromTerms s w bc m gp h d c
end E612.Bridge
