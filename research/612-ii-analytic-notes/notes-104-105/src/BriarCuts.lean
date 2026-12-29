import BriarBank
namespace E612.Briar
open HalfCore Large
set_option maxHeartbeats 3000000
set_option maxRecDepth 6000
set_option linter.unusedVariables false
variable {r d t x y z u v w p q h f g s b c : Int} {i k n j m : Nat}
variable {H L A X : Seq}

theorem peelLeft (a : Fit r d H L A X k) (len : i+(n+3)≤k)
    (dom : L i+L (i+1)≤H i) :
    gain H L i (n+3)+2≤gain H L (i+3) n := by
  have :=twice (read a (i:=i) (by omega)) dom
  rw [gain,gain,gain,show i+1+1=i+2 by omega,show i+2+1=i+3 by omega];omega

theorem peelRight (a : Fit r d H L A X k) (len : i+(n+3)≤k)
    (dom : L (i+n+2)+L (i+n+3)≤H (i+n+2)) :
    gain H L i (n+3)+2≤gain H L i n := by
  have :=twice (rear a (i:=i+n) (by omega)) (by omega)
  rw [back,back,back,show i+(n+2)=i+n+2 by omega,show i+(n+1)=i+n+1 by omega,
    show i+n+1+1=i+n+2 by omega,show i+n+2+1=i+n+3 by omega];omega

theorem ends (a : Fit r d H L A X k) (len : i+n≤k) (pos : 0<gain H L i n) :
    1≤n ∧ L i+L (i+1)<H i ∧ L (i+n-1)+L (i+n)<H (i+n-1) := by
  induction n using Nat.strongRecOn generalizing i with
  | ind n ih =>
    match n with
    | 0 => have :=a.lo i (by omega);rw [gain] at pos;omega
    | 1 => rw [gain,gain] at pos;rw [Nat.add_sub_cancel];omega
    | 2 =>
      have b:=five a.rank (a.lo (i+1) (by omega)) (a.hi i (by omega)) (a.hi (i+1) len)
        (a.neg i (by omega)) (a.pos i (by omega)) (a.pos (i+1) len) (a.neg (i+2) len)
        (a.odd i (by omega)) (a.even i (by omega)) (a.odd (i+1) len)
      rw [gain,gain,gain,show i+1+1=i+2 by omega] at pos;omega
    | j+3 =>
      rcases polar a (i:=i) (n:=j+1) (by omega) pos with b|b
      · have e:=peelLeft a len (by omega)
        have z:=ih j (by omega) (i:=i+3) (by omega) (by omega)
        rw [show i+3+j=i+(j+3) by omega] at z;omega
      · rw [show i+(j+1)+1=i+j+2 by omega,show i+(j+1)+2=i+j+3 by omega] at b
        have e:=peelRight a len (by omega)
        have z:=ih j (by omega) (i:=i) (by omega) (by omega)
        rw [show i+(j+3)-1=i+j+2 by omega,show i+(j+3)=i+j+3 by omega];omega

theorem shorter (a : Fit r d H L A X k) (len : i+(n+3)≤k)
    (pos : 0<gain H L i (n+3)) :
    gain H L i (n+3)+2≤gain H L (i+3) n ∧ gain H L i (n+3)+2≤gain H L i n := by
  obtain ⟨_,v,w⟩:=ends a len pos
  rw [show i+(n+3)-1=i+n+2 by omega,show i+(n+3)=i+n+3 by omega] at w
  exact ⟨peelLeft a len (by omega),peelRight a len (by omega)⟩
end E612.Briar
