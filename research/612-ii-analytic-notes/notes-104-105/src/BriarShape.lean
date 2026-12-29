import BriarCuts
namespace E612.Briar
open HalfCore Large
set_option maxHeartbeats 3000000
set_option maxRecDepth 6000
set_option linter.unusedVariables false
variable {r d t x y z u v w p q h f g s b c : Int} {i k n j m : Nat}
variable {H L A X : Seq}

theorem shape (a : Fit r d H L A X k) (len : i+n≤k) (pos : 0<gain H L i n) :
    ∃ m : Nat, n=3*m+1 := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    match n with
    | 0 => have :=(ends a len pos).1;omega
    | 1 => exact ⟨0,rfl⟩
    | 2 =>
      have b:=five a.rank (a.lo (i+1) (by omega)) (a.hi i (by omega)) (a.hi (i+1) len)
        (a.neg i (by omega)) (a.pos i (by omega)) (a.pos (i+1) len) (a.neg (i+2) len)
        (a.odd i (by omega)) (a.even i (by omega)) (a.odd (i+1) len)
      rw [gain,gain,gain,show i+1+1=i+2 by omega] at pos;omega
    | j+3 =>
      have b:=(shorter a len pos).2
      obtain ⟨m,w⟩:=ih j (by omega) (by omega) (by omega)
      exact ⟨m+1,by omega⟩

theorem aligned (a : Fit r d H L A X k) (len : i+(3*m+1)≤k)
    (pos : 0<gain H L i (3*m+1)) (idx : j≤m) :
    gain H L i (3*m+1)+2*m ≤ H (i+3*j)-L (i+3*j)-L (i+3*j+1) := by
  induction m generalizing i j with
  | zero =>
    rw [show j=0 by omega]
    simp [gain];omega
  | succ m ih =>
    rw [show 3*(m+1)+1=3*m+1+3 by omega] at len pos ⊢
    obtain ⟨b,c⟩:=shorter a len pos
    cases j with
    | zero =>
      have :=ih (i:=i) (j:=0) (by omega) (by omega) (by omega)
      omega
    | succ j =>
      have z:=ih (i:=i+3) (j:=j) (by omega) (by omega) (by omega)
      rw [show i+3+3*j=i+3*(j+1) by omega] at z
      omega

theorem spine (a : Fit r d H L A X k) (len : i+n≤k) (pos : 0<gain H L i n) :
    ∃ m : Nat, n=3*m+1 ∧
      ∀ j : Nat, j≤m →
        gain H L i n+2*m ≤ H (i+3*j)-L (i+3*j)-L (i+3*j+1) := by
  obtain ⟨m,rfl⟩:=shape a len pos
  exact ⟨m,rfl,fun _ h=>aligned a len pos h⟩
end E612.Briar
