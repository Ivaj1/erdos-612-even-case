import JettyLocal
namespace E612.Jetty
open Bridge Hill Bank Reef Shore
set_option maxHeartbeats 4500000
set_option linter.unusedVariables false
variable {r L x y z R p q w A B C D I J M N : Int} {n k i j : Nat} {a b t : Series}

def node (r A B : Int) := 1≤B ∧ B≤A ∧ sector r A B
def route (r H X Y : Int) := ∀ A B C D, node r A B → node r C D →
    A-C≤X → D-B≤Y → ∃ N, Road r upper A B C D (3*H+(C-D)-(A-B)) N

theorem append {H H' X X' Y Y' : Int} (a : route r H X Y) (b : route r H' X' Y')
    (v : Y≤X) (l : 0≤Y) (u : 0≤Y') (w : 0≤X') :
    route r (H+H') (X+X') (Y+Y') := by
  intro A B C D n m h k
  let T:=max 1 (D-Y')
  let P:=max T (A-X)
  have j : node r P T := by
    unfold node sector at n m ⊢
    unfold P T;omega
  have :=m.1;have s:=n.1;have :=m.2.1
  obtain ⟨i,g⟩ := a A B P T n j (by unfold P;omega) (by unfold T;omega)
  obtain ⟨k,f⟩ := b P T C D j m (by unfold P T;omega) (by unfold T;omega)
  have z:= Bank.chain g f
  rw [show 3*H+(P-T)-(A-B)+(3*H'+(C-D)-(P-T)) =
        3*(H+H')+(C-D)-(A-B) by omega] at z
  exact ⟨_,z⟩

theorem left (hr : 16≤r) (e : 14≤q) (ha : 1≤A) (hd : 1≤D) (g : 2*A≤27*r-10)
    (z : 14≤p ∨ 15≤q ∧ 13≤p ∨ 63≤q ∧ 8≤p) : fit r q A D p := by
  have w:=enough hr e
  rcases z with h|⟨f,h⟩|⟨f,h⟩
  · by_cases u : q=14
    · exact better w ha ha (by omega) hd hd (by omega) (by omega) (base hr e hd)
    exact better w ha ha (by omega) hd hd (by omega) (by omega)
      (thirteen hr (by omega) ha hd (by omega))
  · exact better w ha ha (by omega) hd hd (by omega) (by omega)
      (thirteen hr f ha hd (by omega))
  exact loadAt hr f ha hd g (by omega) (by intro l;omega)

theorem right (hr : 16≤r) (e : 14≤q) (ha : 1≤A) (hd : 1≤D) (g : 2*D≤14*r-9)
    (c : D≤C) (z : 7≤C+q-A ∨ 63≤q ∧ 5≤C+q-A) : fit r q D A (C+q-A) := by
  have u:=enough hr e
  rcases z with h|⟨l,h⟩
  · by_cases b : D≤A
    · exact better u hd hd (by omega) ha ha h (by omega) (seven hr e hd b (by omega))
    exact better u hd hd (by omega) ha ha (by omega) (by omega) (base hr e ha)
  exact better u hd hd (by omega) ha ha h (by omega)
    (loadAt hr l hd ha (by omega) (by decide : (4:Int)≤5) (by intro _;omega))
end E612.Jetty
