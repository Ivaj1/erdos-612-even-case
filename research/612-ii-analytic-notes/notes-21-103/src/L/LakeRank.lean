import LakeDual
import ShoalCount
namespace E612.Lake
open Hill Bank Bridge
set_option maxHeartbeats 9200000
set_option linter.unusedVariables false
variable {r L x y z R p q w A B C D E F a b c d h k m n s t u v X Y Z U V I J M N : Int}

def pairs : List Shoal.Key := (List.range 11).flatMap fun i =>
  (List.range (11-i)).map fun (j : Nat) => ((i:Int)+14,(j:Int)+1)
theorem length : pairs.length=66 := by decide +kernel

theorem member : (q,p)∈pairs ↔ 14≤q ∧ 1≤p ∧ q+p≤25 := by
  unfold pairs
  simp only [List.mem_flatMap,List.mem_range,List.mem_map,Prod.mk.injEq]
  constructor
  · rintro ⟨i,f,j,g,u,v⟩;omega
  intro b
  exact ⟨(q-14).toNat,by omega,(p-1).toNat,by omega,by omega,by omega⟩

def good (r A B : Int) (e : Shoal.Key) := Shore.fit r e.1 A (B+e.1-e.2) e.2
noncomputable def index (r A B : Int) := Shoal.hits (good r A B) pairs

theorem ceiling : index r A B≤66 := by
  have := Shoal.countBound (good r A B) pairs
  unfold index;rw [length] at this;assumption

theorem advance (hr : 16≤r) (g : 1≤C) (h : 1≤B) (l : C≤A) (j : B≤D) :
    index r A B≤index r C D ∧ (index r A B=index r C D →
      ∀ p q w, eligible r C D p q w → eligible r A B p q w) := by
  obtain ⟨i,b⟩ := Shoal.compare (good r A B) (good r C D) pairs (by
    rintro ⟨q,p⟩ v f
    have := member.mp v
    exact Shore.better (p:=p) (w:=p) (Shore.enough hr (q:=q) (by omega)) (by omega) g l
      (show 1≤B+q-p by omega) (show 1≤D+q-p by omega) (by omega) (by omega) f)
  refine ⟨i,?_⟩
  intro e p q w v
  obtain ⟨t,f,g0⟩ := v
  have u := t
  unfold types at u
  have y := b (show index r C D≤index r A B by omega) (q,p) (member.mpr (by omega)) f
  refine ⟨t,y,?_⟩
  exact Shore.better (p:=w) (w:=w) (Shore.enough hr (q:=q) (by omega))
    (show 1≤D+q-p by omega) (show 1≤B+q-p by omega) (by omega)
    g (by omega) (by omega) (by omega) g0
end E612.Lake
