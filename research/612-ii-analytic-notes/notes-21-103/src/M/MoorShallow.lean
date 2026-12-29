import MoorRule
namespace E612.Moor
set_option maxHeartbeats 3200000
set_option linter.unusedVariables false
variable {r x y b p q w m u v k f g l a j z h d s t e i n o : Int}
variable {A B C D E F L R X Y Z U V I J K M N P Q W : Int}

def shallow (r b : Int) : List Piece :=
  [⟨324*r+46*b,2420,2320⟩,
   ⟨989*r-26*b,2420,2685⟩,
   ⟨1031*r+71*b,2420,2040⟩,
   ⟨1736*r+66*b,2420,2320⟩,
   ⟨2319*r-8*b,1630,2685⟩,
   ⟨2666*r+90*b,2420,2040⟩,
   ⟨3215*r+104*b,1810,2320⟩,
   ⟨3751*r,840,2685⟩,
   ⟨3936*r+97*b,3000,0⟩,
   ⟨4303*r+37*b,2000,0⟩,
   ⟨4387*r,1960,2040⟩,
   ⟨4701*r+133*b,2000,0⟩,
   ⟨5001*r,1130,2320⟩,
   ⟨5145*r+47*b,2000,0⟩,
   ⟨5251*r,50,2685⟩,
   ⟨5643*r+131*b,2000,0⟩,
   ⟨8500*r,1000,0⟩]

theorem shallowWorks (h : Shift r b) (i : 4*b≤9*r) : Works r b 0 (shallow r b) := by
  unfold Shift at h
  simp only [shallow,Works]
  refine ⟨by omega,?_,?_⟩
  · intro j u v;constructor <;> omega
  refine ⟨by omega,?_,?_⟩
  · intro j u v;constructor <;> omega
  refine ⟨by omega,?_,?_⟩
  · intro j u v;constructor <;> omega
  refine ⟨by omega,?_,?_⟩
  · intro j u v;constructor <;> omega
  refine ⟨by omega,?_,?_⟩
  · intro j u v;constructor <;> omega
  refine ⟨by omega,?_,?_⟩
  · intro j u v;constructor <;> omega
  refine ⟨by omega,?_,?_⟩
  · intro j u v;constructor <;> omega
  refine ⟨by omega,?_,?_⟩
  · intro j u v;constructor <;> omega
  refine ⟨by omega,?_,?_⟩
  · intro j u v;constructor <;> omega
  refine ⟨by omega,?_,?_⟩
  · intro j u v;constructor <;> omega
  refine ⟨by omega,?_,?_⟩
  · intro j u v;constructor <;> omega
  refine ⟨by omega,?_,?_⟩
  · intro j u v;constructor <;> omega
  refine ⟨by omega,?_,?_⟩
  · intro j u v;constructor <;> omega
  refine ⟨by omega,?_,?_⟩
  · intro j u v;constructor <;> omega
  refine ⟨by omega,?_,?_⟩
  · intro j u v;constructor <;> omega
  refine ⟨by omega,?_,?_⟩
  · intro j u v;constructor <;> omega
  refine ⟨by omega,?_,?_⟩
  · intro j u v;constructor <;> omega
  trivial

theorem shallowLeaves (h : Shift r b) (i : 4*b≤9*r) :
    Leaves r b 0 (40175000*r+full Piece.head 0 (shallow r b)) (shallow r b) := by
  unfold Shift at h
  simp only [shallow,Leaves,full,Space]
  repeat' first | apply And.intro | omega

end E612.Moor
