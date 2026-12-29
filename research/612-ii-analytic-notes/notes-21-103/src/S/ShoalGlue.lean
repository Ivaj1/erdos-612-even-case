import ShoalCover
namespace E612.Shoal
open Bridge Hill Bank Shore
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false
variable {r L x y z R p q w A B C D : Int} {n k i j : Nat} {a b t : Series}

theorem put {u v : List Move}
    (f : Follows r x z A B u) (g : Follows r C D x z v) :
    Follows r C D A B (u++v) := by
  induction u generalizing A B with
  | nil =>
    rw [Follows] at f
    obtain ⟨rfl,rfl,_⟩:=f
    exact g
  | cons e u ih =>
    rw [Follows] at f
    rw [List.cons_append,Follows]
    exact ⟨f.1,f.2.1,ih f.2.2⟩

theorem costs (u v : List Move) : blocks (u++v)≤blocks u+blocks v := by
  induction u with
  | nil => simp [blocks]
  | cons e u ih =>
    cases u with
    | nil =>
      cases v with
      | nil => simp [blocks]
      | cons f v =>
        rw [List.cons_append,List.nil_append,blocks,blocks]
        split <;> omega
    | cons f u =>
      rw [List.cons_append,List.cons_append,blocks,blocks]
      rw [List.cons_append] at ih;omega

theorem rowJoin (a b t : Series) (i k n : Nat) :
    row a b t i (k+n)=row a b t i k++row a b t (i+k) n := by
  induction k generalizing i with
  | zero => simp [row]
  | succ k ih =>
    rw [show k+1+n=k+n+1 by omega,row,ih,row,List.cons_append]
    rw [show i+1+k=i+(k+1) by omega]

theorem unit (s : Trail r n a b t) (h : i<n) :
    Follows r (a (i+1)) (b (i+1)) (a i) (b i) [mode a b t i] := by
  rw [Follows,Follows]
  simp only [mode,Move.dx,Move.dy]
  rw [show b i+(t i-(b i+t i-b (i+1)))=b (i+1) by omega,
    show a i-(t i-(a (i+1)+t i-a i))=a (i+1) by omega]
  exact ⟨(s.on i (by omega)).2.1,s.go i h,rfl,rfl,(s.on _ h).2.1⟩

def changeRun (r : Int) (a b t : Series) (i j k : Nat) :=
  i≤j ∧ ∃ u, List.Perm (row a b t i (j+1-i)) u ∧ blocks u≤k ∧
     Follows r (a (j+1)) (b (j+1)) (a i) (b i) u

theorem singlePiece (s : Trail r n a b t) (v : Piece r a b t i j) (m : j<n) :
    changeRun r a b t i j 15 := by
  obtain ⟨h,_,y⟩:=v
  refine ⟨h,?_⟩
  rcases y with rfl|⟨k,u,l,p,f,_,_,_,g⟩
  · rw [show i+1-i=1 by omega]
    exact ⟨[mode a b t i],by simp [row],by rw [blocks];omega,unit s m⟩
  let x:=mode a b t i
  let z:=mode a b t j
  refine ⟨([x]++u)++[z],?_,?_,put (put (unit s (by omega)) f) (unit s m)⟩
  · rw [show j+1-i=1+(k+1) by omega,rowJoin,rowJoin a b t (i+1) k 1,l]
    rw [List.append_assoc]
    exact List.Perm.append (List.Perm.refl _) (List.Perm.append p (List.Perm.refl _))
  have :=costs ([x]++u) [z]
  have :=costs [x] u
  have : blocks [z]=1 := by rw [blocks]
  have : blocks [x]=1 := by rw [blocks]
  omega

theorem glue (s : Trail r n a b t) (w : Cover r a b t i j k) (m : j<n) :
    changeRun r a b t i j (15*k) := by
  induction w with
  | last p => exact singlePiece s p m
  | @more i j l k p v ih =>
    obtain ⟨e,u,z,g,f⟩:=ih m
    obtain ⟨q,x,y,h,a1⟩:=singlePiece s p (by omega)
    refine ⟨by omega,x++u,?_,?_,put a1 f⟩
    · rw [show l+1-i=(j+1-i)+(l+1-(j+1)) by omega,rowJoin,show i+(j+1-i)=j+1 by omega]
      exact List.Perm.append y z
    have :=costs x u;omega

theorem assembled (hr : 16≤r) (s : Normal r n a b t)
    (lo : i≤j) (m : j+1<n)
    (h : ∀ k, i≤k → k≤j+1 → 14≤t k)
    (f : ∀ k, i≤k → k≤j → (mode a b t k).fee≤1) :
    changeRun r a b t i j 2115 := by
  obtain ⟨k,v,w⟩:=compress hr s lo m h f
  obtain ⟨e,u,z,g,l⟩:=glue s.line w (by omega)
  exact ⟨e,u,z,by omega,l⟩
end E612.Shoal
