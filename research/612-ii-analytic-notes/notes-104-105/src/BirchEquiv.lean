import BirchCircle
namespace E612.Birch
open Large HalfCore Quoin Beach
set_option maxHeartbeats 4500000
set_option maxRecDepth 6000
set_option linter.unusedVariables false
variable {r d t p q w x y z k e : Int} {i n j m : Nat}
variable {A B C X Y Z J K S : Pt}
variable {v u : Nat → Pt} {a b : Seq}

theorem realize (h : Pairs r t n v) (g : Budget r t n v a) (e : allFunded r v a)
    (f : total (cost v a) 0 n<t*r*n) : Counter r t := by
  obtain ⟨u,w⟩:=build h g
  have p:=periodic h g w
  have j:=(iffPaid h g w).mpr e
  have s (i : Nat):= (w.up i).fresh
  refine ⟨n,fun i=>(u i).a,fun i=>(u i).u,h.pos,
    fun i=>congrArg Pt.a (p i),fun i=>congrArg Pt.u (p i),
    fun i=>⟨(s i).1,(s i).2.1⟩,fun i=>(s i).2.2.1,fun i=>(j i).2.1,
    fun i=>⟨_,(s (i+1)).2.2.2.2.2.1,(s (i+1)).2.2.2.2.2.2,(s (i+1)).2.2.2.2.1,(j i).2.2⟩,?_⟩
  have vv : per n (cost v a) := by intro i;unfold cost;rw [h.pv,g.pa]
  rw [show (fun i=>(u i).a)=(fun i=>cost v a (i+1)) from funext w.width, Large.shift,
    around vv]
  exact f

theorem initial (p : Counter r t) :
    ∃ n v, Pairs r t n v ∧ line r t v ∧ total (cost v (fun _=>0)) 0 n<t*r*n := by
  obtain ⟨n,a,u,k,ha,hu,size,pos,g,ct,m⟩:=p
  have f (i : Nat) : ∃ c, HalfCore.Contact r (a i) (a (i+1)) (a (i+2)) (u i) (u (i+1)) (u (i+2)) c := ct i
  let c (i : Nat) := Classical.choose (f i)
  have hc (i : Nat) : HalfCore.Contact r (a i) (a (i+1)) (a (i+2)) (u i) (u (i+1)) (u (i+2)) (c i) := Classical.choose_spec (f i)
  let v (i : Nat) : Pt := ⟨a i,u i,c (i+n-1)⟩
  have good (j : Nat) : Good r t (v j) := by
    have e:=hc (j+n-1)
    rw [show j+n-1+1=j+n by omega,ha,hu] at e
    unfold HalfCore.Contact at e
    have lo : 1≤c (j+n-1) := by
      by_cases l : c (j+n-1)≤0
      · have d := Int.mul_nonneg (show 0≤-c (j+n-1) by omega) (show 0≤u j by have :=pos j;omega)
        rw [Int.neg_mul] at d
        have :=size j;omega
      omega
    exact ⟨(size j).1,(size j).2,pos j,lo,e.2.2.1,e.1,e.2.1⟩
  have w : line r t v := by
    intro i
    refine ⟨good _,g i,?_⟩
    have e:=hc (i+n)
    rw [show i+n+1=i+1+n by omega,show i+n+2=i+2+n by omega,ha,ha,ha,hu,hu,hu] at e
    simp only [Large.tax,v,show i+1+n-1=i+n by omega]
    exact e.2.2.2
  have pv (i : Nat) : v (i+n)=v i :=
    uniq (good _) (good _) (ha i) (hu i)
  have edge (i : Nat) : Edge r (v i) (v (i+1)) := by
    have q:=w (i+n-1)
    rw [show i+n-1+1=i+n by omega,show i+n-1+2=i+1+n by omega,pv,pv] at q
    have m:=w i
    refine ⟨together q m,?_,?_⟩
    · have :=q.2.2;unfold alone Large.tax at *;omega
    · have :=m.2.2;unfold alone Large.tax at *;omega
  refine ⟨n,v,⟨k,pv,fun i=>⟨good _,good _,good _,(w i).2.1,edge i,edge (i+1)⟩⟩,w,?_⟩
  rw [show cost v (fun _=>0)=a by funext j; simp [cost,v]]
  exact m

def Invoice (r t : Int) := ∀ n v a, Pairs r t n v → Budget r t n v a →
  allFunded r v a → t*r*n≤total (cost v a) 0 n

theorem zeroPlan (h : Pairs r t n v) (e : line r t v) :
    Budget r t n v (fun _=>0) ∧ allFunded r v (fun _=>0) := by
  refine ⟨⟨fun _=>rfl,fun _=>by decide,fun i=>by have :=(h.at3 i).gX.2.1;omega⟩,?_⟩
  intro i;right
  simpa [fund] using (testAt (h.at3 (i+1))).mp (e (i+1))

theorem criterion : ¬Counter r t ↔ Invoice r t := by
  constructor
  · intro h n v a j k e
    by_cases b : total (cost v a) 0 n<t*r*n
    · exact False.elim (h (realize j k e b))
    omega
  intro i p
  obtain ⟨n,v,h,e,g⟩:=initial p
  obtain ⟨b,k⟩:=zeroPlan h e
  exact (Int.not_le.mpr g) (i n v _ h b k)
end E612.Birch
