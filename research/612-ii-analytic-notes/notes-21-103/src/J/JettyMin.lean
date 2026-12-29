import JettyMix
namespace E612.Jetty
open Bridge Hill Bank Reef Shore
set_option maxHeartbeats 4500000
set_option linter.unusedVariables false
variable {r L x y z R p q w A B C D I J M N : Int} {n k i j : Nat} {a b t : Series}

def cost (A B C D M : Int) := 2*M+(A-B)-(C-D)

def terminal (r A B x L M : Int) := ∃ y z R p q w,
    q<118 ∧ Window r L x y z R p q w ∧ R≤z ∧ 0<x-L+z-R ∧
    ¬Bank.share (x-L) (z-R) (p+q+w-27) (2*M-tag r A B)

structure Off (r A B C D M : Int) : Prop where
  pos : 1≤B
  inside : sector r A B
  reach : ∃ N, Road r upper A B C D M N
  exitStep : terminal r A B C D M

structure Best (r A B C D M : Int) : Prop extends Off r A B C D M where
  opt : ∀ U V X Y F, Off r U V X Y F → cost A B C D M ≤ cost U V X Y F

def miss (r : Int) := ∃ A B C D M, Off r A B C D M

theorem criterion (hr : 16≤r) : allSafe r ↔ ¬miss r := by
  constructor
  · rintro h ⟨A,B,C,D,M,u⟩
    obtain ⟨N,w⟩:=u.reach
    obtain ⟨y,z,R,p,q,l,b,s,e,c,f⟩:=u.exitStep
    have i:=u.pos
    have h1:= (Bank.ends w).1
    unfold upper at h1
    exact f (h _ _ (by omega) u.pos u.inside _ _ _ _ _ _ _ _ _ _ w b s e c)
  intro no A B ha hb e L x y z R p q w M N j u v g c
  apply Classical.byContradiction
  intro f
  exact no ⟨A,B,x,L,M,hb,e,⟨N,j⟩,⟨y,z,R,p,q,w,u,v,g,c,f⟩⟩

theorem positive (g : Road r upper A B C D M N) : 0≤cost A B C D M := by
  have:= (propagation g).2
  unfold cost;omega

theorem select (h : miss r) : ∃ A B C D M, Best r A B C D M := by
  obtain ⟨a,b,c,d,m,s⟩:=h
  let P:=fun v => ∃ A B C D M, Off r A B C D M ∧ (cost A B C D M).toNat=v
  have f : P (cost a b c d m).toNat := ⟨a,b,c,d,m,s,rfl⟩
  obtain ⟨v,⟨A,B,C,D,M,u,g⟩,l⟩:=short P f
  refine ⟨A,B,C,D,M,u,?_⟩
  intro U V X Y F w
  obtain ⟨N,s⟩:=w.reach
  have :=positive s
  by_cases z : cost U V X Y F < cost A B C D M
  · exact False.elim (l (cost U V X Y F).toNat (by omega) ⟨U,V,X,Y,F,w,rfl⟩)
  omega

theorem replace (g : Best r A B C D M) (s : Road r upper A B C D I J) :
    M≤I := by
  by_cases a : I<M
  · obtain ⟨y,z,R,p,q,w,k,t,h,c,f⟩:=g.exitStep
    have u:=g.opt A B C D I ⟨g.pos,g.inside,⟨_,s⟩,⟨y,z,R,p,q,w,k,t,h,c,by
      unfold Bank.share at *;omega⟩⟩
    unfold cost at u;omega
  omega
end E612.Jetty
