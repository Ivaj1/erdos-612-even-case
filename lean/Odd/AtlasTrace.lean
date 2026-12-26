import Odd.AtlasSplit
import Odd.AtlasSheet
import Odd.CrossTrace
namespace E612.Odd.Cross.Strip.Mesh
set_option maxHeartbeats 720000
variable {s : Params} {fs : List T} {p q : V} {x z a b : ℚ}

theorem reflected (h : guard s (pair p) a b) : guard s p (-b) (-a) := by
  rcases h with d|⟨d,rfl,rfl⟩
  · left
    intro i j k m
    have e : Pass s (pair p) k j i :=
      ⟨m.last,m.mid,m.prev,by rw [add_comm];exact m.ne,m.two,m.one,by
        have u := m.joint
        simp only [pair,loc,J,e3] at u ⊢
        rw [add_comm (k:ℚ) i,add_comm p.z p.x,max_comm (3*_ * ((k:ℚ)-j)-_)]
        exact u⟩
    linarith only [d e]
  · right
    simp only [pair,loc] at d
    exact ⟨by linarith,neg_zero,neg_zero⟩

noncomputable def pot (fs : List T) (x z : ℚ) : ℚ :=
  if x+z≤80 then if z≤x then val fs (loc x z) else -val fs (loc z x) else 0

def firstQ (p : V) := 0 ≤ p.x ∧ 0 ≤ p.z
theorem Sheet.direct (_h : Sheet s fs) (u : inside p) : pot fs p.x p.z=val fs (loc p.x p.z) := by
  rw [pot,ite_eq_left u.2.2,ite_eq_left u.2.1]

theorem Sheet.reverse (h : Sheet s fs) (u : inside (pair p)) :
    pot fs p.x p.z = -val fs (pair p) := by
  simp only [inside,pair,loc] at u
  rw [pot,ite_eq_left (by linarith [u.2.2] : p.x+p.z≤80)]
  rcases u.2.1.eq_or_lt with e|e
  · rw [e,ite_eq_left le_rfl]
    have v := h.diag (y:=loc p.z p.z) ⟨by simpa [e,loc] using u.1,le_rfl,by
      simp only [loc];linarith [u.2.2]⟩ rfl
    simp [pair,e,v]
  · rw [ite_eq_right (not_le.mpr e)];rfl

theorem Sheet.outer (h : Sheet s fs) (u : firstQ p) (e : 80≤p.x+p.z) :
    pot fs p.x p.z=0 := by
  unfold pot
  split
  next v =>
    split
    next t => exact h.zero (y:=loc p.x p.z) ⟨u.2,t,v⟩ e
    next t =>
      exact neg_eq_zero.mpr (h.zero (y:=loc p.z p.x)
        ⟨u.1,(not_le.mp t).le,by simp [loc];linarith⟩ (by simp [loc];linarith))
  rfl

theorem Sheet.budget (h : Sheet s fs) (hx : 0≤x) (hz : 0≤z) (e : pot fs x z≠0) :
    Mesh.safe s (loc x z) (pot fs x z) := by
  by_cases u : x+z≤80
  · rcases le_total z x with k|k
    · have d : inside (loc x z) := ⟨hz,k,u⟩
      have rel : pot fs x z = val fs (loc x z) := h.direct d
      rw [rel] at e ⊢
      exact h.safe d e
    · have d : inside (pair (loc x z)) := ⟨hx,k,by simp only [pair,loc];linarith⟩
      have rel : pot fs x z = -val fs (pair (loc x z)) := h.reverse d
      rw [rel] at e ⊢
      have v := h.safe d (neg_ne_zero.mp e)
      simp only [Mesh.safe,pair,loc,abs_neg] at v ⊢
      exact ⟨by linarith [v.1],by linarith [v.2.2],by linarith [v.2.1]⟩
  exact False.elim (e (h.outer (p:=loc x z) ⟨hx,hz⟩ (not_le.mp u).le))

theorem val_loc (fs : List T) (p : V) : val fs (loc p.x p.z)=val fs p := by
  classical
  have K : ∀ q, near fs (loc p.x p.z) q ↔ near fs p q := by
    intro q; simp only [near,keep,turn,loc]
  have E : (∃ q, near fs (loc p.x p.z) q) ↔ ∃ q, near fs p q := exists_congr K
  unfold val
  have k : near fs (loc p.x p.z)=near fs p := funext (fun q => propext (K q))
  simp only [k]
  split
  · apply total_congr;intro f _;simp only [T.atP,T.α,T.β,T.γ,turn,loc]
  rfl

theorem Sheet.half (h : Sheet s fs) (d : inside p) (e : inside q)
    (u : stable (fs.flatMap forms) p q) :
    ∃ a b, guard s p a b ∧ val fs q-val fs p=a*(q.x-p.x)+b*(q.z-p.z) := by
  have mid : inside (mix p q (1/2)) := by
    simp only [inside,mix,loc,arc] at d e ⊢
    obtain ⟨i,j,k⟩ := d;obtain ⟨l,m,n⟩ := e
    exact ⟨by linarith,by linarith,by linarith⟩
  obtain ⟨f,hf,v⟩ := h.ch.cover mid
  obtain ⟨a,b⟩ := agree hf u v
  rw [h.ch.value h.dom hf a,h.ch.value h.dom hf b]
  exact ⟨_,_,(h.all f hf).grad a,T.tangent (h.all f hf).pos p q⟩

theorem Sheet.piece (h : Sheet s fs) (d : firstQ p) (e : firstQ q)
    (u : stable (cuts fs) p q) :
    ∃ a b, guard s p a b ∧ pot fs q.x q.z-pot fs p.x p.z=a*(q.x-p.x)+b*(q.z-p.z) := by
  have m := u cap (by simp [cuts])
  have n := u Mesh.diag (by simp [cuts])
  simp only [steady,Mesh.diag,cap] at m n
  rcases m with ⟨A,B⟩|⟨A,B⟩
  · rcases n with ⟨C,D⟩|⟨C,D⟩
    · have i : inside p := ⟨d.2,by linarith,by linarith⟩
      have j : inside q := ⟨e.2,by linarith,by linarith⟩
      rw [h.direct i,h.direct j,val_loc,val_loc]
      exact h.half i j fun g hg => u g (by simp [cuts,hg])
    · have i : inside (pair p) := ⟨d.1,by simp [pair,loc];linarith,by simp [pair,loc];linarith⟩
      have j : inside (pair q) := ⟨e.1,by simp [pair,loc];linarith,by simp [pair,loc];linarith⟩
      have k : stable (fs.flatMap forms) (pair p) (pair q) := by
        intro g hg
        exact u (revForm g) (by simp only [cuts,List.mem_cons,List.mem_append]
                                exact .inr (.inr (.inr (List.mem_map_of_mem hg))))
      obtain ⟨a,b,m,v⟩ := h.half i j k
      rw [h.reverse i,h.reverse j]
      refine ⟨_,_,reflected m,?_⟩
      simp only [pair,loc] at v ⊢;linarith
  · have l : cut s≤80 := by unfold cut;split_ifs <;>norm_num
    rw [h.outer d (by linarith),h.outer e (by linarith)]
    exact ⟨0,0,.inr ⟨by linarith,rfl,rfl⟩,by ring⟩
end E612.Odd.Cross.Strip.Mesh
