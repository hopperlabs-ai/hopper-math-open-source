import SurveyThreeColumns

/-!
Lift each projected step using a single common table and two short
tables. Local connectivity adjusts the endpoint coupling before each
step. Intermediate projected histograms need no separate witness.
-/
namespace SurveyAffine.Bipartite.Three
open Sites

namespace Realization
variable {J : Type} {xs ys : Table J} {u v : V} {r : J → Moment}

def combine (s t : Moment) : Moment :=
  ⟨s.n+t.n,s.a+t.a,s.b+t.b,s.c+t.c⟩

theorem combined {u v w : V} (eq : ∀ x, u x = v x + w x) :
    obs u = combine (obs v) (obs w) := by
  simp [obs,total,eq,combine]
  omega

theorem append_col (xs ys : Table J) (j : J) :
    obs (col (xs++ys) j) = combine (obs (col ys j)) (obs (col xs j)) :=
  combined (fun x => by rw [col_add,Int.add_comm])

theorem append_hist (xs ys : Table J) :
    obs (hist (xs++ys)) = combine (obs (hist ys)) (obs (hist xs)) :=
  combined (fun x => by rw [hist_add,Int.add_comm])

theorem actual_step (h : Lift u v r) :
    ∃ ps qs : Table J, hist ps = u ∧ hist qs = v ∧
    (∀ j, obs (col ps j) = r j) ∧ (∀ j, obs (col qs j) = r j) ∧ Move 6 ps qs := by
  obtain ⟨c,a,b,s,t,ffc,ffa,ffb,eq,eq',d,e,small⟩ := h.parts
  obtain ⟨cs,hc,cc⟩ := actual ffc
  obtain ⟨as,ha,ca⟩ := actual ffa
  obtain ⟨bs,hb,cb⟩ := actual ffb
  have x (j : J) : obs (col (as++cs) j) = r j := by
    rw [append_col,cc,ca,d]
    rfl
  have y (j : J) : obs (col (bs++cs) j) = r j := by
    rw [append_col,cc,cb,d]
    rfl
  have l : (as.length : Int) = total a := by rw [← total_hist,ha]
  have m : (bs.length : Int) = total a := by
    rw [← total_hist,hb]
    exact congrArg Moment.n e.symm
  have edge : Edges (as++cs) (bs++cs) := by
    refine edges ?_ (fun j => (x j).trans (y j).symm)
    rw [append_hist,append_hist,ha,hb,e]
  refine ⟨as++cs,bs++cs,?_,?_,x,y,
    ⟨edge,as,bs,cs,by omega,by omega,List.Perm.refl _,List.Perm.refl _⟩⟩
  · funext i; rw [hist_add,ha,hc,eq,Int.add_comm]
  · funext i; rw [hist_add,hb,hc,eq',Int.add_comm]

theorem lift_walk (localStep : LocalConnectivity) (rights : List J) (full : ∀ j, j ∈ rights)
    (j₀ : J) (h : Walk r u v) (start : hist xs = u) (seen : ∀ j, obs (col xs j) = r j) :
    ∃ ys, Path 6 xs ys ∧ hist ys = v ∧ ∀ j, obs (col ys j) = r j := by
  induction h generalizing xs with
  | stay => exact ⟨xs,.stay,start,seen⟩
  | step a =>
    obtain ⟨ps,qs,l,m,x,y,move⟩ := actual_step a
    have k := fixed rights full j₀ localStep (start.trans l.symm)
      (fun j => (seen j).trans (x j).symm)
    exact ⟨qs,.step k move,m,y⟩
  | join _ _ ih jh =>
    obtain ⟨ys,p,e,k⟩ := ih start seen
    obtain ⟨zs,q,f,g⟩ := jh e k
    exact ⟨zs,join p q,f,g⟩

end Realization

open Realization

/-- Complete upper bound from the two independent connectivity lemmas.
    The proof permits arbitrary finite nonempty right rosters. -/
theorem connect (localStep : LocalConnectivity) (projected : ProjectedConnectivity)
    {J : Type} (rights : List J) (_nd : rights.Nodup) (full : ∀ j, j ∈ rights)
    (j₀ : J) (xs ys : List (Dual (Fin 3) J)) (e : Edges xs ys) : Path 6 xs ys := by
  obtain ⟨h,k⟩ := Realization.project e j₀
  let r (j : J) := obs (col ys j)
  have source : Feasible (hist xs) r :=
    ⟨Realization.nonneg xs,fun j => ⟨_,Realization.fits xs j,k j⟩⟩
  have walk := projected r _ _ source (Realization.feasible ys) h
  obtain ⟨zs,p,f,g⟩ := lift_walk localStep rights full j₀ walk rfl k
  exact Realization.join p (Realization.fixed rights full j₀ localStep f g)

end SurveyAffine.Bipartite.Three

#print axioms SurveyAffine.Bipartite.Three.Realization.actual_step
#print axioms SurveyAffine.Bipartite.Three.Realization.lift_walk
#print axioms SurveyAffine.Bipartite.Three.connect
