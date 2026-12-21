import SurveyThreeGapRoute
import SurveyThreeExact

/-!
Refine *any* degree-six path to one with jumps of at most two in the
number of empty rows. Only the moving rows enter the induction. This
avoids imposing any extra condition on the earlier projection theorem.
-/
namespace SurveyAffine.Bipartite.Three.Gap
open Realization WalkGeometry
variable {J : Type} {xs ys zs : Table J}

section
variable (rights : List J) (full : ∀ j, j ∈ rights) (j₀ : J)
include rights full j₀

/-- If the left zero counts are already close, first realize nested
    zero sets at each endpoint. All the remaining rows can move at once. -/
theorem near (h : Edges xs ys) (small : xs.length ≤ 6)
    (close : (hist xs 0 - hist ys 0).natAbs ≤ 1) : Route xs ys := by
  obtain ⟨ps,l,⟨i,ip⟩,lp⟩ := normalize j₀ xs
  obtain ⟨qs,r,⟨j,jq⟩,lq⟩ := normalize j₀ ys
  have e := (l.symm.edges.trans h).trans r.edges
  obtain ⟨same,m⟩ := project e j₀
  rw [l.left,r.left] at close
  have size : total (hist ps) ≤ 6 := by
    rw [← l.left,total_hist]
    omega
  have bound := fun k => unselected_gap (fits ps k) (fits qs k) same (m k) size close
  have step : Route ps qs := by
    have len : total (hist ps) = total (hist qs) := congrArg Moment.n same
    rw [total_hist,total_hist] at len
    rw [total_hist] at size
    refine .move ⟨e,ps,qs,[],by omega,by omega,by simp,by simp⟩ ?_
    have := bound i
    have := bound j
    have := lp j
    have := lq i
    omega
  exact .join (couple rights full j₀ l) (.join step (couple rights full j₀ r.symm))

/-- At most six rows are in play. A decreasing integer budget on the
    left histograms suffices, with no restrictions on the other bits. -/
theorem short (h : Edges xs ys) (small : xs.length ≤ 6) : Route xs ys := by
  suffices ∀ fuel : Nat, ∀ us : Table J, Edges us ys → us.length ≤ 6 →
      budget (hist us) (hist ys) < fuel → Route us ys by
    exact this _ xs h small (Nat.lt_succ_self _)
  intro fuel
  induction fuel with
  | zero => intro _ _ _ z; omega
  | succ fuel ih =>
    intro us e len b
    by_cases done : hist us = hist ys
    · exact near rights full j₀ e len (by rw [done]; simp)
    obtain ⟨eq,m⟩ := project e j₀
    obtain ⟨s,p⟩ := pick_step eq done
    have tr := stay_inside eq p
    have src : Feasible (hist us) (fun j => obs (col ys j)) :=
      ⟨Realization.nonneg us,fun j => ⟨_,fits us j,m j⟩⟩
    have ok := tr.toInside.feasible Three.mixed src (Realization.feasible ys) eq
    obtain ⟨ws,w,cols⟩ := Realization.actual ok
    have first : Edges us ws := edges (by rw [w,tr.same]) (fun j => (m j).trans (cols j).symm)
    have last : Edges ws ys := edges (by rw [w,tr.same,eq]) cols
    have d : (hist us 0 - hist ws 0).natAbs ≤ 1 := by
      have sh := p.valid.1.2.2.2.2.2 0
      rw [w]
      unfold advance
      omega
    have le : ws.length ≤ 6 := by
      have t : total (hist ws) = total (hist us) := congrArg Moment.n ((congrArg obs w).trans tr.same)
      rw [total_hist,total_hist] at t
      omega
    refine .join (near rights full j₀ first len d) (ih ws last le ?_)
    rw [w]
    have := spend eq p
    omega

theorem refine_move (m : Move 6 xs ys) : Route xs ys := by
  obtain ⟨a,b,c,small,_,l,r⟩ := m.replace
  have same := ((perm_same l.symm).edges.trans m.same).trans (perm_same r).edges
  have e : Edges a b := by
    intro i j x y
    have k := same i j x y
    rw [List.countP_append,List.countP_append] at k
    exact Nat.add_right_cancel k
  exact .join (perm l) (.join ((short rights full j₀ e small).append c) (perm r.symm))

theorem refine_path (p : Path 6 xs ys) : Route xs ys := by
  induction p with
  | stay => exact .stay
  | step _ m ih => exact .join ih (refine_move rights full j₀ m)

end

theorem connected {q : Nat} (hq : 0 < q) {xs ys : Table (Fin q)} (h : Edges xs ys) : Route xs ys :=
  refine_path (List.finRange q) List.mem_finRange ⟨0,hq⟩ (Three.upper hq xs ys h)

end SurveyAffine.Bipartite.Three.Gap

#print axioms SurveyAffine.Bipartite.Three.Gap.near
#print axioms SurveyAffine.Bipartite.Three.Gap.short
#print axioms SurveyAffine.Bipartite.Three.Gap.refine_move
#print axioms SurveyAffine.Bipartite.Three.Gap.refine_path
#print axioms SurveyAffine.Bipartite.Three.Gap.connected
