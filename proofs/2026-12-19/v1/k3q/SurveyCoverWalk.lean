import SurveyCoverPeel
import SurveyCoverColumns
import SurveyThreeWalk

/-! Follow the three-bit lattice walk. A direct short edge is taken
before trying to bound its pair changes. Long non-atomic edges use the
existing mixed bypass. All fixed internal pairs remain unchanged. -/
namespace SurveyAffine.Bipartite.Three.Cover
open WalkGeometry Realization

variable {J : Type} {G : Graph J} {r : J → Moment} {u v w : V} {xs ys : Table J}

def Linked (G : Graph J) (r : J → Moment) (u v : V) :=
  ∀ (xs ys : Table J), Displays G u r xs → Displays G v r ys → Route G xs ys

theorem through (a : Linked G r u v) (b : Linked G r v w) (ok : Feas G v r) : Linked G r u w := by
  obtain ⟨_,h,_⟩ := display ok
  exact fun _ _ h₁ h₂ => .join (a _ _ h₁ h) (b _ _ h h₂)

private theorem atomic {s : Dir} (hu : Nonneg u) (hv : Nonneg (advance u s)) (a : Atomic s) :
    Edge u (advance u s) := by
  refine Or.inr ⟨fun i => min (u i) (advance u s i),negPart s,posPart s,?_,?_,?_,a.2⟩
  · exact fun i => Int.le_min.mpr ⟨hu i,hv i⟩
  · intro i
    change u i = min (u i) (u i+shift s i) + max 0 (-shift s i)
    omega
  · intro i
    change u i+shift s i = min (u i) (u i+shift s i) + max 0 (shift s i)
    omega

variable (rights : List J) (full : ∀ j, j ∈ rights)
include rights full

theorem unchanged (G : Graph J) (r : J → Moment) (u : V) : Linked G r u u := by
  intro xs ys a b
  exact fixed G rights full (a.1.trans b.1.symm) (fun j => (a.2 j).trans (b.2 j).symm)

theorem bridge (h : Short G u v r) (e : obs u=obs v)
    (p : pairs G.internal u=pairs G.internal v) : Linked G r u v := by
  obtain ⟨as,bs,x,y,m,jump⟩ := h
  have same : Reports G as bs :=
    ⟨by rw [x.1,y.1,e],by rw [x.1,y.1,p],fun j => (x.2 j).trans (y.2 j).symm⟩
  intro xs ys a b
  exact .join (unchanged rights full G r u _ _ a x)
    (.join (.move same m jump) (unchanged rights full G r v _ _ y b))

theorem walk (hu : Feas G u r) (hv : Feas G v r)
    (e : obs u=obs v) (p : pairs G.internal u=pairs G.internal v) : Linked G r u v := by
  suffices ∀ fuel : Nat, ∀ x, Feas G x r → obs x=obs v →
      pairs G.internal x=pairs G.internal v → budget x v < fuel → Linked G r x v by
    intro xs ys hx hy
    exact this (budget u v+1) u hu e p (Nat.lt_succ_self _) xs ys hx hy
  intro fuel
  induction fuel with
  | zero => intro _ _ _ _ h; omega
  | succ fuel ih =>
    intro x hx eq fixedPairs bound
    by_cases done : x=v
    · subst x; exact unchanged rights full G r v
    obtain ⟨s,k⟩ := pick_step eq done
    have tr := stay_inside eq k
    have next := inside tr.toInside hx hv eq
    have pp := held tr.toInside fixedPairs
    have rest := ih _ next (tr.same.trans eq) (pp.trans fixedPairs) (by
      have := spend eq k
      omega)
    refine through ?_ rest next
    by_cases low : total x≤6
    · have z : (x 0-advance x s 0).natAbs≤1 := by
        have := k.valid.1.2.2.2.2.2 0
        unfold advance
        omega
      exact bridge rights full (small hx next tr.same.symm low z) tr.same.symm pp.symm
    rcases k.valid.2 with atom|bis
    · have edge := atomic hx.1 next.1 atom
      exact bridge rights full (large hx next edge (by omega)) tr.same.symm pp.symm
    · obtain ⟨z,mid,h₁,h₂⟩ := bypass hx.1 next.1 (by omega) k.valid.1 bis
      have hz := inside mid hx next tr.same.symm
      have hpair := held mid pp.symm
      have big : 6<total z := by
        have : total z=total x := congrArg Moment.n mid.same
        omega
      exact through
        (bridge rights full (large hx hz h₁ (by omega)) mid.same.symm hpair.symm)
        (bridge rights full (large hz next h₂ big) (mid.same.trans tr.same.symm)
          (hpair.trans pp.symm)) hz

theorem connected (e : Reports G xs ys) : Route G xs ys := by
  let s := fun j => obs (col ys j)
  have a : Displays G (hist xs) s xs := ⟨rfl,e.right⟩
  have b : Displays G (hist ys) s ys := ⟨rfl,fun _ => rfl⟩
  exact walk rights full a.feas b.feas e.left e.fixed xs ys a b

end SurveyAffine.Bipartite.Three.Cover

#print axioms SurveyAffine.Bipartite.Three.Cover.walk
#print axioms SurveyAffine.Bipartite.Three.Cover.connected
