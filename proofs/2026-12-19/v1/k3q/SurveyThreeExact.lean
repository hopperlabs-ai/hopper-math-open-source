import SurveyThreeLower
import SurveyThreeLocal
import SurveyThreeLift
import SurveyThreeBounds
import SurveyThreeLayerFill
import SurveyThreeGlue
import SurveyThreeDrop
import SurveyThreeProfile

/-!
Exact degree for every binary K(3,q) with q ≥ 3.
A move may replace at most D sites and must preserve all four cells of
every cross edge. Row permutations cost zero. All word patterns are allowed.
-/
namespace SurveyAffine.Bipartite.Three

theorem mixed : MixedSuffices :=
  fun _ _ nonneg mix ok => Layers.realize nonneg mix (Layers.covers nonneg ok)

theorem profile_iff {u : V} {m : Moment} (hu : Nonneg u) (mix : Mixed u) :
    Profile u m ↔ Tests u m :=
  ⟨fun h => h.tests,mixed _ _ hu mix⟩

theorem criterion {u : V} (hu : Nonneg u) (m : Moment) :
    Profile u m ↔ Numeric u m := numeric_iff mixed hu m

theorem projected_moves : ProjectedConnectivity := by
  apply WalkGeometry.projected (removal mixed)
  intro J r u v w p q e h
  exact WalkGeometry.Inside.feasible mixed h p q e

/-- The bound six holds for all nonempty finite right parts. -/
theorem upper {q : Nat} (hq : 0 < q) (xs ys : List (Dual (Fin 3) (Fin q)))
    (h : Edges xs ys) : Path 6 xs ys :=
  connect local_moves projected_moves (List.finRange q) (List.nodup_finRange q)
    List.mem_finRange ⟨0,hq⟩ xs ys h

theorem increase {I J : Type} {xs ys : List (Dual I J)} {d D : Nat}
    (le : d ≤ D) (w : Path d xs ys) : Path D xs ys := by
  induction w with
  | stay => exact .stay
  | step _ h ih =>
    obtain ⟨old,new,kept,l,r,p,q⟩ := h.replace
    exact .step ih ⟨h.same,old,new,kept,Nat.le_trans l le,Nat.le_trans r le,p,q⟩

def Universal (q D : Nat) : Prop :=
  ∀ xs ys : List (Dual (Fin 3) (Fin q)), Edges xs ys → Path D xs ys

theorem exact_degree (q D : Nat) (hq : 3 ≤ q) : Universal q D ↔ 6 ≤ D := by
  constructor
  · intro h
    obtain ⟨xs,ys,t,k⟩ := six_fibre hq
    exact (k D).mp (h xs ys t.2.2.1)
  · intro le xs ys h
    exact increase le (upper (by omega) xs ys h)

end SurveyAffine.Bipartite.Three

#print axioms SurveyAffine.Bipartite.Three.mixed
#print axioms SurveyAffine.Bipartite.Three.profile_iff
#print axioms SurveyAffine.Bipartite.Three.criterion
#print axioms SurveyAffine.Bipartite.Three.projected_moves
#print axioms SurveyAffine.Bipartite.Three.upper
#print axioms SurveyAffine.Bipartite.Three.exact_degree
