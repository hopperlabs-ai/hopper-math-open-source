import SurveyThreeWalk
import SurveyThreePeel

namespace SurveyAffine.Bipartite.Three.WalkGeometry

/-- The two profile properties give projected connectivity for an
    arbitrary index type of right bits. -/
theorem projected (remove : Removal)
    (inside : ∀ {J : Type} (r : J → Moment) (u v w : V), Feasible u r → Feasible v r →
      obs u = obs v → Inside u v w → Feasible w r) :
    ProjectedConnectivity := by
  intro J r u v hu hv he
  apply connect r u v hu hv he
  · exact fun w => inside r u v w hu hv he
  · exact lift_edge remove r

#print axioms SurveyAffine.Bipartite.Three.WalkGeometry.projected
end SurveyAffine.Bipartite.Three.WalkGeometry
