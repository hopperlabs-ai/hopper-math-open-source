import SurveyCoverSharp
import SurveyThreeGap

/-! The six-row bound in general form: a vertex cover of at most three vertices alone
gives it. No minor hypothesis. Both statements follow in two lines from
`Cover.Native.connected` and `Path.moves`. -/
namespace CoverBound
open SurveyAffine SurveyAffine.Sites

/-- Any two tables with the same report are joined by moves of at most six rows. -/
theorem upper {I : Type} {E : I → I → Prop} (roster : List I) (full : ∀ i, i ∈ roster)
    (cover : SurveyAffine.Bipartite.Three.Cover.Native.AtMostThree E) :
    SurveyAffine.Bipartite.Three.Cover.Native.Universal E 6 := by
  intro xs ys e
  exact (SurveyAffine.Bipartite.Three.Cover.Native.connected roster full cover
    SurveyAffine.Bipartite.Three.Cover.Native.empty e).moves (Nat.le_refl 6)

theorem upper_mono {I : Type} {E : I → I → Prop} (roster : List I) (full : ∀ i, i ∈ roster)
    (cover : SurveyAffine.Bipartite.Three.Cover.Native.AtMostThree E) (d : Nat) (h : 6 ≤ d) :
    SurveyAffine.Bipartite.Three.Cover.Native.Universal E d := by
  intro xs ys e
  exact (SurveyAffine.Bipartite.Three.Cover.Native.connected roster full cover
    SurveyAffine.Bipartite.Three.Cover.Native.empty e).moves h

/-- Step two for every pattern: the chain changes the number of copies of `p` by at most two per move. -/
theorem step_two {I : Type} {E : I → I → Prop} (roster : List I) (full : ∀ i, i ∈ roster)
    (cover : SurveyAffine.Bipartite.Three.Cover.Native.AtMostThree E) (p : Site I)
    (xs ys : List (Site I)) (e : SurveyAffine.Bipartite.Three.Cover.Native.Report E xs ys) :
    SurveyAffine.Bipartite.Three.Cover.Native.Path E p xs ys :=
  SurveyAffine.Bipartite.Three.Cover.Native.connected roster full cover p e

end CoverBound

#print axioms CoverBound.upper
#print axioms CoverBound.upper_mono
#print axioms CoverBound.step_two
