import SurveyCoverProper
import SurveyThreeBounds
import SurveyThreeLayerFill

namespace SurveyAffine.Bipartite.Three.Cover
open WalkGeometry BandProof

theorem full_mixed : MixedSuffices :=
  fun _ _ hu mix ok => Layers.realize hu mix (Layers.covers hu ok)

theorem pass_iff {d : Mask} {u : V} {m : Moment} (hu : Nonneg u) (mix : d=all → Mixed u) :
    ProfileAt d u m ↔ Pass d u m := by
  refine ⟨ProfileAt.pass,fun p => ?_⟩
  by_cases e : d=all
  · subst d
    obtain ⟨y,hy,ey⟩ := full_mixed u m hu (mix rfl) p.full
    exact ⟨y,hy,by rw [ey]⟩
  · exact proper hu p e

theorem inside {J : Type} {G : Graph J} {u v w : V} {r : J → Moment}
    (h : Inside u v w) (hu : Feas G u r) (hv : Feas G v r) (eq : obs u=obs v) :
    Feas G w r := by
  have hw : Nonneg w := fun i => Int.le_trans (Int.le_min.mpr ⟨hu.1 i,hv.1 i⟩) (h.lower i)
  by_cases hm : Mixed w
  · exact ⟨hw,fun j => (pass_iff hw (fun _ => hm)).mpr
      (Pass.inside h eq (hu.2 j).pass (hv.2 j).pass)⟩
  · rcases endpoint h eq hu.1 hv.1 hw hm with rfl|rfl
    · exact hu
    · exact hv

end SurveyAffine.Bipartite.Three.Cover

#print axioms SurveyAffine.Bipartite.Three.Cover.pass_iff
#print axioms SurveyAffine.Bipartite.Three.Cover.inside
