import SurveyCoverDecode
import SurveyCoverWalk

/-! Binary graph models with a vertex cover of size at most three. -/
namespace SurveyAffine.Bipartite.Three.Cover.Native
open Sites

variable {I : Type} {E : I → I → Prop} {xs ys : List (Site I)}

theorem empty_path (roster : List I) (full : ∀ i, i∈roster) (cover : AtMostThree E)
    (e : Report E xs ys) : Path E empty xs ys := by
  obtain ⟨l,small,touches⟩ := cover
  have p := Cover.connected roster full (encoded (c:=places l) e)
  have q := project small touches p (start _ _)
  simpa [Function.comp_def,encode] using q

/-- For any designated cell, connect every two tables with identical
reported data, using at most six sites per move and changing the cell
count by at most two at every step. -/
theorem connected (roster : List I) (full : ∀ i, i∈roster) (cover : AtMostThree E)
    (p : Site I) (e : Report E xs ys) : Path E p xs ys := by
  have h := empty_path roster full cover (e.flip p)
  simpa only [map_twice] using h.unflip p

theorem interpolate (roster : List I) (full : ∀ i, i∈roster) (cover : AtMostThree E)
    (p : Site I) (e : Report E xs ys) (k : Nat)
    (lo : multiplicity xs p≤k) (hi : k≤multiplicity ys p) :
    ∃ zs, Report E xs zs ∧ k≤multiplicity zs p ∧ multiplicity zs p≤k+1 :=
  (connected roster full cover p e).hit k lo hi

/-- A gap between consecutive attainable counts of any cell is at most two. -/
theorem consecutive (roster : List I) (full : ∀ i, i∈roster) (cover : AtMostThree E)
    (p : Site I) (e : Report E xs ys) (lt : multiplicity xs p < multiplicity ys p)
    (nothing : ∀ zs, Report E xs zs → multiplicity xs p < multiplicity zs p →
      multiplicity ys p ≤ multiplicity zs p) :
    multiplicity ys p ≤ multiplicity xs p + 2 := by
  obtain ⟨zs,h,a,b⟩ := interpolate roster full cover p e (multiplicity xs p+1) (by omega) lt
  have := nothing zs h a
  omega

end SurveyAffine.Bipartite.Three.Cover.Native

#print axioms SurveyAffine.Bipartite.Three.Cover.Native.connected
#print axioms SurveyAffine.Bipartite.Three.Cover.Native.interpolate
#print axioms SurveyAffine.Bipartite.Three.Cover.Native.consecutive
