import SurveyCoverDegree
import SurveyCoverUnion

/-! For graphs with a vertex cover of size at most three and a
four-clique minor, the two upper bounds are exact. -/
namespace SurveyAffine.Bipartite.Three.Cover.Native
open Sites

variable {I : Type} {E : I → I → Prop}

def GapBound (E : I → I → Prop) (p : Site I) (d : Nat) :=
  ∀ xs ys, Report E xs ys → multiplicity xs p < multiplicity ys p →
    (∀ zs, Report E xs zs → multiplicity xs p < multiplicity zs p →
      multiplicity ys p ≤ multiplicity zs p) →
    multiplicity ys p ≤ multiplicity xs p + d

def UnionBound (E : I → I → Prop) (d : Nat) :=
  ∀ xs ys, Report E xs ys → covered xs < covered ys →
    (∀ zs, Report E xs zs → covered xs < covered zs → covered ys ≤ covered zs) →
    covered ys ≤ covered xs + d

theorem K4Minor.exact_degree (M : K4Minor E) (roster : List I) (full : ∀ i, i∈roster)
    (cover : AtMostThree E) (d : Nat) : Universal E d ↔ 6≤d := by
  constructor
  · intro h
    obtain ⟨xs,ys,w⟩ := M.witness empty
    exact (w.threshold d).mp (h xs ys w.report)
  · intro big xs ys e
    exact (Native.connected roster full cover empty e).moves big

theorem K4Minor.exact_gap (M : K4Minor E) (roster : List I) (full : ∀ i, i∈roster)
    (cover : AtMostThree E) (p : Site I) (d : Nat) : GapBound E p d ↔ 2≤d := by
  constructor
  · intro h
    obtain ⟨xs,ys,w⟩ := M.witness p
    have a := w.low
    have b := w.high
    have endpt := h xs ys w.report (by omega) (fun zs e _ => by
      have := w.only_counts e
      omega)
    omega
  · intro big xs ys e lt sorted
    have := consecutive roster full cover p e lt sorted
    omega

theorem K4Minor.exact_union (M : K4Minor E) (roster : List I) (full : ∀ i, i∈roster)
    (cover : AtMostThree E) (d : Nat) : UnionBound E d ↔ 2≤d := by
  constructor
  · intro h
    obtain ⟨xs,ys,r,a,b,only⟩ := M.union_example
    have endpt := h xs ys r (by omega) (fun zs e _ => by have := only zs e; omega)
    omega
  · intro big xs ys e lt sorted
    have := union_consecutive roster full cover e lt sorted
    omega

end SurveyAffine.Bipartite.Three.Cover.Native

#print axioms SurveyAffine.Bipartite.Three.Cover.Native.K4Minor.exact_degree
#print axioms SurveyAffine.Bipartite.Three.Cover.Native.K4Minor.exact_gap
#print axioms SurveyAffine.Bipartite.Three.Cover.Native.K4Minor.exact_union
