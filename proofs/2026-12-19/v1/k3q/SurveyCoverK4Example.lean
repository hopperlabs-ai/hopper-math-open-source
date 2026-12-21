import SurveyCoverSharp

/-! Standalone application to K(3,3) together with an isolated bit.
Two branch sets use genuine edges, two are singletons and the seventh
vertex is outside the model. -/
namespace SurveyAffine.Bipartite.Three.Cover.Native.Check
open Sites

def edge (i j : Fin 7) := i.val<3 ∧ 3≤j.val ∧ j.val<6

def label (i : Fin 7) : Option (Fin 4) :=
  match i.val with
  | 0 | 3 => some 0
  | 1 | 4 => some 1
  | 2 => some 2
  | 5 => some 3
  | _ => none

def root (i : Fin 4) : Fin 7 :=
  match i.val with
  | 0 => 0
  | 1 => 1
  | 2 => 2
  | _ => 5

theorem roots : ∀ i, label (root i)=some i := by decide +kernel

def minor : K4Minor edge where
  label := label
  root := root
  member := roots
  connected := by
    intro b i h
    by_cases z : i=root b
    · subst i; exact .start (roots b)
    · have rel : ∀ b i, label i=some b → i≠root b → Adj edge (root b) i := by
        unfold Adj edge
        decide +kernel
      exact .step (.start (roots b)) (rel b i h z) h
  adjacent := by
    unfold Adj edge
    decide +kernel

theorem cover : AtMostThree edge := by
  refine ⟨[0,1,2],by decide,?_⟩
  unfold VertexCover edge
  decide +kernel

theorem sharp (p : Site (Fin 7)) :
    (∀ d, Universal edge d ↔ 6≤d) ∧ (∀ d, GapBound edge p d ↔ 2≤d) ∧
      ∀ d, UnionBound edge d ↔ 2≤d :=
  ⟨minor.exact_degree (List.finRange 7) List.mem_finRange cover,
    minor.exact_gap (List.finRange 7) List.mem_finRange cover p,
    minor.exact_union (List.finRange 7) List.mem_finRange cover⟩

end SurveyAffine.Bipartite.Three.Cover.Native.Check

#print axioms SurveyAffine.Bipartite.Three.Cover.Native.Check.sharp
