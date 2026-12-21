import SurveyCube

/-!
The two histograms on the face differ by the signed vector
(1,−4,−1,3,6,−5,−2,2) on the tagged vertices, and by its negative
on the untagged vertices. The tag count at vertex zero is the free unit.
-/
namespace SurveyAffine.Bipartite.Cube
open Sites

def a (i : Fin 16) := ([1,0,0,3,6,0,0,2, 0,4,1,0,0,5,2,0] : List Nat).get i
def b (i : Fin 16) := ([0,4,1,0,0,5,2,0, 1,0,0,3,6,0,0,2] : List Nat).get i

def minus := face.table a
def plus := face.table b

set_option maxHeartbeats 3000000 in
theorem primitive : face.Primitive a b := by
  intro g e
  have mass := e _ (Observed.edge 0 0 (fun _ _ => 1))
  have z := e _ (Observed.edge 2 0 (fun x _ => hit x))
  have tag := e _ (Observed.edge 3 0 (fun x _ => hit x))
  have m0 := e _ (Observed.edge 0 0 (fun _ y => hit y))
  have m1 := e _ (Observed.edge 0 1 (fun _ y => hit y))
  have m2 := e _ (Observed.edge 0 2 (fun _ y => hit y))
  have m3 := e _ (Observed.edge 0 3 (fun _ y => hit y))
  have m4 := e _ (Observed.edge 0 4 (fun _ y => hit y))
  have m5 := e _ (Observed.edge 0 5 (fun _ y => hit y))
  have t0 := e _ (Observed.edge 3 0 (fun x y => hit (x && y)))
  have t1 := e _ (Observed.edge 3 1 (fun x y => hit (x && y)))
  have t2 := e _ (Observed.edge 3 2 (fun x y => hit (x && y)))
  have t3 := e _ (Observed.edge 3 3 (fun x y => hit (x && y)))
  have t4 := e _ (Observed.edge 3 4 (fun x y => hit (x && y)))
  have t5 := e _ (Observed.edge 3 5 (fun x y => hit (x && y)))
  clear e
  simp +decide [face,codes,sumOn,hit] at mass z tag m0 m1 m2 m3 m4 m5 t0 t1 t2 t3 t4 t5
  refine ⟨g 8,?_⟩
  intro i
  have all : ∀ i : Fin 16, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 := by decide
  rcases all i with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · change g 0 = g 8 * (-1 : Int)
    omega
  · change g 1 = g 8 * (4 : Int)
    omega
  · change g 2 = g 8 * (1 : Int)
    omega
  · change g 3 = g 8 * (-3 : Int)
    omega
  · change g 4 = g 8 * (-6 : Int)
    omega
  · change g 5 = g 8 * (5 : Int)
    omega
  · change g 6 = g 8 * (2 : Int)
    omega
  · change g 7 = g 8 * (-2 : Int)
    omega
  · change g 8 = g 8 * (1 : Int)
    omega
  · change g 9 = g 8 * (-4 : Int)
    omega
  · change g 10 = g 8 * (-1 : Int)
    omega
  · change g 11 = g 8 * (3 : Int)
    omega
  · change g 12 = g 8 * (6 : Int)
    omega
  · change g 13 = g 8 * (-5 : Int)
    omega
  · change g 14 = g 8 * (-2 : Int)
    omega
  · change g 15 = g 8 * (2 : Int)
    omega

theorem edges : Edges minus plus := by
  unfold Edges
  decide +kernel

theorem disjoint : ∀ p ∈ minus, p ∉ plus := face.disjoint a b (by decide +kernel)

theorem only (xs : List Row) (h : Edges minus xs) :
    xs.Perm minus ∨ xs.Perm plus :=
  face.only a b primitive ⟨8,rfl,rfl⟩ ⟨0,rfl,rfl⟩ xs h

theorem fibre : minus.length = 24 ∧ plus.length = 24 ∧ Edges minus plus ∧
    (∀ p ∈ minus, p ∉ plus) ∧ (∀ xs, Edges minus xs → xs.Perm minus ∨ xs.Perm plus) :=
  ⟨by rw [minus,Face.length]; decide,by rw [plus,Face.length]; decide,edges,disjoint,only⟩

theorem threshold (D : Nat) : Path D minus plus ↔ 24 ≤ D := by
  constructor
  · intro path
    by_cases e : 24 ≤ D
    · exact e
    have lt : D < minus.length := by rw [fibre.1]; omega
    exact (Marker.obstruction disjoint only D lt path).elim
  · intro enough
    apply Path.step Path.stay
    exact ⟨edges,minus,plus,[],by rw [fibre.1]; exact enough,
      by rw [fibre.2.1]; exact enough,by simp,by simp⟩

theorem separated : ¬ Path (2^min 4 6) minus plus := by rw [threshold]; decide

end SurveyAffine.Bipartite.Cube

#print axioms SurveyAffine.Bipartite.Cube.primitive
#print axioms SurveyAffine.Bipartite.Cube.edges
#print axioms SurveyAffine.Bipartite.Cube.fibre
#print axioms SurveyAffine.Bipartite.Cube.threshold
#print axioms SurveyAffine.Bipartite.Cube.separated
