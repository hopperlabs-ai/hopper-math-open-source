import SurveyCoverUnion

/-! Standalone controls. These examples do not enter the main theorem. -/
namespace SurveyAffine.Bipartite.Three.Cover.Controls

open Sites Native

def edge (i j : Fin 3) := i=0 ∧ j=1
def extra (i j : Fin 3) := i=0 ∧ (j=1 ∨ j=2)
def xs : List (Site (Fin 3)) := [fun _ => false,fun _ => true]
def ys : List (Site (Fin 3)) := [fun i => decide (i=2),fun i => decide (i≠2)]
def zs : List (Site (Fin 3)) := [fun _ => false,fun i => decide (i≠2)]

theorem one_edge : Native.Report edge xs ys := by
  rw [iff_counts]
  unfold edge
  decide +kernel

theorem extra_fails : ¬Native.Report extra xs ys := by
  intro h
  exact (by decide : sumOn xs (joint 0 2) ≠ sumOn ys (joint 0 2)) (h.two 0 2 (by unfold extra; decide))

theorem isolate_fails : ¬Native.Report edge xs zs := by
  intro h
  exact (by decide : sumOn xs (coord 2) ≠ sumOn zs (coord 2)) (h.one 2)

theorem single_cover : AtMostThree edge := by
  refine ⟨[0],by decide,?_⟩
  intro i j e
  exact Or.inl (List.mem_singleton.mpr e.1)

theorem witness (p : Site (Fin 3)) : Native.Path edge p xs ys :=
  Native.connected (List.finRange 3) List.mem_finRange single_cover p one_edge

theorem no_right {p : Site Empty} {a b : List (Site Empty)}
    (h : Native.Report (fun _ _ => False) a b) : Native.Path (fun _ _ => False) p a b :=
  Native.connected [] (fun i => Empty.elim i) ⟨[],by decide,fun _ _ e => False.elim e⟩ p h

theorem omitted_bit :
    ProfileAt ⟨true,false,true⟩ (atom 0) ⟨1,0,123,0⟩ ∧
    ¬ Profile (atom 0) ⟨1,0,123,0⟩ := by
  constructor
  · exact ⟨atom 0,by unfold Fits atom; decide,rfl⟩
  · intro h
    have a := h.tests.1 .any .on .any
    exact (by decide : ¬need .any .on .any ⟨1,0,123,0⟩ ≤ amount .any .on .any (atom 0)) a

end SurveyAffine.Bipartite.Three.Cover.Controls
#print axioms SurveyAffine.Bipartite.Three.Cover.Controls.witness
#print axioms SurveyAffine.Bipartite.Three.Cover.Controls.omitted_bit
