import SurveyCoverContract

namespace SurveyAffine.Bipartite.Three.Cover
open Opposites

inductive Column (d : Mask) (u : V) : V → V → Prop where
  | stay {a} : Column d u a a
  | move {a b} : Fits u a → Fits u b → view d (obs a)=view d (obs b) → dist a b≤6 →
      (a 0-b 0).natAbs≤2 → Column d u a b
  | join {a b c} : Column d u a b → Column d u b c → Column d u a c

theorem local_column (d : Mask) (u y z : V) (hy : Fits u y) (hz : Fits u z)
    (e : view d (obs y)=view d (obs z)) : Column d u y z := by
  suffices ∀ n : Nat, ∀ a : V, Fits u a → view d (obs a)=view d (obs z) →
      dist a z < (n:Int) → Column d u a z from this ((dist y z).toNat+1) y hy e (by omega)
  intro n
  induction n with
  | zero =>
    intro a _ _ h
    simp only [dist,total] at h
    omega
  | succ n ih =>
    intro a ha ea bound
    by_cases same : a=z
    · subst a; exact .stay
    have ne : (fun i => z i-a i) ≠ (fun _ => 0) := by
      intro eq
      exact same (funext (fun i => (Int.sub_eq_zero.mp (congrFun eq i)).symm))
    obtain ⟨g,ok,pos,small,near,along⟩ := descends d _ (sub_view d _ _ ea) ne
    have hw := add_fit ha hz along
    have eq := add_view d a g ok
    refine .join (.move ha hw eq (by rw [dist_step]; exact small) ?_) ?_
    · change (a 0-(a 0+g 0)).natAbs≤2
      omega
    · exact ih _ hw (eq.symm.trans ea) (by have := dist_rest along; omega)

end SurveyAffine.Bipartite.Three.Cover

#print axioms SurveyAffine.Bipartite.Three.Cover.local_column
