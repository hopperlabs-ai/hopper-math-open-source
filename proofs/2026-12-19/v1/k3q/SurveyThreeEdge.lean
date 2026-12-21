import SurveyThree

namespace SurveyAffine.Bipartite.Three.WalkGeometry

def Between (l m h : Int) : Prop := (l ≤ m ∧ m ≤ h) ∨ (h ≤ m ∧ m ≤ l)

structure Inside (u v w : V) : Prop where
  same : obs w = obs u
  lower : ∀ i, min (u i) (v i) ≤ w i
  abBt : Between (ab u) (ab w) (ab v)
  acBt : Between (ac u) (ac w) (ac v)
  bcBt : Between (bc u) (bc w) (bc v)
  parity : Mixed w ∨ Between (even u) (even w) (even v)

structure UnitPair (a b : V) : Prop where
  bits : ∀ i, (a i = 0 ∧ b i = 0) ∨ (a i = 0 ∧ b i = 1) ∨ (a i = 1 ∧ b i = 0)
  same : obs a = obs b
  abBd : -1 ≤ ab a - ab b ∧ ab a - ab b ≤ 1
  acBd : -1 ≤ ac a - ac b ∧ ac a - ac b ≤ 1
  bcBd : -1 ≤ bc a - bc b ∧ bc a - bc b ≤ 1
  kind : ((total a = 2 ∨ total a = 4) ∧
           ((odd a = 0 ∧ even b = 0) ∨ (even a = 0 ∧ odd b = 0))) ∨
         (total a = 2 ∧ Mixed a ∧ Mixed b)

def Edge (u v : V) : Prop :=
  total u ≤ 6 ∨ ∃ c a b : V, Nonneg c ∧
    (∀ i, u i = c i + a i) ∧ (∀ i, v i = c i + b i) ∧ UnitPair a b

end SurveyAffine.Bipartite.Three.WalkGeometry
