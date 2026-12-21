import SurveyThreeBands

/-! Split the first two observations by their joint count t. In each
    of the four cells the number of selected third bits lies in a
    closed interval of integers. -/
namespace SurveyAffine.Bipartite.Three.Layers

def low (u : V) (m : Moment) : Int :=
  max (max 0 (m.a + m.b - m.n))
    (max (m.a - (u 1 + u 5)) (m.b - (u 2 + u 6)))

def high (u : V) (m : Moment) : Int :=
  min (min m.a m.b) (min (m.a + m.b - m.n + (u 0 + u 4)) (u 3 + u 7))

def least (u : V) (m : Moment) (t : Int) :=
  max 0 (m.n - m.a - m.b + t - u 0) + max 0 (m.a - t - u 1) +
  max 0 (m.b - t - u 2) + max 0 (t - u 3)

def most (u : V) (m : Moment) (t : Int) :=
  min (u 4) (m.n - m.a - m.b + t) + min (u 5) (m.a - t) +
  min (u 6) (m.b - t) + min (u 7) t

def Within (u : V) (m : Moment) (t : Int) := low u m ≤ t ∧ t ≤ high u m

def Covers (u : V) (m : Moment) : Prop :=
  (∃ t, Within u m t ∧ least u m t ≤ m.c) ∧ (∃ t, Within u m t ∧ m.c ≤ most u m t)

end SurveyAffine.Bipartite.Three.Layers
