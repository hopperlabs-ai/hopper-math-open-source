import SurveyThreeEdge

/-! Delete one common site from two profiles. A single choice of the
    new right word must work at both histograms. -/
namespace SurveyAffine.Bipartite.Three
open WalkGeometry

def dropV (u : V) (x : X) : V := fun i => u i - if i = x then 1 else 0
def atom (x : X) : V := fun i => if i = x then 1 else 0

def dropMoment (b : Moment) (x : X) (e : Bool) : Moment :=
  if e then
    let w := obs (atom x)
    ⟨b.n - w.n, b.a - w.a, b.b - w.b, b.c - w.c⟩
  else b

def ReadyAt (u v : V) (x : X) :=
  (2 ≤ u x ∧ Mixed (dropV v x)) ∨ (2 ≤ v x ∧ Mixed (dropV u x))

structure Close (u v : V) : Prop where
  same : obs u = obs v
  single : ∀ i, -1 ≤ u i - v i ∧ u i - v i ≤ 1
  abBd : -1 ≤ ab u - ab v ∧ ab u - ab v ≤ 1
  acBd : -1 ≤ ac u - ac v ∧ ac u - ac v ≤ 1
  bcBd : -1 ≤ bc u - bc v ∧ bc u - bc v ≤ 1

def Removal : Prop :=
  ∀ {J : Type} (r : J → Moment) (u v : V) (x : X), Feasible u r → Feasible v r →
    Close u v → 0 < u x → 0 < v x → ReadyAt u v x →
    ∃ e : J → Bool, Feasible (dropV u x) (fun j => dropMoment (r j) x (e j)) ∧
      Feasible (dropV v x) (fun j => dropMoment (r j) x (e j))

end SurveyAffine.Bipartite.Three
