import SurveyThreeRemoval

/-! Binary subcubes. A one-bit profile and its complement must each
    satisfy the union bound inside every such subcube. -/
namespace SurveyAffine.Bipartite.Three

inductive Mark where
  | any | off | on
  deriving DecidableEq, Repr

def mismatch (d : Mark) (n t : Int) : Int :=
  match d with
  | .any => 0
  | .off => t
  | .on => n-t

def need (i j k : Mark) (m : Moment) : Int :=
  m.n - mismatch i m.n m.a - mismatch j m.n m.b - mismatch k m.n m.c

def demand (i j k : Mark) (x : X) : Int :=
  need i j k (obs (atom x))

def cellCost (i j k : Mark) (x : X) : Int := max 0 (demand i j k x)

def amount (i j k : Mark) (u : V) : Int :=
  sumOn vertices (fun x => cellCost i j k x * u x)

def remaining (u : V) (m : Moment) : Moment :=
  ⟨(obs u).n-m.n,(obs u).a-m.a,(obs u).b-m.b,(obs u).c-m.c⟩

def Bounds (u : V) (m : Moment) : Prop := ∀ i j k, need i j k m ≤ amount i j k u
def Tests (u : V) (m : Moment) : Prop := Bounds u m ∧ Bounds u (remaining u m)
def MixedSuffices : Prop := ∀ u m, Nonneg u → Mixed u → Tests u m → Profile u m

end SurveyAffine.Bipartite.Three
