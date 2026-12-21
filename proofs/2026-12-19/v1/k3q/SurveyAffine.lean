import Std

/-! A finite binary configuration with a single affine dependence. -/
namespace SurveyAffine

def sumOn {T : Type} (l : List T) (v : T → Int) : Int := (l.map v).sum

def Vanish {C K : Type} (cols : List C) (bit : K → C → Bool) (v : C → Int) : Prop :=
  sumOn cols v = 0 ∧ ∀ k, sumOn cols (fun c => if bit k c then v c else 0) = 0

structure Block (C K : Type) where
  cols : List C
  keys : List K
  colNd : cols.Nodup
  keyNd : keys.Nodup
  colAll (c : C) : c ∈ cols
  keyAll (k : K) : k ∈ keys
  src : C
  dst : C
  apart : src ≠ dst
  bit : K → C → Bool
  amp : Nat
  v : C → Int
  source : v src = 1
  target : v dst = (amp : Int)
  base : Vanish cols bit v
  unique (w : C → Int) : Vanish cols bit w → ∀ c, w c = w src * v c

end SurveyAffine
