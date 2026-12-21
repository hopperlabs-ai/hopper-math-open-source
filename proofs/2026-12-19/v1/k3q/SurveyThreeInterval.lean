import SurveyThreeLayers

/-!
Four cell deficits have slopes +1, −1, −1, +1. A sum of their
positive parts is at most d iff all sixteen partial sums are at most d.
Separate these into lower, constant and upper inequalities on t.
-/
namespace SurveyAffine.Bipartite.Three.Layers

structure Deficits (a b c e d l h : Int) : Prop where
  range : l ≤ h
  empty : 0 ≤ d
  ba : b-a ≤ d
  be : b-e ≤ d
  ca : c-a ≤ d
  ce : c-e ≤ d
  all : b+c-a-e ≤ d
  la : l-a ≤ d
  le : l-e ≤ d
  lae : 2*l-a-e ≤ d
  lbae : l+b-a-e ≤ d
  lcae : l+c-a-e ≤ d
  bh : b-h ≤ d
  ch : c-h ≤ d
  bch : b+c-2*h ≤ d
  bcah : b+c-a-h ≤ d
  bceh : b+c-e-h ≤ d

private def start (a b c e d l : Int) :=
  max (max l (max (b-d) (c-d)))
    (max ((b+c-d+1)/2) (max (b+c-a-d) (b+c-e-d)))

private def stop (a b c e d h : Int) :=
  min (min h (min (d+a) (d+e)))
    (min ((d+a+e)/2) (min (d+a+e-b) (d+a+e-c)))

set_option maxHeartbeats 2000000 in
private theorem ordered {a b c e d l h : Int} (ok : Deficits a b c e d l h) :
    start a b c e d l ≤ stop a b c e d h := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_⟩ := ok
  simp only [start,stop,Int.max_le,Int.le_min]
  repeat' constructor
  all_goals omega

set_option maxHeartbeats 2000000 in
theorem minimize {a b c e d l h : Int} (ok : Deficits a b c e d l h) :
    ∃ t : Int, (l ≤ t ∧ t ≤ h) ∧
      max 0 (t-a) + max 0 (b-t) + max 0 (c-t) + max 0 (t-e) ≤ d := by
  have z := ordered ok
  generalize ht : start a b c e d l = t at z
  have low : start a b c e d l ≤ t := Int.le_of_eq ht
  clear ht
  simp only [start,stop,Int.max_le,Int.le_min] at low z
  obtain ⟨⟨lt,p,q⟩,r,s,u⟩ := low
  obtain ⟨⟨th,p',q'⟩,r',s',u'⟩ := z
  obtain ⟨_,z,a₁,a₂,a₃,a₄,a₅,_⟩ := ok
  refine ⟨t,⟨lt,th⟩,?_⟩
  omega

end SurveyAffine.Bipartite.Three.Layers

#print axioms SurveyAffine.Bipartite.Three.Layers.minimize
