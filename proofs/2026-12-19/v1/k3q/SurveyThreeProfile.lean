import SurveyThreeTests

/-!
A numerical profile criterion. On either pure parity class the four
entries are forced by the four moments. Their doubled values must be
even integers within the doubled capacities. On a mixed histogram use
the subcube tests under the stated sufficiency hypothesis.
-/
namespace SurveyAffine.Bipartite.Three

def DoubleFit (cap t : Int) : Prop := t % 2 = 0 ∧ 0 ≤ t ∧ t ≤ 2*cap

def EvenCheck (u : V) (m : Moment) : Prop :=
  DoubleFit (u 0) (2*m.n-m.a-m.b-m.c) ∧
  DoubleFit (u 3) (m.a+m.b-m.c) ∧
  DoubleFit (u 5) (m.a+m.c-m.b) ∧
  DoubleFit (u 6) (m.b+m.c-m.a)

def OddCheck (u : V) (m : Moment) : Prop :=
  DoubleFit (u 1) (m.n+m.a-m.b-m.c) ∧
  DoubleFit (u 2) (m.n+m.b-m.a-m.c) ∧
  DoubleFit (u 4) (m.n+m.c-m.a-m.b) ∧
  DoubleFit (u 7) (m.a+m.b+m.c-m.n)

def Numeric (u : V) (m : Moment) : Prop :=
  if 0 < even u ∧ 0 < odd u then Tests u m
  else if odd u = 0 then EvenCheck u m else OddCheck u m

namespace ParityCheck

def four (i j k l : X) (a b c d : Int) : V :=
  fun x => if x = i then a else if x = j then b else if x = k then c
    else if x = l then d else 0

theorem fits {u : V} (hu : Nonneg u) {i j k l : X} {a b c d : Int}
    (ha : 0 ≤ a ∧ a ≤ u i) (hb : 0 ≤ b ∧ b ≤ u j)
    (hc : 0 ≤ c ∧ c ≤ u k) (hd : 0 ≤ d ∧ d ≤ u l) :
    Fits u (four i j k l a b c d) := by
  intro x
  unfold four
  split
  · subst x; exact ha
  split
  · subst x; exact hb
  split
  · subst x; exact hc
  split
  · subst x; exact hd
  · exact ⟨Int.le_refl _,hu x⟩

theorem halve {cap t : Int} (h : DoubleFit cap t) :
    ∃ a : Int, (0 ≤ a ∧ a ≤ cap) ∧ t = 2*a := by
  unfold DoubleFit at h
  exact ⟨t/2,by omega⟩

theorem even_iff {u : V} (hu : Nonneg u) (pure : odd u = 0) (m : Moment) :
    Profile u m ↔ EvenCheck u m := by
  constructor
  · rintro ⟨y,hy,rfl⟩
    have h0 := hy 0
    have h1 := hy 1
    have h2 := hy 2
    have h3 := hy 3
    have h4 := hy 4
    have h5 := hy 5
    have h6 := hy 6
    have h7 := hy 7
    unfold odd at pure
    have h : y 1 = 0 ∧ y 2 = 0 ∧ y 4 = 0 ∧ y 7 = 0 := by omega
    simp only [EvenCheck,DoubleFit,obs,total,h.1,h.2.1,h.2.2.1,h.2.2.2]
    omega
  · rintro ⟨a,b,c,d⟩
    obtain ⟨p,hp,ep⟩ := halve a
    obtain ⟨q,hq,eq⟩ := halve b
    obtain ⟨r,hr,er⟩ := halve c
    obtain ⟨s,hs,es⟩ := halve d
    refine ⟨_,fits hu hp hq hr hs,?_⟩
    cases m
    simp +decide [obs,total,four] at ep eq er es ⊢
    omega

theorem odd_iff {u : V} (hu : Nonneg u) (pure : even u = 0) (m : Moment) :
    Profile u m ↔ OddCheck u m := by
  constructor
  · rintro ⟨y,hy,rfl⟩
    have h0 := hy 0
    have h1 := hy 1
    have h2 := hy 2
    have h3 := hy 3
    have h4 := hy 4
    have h5 := hy 5
    have h6 := hy 6
    have h7 := hy 7
    unfold even at pure
    have h : y 0 = 0 ∧ y 3 = 0 ∧ y 5 = 0 ∧ y 6 = 0 := by omega
    simp only [OddCheck,DoubleFit,obs,total,h.1,h.2.1,h.2.2.1,h.2.2.2]
    omega
  · rintro ⟨a,b,c,d⟩
    obtain ⟨p,hp,ep⟩ := halve a
    obtain ⟨q,hq,eq⟩ := halve b
    obtain ⟨r,hr,er⟩ := halve c
    obtain ⟨s,hs,es⟩ := halve d
    refine ⟨_,fits hu hp hq hr hs,?_⟩
    cases m
    simp +decide [obs,total,four] at ep eq er es ⊢
    omega

end ParityCheck

theorem numeric_iff (s : MixedSuffices) {u : V} (hu : Nonneg u) (m : Moment) :
    Profile u m ↔ Numeric u m := by
  unfold Numeric
  split
  · next h => exact ⟨Profile.tests,s _ _ hu h⟩
  · next hm =>
    split
    · next ho => exact ParityCheck.even_iff hu ho m
    · next ho =>
      have h0 := hu 0
      have h1 := hu 1
      have h2 := hu 2
      have h3 := hu 3
      have h4 := hu 4
      have h5 := hu 5
      have h6 := hu 6
      have h7 := hu 7
      apply ParityCheck.odd_iff hu
      unfold even odd at *
      omega

def evenOnes : V := ParityCheck.four 0 3 5 6 1 1 1 1
def middle : Moment := ⟨2,1,1,1⟩

/-- The fractional assignment of one half at each even vertex passes
all tests. The forced doubled counts are all one, excluding every
integral assignment. -/
theorem pure_counterexample :
    Nonneg evenOnes ∧ Tests evenOnes middle ∧ ¬ Profile evenOnes middle := by
  have nn : Nonneg evenOnes := by unfold Nonneg; decide
  have b : Bounds evenOnes middle := by
    intro i j k
    cases i <;> cases j <;> cases k <;> decide
  have eq : remaining evenOnes middle = middle := rfl
  have no : ¬ EvenCheck evenOnes middle := by unfold EvenCheck DoubleFit; decide
  exact ⟨nn,⟨b,eq.symm ▸ b⟩,fun h => no ((ParityCheck.even_iff nn rfl middle).mp h)⟩

end SurveyAffine.Bipartite.Three

#print axioms SurveyAffine.Bipartite.Three.ParityCheck.even_iff
#print axioms SurveyAffine.Bipartite.Three.ParityCheck.odd_iff
#print axioms SurveyAffine.Bipartite.Three.numeric_iff
#print axioms SurveyAffine.Bipartite.Three.pure_counterexample
