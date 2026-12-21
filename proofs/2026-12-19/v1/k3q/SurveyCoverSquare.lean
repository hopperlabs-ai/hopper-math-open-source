import SurveyCoverModel

/-! Small projected neighborhoods. One missing incidence leaves a
two-by-two table with a single free integer cell. -/
namespace SurveyAffine.Bipartite.Three.Cover

def Within (t a : Int) := 0 ≤ t ∧ t ≤ a

theorem pair_fill (a b n : Int) (h : 0≤a ∧ 0≤b ∧ Within n (a+b)) :
    ∃ x y, Within x a ∧ Within y b ∧ x+y=n := by
  refine ⟨min a n,n-min a n,?_⟩
  unfold Within at *
  omega

theorem four_fill (a b c d n : Int)
    (h : 0≤a ∧ 0≤b ∧ 0≤c ∧ 0≤d ∧ Within n (a+b+c+d)) :
    ∃ w x y z, Within w a ∧ Within x b ∧ Within y c ∧ Within z d ∧ w+x+y+z=n := by
  obtain ⟨i,j,u,v,e⟩ := pair_fill (a+b) (c+d) n (by unfold Within at *; omega)
  obtain ⟨w,x,p,q,k⟩ := pair_fill a b i ⟨h.1,h.2.1,u⟩
  obtain ⟨y,z,s,t,l⟩ := pair_fill c d j ⟨h.2.2.1,h.2.2.2.1,v⟩
  exact ⟨w,x,y,z,p,q,s,t,by omega⟩

def Square (a b c d n x y : Int) :=
  0≤a ∧ 0≤b ∧ 0≤c ∧ 0≤d ∧
  Within x (b+d) ∧ Within (n-x) (a+c) ∧
  Within y (c+d) ∧ Within (n-y) (a+b) ∧
  n-x-y≤a ∧ x-y≤b ∧ y-x≤c ∧ x+y-n≤d

theorem square (a b c d n x y : Int) (h : Square a b c d n x y) :
    ∃ e f g k, Within e a ∧ Within f b ∧ Within g c ∧ Within k d ∧
      e+f+g+k=n ∧ f+k=x ∧ g+k=y := by
  let t := max (max 0 (x+y-n)) (max (x-b) (y-c))
  refine ⟨n-x-y+t,x-t,y-t,t,?_⟩
  unfold Square Within at h
  unfold Within t
  omega

def pack (a b c d e f g h : Int) : V := fun i =>
  match i.val with
  | 0 => a
  | 1 => b
  | 2 => c
  | 3 => d
  | 4 => e
  | 5 => f
  | 6 => g
  | _ => h

theorem axes (a b c d e f g h : Int) :
    obs (pack a b c d e f g h)=⟨a+b+c+d+e+f+g+h,b+d+f+h,c+d+g+h,e+f+g+h⟩ := rfl

theorem fits_pack (u : V) (a b c d e f g h : Int)
    (ha : Within a (u 0)) (hb : Within b (u 1)) (hc : Within c (u 2)) (hd : Within d (u 3))
    (he : Within e (u 4)) (hf : Within f (u 5)) (hg : Within g (u 6)) (hh : Within h (u 7)) :
    Fits u (pack a b c d e f g h) := by
  intro i
  have eight : ∀ k : X, k=0 ∨ k=1 ∨ k=2 ∨ k=3 ∨ k=4 ∨ k=5 ∨ k=6 ∨ k=7 := by decide
  rcases eight i with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ha
  · exact hb
  · exact hc
  · exact hd
  · exact he
  · exact hf
  · exact hg
  · exact hh

open BandProof
theorem Pass.atMask {d : Mask} {u : V} {m : Moment} (p : Pass d u m)
    (i j k : Mark) (a : Allowed d i j k) :
    need i j k m ≤ formula u i j k ∧ need i j k (remaining u m) ≤ formula u i j k := by
  rw [←amount_formula]
  exact ⟨p.1 i j k a,p.2 i j k a⟩

end SurveyAffine.Bipartite.Three.Cover
#print axioms SurveyAffine.Bipartite.Three.Cover.square
