import SurveyCoverSquare
import SurveyThreeLocal

/-! Signed column moves, with a bound at the full zero vertex.
An absent axis can be contracted and then split back without
increasing the variation of a nonzero projected move. -/
namespace SurveyAffine.Bipartite.Three.Cover

open Opposites

def Step (d : Mask) (f : V) := ∃ g : V,
  view d (obs g) = zero ∧ 0 < size g ∧ size g ≤ 6 ∧ (g 0).natAbs ≤ 2 ∧
  ∀ i, Along (f i) (g i)

def Descends (d : Mask) := ∀ f : V, view d (obs f) = zero → f ≠ (fun _ => 0) → Step d f

theorem full_zero (g : V) (e : obs g=zero) (h : size g ≤ 6) : (g 0).natAbs ≤ 2 := by
  simp only [obs,total,zero,Moment.mk.injEq] at e
  have wt : 3*g 0 + 2*(g 1+g 2+g 4) + g 3 + g 5 + g 6 = 0 := by omega
  have each (i : X) : -((g i).natAbs:Int)≤g i ∧ g i≤((g i).natAbs:Int) := by omega
  have h1 := each 1
  have h2 := each 2
  have h3 := each 3
  have h4 := each 4
  have h5 := each 5
  have h6 := each 6
  simp only [size,total] at h
  omega

theorem all_descend : Descends all := by
  intro f e ne
  rw [view_all] at e
  by_cases k : f 7 ≤ f 0
  · obtain ⟨g,⟨a,b,c⟩,z⟩ := conformal f e k ne
    exact ⟨g,by rw [view_all,a],b,c,full_zero _ a c,z⟩
  · let u : V := fun i => -f i
    have a : obs u=zero := by
      simp only [obs,total,zero,u,Moment.mk.injEq] at e ⊢
      omega
    have b : u 7 ≤ u 0 := by unfold u; omega
    have n : u ≠ (fun _ => 0) := by
      intro eq
      apply ne
      funext i
      have h := congrFun eq i
      change -f i = 0 at h
      omega
    obtain ⟨g,⟨r,s,t⟩,along⟩ := conformal u a b n
    let v : V := fun i => -g i
    have m : obs v=zero := by
      simp only [obs,total,zero,v,Moment.mk.injEq] at r ⊢
      omega
    have z : size v=size g := by simp only [size,v,Int.natAbs_neg]
    refine ⟨v,by rw [view_all,m],by omega,by omega,full_zero _ m (by omega),?_⟩
    intro i
    have p := along i
    unfold Along at *
    simp only [u,v] at p ⊢
    omega

theorem sub_view (d : Mask) (y z : V) (e : view d (obs y)=view d (obs z)) :
    view d (obs (fun i => z i-y i))=zero := by
  have hz : view d zero=zero := by simp [view,zero]
  rw [←hz,view_iff]
  rw [view_iff] at e
  simp only [obs,total,zero] at e ⊢
  refine ⟨by omega,fun h => ?_,fun h => ?_,fun h => ?_⟩
  · have := e.2.1 h; omega
  · have := e.2.2.1 h; omega
  · have := e.2.2.2 h; omega

theorem add_view (d : Mask) (y g : V) (e : view d (obs g)=zero) :
    view d (obs y)=view d (obs (fun i => y i+g i)) := by
  have hz : view d zero=zero := by simp [view,zero]
  rw [←hz,view_iff] at e
  rw [view_iff]
  simp only [obs,total,zero] at e ⊢
  refine ⟨by omega,fun h => ?_,fun h => ?_,fun h => ?_⟩
  · have := e.2.1 h; omega
  · have := e.2.2.1 h; omega
  · have := e.2.2.2 h; omega

theorem cancel {d : Mask} {f : V} {i j : X} (hi : 0<f i) (hj : f j<0)
    (e : view d (obs (atom i))=view d (obs (atom j))) : Step d f := by
  have ne : i≠j := by rintro rfl; omega
  have weight : ∀ a b : X, a≠b → size (fun z => atom a z-atom b z)=2 := by decide
  have w := weight i j ne
  refine ⟨_,sub_view d _ _ e.symm,by omega,by omega,?_,?_⟩
  · unfold atom
    split <;> split <;> omega
  · intro k
    unfold Along atom
    by_cases a : k=i
    · subst k; simp [ne]; omega
    by_cases b : k=j
    · subst k; simp [a]; omega
    simp [a,b]

theorem no_cancel {d : Mask} {f : V} (no : ¬Step d f) (i j : X)
    (e : view d (obs (atom i))=view d (obs (atom j))) (z : f i + f j=0) :
    f i=0 ∧ f j=0 := by
  by_cases p : 0<f i
  · exact False.elim (no (cancel p (by omega) e))
  by_cases q : 0<f j
  · exact False.elim (no (cancel q (by omega) e.symm))
  omega

theorem split_signed (x y k : Int) (h : Along (x+y) k) :
    ∃ a b, Along x a ∧ Along y b ∧ a+b=k ∧ a.natAbs+b.natAbs=k.natAbs := by
  by_cases pos : 0≤k
  · let a := min k (max 0 x)
    refine ⟨a,k-a,?_⟩
    unfold Along at *
    unfold a
    omega
  · let a := max k (min 0 x)
    refine ⟨a,k-a,?_⟩
    unfold Along at *
    unfold a
    omega

theorem along_zero {b : Int} (h : Along 0 b) : b=0 := by unfold Along at h; omega

theorem along_pack (f : V) (a b c d e h i j : Int)
    (ha : Along (f 0) a) (hb : Along (f 1) b) (hc : Along (f 2) c) (hd : Along (f 3) d)
    (he : Along (f 4) e) (hh : Along (f 5) h) (hi : Along (f 6) i) (hj : Along (f 7) j) :
    ∀ x, Along (f x) (pack a b c d e h i j x) := by
  intro x
  rcases eight x with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ha
  · exact hb
  · exact hc
  · exact hd
  · exact he
  · exact hh
  · exact hi
  · exact hj

theorem size_pack (a b c d e f g h : Int) :
    size (pack a b c d e f g h) =
      (a.natAbs:Int)+b.natAbs+c.natAbs+d.natAbs+e.natAbs+f.natAbs+g.natAbs+h.natAbs := rfl

end SurveyAffine.Bipartite.Three.Cover

#print axioms SurveyAffine.Bipartite.Three.Cover.all_descend
#print axioms SurveyAffine.Bipartite.Three.Cover.split_signed
