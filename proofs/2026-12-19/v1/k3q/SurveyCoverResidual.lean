import SurveyCoverEmpty
import SurveyCoverRoute

/-! Choose and couple realizations of a short residual. The blank
count is the smallest unselected count at the full zero word, or the
entire zero-word count if there are no right columns. -/
namespace SurveyAffine.Bipartite.Three.Cover
open Realization Gap

variable {J : Type} {G : Graph J} {u v : V} {r : J → Moment} {xs ys : Table J}

def Displays (G : Graph J) (u : V) (r : J → Moment) (xs : Table J) :=
  hist xs=u ∧ ∀ j, readings G xs j=view (G.sees j) (r j)

def Short (G : Graph J) (u v : V) (r : J → Moment) :=
  ∃ ps qs : Table J, Displays G u r ps ∧ Displays G v r qs ∧
    Replace ps qs ∧ (blanks ps-blanks qs).natAbs≤2

theorem Displays.feas (h : Displays G u r xs) : Feas G u r := by
  rw [←h.1]
  exact ⟨nonneg xs,fun j => ⟨_,fits xs j,h.2 j⟩⟩

theorem display (h : Feas G u r) :
    ∃ xs : Table J, Displays G u r xs ∧ ∀ j, Vacant (G.sees j) u (col xs j) := by
  let y := fun j => Classical.choose (prefer (h.2 j))
  have law (j) : Fits u (y j) ∧ view (G.sees j) (obs (y j))=view (G.sees j) (r j) ∧
      Vacant (G.sees j) u (y j) := Classical.choose_spec (prefer (h.2 j))
  have c (j) : col (realize u y) j = y j := realize_col j (law j).1
  refine ⟨realize u y,⟨realize_hist h.1 y,fun j => ?_⟩,fun j => ?_⟩
  · rw [readings,c]
    exact (law j).2.1
  · rw [c]
    exact (law j).2.2

theorem empty_right (none : ¬Nonempty J) (xs : Table J) : blanks xs=hist xs 0 := by
  induction xs with
  | nil => rfl
  | cons p xs ih =>
    have iff : isBlank p=true ↔ code p.1=0 := by
      rw [blank_iff]
      exact ⟨And.left,fun x => ⟨x,fun j => False.elim (none ⟨j⟩)⟩⟩
    have eq : isBlank p=decide (code p.1=0) := by
      by_cases e : code p.1=0
      · rw [iff.mpr e,decide_eq_true e]
      · rw [Bool.eq_false_iff.mpr (fun t => e (iff.mp t)),decide_eq_false e]
    rw [blanks_cons,hist_cons,ih,eq,atWord]

theorem nested (j₀ : J) (h : Feas G u r) :
    ∃ xs : Table J, Displays G u r xs ∧ (∀ j, Vacant (G.sees j) u (col xs j)) ∧
      (∃ j, blanks xs=u 0-col xs j 0) ∧ ∀ j, blanks xs≤u 0-col xs j 0 := by
  obtain ⟨xs,d,p⟩ := display h
  obtain ⟨ys,a,hs,le⟩ := Gap.normalize j₀ xs
  have hy := a.left.symm.trans d.1
  rw [hy] at hs le
  refine ⟨ys,⟨hy,fun j => ?_⟩,fun j => ?_,hs,le⟩
  · rw [readings,←a.right]; exact d.2 j
  · rw [←a.right]; exact p j

theorem small (hu : Feas G u r) (hv : Feas G v r) (same : obs u=obs v)
    (mass : total u≤6) (near : (u 0-v 0).natAbs≤1) : Short G u v r := by
  have repl {as bs : Table J} (a : Displays G u r as) (b : Displays G v r bs) :
      Replace as bs := by
    have x := congrArg total a.1
    have y := congrArg total b.1
    have z : total u=total v := congrArg Moment.n same
    rw [total_hist] at x y
    exact ⟨as,bs,[],by omega,by omega,by simp,by simp⟩
  by_cases active : Nonempty J
  · obtain ⟨j₀⟩ := active
    obtain ⟨ps,p,x,⟨i,hi⟩,lp⟩ := nested j₀ hu
    obtain ⟨qs,q,y,⟨j,hj⟩,lq⟩ := nested j₀ hv
    refine ⟨ps,qs,p,q,repl p q,?_⟩
    have bound (k : J) : ((u 0-col ps k 0)-(v 0-col qs k 0)).natAbs≤2 := by
      have f := fits ps k
      have g := fits qs k
      rw [p.1] at f
      rw [q.1] at g
      exact zero_gap f g (x k) (y k) same ((p.2 k).trans (q.2 k).symm) mass near
    have := lp j
    have := lq i
    have := bound i
    have := bound j
    omega
  · obtain ⟨ps,p,_⟩ := display hu
    obtain ⟨qs,q,_⟩ := display hv
    refine ⟨ps,qs,p,q,repl p q,?_⟩
    rw [empty_right active,empty_right active,p.1,q.1]
    omega

end SurveyAffine.Bipartite.Three.Cover

#print axioms SurveyAffine.Bipartite.Three.Cover.display
#print axioms SurveyAffine.Bipartite.Three.Cover.small
