import SurveyCoverThree

/-! Ordinary count conventions and union sizes. -/
namespace SurveyAffine.Bipartite.Three.Cover.Native
open Sites

variable {I : Type} {E : I → I → Prop} {xs ys : List (Site I)}

theorem iff_counts :
    Report E xs ys ↔
      xs.length=ys.length ∧
      (∀ i, xs.countP (fun x => x i)=ys.countP (fun x => x i)) ∧
      ∀ i j, E i j → xs.countP (fun x => x i && x j)=ys.countP (fun x => x i && x j) := by
  have one (l : List (Site I)) (i : I) :
      sumOn l (coord i)=(l.countP (fun x => x i):Int) := hit_count _ _
  have two (l : List (Site I)) (i j : I) :
      sumOn l (joint i j)=(l.countP (fun x => x i && x j):Int) := by
    rw [←hit_count]
    exact s_all _ (fun x => (hit_and (x i) (x j)).symm)
  constructor
  · intro h
    refine ⟨h.frame,?_,?_⟩
    · simpa only [one,Int.ofNat_inj] using h.one
    · simpa only [two,Int.ofNat_inj] using h.two
  · rintro ⟨a,b,c⟩
    exact ⟨a,fun i => by rw [one,one,b],fun i j e => by rw [two,two,c i j e]⟩

theorem Path.union_hit (h : Path E empty xs ys) (k : Nat) (lo : covered xs≤k)
    (hi : k≤covered ys) :
    ∃ zs, Report E xs zs ∧ k≤covered zs ∧ covered zs≤k+1 := by
  induction h with
  | stay => exact ⟨_,Report.refl _ _,by omega,by omega⟩
  | @move a b e _ jump =>
    by_cases t : k=covered a
    · exact ⟨a,Report.refl _ _,by omega,by omega⟩
    · refine ⟨b,e,hi,?_⟩
      have frame := e.frame
      unfold empty at jump
      unfold covered at *
      omega
  | @join a b c x _ ih jh =>
    by_cases t : k≤covered b
    · exact ih lo t
    · obtain ⟨z,e,u,v⟩ := jh (by omega) hi
      exact ⟨z,x.report.trans e,u,v⟩

theorem union_interpolate (roster : List I) (full : ∀ i, i∈roster) (cover : AtMostThree E)
    (e : Report E xs ys) (k : Nat) (lo : covered xs≤k) (hi : k≤covered ys) :
    ∃ zs, Report E xs zs ∧ k≤covered zs ∧ covered zs≤k+1 :=
  (connected roster full cover empty e).union_hit k lo hi

theorem union_consecutive (roster : List I) (full : ∀ i, i∈roster) (cover : AtMostThree E)
    (e : Report E xs ys) (lt : covered xs < covered ys)
    (nothing : ∀ zs, Report E xs zs → covered xs < covered zs → covered ys ≤ covered zs) :
    covered ys ≤ covered xs + 2 := by
  obtain ⟨zs,h,a,b⟩ := union_interpolate roster full cover e (covered xs+1) (by omega) lt
  have := nothing zs h a
  omega

end SurveyAffine.Bipartite.Three.Cover.Native

#print axioms SurveyAffine.Bipartite.Three.Cover.Native.iff_counts
#print axioms SurveyAffine.Bipartite.Three.Cover.Native.union_interpolate
#print axioms SurveyAffine.Bipartite.Three.Cover.Native.union_consecutive
