import SurveyThreeBands

/-!
Every selected assignment and its complement satisfy the twenty-seven
subcube tests. For a fixed cell its unused contribution bounds how much
one can subtract from the right side of a test. This also provides the
slack needed to remove a common site at two neighboring histograms.
-/
namespace SurveyAffine.Bipartite.Three
namespace BandProof

theorem all_vertices (x : X) : x ∈ vertices := by revert x; decide

theorem one_copy : vertices.Nodup := by decide

theorem need_sum (i j k : Mark) (y : V) :
    need i j k (obs y) = sumOn vertices (fun x => demand i j k x * y x) := by
  have hn : sumOn vertices (fun x => (obs (atom x)).n * y x) = (obs y).n := by
    simp +decide [vertices,sumOn,obs,atom,total]; omega
  have ha : sumOn vertices (fun x => (obs (atom x)).a * y x) = (obs y).a := by
    simp +decide [vertices,sumOn,obs,atom]; omega
  have hb : sumOn vertices (fun x => (obs (atom x)).b * y x) = (obs y).b := by
    simp +decide [vertices,sumOn,obs,atom]; omega
  have hc : sumOn vertices (fun x => (obs (atom x)).c * y x) = (obs y).c := by
    simp +decide [vertices,sumOn,obs,atom]; omega
  have bit (p : Mark) (v : Moment → Int) (e :
      sumOn vertices (fun x => v (obs (atom x)) * y x) = v (obs y)) :
      sumOn vertices (fun x => mismatch p (obs (atom x)).n (v (obs (atom x))) * y x) =
      mismatch p (obs y).n (v (obs y)) := by
    cases p <;> simp [mismatch,Int.sub_mul,Sites.s_sub,hn,e]
  unfold need demand
  simp only [need,Int.sub_mul,Sites.s_sub,hn,bit i Moment.a ha,bit j Moment.b hb,bit k Moment.c hc]

theorem nonnegative {u y : V} (h : Fits u y) (i j k : Mark) (x : X) :
    0 ≤ cellCost i j k x * u x - demand i j k x * y x := by
  have hc : 0 ≤ cellCost i j k x := Int.le_max_left _ _
  have hd : demand i j k x ≤ cellCost i j k x := Int.le_max_right _ _
  have a := Int.mul_le_mul_of_nonneg_right hd (h x).1
  have b := Int.mul_le_mul_of_nonneg_left (h x).2 hc
  omega

theorem term {z : V} (h : Nonneg z) (x : X) : z x ≤ sumOn vertices z := by
  have s := Sites.s_nonneg vertices (f := fun i => z i - if i = x then z i else 0) (by
    intro i _
    by_cases e : i = x
    · simp [e]
    · simpa [e] using h i)
  rw [Sites.s_sub,Sites.s_unique _ one_copy all_vertices] at s
  omega

theorem slack {u y : V} (h : Fits u y) (i j k : Mark) (x : X) :
    cellCost i j k x * u x - demand i j k x * y x ≤
      amount i j k u - need i j k (obs y) := by
  rw [need_sum,amount,←Sites.s_sub]
  exact term (nonnegative h i j k) x

theorem bounds {u y : V} (h : Fits u y) : Bounds u (obs y) := by
  intro i j k
  have s := slack h i j k 0
  have p := nonnegative h i j k 0
  omega

def other (u y : V) : V := fun x => u x - y x

theorem other_fits {u y : V} (h : Fits u y) : Fits u (other u y) := by
  intro x
  change 0 ≤ u x - y x ∧ u x - y x ≤ u x
  have := h x
  omega

theorem other_obs (u y : V) : obs (other u y) = remaining u (obs y) := by
  simp only [obs,other,remaining,total,Moment.mk.injEq]
  omega

theorem remaining_eq {u v : V} (e : obs u = obs v) (m : Moment) :
    remaining u m = remaining v m := by simp only [remaining,e]

end BandProof

theorem Profile.tests {u : V} {m : Moment} (h : Profile u m) : Tests u m := by
  obtain ⟨y,hy,rfl⟩ := h
  refine ⟨BandProof.bounds hy,?_⟩
  rw [←BandProof.other_obs]
  exact BandProof.bounds (BandProof.other_fits hy)

end SurveyAffine.Bipartite.Three

#print axioms SurveyAffine.Bipartite.Three.BandProof.need_sum
#print axioms SurveyAffine.Bipartite.Three.BandProof.slack
#print axioms SurveyAffine.Bipartite.Three.Profile.tests
