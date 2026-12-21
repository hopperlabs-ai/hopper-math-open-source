import SurveyThreeAmounts

/-!
Removal from two close profiles. If both bit values occur at the source
we copy one from the target. Otherwise the source has two equal bits and
its slack covers twice the cost of removing one. Closeness loses at most
one unit. The individual target tests cover the zero-cost case.
-/
namespace SurveyAffine.Bipartite.Three
namespace BandProof

variable {u v y : V} {m : Moment} {x : X}

def available (u y : V) (x : X) (b : Bool) := if b then 0 < y x else y x < u x

theorem nonneg_drop (hu : Nonneg u) (hx : 0 < u x) : Nonneg (dropV u x) := by
  intro i
  by_cases hi : i = x
  · subst i; simp [dropV]; omega
  · simpa [dropV,hi] using hu i

theorem drop_obs (y : V) (x : X) : obs (dropV y x) = dropMoment (obs y) x true := by
  simp only [dropV,dropMoment,ite_true,atom,obs,total,Moment.mk.injEq]
  omega

theorem can_drop (h : Fits u y) (b : Bool) (ok : available u y x b) :
    Profile (dropV u x) (dropMoment (obs y) x b) := by
  cases b with
  | false =>
    change y x < u x at ok
    refine ⟨y,fun i => ⟨(h i).1,?_⟩,rfl⟩
    by_cases hi : i = x
    · subst i; simp [dropV]; omega
    · simpa [dropV,hi] using (h i).2
  | true =>
    change 0 < y x at ok
    refine ⟨dropV y x,fun i => ?_,drop_obs y x⟩
    by_cases hi : i = x
    · subst i; have := h x; simp [dropV]; omega
    · simpa [dropV,hi] using h i

theorem amount_drop (u : V) (x : X) (i j k : Mark) :
    amount i j k (dropV u x) = amount i j k u - cellCost i j k x := by
  have eq (t) : cellCost i j k t * dropV u x t =
      cellCost i j k t * u t - if t = x then cellCost i j k t else 0 := by
    by_cases h : t = x <;> simp [dropV,h,Int.mul_sub]
  simp only [amount,eq,Sites.s_sub,Sites.s_unique _ one_copy all_vertices]

theorem need_drop (m : Moment) (x : X) (b : Bool) (i j k : Mark) :
    need i j k (dropMoment m x b) = need i j k m - if b then demand i j k x else 0 := by
  have sub (p : Mark) (n f a z : Int) :
      mismatch p (n-f) (a-z) = mismatch p n a - mismatch p f z := by
    cases p <;> simp [mismatch] <;> omega
  cases b
  · simp [dropMoment]
  · simp only [dropMoment,ite_true,demand,need,sub]
    omega

theorem remaining_drop (u : V) (m : Moment) (x : X) (b : Bool) :
    remaining (dropV u x) (dropMoment m x b) = dropMoment (remaining u m) x (!b) := by
  unfold remaining
  rw [drop_obs]
  cases b <;> simp [dropMoment] <;> omega

/-- If all source bits agree, the test cost of removing a matching site
is covered by at least two copies' worth of source slack. -/
theorem transfer (h : Close u v) (hu : Fits u y) (two : 2 ≤ u x)
    (b : Bool) (all : y x = if b then u x else 0) (hv : Bounds v (obs y)) :
    Bounds (dropV v x) (dropMoment (obs y) x b) := by
  intro i j k
  let loss := cellCost i j k x - if b then demand i j k x else 0
  have nn : 0 ≤ loss := by
    have p : 0 ≤ cellCost i j k x := Int.le_max_left _ _
    have q : demand i j k x ≤ cellCost i j k x := Int.le_max_right _ _
    unfold loss; split <;> omega
  have margin : loss * 2 ≤ amount i j k u - need i j k (obs y) := by
    have s := slack hu i j k x
    rw [all] at s
    apply Int.le_trans (Int.mul_le_mul_of_nonneg_left two nn)
    unfold loss
    cases b <;> simpa [Int.sub_mul] using s
  have edge := near h i j k
  have old := hv i j k
  rw [amount_drop,need_drop]
  unfold loss at nn margin
  omega

theorem forced (s : MixedSuffices) (h : Close u v) (hu : Fits u y) (two : 2 ≤ u x)
    (b : Bool) (all : y x = if b then u x else 0) (pv : Profile v (obs y))
    (nv : Nonneg v) (pos : 0 < v x) (mv : Mixed (dropV v x)) :
    Profile (dropV v x) (dropMoment (obs y) x b) := by
  apply s _ _ (nonneg_drop nv pos) mv
  refine ⟨transfer h hu two b all pv.tests.1,?_⟩
  have other_all : other u y x = if !b then u x else 0 := by
    unfold other
    rw [all]
    cases b <;> simp
  have eq : remaining v (obs y) = obs (other u y) := by
    rw [other_obs,remaining_eq h.same]
  rw [remaining_drop,eq]
  exact transfer h (other_fits hu) two (!b) other_all (eq ▸ pv.tests.2)

theorem two_from (s : MixedSuffices) (h : Close u v) (two : 2 ≤ u x)
    (pu : Profile u m) (pv : Profile v m) (nv : Nonneg v) (pos : 0 < v x)
    (mv : Mixed (dropV v x)) :
    ∃ b, Profile (dropV u x) (dropMoment m x b) ∧ Profile (dropV v x) (dropMoment m x b) := by
  obtain ⟨y,hu,rfl⟩ := pu
  by_cases lo : y x = 0
  · exact ⟨false,can_drop hu false (x:=x) (show y x < u x by omega),
      forced s h hu two false lo pv nv pos mv⟩
  by_cases hi : y x = u x
  · exact ⟨true,can_drop hu true (x:=x) (show 0 < y x by omega),
      forced s h hu two true hi pv nv pos mv⟩
  obtain ⟨z,hz,e⟩ := pv
  have hyx := hu x
  have hzx := hz x
  by_cases hy : 0 < z x
  · refine ⟨true,can_drop hu true (x:=x) (show 0 < y x by omega),?_⟩
    rw [←e]
    exact can_drop hz true hy
  · refine ⟨false,can_drop hu false (x:=x) (show y x < u x by omega),?_⟩
    rw [←e]
    exact can_drop hz false (show z x < v x by omega)

theorem reverse (h : Close u v) : Close v u := by
  refine ⟨h.same.symm,fun i => ?_,?_,?_,?_⟩
  · have := h.single i; omega
  · have := h.abBd; omega
  · have := h.acBd; omega
  · have := h.bcBd; omega

end BandProof

theorem removal (s : MixedSuffices) : Removal := by
  intro J r u v x hu hv close pu pv ready
  have choice (j : J) :
      ∃ b, Profile (dropV u x) (dropMoment (r j) x b) ∧
        Profile (dropV v x) (dropMoment (r j) x b) := by
    rcases ready with ⟨two,mv⟩|⟨two,mu⟩
    · exact BandProof.two_from s close two (hu.2 j) (hv.2 j) hv.1 pv mv
    · obtain ⟨b,a,c⟩ := BandProof.two_from s (BandProof.reverse close) two
        (hv.2 j) (hu.2 j) hu.1 pu mu
      exact ⟨b,c,a⟩
  exact ⟨fun j => Classical.choose (choice j),
    ⟨BandProof.nonneg_drop hu.1 pu,fun j => (Classical.choose_spec (choice j)).1⟩,
    ⟨BandProof.nonneg_drop hv.1 pv,fun j => (Classical.choose_spec (choice j)).2⟩⟩

end SurveyAffine.Bipartite.Three

#print axioms SurveyAffine.Bipartite.Three.BandProof.amount_drop
#print axioms SurveyAffine.Bipartite.Three.BandProof.need_drop
#print axioms SurveyAffine.Bipartite.Three.BandProof.transfer
#print axioms SurveyAffine.Bipartite.Three.BandProof.forced
#print axioms SurveyAffine.Bipartite.Three.BandProof.two_from
#print axioms SurveyAffine.Bipartite.Three.removal
