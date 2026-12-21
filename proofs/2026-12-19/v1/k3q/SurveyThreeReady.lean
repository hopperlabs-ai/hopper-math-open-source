import SurveyThreeRemoval

/-! An edge above six sites always has a removable common site.
    A pure step uses the four places of one parity. A mixed step
    uses the eight places of the cube. -/
namespace SurveyAffine.Bipartite.Three.WalkGeometry

private theorem high_even (u v : V) (hu : 4 < even u) (he : 1 < even v) (ho : 0 < odd v) :
    ∃ x, 2 ≤ u x ∧ Mixed (dropV v x) := by
  unfold even at hu he
  unfold odd at ho
  have h : 2 ≤ u 0 ∨ 2 ≤ u 3 ∨ 2 ≤ u 5 ∨ 2 ≤ u 6 := by omega
  rcases h with h|h|h|h
  · refine ⟨0,h,?_⟩
    simp [Mixed,even,odd,dropV]
    omega
  · refine ⟨3,h,?_⟩
    simp [Mixed,even,odd,dropV]
    omega
  · refine ⟨5,h,?_⟩
    simp [Mixed,even,odd,dropV]
    omega
  · refine ⟨6,h,?_⟩
    simp [Mixed,even,odd,dropV]
    omega

private theorem high_odd (u v : V) (hu : 4 < odd u) (ho : 1 < odd v) (he : 0 < even v) :
    ∃ x, 2 ≤ u x ∧ Mixed (dropV v x) := by
  unfold odd at hu ho
  unfold even at he
  have h : 2 ≤ u 1 ∨ 2 ≤ u 2 ∨ 2 ≤ u 4 ∨ 2 ≤ u 7 := by omega
  rcases h with h|h|h|h
  · refine ⟨1,h,?_⟩
    simp [Mixed,even,odd,dropV]
    omega
  · refine ⟨2,h,?_⟩
    simp [Mixed,even,odd,dropV]
    omega
  · refine ⟨4,h,?_⟩
    simp [Mixed,even,odd,dropV]
    omega
  · refine ⟨7,h,?_⟩
    simp [Mixed,even,odd,dropV]
    omega

private theorem add_even {c a u : V} (eq : ∀ i, u i = c i + a i) :
    even u = even c + even a := by
  simp only [even,eq]
  omega

private theorem add_odd {c a u : V} (eq : ∀ i, u i = c i + a i) :
    odd u = odd c + odd a := by
  simp only [odd,eq]
  omega

theorem total_parts (c : V) : total c = even c + odd c := by
  unfold total even odd
  omega

theorem add_total {c a u : V} (eq : ∀ i, u i = c i + a i) :
    total u = total c + total a := by
  rw [total_parts u, total_parts c, total_parts a, add_even eq, add_odd eq]
  omega

private theorem nine_places {c a b : V} (h : 8 < total c + total a + total b) :
    ∃ x, 2 ≤ c x + a x + b x := by
  apply Classical.byContradiction
  intro bad
  have small (x : X) : c x + a x + b x ≤ 1 := by
    have : ¬ 2 ≤ c x + a x + b x := fun t => bad ⟨x,t⟩
    omega
  have := small 0
  have := small 1
  have := small 2
  have := small 3
  have := small 4
  have := small 5
  have := small 6
  have := small 7
  unfold total at h
  omega

theorem drop_nonneg {c : V} {x : X} (hc : Nonneg c) (h : 0 < c x) :
    Nonneg (dropV c x) := by
  intro i
  have := hc i
  unfold dropV
  split
  · subst i
    omega
  · omega

private theorem mixed_after {c a u : V} {x : X} (eq : ∀ i, u i = c i + a i)
    (hc : Nonneg c) (h : 0 < c x) (ha : Mixed a) : Mixed (dropV u x) := by
  have lo (i : X) : a i ≤ dropV u x i := by
    have := drop_nonneg hc h i
    unfold dropV at *
    rw [eq]
    omega
  have := lo 0
  have := lo 1
  have := lo 2
  have := lo 3
  have := lo 4
  have := lo 5
  have := lo 6
  have := lo 7
  unfold Mixed even odd at ha ⊢
  omega

theorem close_pair {u v c a b : V} (eq : obs u = obs v)
    (eu : ∀ i, u i = c i + a i) (ev : ∀ i, v i = c i + b i) (pair : UnitPair a b) :
    Close u v := by
  refine ⟨eq,?_,?_,?_,?_⟩
  · intro i
    have := pair.bits i
    rw [eu,ev]
    omega
  · have := pair.abBd
    simp only [ab,eu,ev] at *
    omega
  · have := pair.acBd
    simp only [ac,eu,ev] at *
    omega
  · have := pair.bcBd
    simp only [bc,eu,ev] at *
    omega

theorem ready {u v c a b : V} (hc : Nonneg c)
    (eu : ∀ i, u i = c i + a i) (ev : ∀ i, v i = c i + b i) (pair : UnitPair a b)
    (large : 6 < total u) : ∃ x, 0 < c x ∧ ReadyAt u v x := by
  have eq : total a = total b := congrArg Moment.n pair.same
  have more := add_total eu
  rcases pair.kind with ⟨size,par⟩|⟨size,ma,mb⟩
  · have uE := add_even eu
    have uO := add_odd eu
    have vE := add_even ev
    have vO := add_odd ev
    have := total_parts a
    have := total_parts b
    have := total_parts c
    have ce : 0 ≤ even c := by
      have := hc 0
      have := hc 3
      have := hc 5
      have := hc 6
      unfold even
      omega
    have co : 0 ≤ odd c := by
      have := hc 1
      have := hc 2
      have := hc 4
      have := hc 7
      unfold odd
      omega
    have hit : (4 < even u ∧ 1 < even v ∧ 0 < odd v) ∨
               (4 < odd u ∧ 1 < odd v ∧ 0 < even v) ∨
               (4 < even v ∧ 1 < even u ∧ 0 < odd u) ∨
               (4 < odd v ∧ 1 < odd u ∧ 0 < even u) := by omega
    have found : ∃ x, ReadyAt u v x := by
      rcases hit with ⟨i,j,k⟩|⟨i,j,k⟩|⟨i,j,k⟩|⟨i,j,k⟩
      · obtain ⟨x,h⟩ := high_even u v i j k
        exact ⟨x,Or.inl h⟩
      · obtain ⟨x,h⟩ := high_odd u v i j k
        exact ⟨x,Or.inl h⟩
      · obtain ⟨x,h⟩ := high_even v u i j k
        exact ⟨x,Or.inr h⟩
      · obtain ⟨x,h⟩ := high_odd v u i j k
        exact ⟨x,Or.inr h⟩
    obtain ⟨x,hx⟩ := found
    refine ⟨x,?_,hx⟩
    have := pair.bits x
    have := eu x
    have := ev x
    unfold ReadyAt at hx
    omega
  · have big : 8 < total c + total a + total b := by omega
    obtain ⟨x,hx⟩ := nine_places big
    have := pair.bits x
    have h : 0 < c x := by omega
    have high : 2 ≤ u x ∨ 2 ≤ v x := by rw [eu,ev]; omega
    refine ⟨x,h,?_⟩
    rcases high with hi|hi
    · exact Or.inl ⟨hi,mixed_after ev hc h mb⟩
    · exact Or.inr ⟨hi,mixed_after eu hc h ma⟩

end SurveyAffine.Bipartite.Three.WalkGeometry
