import SurveyThreeLayers

/-!
The feasible 11-counts form an integer interval. The attainable counts
of the third bit at two neighboring parameters never skip an integer
when both parities have positive capacity. This yields an actual choice
of the eight per-word counts from the two one-sided witnesses in Covers.
-/
namespace SurveyAffine.Bipartite.Three.Layers

private def Room (r s n : Int) := 0 ≤ n ∧ n ≤ r+s

private theorem rooms {u : V} {m : Moment} {t : Int} (w : Within u m t) :
    Room (u 0) (u 4) (m.n - m.a - m.b + t) ∧ Room (u 1) (u 5) (m.a - t) ∧
    Room (u 2) (u 6) (m.b - t) ∧ Room (u 3) (u 7) t := by
  unfold Within low high at w
  unfold Room
  omega

private def Rise (r l h : Int) := l ≤ h+1 ∧ (0 < r → l ≤ h)
private def Fall (s l h : Int) := l ≤ h ∧ (0 < s → l+1 ≤ h)

private theorem neighbor {r s a b : Int} (hr : 0 ≤ r) (hs : 0 ≤ s)
    (p : Room r s a) (q : Room r s b) (one : b = a+1) :
    Rise r (max 0 (b-r)) (min s a) ∧ Fall s (max 0 (a-r)) (min s b) := by
  unfold Room at p q
  unfold Rise Fall
  omega

private theorem splice {a b c d l₀ l₁ l₂ l₃ h₀ h₁ h₂ h₃ : Int}
    (r : Rise a l₀ h₀) (s : Fall b l₁ h₁) (t : Fall c l₂ h₂) (v : Rise d l₃ h₃)
    (someCap : 0 < a+d+b+c) : l₀ + l₁ + l₂ + l₃ ≤ h₀ + h₁ + h₂ + h₃ + 1 := by
  unfold Rise at r v
  unfold Fall at s t
  omega

private theorem reverse_splice {a b c d l₀ l₁ l₂ l₃ h₀ h₁ h₂ h₃ : Int}
    (r : Fall a l₀ h₀) (s : Rise b l₁ h₁) (t : Rise c l₂ h₂) (v : Fall d l₃ h₃)
    (someCap : 0 < b+c+a+d) : l₀ + l₁ + l₂ + l₃ ≤ h₀ + h₁ + h₂ + h₃ + 1 := by
  unfold Fall at r v
  unfold Rise at s t
  omega

theorem adjacent {u : V} {m : Moment} {t : Int} (nn : Nonneg u) (mix : Mixed u)
    (a : Within u m t) (b : Within u m (t+1)) :
    least u m (t+1) ≤ most u m t + 1 ∧ least u m t ≤ most u m (t+1) + 1 := by
  obtain ⟨a₀,a₁,a₂,a₃⟩ := rooms a
  obtain ⟨b₀,b₁,b₂,b₃⟩ := rooms b
  obtain ⟨r₀,f₀⟩ := neighbor (nn 0) (nn 4) a₀ b₀ (by omega)
  obtain ⟨r₁,f₁⟩ := neighbor (nn 1) (nn 5) b₁ a₁ (by omega)
  obtain ⟨r₂,f₂⟩ := neighbor (nn 2) (nn 6) b₂ a₂ (by omega)
  obtain ⟨r₃,f₃⟩ := neighbor (nn 3) (nn 7) a₃ b₃ rfl
  exact ⟨splice r₀ f₁ f₂ r₃ mix.1,reverse_splice f₀ r₁ r₂ f₃ mix.2⟩

/-- Advance the lower witness toward the upper witness, stopping as soon
    as its upper endpoint reaches the target. No monotonicity is assumed. -/
private theorem interpolate (f g : Int → Int) (l h c : Int)
    (step : ∀ t, l ≤ t → t+1 ≤ h → f (t+1) ≤ g t + 1 ∧ f t ≤ g (t+1) + 1)
    (a b : Int) (lowA : l ≤ a) (highA : a ≤ h) (fa : f a ≤ c)
    (lowB : l ≤ b) (highB : b ≤ h) (gb : c ≤ g b) :
    ∃ t, (l ≤ t ∧ t ≤ h) ∧ f t ≤ c ∧ c ≤ g t := by
  suffices go : ∀ (n : Nat) (x : Int), l ≤ x → x ≤ h → f x ≤ c →
      x-b ≤ n → b-x ≤ n → ∃ t, (l ≤ t ∧ t ≤ h) ∧ f t ≤ c ∧ c ≤ g t by
    exact go (a-b).natAbs a lowA highA fa (by omega) (by omega)
  intro n
  induction n with
  | zero =>
    intro x lo hi fx near near'
    have eq : x = b := by omega
    exact ⟨x,⟨lo,hi⟩,fx,eq.symm ▸ gb⟩
  | succ n ih =>
    intro x lo hi fx near near'
    by_cases ok : c ≤ g x
    · exact ⟨x,⟨lo,hi⟩,fx,ok⟩
    have ne : x ≠ b := fun eq => ok (eq.symm ▸ gb)
    by_cases lt : x < b
    · have j := (step x lo (by omega)).1
      exact ih (x+1) (by omega) (by omega) (by omega) (by omega) (by omega)
    · have j := (step (x-1) (by omega) (by omega)).2
      rw [show x-1+1 = x by omega] at j
      exact ih (x-1) (by omega) (by omega) (by omega) (by omega) (by omega)

theorem overlap {u : V} {m : Moment} (nn : Nonneg u) (mix : Mixed u) (c : Covers u m) :
    ∃ t, Within u m t ∧ least u m t ≤ m.c ∧ m.c ≤ most u m t := by
  obtain ⟨⟨a,⟨al,ah⟩,fa⟩,⟨b,⟨bl,bh⟩,gb⟩⟩ := c
  exact interpolate (least u m) (most u m) (low u m) (high u m) m.c
    (fun _ lo hi => adjacent nn mix ⟨lo,by omega⟩ ⟨by omega,hi⟩) a b al ah fa bl bh gb

private theorem segment {r s n : Int} (hr : 0 ≤ r) (hs : 0 ≤ s) (q : Room r s n) :
    max 0 (n-r) ≤ min s n := by unfold Room at q; omega

private theorem distribute {a b c d e f g h z : Int}
    (p : a ≤ e) (q : b ≤ f) (r : c ≤ g) (s : d ≤ h)
    (lo : a+b+c+d ≤ z) (hi : z ≤ e+f+g+h) :
    ∃ i j k l, (a ≤ i ∧ i ≤ e) ∧ (b ≤ j ∧ j ≤ f) ∧ (c ≤ k ∧ k ≤ g) ∧
      (d ≤ l ∧ l ≤ h) ∧ i+j+k+l = z := by
  let i := min e (z-b-c-d)
  let j := min f (z-i-c-d)
  let k := min g (z-i-j-d)
  refine ⟨i,j,k,z-i-j-k,?_⟩
  unfold k j i
  omega

private theorem fits_pair {r s n t : Int} (a : max 0 (n-r) ≤ t ∧ t ≤ min s n) :
    (0 ≤ n-t ∧ n-t ≤ r) ∧ (0 ≤ t ∧ t ≤ s) := by omega

theorem realize {u : V} {m : Moment} (nonneg : Nonneg u) (mix : Mixed u)
    (c : Covers u m) : Profile u m := by
  obtain ⟨t,w,lo,hi⟩ := overlap nonneg mix c
  obtain ⟨a,b,d,e⟩ := rooms w
  obtain ⟨i,j,k,l,si,sj,sk,sl,tot⟩ := distribute
    (segment (nonneg 0) (nonneg 4) a) (segment (nonneg 1) (nonneg 5) b)
    (segment (nonneg 2) (nonneg 6) d) (segment (nonneg 3) (nonneg 7) e) lo hi
  let y : V := fun x =>
    if x = 0 then m.n-m.a-m.b+t-i else if x = 1 then m.a-t-j else
    if x = 2 then m.b-t-k else if x = 3 then t-l else
    if x = 4 then i else if x = 5 then j else if x = 6 then k else l
  refine ⟨y,?_,?_⟩
  · intro x
    have eq : ∀ z : X, z = 0 ∨ z = 1 ∨ z = 2 ∨ z = 3 ∨ z = 4 ∨ z = 5 ∨ z = 6 ∨ z = 7 := by decide
    rcases eq x with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact (fits_pair si).1
    · exact (fits_pair sj).1
    · exact (fits_pair sk).1
    · exact (fits_pair sl).1
    · exact (fits_pair si).2
    · exact (fits_pair sj).2
    · exact (fits_pair sk).2
    · exact (fits_pair sl).2
  · cases m
    simp only at tot
    simp +decide [obs,total,y]
    omega

end SurveyAffine.Bipartite.Three.Layers

#print axioms SurveyAffine.Bipartite.Three.Layers.adjacent
#print axioms SurveyAffine.Bipartite.Three.Layers.overlap
#print axioms SurveyAffine.Bipartite.Three.Layers.realize
