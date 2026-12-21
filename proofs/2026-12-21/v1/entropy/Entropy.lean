import Mathlib

set_option maxHeartbeats 1800000

-- CellGame.lean
section


/-!
# A three-cell conditional-iid experiment

A point is the pair of conditional masses on two disjoint events. The leftover
mass belongs to the third event. A law acts on continuous observables on the
closed simplex. Positive normalized linear expectation includes every Borel
probability on that compact space, and permits a two-atom law explicitly.
-/

noncomputable section

namespace CellGame

def simplex : Set (ℝ × ℝ) :=
  {z | 0 ≤ z.1 ∧ 0 ≤ z.2 ∧ z.1 + z.2 ≤ 1}

abbrev Pt := ↥simplex
abbrev Obs := C(Pt, ℝ)

def X : Obs := ⟨fun z => z.1.1, by fun_prop⟩
def Y : Obs := ⟨fun z => z.1.2, by fun_prop⟩

theorem X_nonneg (z : Pt) : 0 ≤ X z := z.2.1
theorem Y_nonneg (z : Pt) : 0 ≤ Y z := z.2.2.1
theorem sum_le_one (z : Pt) : X z + Y z ≤ 1 := z.2.2.2
theorem Y_le_one (z : Pt) : Y z ≤ 1 := by linarith [X_nonneg z, sum_le_one z]

theorem simplex_compact : IsCompact simplex := by
  have hc : IsClosed simplex := by
    change IsClosed {z : ℝ × ℝ | 0 ≤ z.1 ∧ 0 ≤ z.2 ∧ z.1 + z.2 ≤ 1}
    exact (isClosed_le continuous_const continuous_fst).inter
      ((isClosed_le continuous_const continuous_snd).inter
        (isClosed_le (continuous_fst.add continuous_snd) continuous_const))
  apply (isCompact_Icc (a := ((0, 0) : ℝ × ℝ)) (b := ((1, 1) : ℝ × ℝ))).of_isClosed_subset hc
  rintro ⟨x,y⟩ ⟨hx,hy,hs⟩
  change 0 ≤ x at hx
  change 0 ≤ y at hy
  change x + y ≤ 1 at hs
  exact ⟨⟨hx, hy⟩, ⟨by change x ≤ 1; linarith, by change y ≤ 1; linarith⟩⟩

instance ptCompact : CompactSpace Pt := isCompact_iff_compactSpace.mp simplex_compact

structure Law where
  ev : Obs →ₗ[ℝ] ℝ
  norm : ev 1 = 1
  mono : Monotone ev

namespace Law

variable (μ : Law)

theorem pos {f : Obs} (hf : ∀ z, 0 ≤ f z) : 0 ≤ μ.ev f := by
  have h : (0 : Obs) ≤ f := fun z => hf z
  simpa using μ.mono h

theorem compare (f g : Obs) (h : ∀ z, f z ≤ g z) : μ.ev f ≤ μ.ev g :=
  μ.mono (show f ≤ g from fun z => h z)

open MeasureTheory

theorem obs_integrable (P : Measure Pt) [IsProbabilityMeasure P] (f : Obs) :
    Integrable f P := by
  exact integrableOn_univ.mp (f.continuous.continuousOn.integrableOn_compact isCompact_univ)

/-- Every probability distribution of the random mass pair induces an admissible
expectation functional. No finite-support assumption is needed. -/
def ofMeasure (P : Measure Pt) [IsProbabilityMeasure P] : Law where
  ev := {
    toFun := fun f => ∫ z, f z ∂P
    map_add' := by
      intro f g
      exact integral_add (obs_integrable P f) (obs_integrable P g)
    map_smul' := by
      intro c f
      exact integral_const_mul c (fun z => f z)
  }
  norm := by change (∫ _ : Pt, (1:ℝ) ∂P) = 1; simp
  mono := by
    intro f g h
    exact integral_mono (obs_integrable P f) (obs_integrable P g) (fun z => h z)

def mix (o u : Pt) (w : ℝ) (hw : 0 ≤ w) (hw' : w ≤ 1) : Law where
  ev := {
    toFun := fun f => w * f o + (1-w) * f u
    map_add' := by intros; simp only [ContinuousMap.add_apply]; ring
    map_smul' := by intros; simp only [ContinuousMap.smul_apply, RingHom.id_apply, smul_eq_mul]; ring
  }
  norm := by change w * (1:ℝ) + (1-w)*1 = 1; ring
  mono := by
    intro f g h
    exact add_le_add (mul_le_mul_of_nonneg_left (h o) hw)
      (mul_le_mul_of_nonneg_left (h u) (sub_nonneg.mpr hw'))

@[simp] theorem mix_ev (o u : Pt) (w : ℝ) (hw : 0 ≤ w) (hw' : w ≤ 1) (f : Obs) :
    (mix o u w hw hw').ev f = w * f o + (1-w) * f u := rfl

def vx (p : ℝ) : ℝ := μ.ev (X ^ 2) - p^2
def vy (q : ℝ) : ℝ := μ.ev (Y ^ 2) - q^2
def cov (p q : ℝ) : ℝ := μ.ev (X*Y) - p*q

end Law

/-- The optimizer is an actual probability distribution on at most two points. -/
def TwoAtom (μ : Law) : Prop :=
  ∃ (o e : Pt) (w : ℝ) (h : 0 ≤ w) (h' : w ≤ 1), μ = Law.mix o e w h h'

/-- Quadratic form with diagonal entries v, w and off-diagonal entry c. -/
def form (v c w u z : ℝ) : ℝ := v*u^2 + 2*c*u*z + w*z^2

/-- Covariance of a pair of functions on separate draws. Each function
is normalized to vanish on the third cell by subtracting a constant. -/
def bil (v c w u z a b : ℝ) : ℝ := v*u*a + c*(u*b+z*a) + w*z*b

def base (p q u z : ℝ) : ℝ := form (p*(1-p)) (-(p*q)) (q*(1-q)) u z

def actual (μ : Law) (p q u z : ℝ) : ℝ :=
  form (μ.vx p) (μ.cov p q) (μ.vy q) u z

/-- The variances here are the single-draw variances. The covariance is
between different draws under the same latent law. -/
def HGR (μ : Law) (p q r : ℝ) : Prop :=
  ∀ u z a b : ℝ, |bil (μ.vx p) (μ.cov p q) (μ.vy q) u z a b| ≤
    r * Real.sqrt (base p q u z) * Real.sqrt (base p q a b)

structure Params (p q r : ℝ) : Prop where
  hp : 0 < p
  hq : 0 < q
  hs : p + q < 1
  hr : 0 ≤ r
  hr1 : r ≤ 1

structure Admissible (μ : Law) (p q r : ℝ) : Prop where
  mx : μ.ev X = p
  my : μ.ev Y = q
  cap : ∀ u z : ℝ, actual μ p q u z ≤ r * base p q u z

variable {p q r : ℝ} {μ : Law}

theorem Params.p1 (h : Params p q r) : p < 1 := by linarith [h.hq, h.hs]
theorem Params.q1 (h : Params p q r) : q < 1 := by linarith [h.hp, h.hs]

theorem form_of_centering (μ : Law) (p q u z : ℝ)
    (mx : μ.ev X = p) (my : μ.ev Y = q) :
    μ.ev (u^2 • (X^2) + (2*u*z) • (X*Y) + z^2 • (Y^2) -
       (2*(u*p+z*q)*u) • X - (2*(u*p+z*q)*z) • Y + (u*p+z*q)^2 • (1:Obs)) =
       actual μ p q u z := by
  simp only [map_add, map_sub, map_smul, mx, my, μ.norm, smul_eq_mul,
    actual, Law.vx, Law.vy, Law.cov, form]
  ring

theorem actual_nonneg (μ : Law) (p q u z : ℝ)
    (mx : μ.ev X = p) (my : μ.ev Y = q) :
    0 ≤ actual μ p q u z := by
  rw [← form_of_centering μ p q u z mx my]
  apply μ.pos
  intro t
  simp only [ContinuousMap.add_apply, ContinuousMap.sub_apply, ContinuousMap.smul_apply,
    ContinuousMap.mul_apply, ContinuousMap.pow_apply, ContinuousMap.one_apply, smul_eq_mul]
  convert sq_nonneg (u*(X t-p)+z*(Y t-q)) using 1; ring

theorem base_nonneg (h : Params p q r) (u z : ℝ) : 0 ≤ base p q u z := by
  have hs : 0 ≤ 1-p-q := by linarith [h.hs]
  have e : base p q u z = p*(u-(p*u+q*z))^2 + q*(z-(p*u+q*z))^2 +
      (1-p-q)*(p*u+q*z)^2 := by unfold base form; ring
  rw [e]
  exact add_nonneg (add_nonneg (mul_nonneg h.hp.le (sq_nonneg _))
    (mul_nonneg h.hq.le (sq_nonneg _))) (mul_nonneg hs (sq_nonneg _))

/-- Cauchy-Schwarz for any positive semidefinite form, including a zero
diagonal. This proof also applies to the slack in the cap. -/
theorem disc {x y z : ℝ} (h : ∀ a b : ℝ, 0 ≤ form x y z a b) :
    y ^ 2 ≤ x * z := by
  have h0 := h 1 0
  simp [form] at h0
  rcases h0.eq_or_lt with hx | hx
  · subst x
    by_cases hy : y = 0
    · simp [hy]
    have hu := h ((-1-z)/(2*y)) 1
    simp only [form, zero_mul, zero_add, mul_one, one_pow] at hu
    rw [mul_div_cancel₀ _ (show 2*y ≠ 0 from mul_ne_zero (by norm_num) hy)] at hu
    linarith
  · apply le_of_mul_le_mul_left _ hx
    have hu := h (-y) x
    unfold form at hu
    nlinarith only [hu]

theorem bil_sq {v c w : ℝ} (hp : ∀ a b : ℝ, 0 ≤ form v c w a b) (u z a b : ℝ) :
    (bil v c w u z a b)^2 ≤ form v c w u z * form v c w a b := by
  apply disc
  intro s t
  convert hp (s*u+t*a) (s*z+t*b) using 1; unfold form bil; ring

theorem hgr_iff (h : Params p q r) (mx : μ.ev X = p) (my : μ.ev Y = q) :
    HGR μ p q r ↔ Admissible μ p q r := by
  constructor
  · intro hc
    refine ⟨mx, my, fun u z => ?_⟩
    have h1 := hc u z u z
    rw [mul_assoc, ← sq, Real.sq_sqrt (base_nonneg h u z)] at h1
    calc
      actual μ p q u z = bil (μ.vx p) (μ.cov p q) (μ.vy q) u z u z := by
        unfold actual bil form; ring
      _ ≤ _ := (le_abs_self _).trans h1
  · intro h1 u z a b
    have hp := fun i j => actual_nonneg μ p q i j mx my
    have hr := h.hr
    have hk := (bil_sq (v := μ.vx p) (c := μ.cov p q) (w := μ.vy q) hp u z a b).trans
      (mul_le_mul (h1.cap u z) (h1.cap a b) (hp a b) ((hp u z).trans (h1.cap u z)))
    apply le_of_sq_le_sq _ (by positivity)
    rw [sq_abs, mul_pow, mul_pow, Real.sq_sqrt (base_nonneg h u z),
      Real.sq_sqrt (base_nonneg h a b)]
    convert hk using 1; ring

end CellGame
end
end

-- Atomic.lean
section


/-! # A rank-one feasible law and exact costs at every arity -/
noncomputable section
namespace CellGame

def earn (g : ℝ → ℝ) (hg : Continuous g) : Obs :=
  ⟨fun z => g (X z + Y z)-g (Y z), by fun_prop⟩
def moment (n : ℕ) : Obs := X * Y^n
def gain (k : ℕ) : Obs := (X+Y)^k - Y^k
def secant (k : ℕ) (a b : ℝ) : ℝ := ((a+b)^k - b^k)/a

variable {p q r v t a b : ℝ}

theorem in_simplex (h : Params p q r) (h0 : 0 ≤ v) (h1 : v ≤ p*(1-p))
    (hl : q ≤ t*(1-p)) (hu : t*p ≤ 1-q) (ha : p*a = p^2+v)
    (hb : p*b = p*q-t*v) (_hb0 : 0 ≤ b) :
    0 < a ∧ p ≤ a ∧ a+b ≤ 1 ∧ 0 ≤ q+t*p ∧ q+t*p ≤ 1 := by
  have hp := h.hp
  have hq := h.hq
  have ht : 0 ≤ t := nonneg_of_mul_nonneg_left (hq.le.trans hl) (by linarith [h.p1])
  have hpa : p ≤ a := by apply le_of_mul_le_mul_left _ hp; nlinarith
  refine ⟨hp.trans_le hpa, hpa, ?_, by positivity, by linarith⟩
  apply le_of_mul_le_mul_left _ hp
  rcases le_total 1 t with ht1 | ht1
  · nlinarith [mul_nonneg (sub_nonneg.mpr ht1) h0, mul_le_mul_of_nonneg_left h.hs.le hp.le]
  · nlinarith [mul_le_mul_of_nonneg_left hl hp.le,
       mul_le_mul_of_nonneg_left h1 (sub_nonneg.mpr ht1)]

/-- On the two support points we have Y = q - t(X-p). -/
theorem line_law (h : Params p q r) (h0 : 0 ≤ v) (h1 : v ≤ p*(1-p))
    (hl : q ≤ t*(1-p)) (hu : t*p ≤ 1-q) (ha : p*a = p^2+v)
    (hb : p*b = p*q-t*v) (hb0 : 0 ≤ b)
    (hc : ∀ u z, v*(u-t*z)^2 ≤ r * base p q u z) :
    ∃ μ : Law, TwoAtom μ ∧ Admissible μ p q r ∧ μ.vx p = v ∧ μ.cov p q = -t*v ∧ μ.vy q = t^2*v ∧
      (∀ n : ℕ, μ.ev (moment n) = p*b^n) ∧
      (∀ k : ℕ, μ.ev (gain k) = p*secant k a b) ∧
      (∀ (g : ℝ → ℝ) (hg : Continuous g), μ.ev (earn g hg) = p*((g (a+b)-g b)/a)) := by
  obtain ⟨ha0, hpa, hab, he0, he1⟩ := in_simplex h h0 h1 hl hu ha hb hb0
  let o : Pt := ⟨(a,b),ha0.le,hb0,hab⟩
  let e : Pt := ⟨(0,q+t*p),le_rfl,he0,by simpa using he1⟩
  let w := p/a
  have hw : 0 ≤ w := div_nonneg h.hp.le ha0.le
  have hw1 : w ≤ 1 := (div_le_one ha0).mpr hpa
  let μ := Law.mix o e w hw hw1
  have hw' : w*a = p := div_mul_cancel₀ _ ha0.ne'
  have hbo : b = q+t*p-t*a := by
    apply mul_left_cancel₀ h.hp.ne'
    linear_combination hb + t*ha
  have he (f : Obs) : μ.ev f = w * f o + (1-w)* f e := rfl
  have mx : μ.ev X = p := by rw [he]; change w*a+(1-w)*0=p; linarith
  have my : μ.ev Y = q := by
    rw [he]
    change w*b+(1-w)*(q+t*p)=q
    rw [hbo]
    linear_combination -t * hw'
  have vx : μ.vx p = v := by
    unfold Law.vx
    rw [he]
    change w*a^2+(1-w)*0^2-p^2 = v
    linear_combination a * hw' + ha
  have xy : μ.cov p q = -t*v := by
    unfold Law.cov
    rw [he]
    change w*(a*b)+(1-w)*(0*(q+t*p))-p*q = -t*v
    linear_combination b * hw' + hb
  have vy : μ.vy q = t^2*v := by
    unfold Law.vy
    rw [he]
    change w*b^2+(1-w)*(q+t*p)^2-q^2 = t^2*v
    rw [hbo]
    linear_combination (t^2*a-2*t*(q+t*p))*hw' + t^2*ha
  refine ⟨μ, ⟨o,e,w,hw,hw1,rfl⟩, ⟨mx,my,?_⟩, vx, xy, vy, ?_, ?_, ?_⟩
  · intro u z
    unfold actual
    rw [vx,xy,vy]
    convert hc u z using 1; unfold form; ring
  · intro n
    rw [he]
    change w*(a*b^n)+(1-w)*(0*(q+t*p)^n)=p*b^n
    linear_combination b^n*hw'
  · intro k
    rw [he]
    change w*((a+b)^k-b^k)+(1-w)*((0+(q+t*p))^k-(q+t*p)^k)=p*secant k a b
    simp only [zero_add, sub_self, mul_zero, add_zero]
    unfold w secant
    ring
  · intro g hg
    rw [he]
    change w*(g (a+b)-g b)+(1-w)*(g (0+(q+t*p))-g (q+t*p))=p*((g (a+b)-g b)/a)
    simp only [zero_add, sub_self, mul_zero, add_zero]
    unfold w
    ring

/-- The right tangent estimate, including at the origin, by an elementary
sum-of-squares recurrence. -/
theorem power_tangent (n : ℕ) {x z : ℝ} (hx : 0 ≤ x) (hz : 0 ≤ z) :
    z^(n+1)+((n:ℝ)+1)*z^n*(x-z) ≤ x^(n+1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have he := mul_nonneg (mul_nonneg (show 0 ≤ (n:ℝ)+1 by positivity)
      (pow_nonneg hz n)) (sq_nonneg (x-z))
    push_cast
    rw [pow_succ x, pow_succ z] at ih
    simp only [pow_succ]
    nlinarith only [mul_le_mul_of_nonneg_left ih hx, he]

theorem moment_tilt {μ : Law} {b : ℝ} (mx : μ.ev X = p)
    (hb : 0 ≤ b) (hm : p*b ≤ μ.ev (X*Y)) (n : ℕ) :
    p*b^(n+1) ≤ μ.ev (moment (n+1)) := by
  let c : ℝ := (n+1:ℝ)*b^n
  have hc : 0 ≤ c := by unfold c; positivity
  have ht := μ.compare (b^(n+1) • X + c • (X*Y-b • X)) (moment (n+1)) (by
    intro t
    simp only [moment, ContinuousMap.add_apply, ContinuousMap.sub_apply,
      ContinuousMap.smul_apply, ContinuousMap.mul_apply, ContinuousMap.pow_apply, smul_eq_mul]
    have e := mul_le_mul_of_nonneg_left (power_tangent n (Y_nonneg t) hb) (X_nonneg t)
    unfold c
    nlinarith only [e])
  simp only [map_add,map_sub,map_smul,smul_eq_mul,mx] at ht
  nlinarith only [ht,mul_le_mul_of_nonneg_left hm hc]

end CellGame
end
end

-- Moment.lean
section


/-! # Sharp event moments under a maximal-correlation cap

The same two-atom law attains all positive integer exponents at once.
-/
noncomputable section
namespace CellGame

variable {p q r t : ℝ} {μ : Law}

/-- Separation threshold. -/
def threshold (p q : ℝ) : ℝ :=
  2*p*q/(p*q+Real.sqrt (p*(1-p)*(q*(1-q))))

def bestSlope (p q : ℝ) : ℝ :=
  Real.sqrt (p*(1-p)*(q*(1-q)))/(p*(1-p))

def lowerCell (p q r : ℝ) : ℝ := q * max 0 (1-r/threshold p q)

theorem geometry (h : Params p q r) :
    let t := bestSlope p q
    0 < t ∧ p*(1-p)*t^2 = q*(1-q) ∧
      p*q < p*(1-p)*t ∧ q ≤ t*(1-p) ∧ t*p ≤ 1-q ∧
      0 < threshold p q ∧ threshold p q < 1 := by
  have hp := h.hp
  have hq := h.hq
  have hp1 : 0 < 1-p := sub_pos.mpr h.p1
  have hq1 : 0 < 1-q := sub_pos.mpr h.q1
  have hs : 0 < 1-p-q := by linarith [h.hs]
  let t := bestSlope p q
  let u := Real.sqrt (p*(1-p)*(q*(1-q)))
  have hu : u^2 = p*(1-p)*(q*(1-q)) := Real.sq_sqrt (by positivity)
  have hu0 : 0 ≤ u := Real.sqrt_nonneg _
  have hpu : p*q < u := by
    by_contra! hf
    have he := pow_le_pow_left₀ hu0 hf 2
    nlinarith only [hu, he, mul_pos (mul_pos hp hq) hs]
  have ht0 : 0 < t := by unfold t bestSlope; positivity
  have ht1 : p*(1-p)*t = u := mul_div_cancel₀ u (by positivity)
  have ht2 : p*(1-p)*t^2 = q*(1-q) := by
    apply mul_left_cancel₀ (show p*(1-p) ≠ 0 by positivity)
    calc
      p*(1-p)*(p*(1-p)*t^2) = (p*(1-p)*t)^2 := by ring
      _ = _ := by rw [ht1,hu]
  have ht3 : p*q < p*(1-p)*t := ht1.symm ▸ hpu
  have ht4 : q ≤ t*(1-p) := by
    apply le_of_mul_le_mul_left _ hp
    linarith
  have ht5 : t*p ≤ 1-q := by
    apply le_of_mul_le_mul_left _ hq
    nlinarith only [mul_le_mul_of_nonneg_right ht3.le ht0.le, ht2]
  refine ⟨ht0, ht2, ht3, ht4, ht5, ?_, ?_⟩
  · unfold threshold; positivity
  · change 2*p*q/(p*q+u) < 1
    apply (div_lt_one (by positivity)).mpr
    linarith

theorem loss_id (h : Params p q r) :
    p * lowerCell p q r =
      p*q - min (p*q) (r*(p*q+p*(1-p)*bestSlope p q)/2) := by
  have hp := h.hp
  have hq := h.hq
  have hup := sub_pos.mpr h.p1
  have huq := sub_pos.mpr h.q1
  have he : p*(1-p)*bestSlope p q = Real.sqrt (p*(1-p)*(q*(1-q))) :=
    mul_div_cancel₀ _ (by positivity)
  have hm : p*q * (r/threshold p q) = r*(p*q+p*(1-p)*bestSlope p q)/2 := by
    rw [he]
    unfold threshold
    field_simp
  unfold lowerCell
  rw [← hm, ← mul_assoc, mul_max_of_nonneg _ _ (mul_pos hp hq).le, mul_zero,
    mul_sub, mul_one]
  rcases le_total (p*q) (p*q*(r/threshold p q)) with hle|hle
  · rw [min_eq_left hle,max_eq_left (sub_nonpos.mpr hle),sub_self]
  · rw [min_eq_right hle,max_eq_right (sub_nonneg.mpr hle)]

theorem projection (h : Params p q r) (ha : Admissible μ p q r) :
    p * lowerCell p q r ≤ μ.ev (X*Y) := by
  let t := bestSlope p q
  obtain ⟨ht,he,_⟩ := geometry h
  change 0 < t at ht
  change p*(1-p)*t^2 = q*(1-q) at he
  rw [loss_id h, sub_le_comm]
  apply le_min
  · have hz : 0 ≤ μ.ev (X*Y) := μ.pos (fun z => mul_nonneg (X_nonneg z) (Y_nonneg z))
    linarith
  · have hu := ha.cap t (-1)
    have hl := actual_nonneg μ p q t 1 ha.mx ha.my
    unfold actual base form Law.cov at hu
    unfold actual form Law.cov at hl
    change p*q - μ.ev (X*Y) ≤ r*(p*q+p*(1-p)*t)/2
    apply le_of_mul_le_mul_left _ ht
    have hh : r*(p*(1-p)*t^2) = r*(q*(1-q)) := by rw [he]
    linarith only [hu,hl,hh]

theorem moment_lower (h : Params p q r) (ha : Admissible μ p q r) (n : ℕ) :
    p*q^(n+1)*(max 0 (1-r/threshold p q))^(n+1) ≤ μ.ev (moment (n+1)) := by
  have hb : 0 ≤ lowerCell p q r := mul_nonneg h.hq.le (le_max_left _ _)
  simpa only [lowerCell, mul_pow, mul_assoc] using
    moment_tilt ha.mx hb (projection h ha) n

theorem line_budget (h : Params p q r) (ht : 0 < t)
    (he : p*(1-p)*t^2 = q*(1-q)) (hg : p*q ≤ p*(1-p)*t)
    {d : ℝ} (hd : d ≤ r*(p*q+p*(1-p)*t)/2) (u z : ℝ) :
    d/t*(u-t*z)^2 ≤ r * base p q u z := by
  apply le_of_mul_le_mul_left _ ht
  rw [← mul_assoc, mul_div_cancel₀ _ ht.ne']
  calc
    d*(u-t*z)^2 ≤ r*(p*q+p*(1-p)*t)/2*(u-t*z)^2 :=
      mul_le_mul_of_nonneg_right hd (sq_nonneg _)
    _ ≤ t*(r*base p q u z) := by
      have hp := mul_nonneg (mul_nonneg h.hr (sub_nonneg.mpr hg)) (sq_nonneg (u+t*z))
      unfold base form
      rw [← he]
      nlinarith only [hp]

def burst (p q : ℝ) := p+q/bestSlope p q

theorem moment_witness (h : Params p q r) :
    ∃ a : ℝ, 0 < a ∧ a ≤ burst p q ∧ a+lowerCell p q r ≤ 1 ∧
      ∃ μ : Law, TwoAtom μ ∧ Admissible μ p q r ∧
      (∀ n, μ.ev (moment n) = p*(lowerCell p q r)^n) ∧
      (∀ k, μ.ev (gain k) = p*secant k a (lowerCell p q r)) := by
  let t := bestSlope p q
  let d := min (p*q) (r*(p*q+p*(1-p)*t)/2)
  let a := p+d/t/p
  have hp := h.hp
  have hq := h.hq
  have hr := h.hr
  have hp1 := sub_pos.mpr h.p1
  obtain ⟨ht,he,hg,hl,hu,_⟩ := geometry h
  change 0 < t at ht
  have hd0 : 0 ≤ d := by unfold d; positivity
  have hd1 : d ≤ p*q := min_le_left _ _
  have hv : d/t ≤ p*(1-p) := (div_le_iff₀ ht).mpr (hd1.trans hg.le)
  have ha : p*a = p^2+d/t := by unfold a;rw [mul_add,mul_div_cancel₀ _ hp.ne',sq]
  have hb : p*lowerCell p q r = p*q-t*(d/t) := by
    rw [mul_div_cancel₀ _ ht.ne']
    exact loss_id h
  have hb0 : 0 ≤ lowerCell p q r := mul_nonneg hq.le (le_max_left _ _)
  obtain ⟨h0,_,h1,_⟩ := in_simplex h (div_nonneg hd0 ht.le) hv hl hu ha hb hb0
  obtain ⟨μ,hbin,had,_,_,_,hm,hk,_⟩ := line_law h (div_nonneg hd0 ht.le) hv hl hu ha hb hb0
    (line_budget h ht he hg.le (min_le_right _ _))
  refine ⟨a,h0,?_,h1,μ,hbin,had,hm,hk⟩
  change p+d/t/p ≤ p+q/t
  apply add_le_add le_rfl
  rw [div_le_iff₀ hp]
  have heq : q/t*p = (p*q)/t := by ring
  rw [heq]
  exact div_le_div_of_nonneg_right hd1 ht.le

/-- Sharp value for every positive exponent with a *single* admissible law. -/
theorem simultaneously_attained (h : Params p q r) :
    ∃ μ : Law, TwoAtom μ ∧ Admissible μ p q r ∧ HGR μ p q r ∧
      (∀ n : ℕ, μ.ev (moment (n+1)) =
          p*q^(n+1)*(max 0 (1-r/threshold p q))^(n+1)) ∧
      (∀ ν : Law, Admissible ν p q r →
        ∀ n : ℕ, μ.ev (moment (n+1)) ≤ ν.ev (moment (n+1))) := by
  obtain ⟨a,_,_,_,μ,hbin,had,hm,_⟩ := moment_witness h
  have hit (n : ℕ) : μ.ev (moment (n+1)) = p*q^(n+1)*(max 0 (1-r/threshold p q))^(n+1) := by
    rw [hm]; unfold lowerCell; rw [mul_pow,mul_assoc]
  refine ⟨μ,hbin,had,(hgr_iff h had.mx had.my).mpr had,hit,?_⟩
  intro ν hv' n
  rw [hit]
  exact moment_lower h hv' n



end CellGame
end
end

-- Alphabet.lean
section

/-!
# Arbitrary finite alphabets

Project any latent law on distributions on a finite alphabet to its two
selected masses. The two single-draw correlation test is imposed on all
functions on the original alphabet, including within-cell contrasts.
-/
noncomputable section
namespace CellGame.Alphabet
open MeasureTheory
set_option maxHeartbeats 1100000

def distributions (Ω : Type*) [Fintype Ω] : Set (Ω → ℝ) :=
  {P | (∀ i, 0 ≤ P i) ∧ ∑ i, P i = 1}

abbrev Dist (Ω : Type*) [Fintype Ω] := ↥(distributions Ω)

variable {Ω : Type*} [Fintype Ω]

instance dist_compact : CompactSpace (Dist Ω) := by
  apply isCompact_iff_compactSpace.mp
  have he : distributions Ω = Set.Ici (0 : Ω → ℝ) ∩ {f | ∑ i, f i = (1:ℝ)} := by
    ext P
    rfl
  have hd : IsClosed (distributions Ω) := by
    rw [he]
    exact isClosed_Ici.inter (isClosed_eq (by fun_prop) continuous_const)
  apply (isCompact_Icc (a := (0 : Ω → ℝ)) (b := (1 : Ω → ℝ))).of_isClosed_subset hd
  intro P hP
  refine ⟨hP.1,fun i => ?_⟩
  exact (Finset.single_le_sum (f := P) (fun j _ => hP.1 j) (Finset.mem_univ i)).trans_eq hP.2

def mean (P : Dist Ω) : (Ω → ℝ) →ₗ[ℝ] ℝ where
  toFun f := ∑ i, P.1 i*f i
  map_add' f g := by simp only [Pi.add_apply,mul_add,Finset.sum_add_distrib]
  map_smul' c f := by
    simp only [RingHom.id_apply,Pi.smul_apply,smul_eq_mul,Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring

theorem mean_def (P : Dist Ω) (f : Ω → ℝ) : mean P f = ∑ i, P.1 i*f i := rfl
@[simp] theorem mean_one (P : Dist Ω) : mean P 1 = 1 := by simpa [mean_def] using P.2.2

theorem mean_nonneg (P : Dist Ω) {f : Ω → ℝ} (h : ∀ i, 0 ≤ f i) : 0 ≤ mean P f :=
  Finset.sum_nonneg fun i _ => mul_nonneg (P.2.1 i) (h i)

def score (f : Ω → ℝ) : C(Dist Ω,ℝ) :=
  ⟨fun P => mean P f, by
    simp only [mean_def]
    exact continuous_finsetSum _ fun i _ =>
      ((continuous_apply i).comp continuous_subtype_val).mul continuous_const⟩

def variance (P : Dist Ω) (f : Ω → ℝ) := mean P (f^2) - (mean P f)^2

structure Ensemble (Ω : Type*) [Fintype Ω] where
  ev : C(Dist Ω,ℝ) →ₗ[ℝ] ℝ
  norm : ev 1 = 1
  mono : Monotone ev

namespace Ensemble

variable (M : Measure (Dist Ω)) [IsProbabilityMeasure M]

theorem integrable (f : C(Dist Ω,ℝ)) : Integrable f M :=
  integrableOn_univ.mp (f.continuous.continuousOn.integrableOn_compact isCompact_univ)

def ofMeasure : Ensemble Ω where
  ev := {
    toFun f := ∫ z, f z ∂M
    map_add' f g := integral_add (integrable M f) (integrable M g)
    map_smul' c f := integral_const_mul c (fun z => f z)
  }
  norm := by change (∫ _ : Dist Ω, (1:ℝ) ∂M) = 1; simp
  mono := by
    intro f g h
    exact integral_mono (integrable M f) (integrable M g) (fun z => h z)

def pair (o e : Dist Ω) (w : ℝ) (h : 0 ≤ w) (h' : w ≤ 1) : Ensemble Ω where
  ev := {
    toFun f := w * f o + (1-w) * f e
    map_add' := by intros; simp only [ContinuousMap.add_apply]; ring
    map_smul' := by intros; simp only [ContinuousMap.smul_apply,RingHom.id_apply,smul_eq_mul]; ring
  }
  norm := by change w * (1:ℝ) + (1-w)*1 = 1; ring
  mono := by
    intro f g hfg
    exact add_le_add (mul_le_mul_of_nonneg_left (hfg o) h)
      (mul_le_mul_of_nonneg_left (hfg e) (sub_nonneg.mpr h'))

def binary (μ : Ensemble Ω) : Prop :=
  ∃ (o e : Dist Ω) (w : ℝ) (h : 0 ≤ w) (h' : w ≤ 1), μ = pair o e w h h'

/-- On distinct, conditionally independent draws the mixed first moment
is the expectation of the product of conditional expectations. -/
def cross (μ : Ensemble Ω) (P : Dist Ω) (f g : Ω → ℝ) :=
  μ.ev (score f * score g)-mean P f*mean P g

structure Feasible (μ : Ensemble Ω) (P : Dist Ω) (r : ℝ) : Prop where
  barycenter : ∀ f : Ω → ℝ, μ.ev (score f) = mean P f
  corr : ∀ f g : Ω → ℝ, |μ.cross P f g| ≤ r*Real.sqrt (variance P f)*Real.sqrt (variance P g)

end Ensemble

inductive Cell where | A | B | C
  deriving DecidableEq

open Cell

def ind (d : Ω → Cell) (c : Cell) (i : Ω) : ℝ := if d i = c then 1 else 0
def mass (d : Ω → Cell) (P : Dist Ω) (c : Cell) := mean P (ind d c)

variable (d : Ω → Cell)

omit [Fintype Ω] in
theorem sum_ind : ind d A + ind d B + ind d C = (1:Ω → ℝ) := by
  funext i
  cases h : d i <;> simp [ind,h]

omit [Fintype Ω] in
theorem ind_nonneg (c : Cell) (i : Ω) : 0 ≤ ind d c i := by unfold ind; split <;> norm_num

theorem mass_nonneg (P : Dist Ω) (c : Cell) : 0 ≤ mass d P c :=
  mean_nonneg P (ind_nonneg d c)

theorem mass_total (P : Dist Ω) : mass d P A + mass d P B + mass d P C = 1 := by
  unfold mass
  rw [← map_add,← map_add,sum_ind,mean_one]

theorem point_ok (P : Dist Ω) : (mass d P A,mass d P B) ∈ simplex := by
  refine ⟨mass_nonneg d P A,mass_nonneg d P B,?_⟩
  change mass d P A + mass d P B ≤ 1
  linarith only [mass_total d P,mass_nonneg d P C]

def point : C(Dist Ω,Pt) :=
  ⟨fun P => ⟨(mass d P A,mass d P B),point_ok d P⟩,
    ((score (ind d A)).continuous.prodMk (score (ind d B)).continuous).subtype_mk _⟩

def project (μ : Ensemble Ω) : Law where
  ev := {
    toFun f := μ.ev (f.comp (point d))
    map_add' f g := map_add μ.ev (f.comp (point d)) (g.comp (point d))
    map_smul' c f := map_smul μ.ev c (f.comp (point d))
  }
  norm := μ.norm
  mono := by intro f g h; exact μ.mono (fun z => h (point d z))

def test (u v : ℝ) : Ω → ℝ := u • ind d A + v • ind d B

omit [Fintype Ω] in
theorem test_sq (u v : ℝ) : test d u v ^ 2 = test d (u^2) (v^2) := by
  funext i
  cases h : d i <;> simp [test,ind,h]

theorem test_mean (P : Dist Ω) (u v : ℝ) :
    mean P (test d u v) = u*mass d P A+v*mass d P B := by
  simp only [test,mass,map_add,map_smul,smul_eq_mul]

theorem test_var (P : Dist Ω) (u v : ℝ) :
    variance P (test d u v) = base (mass d P A) (mass d P B) u v := by
  rw [variance,test_sq,test_mean,test_mean]
  unfold base form
  ring

theorem score_sq (u v : ℝ) :
    score (test d u v)*score (test d u v) =
    (u^2 • (X^2) + (2*u*v) • (X*Y) + v^2 • (Y^2)).comp (point d) := by
  ext P
  simp only [ContinuousMap.comp_apply,ContinuousMap.add_apply,ContinuousMap.mul_apply,
    ContinuousMap.pow_apply,ContinuousMap.smul_apply,smul_eq_mul]
  change mean P (test d u v)*mean P (test d u v) = u^2*mass d P A^2+
    2*u*v*(mass d P A*mass d P B)+v^2*mass d P B^2
  rw [test_mean]
  ring

theorem projected_cross (μ : Ensemble Ω) (P : Dist Ω) (u v : ℝ) :
    μ.cross P (test d u v) (test d u v) =
      actual (project d μ) (mass d P A) (mass d P B) u v := by
  rw [Ensemble.cross,score_sq,test_mean]
  change (project d μ).ev (u^2 • (X^2)+(2*u*v) • (X*Y)+v^2 • (Y^2)) -
    (u*mass d P A+v*mass d P B)*(u*mass d P A+v*mass d P B) = _
  simp only [map_add,map_smul,smul_eq_mul,actual,form,Law.vx,Law.vy,Law.cov]
  ring

theorem admissible {P : Dist Ω} {r : ℝ} (h : Params (mass d P A) (mass d P B) r)
    {μ : Ensemble Ω} (hf : μ.Feasible P r) :
    Admissible (project d μ) (mass d P A) (mass d P B) r := by
  refine ⟨hf.barycenter (ind d A),hf.barycenter (ind d B),fun u v => ?_⟩
  have he := hf.corr (test d u v) (test d u v)
  rw [projected_cross,test_var,mul_assoc,← sq,Real.sq_sqrt (base_nonneg h u v)] at he
  exact (le_abs_self _).trans he

end CellGame.Alphabet
end
end

-- Refine.lean
section

/-!
# Restoring all original outcomes after optimization

Conditional on a cell we use the original conditional distribution.
Expectations then depend affinely on the two masses. Jensen's inequality
within each cell makes the correlation test valid for every observable.
-/
noncomputable section
namespace CellGame.Alphabet
open Cell
set_option maxHeartbeats 1200000
variable {Ω : Type*} [Fintype Ω] {d : Ω → Cell} {P : Dist Ω} {r : ℝ}

def Positive (d : Ω → Cell) (P : Dist Ω) : Prop := ∀ c, 0 < mass d P c

theorem positive (h : Params (mass d P A) (mass d P B) r) : Positive d P := by
  intro c
  cases c
  · exact h.hp
  · exact h.hq
  · linarith only [h.hs,mass_total d P]

theorem variance_nonneg (Q : Dist Ω) (f : Ω → ℝ) : 0 ≤ variance Q f := by
  have h : 0 ≤ mean Q (f^2-(2*mean Q f) • f + (mean Q f)^2 • (1:Ω → ℝ)) := by
    apply mean_nonneg
    intro i
    simp only [Pi.add_apply,Pi.sub_apply,Pi.smul_apply,Pi.pow_apply,Pi.one_apply,smul_eq_mul]
    convert sq_nonneg (f i-mean Q f) using 1; ring
  simp only [map_add,map_sub,map_smul,mean_one,smul_eq_mul] at h
  unfold variance
  linarith only [h]

namespace Positive

variable (H : Positive d P)

/-- Conditional probability within one cell. -/
def given (c : Cell) : Dist Ω := by
  refine ⟨fun i => P.1 i*ind d c i/mass d P c, ?_,?_⟩
  · intro i
    exact div_nonneg (mul_nonneg (P.2.1 i) (ind_nonneg d c i)) (H c).le
  · rw [← Finset.sum_div]
    exact div_self (H c).ne'

theorem given_mean (c : Cell) (f : Ω → ℝ) :
    mass d P c * mean (H.given c) f = mean P (ind d c * f) := by
  rw [mean_def,mean_def,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  change mass d P c * ((P.1 i*ind d c i/mass d P c)*f i) = P.1 i*(ind d c i*f i)
  rw [← mul_assoc,mul_div_cancel₀ _ (H c).ne',mul_assoc]

theorem given_cell (c b : Cell) :
    mean (H.given c) (ind d b) = if c = b then 1 else 0 := by
  apply mul_left_cancel₀ (H c).ne'
  rw [H.given_mean]
  split_ifs with h
  · subst b
    have hx : ind d c * ind d c = ind d c := by
      funext i
      simp only [Pi.mul_apply,ind]
      split <;> norm_num
    rw [hx,mul_one]; rfl
  · have hx : ind d c * ind d b = 0 := by
      funext i
      by_cases hi : d i = c
      · simp [ind,hi,h]
      · simp [ind,hi]
    rw [hx,map_zero,mul_zero]

def avg (f : Ω → ℝ) (c : Cell) := mean (H.given c) f

theorem total (f : Ω → ℝ) : mean P f =
    mass d P A*H.avg f A + mass d P B*H.avg f B + mass d P C*H.avg f C := by
  unfold avg
  rw [H.given_mean,H.given_mean,H.given_mean,← map_add,← map_add,
    ← add_mul,← add_mul,sum_ind,one_mul]

def a (f : Ω → ℝ) := H.avg f A - H.avg f C
def b (f : Ω → ℝ) := H.avg f B - H.avg f C

theorem center (f : Ω → ℝ) : mean P f =
    mass d P A*H.a f + mass d P B*H.b f + H.avg f C := by
  rw [H.total f]
  unfold a b
  linear_combination H.avg f C * mass_total d P

theorem contraction (f : Ω → ℝ) :
    base (mass d P A) (mass d P B) (H.a f) (H.b f) ≤ variance P f := by
  have hv (c : Cell) : (H.avg f c)^2 ≤ H.avg (f^2) c :=
    sub_nonneg.mp (variance_nonneg (H.given c) f)
  have hs (c : Cell) := mul_le_mul_of_nonneg_left (hv c) (H c).le
  have ht : mass d P A*(H.avg f A)^2+mass d P B*(H.avg f B)^2+
      mass d P C*(H.avg f C)^2 ≤ mean P (f^2) := by
    rw [H.total (f^2)]
    exact add_le_add (add_le_add (hs A) (hs B)) (hs C)
  have he : base (mass d P A) (mass d P B) (H.a f) (H.b f) =
      mass d P A*(H.avg f A)^2+mass d P B*(H.avg f B)^2+
      mass d P C*(H.avg f C)^2-(mean P f)^2 := by
    rw [H.center f]
    unfold base form a b
    linear_combination -(H.avg f C)^2 * mass_total d P
  rw [he,variance]
  linarith only [ht]

/-- The conditional barycenter after replacing the three cell masses. -/
def restore (z : Pt) : Dist Ω := by
  refine ⟨fun i => X z*(H.given A).1 i + Y z*(H.given B).1 i +
    (1-X z-Y z)*(H.given C).1 i,?_,?_⟩
  · intro i
    exact add_nonneg (add_nonneg (mul_nonneg (X_nonneg z) ((H.given A).2.1 i))
      (mul_nonneg (Y_nonneg z) ((H.given B).2.1 i)))
      (mul_nonneg (by linarith [sum_le_one z]) ((H.given C).2.1 i))
  · rw [Finset.sum_add_distrib,Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum,
      ← Finset.mul_sum,(H.given A).2.2,(H.given B).2.2,(H.given C).2.2]
    ring

theorem restored_mean (z : Pt) (f : Ω → ℝ) : mean (H.restore z) f =
    X z*H.avg f A + Y z*H.avg f B + (1-X z-Y z)*H.avg f C := by
  simp only [mean_def,restore,avg,add_mul,mul_assoc,Finset.sum_add_distrib,Finset.mul_sum]

theorem restored_affine (z : Pt) (f : Ω → ℝ) : mean (H.restore z) f =
    H.a f*X z + H.b f*Y z + H.avg f C := by
  rw [H.restored_mean]
  unfold a b
  ring

theorem project_restore (z : Pt) : point d (H.restore z) = z := by
  apply Subtype.ext
  apply Prod.ext
  · change mean (H.restore z) (ind d A) = X z
    simp [H.restored_mean,avg,H.given_cell]
  · change mean (H.restore z) (ind d B) = Y z
    simp [H.restored_mean,avg,H.given_cell]

end Positive
end CellGame.Alphabet
end
end

-- FullMoment.lean
section

/-!
# An extremal law simultaneously for every arity on every finite space
-/
noncomputable section
namespace CellGame.Alphabet
open Cell
set_option maxHeartbeats 1400000

variable {Ω : Type*} [Fintype Ω] {P : Dist Ω} {r : ℝ} {d : Ω → Cell}

def affine (u v c : ℝ) : Obs := u • X + v • Y + c • (1:Obs)

theorem affine_value (u v c : ℝ) (w : Pt) :
    affine u v c w = u*X w+v*Y w+c := by
  simp [affine]

theorem affine_ev {p q : ℝ} {μ : Law} (hm : Admissible μ p q r) (u v c : ℝ) :
    μ.ev (affine u v c) = u*p+v*q+c := by
  simp only [affine,map_add,map_smul,hm.mx,hm.my,μ.norm,smul_eq_mul,mul_one]

theorem affine_prod (u v a b c e : ℝ) :
    affine u v c * affine a b e = (u*a) • X^2 + (u*b+v*a) • (X*Y) +
      (v*b) • Y^2 + (u*e+c*a) • X + (v*e+c*b) • Y + (c*e) • (1:Obs) := by
  ext z
  simp only [ContinuousMap.mul_apply,affine_value,ContinuousMap.pow_apply,ContinuousMap.add_apply,
    ContinuousMap.smul_apply,ContinuousMap.one_apply,smul_eq_mul]
  ring

theorem affine_bil {p q : ℝ} {μ : Law} (hm : Admissible μ p q r) (u v a b c e : ℝ) :
    μ.ev (affine u v c * affine a b e) - (u*p+v*q+c)*(a*p+b*q+e) =
      bil (μ.vx p) (μ.cov p q) (μ.vy q) u v a b := by
  rw [affine_prod]
  simp only [map_add,map_smul,hm.mx,hm.my,μ.norm,smul_eq_mul,bil,Law.vx,Law.vy,Law.cov]
  ring

namespace Positive

variable (H : Positive d P)

def restoredPair (o e : Pt) (w : ℝ) (hw : 0 ≤ w) (hw' : w ≤ 1) :=
  Ensemble.pair (H.restore o) (H.restore e) w hw hw'

variable {o e : Pt} {w : ℝ} {hw : 0 ≤ w} {hw' : w ≤ 1}

theorem pair_proj (f : Obs) :
    (project d (H.restoredPair o e w hw hw')).ev f = (Law.mix o e w hw hw').ev f := by
  change w*f (point d (H.restore o)) + (1-w)*f (point d (H.restore e)) = _
  rw [H.project_restore,H.project_restore]
  rfl

def liftScore (f : Ω → ℝ) := affine (H.a f) (H.b f) (H.avg f C)

theorem lifted_score (f : Ω → ℝ) (z : Pt) :
    score f (H.restore z) = H.liftScore f z := by
  rw [liftScore,affine_value]
  exact H.restored_affine z f

theorem restored_feasible (h : Params (mass d P A) (mass d P B) r)
    (had : Admissible (Law.mix o e w hw hw') (mass d P A) (mass d P B) r) :
    (H.restoredPair o e w hw hw').Feasible P r := by
  let μ := Law.mix o e w hw hw'
  let ν := H.restoredPair o e w hw hw'
  have hμ : Admissible μ (mass d P A) (mass d P B) r := had
  have hm (f : Ω → ℝ) : mean P f =
      H.a f * mass d P A + H.b f * mass d P B + H.avg f C := by
    rw [H.center f]; ring
  have h1 (f : Ω → ℝ) : ν.ev (score f) = μ.ev (H.liftScore f) := by
    change w*score f (H.restore o)+(1-w)*score f (H.restore e) = _
    rw [H.lifted_score,H.lifted_score]
    rfl
  have h2 (f g : Ω → ℝ) : ν.ev (score f*score g) = μ.ev (H.liftScore f*H.liftScore g) := by
    change w*(score f (H.restore o)*score g (H.restore o)) +
      (1-w)*(score f (H.restore e)*score g (H.restore e)) = _
    simp only [H.lifted_score]
    rfl
  refine ⟨?_,?_⟩
  · intro f
    change ν.ev (score f) = _
    rw [h1,liftScore,affine_ev hμ,hm]
  · intro f g
    change |ν.cross P f g| ≤ _
    rw [Ensemble.cross,h2,liftScore,liftScore,hm f,hm g,affine_bil hμ]
    have hl := (hgr_iff h hμ.mx hμ.my).mpr hμ (H.a f) (H.b f) (H.a g) (H.b g)
    refine hl.trans ?_
    exact mul_le_mul (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (H.contraction f)) h.hr)
      (Real.sqrt_le_sqrt (H.contraction g)) (Real.sqrt_nonneg _)
      (mul_nonneg h.hr (Real.sqrt_nonneg _))
end Positive

/-- Every binary optimizer on the three cells extends to a binary
optimizer on the full space, preserving all continuous cell payoffs. -/
theorem realize (h : Params (mass d P A) (mass d P B) r) {μ : Law}
    (h2 : TwoAtom μ) (hm : Admissible μ (mass d P A) (mass d P B) r) :
    ∃ ν : Ensemble Ω, ν.binary ∧ ν.Feasible P r ∧ ∀ f, (project d ν).ev f = μ.ev f := by
  obtain ⟨o,e,w,hw,hw',rfl⟩ := h2
  let H := positive h
  exact ⟨H.restoredPair o e w hw hw',⟨_,_,_,hw,hw',rfl⟩,H.restored_feasible h hm,H.pair_proj⟩

/-- Probability of an A on the first draw and B on each of the remaining
n+1 independent draws, averaged over the random distribution. -/
def runEvent (d : Ω → Cell) (μ : Ensemble Ω) (n : ℕ) : ℝ :=
  μ.ev (score (ind d A) * score (ind d B)^(n+1))

theorem runEvent_eq (μ : Ensemble Ω) (n : ℕ) :
    runEvent d μ n = (project d μ).ev (moment (n+1)) := rfl

theorem full_moment (h : Params (mass d P A) (mass d P B) r) :
    ∃ μ : Ensemble Ω, μ.binary ∧ μ.Feasible P r ∧
    (∀ n, runEvent d μ n = mass d P A * (mass d P B)^(n+1) *
      (max 0 (1-r/threshold (mass d P A) (mass d P B)))^(n+1)) ∧
    (∀ ν : Ensemble Ω, ν.Feasible P r → ∀ n, runEvent d μ n ≤ runEvent d ν n) := by
  obtain ⟨η,h2,hm,_,he,hl⟩ := simultaneously_attained h
  obtain ⟨μ,hb,hf,hμ⟩ := realize h h2 hm
  refine ⟨μ,hb,hf,?_,?_⟩
  · intro n
    exact (runEvent_eq μ n).trans ((hμ _).trans (he n))
  · intro ν hν n
    rw [runEvent_eq,runEvent_eq,hμ]
    exact hl (project d ν) (admissible _ h hν) n

/-- The labelling by A, B and the remainder is exactly a pair of disjoint
sets. Events of probability zero inside a cell require no special convention. -/
def labels (U V : Set Ω) (x : Ω) : Cell := by
  classical
  exact if x ∈ U then A else if x ∈ V then B else C

omit [Fintype Ω] in
theorem labels_spec {U V : Set Ω} (hd : Disjoint U V) :
    ind (labels U V) A = U.indicator (fun _ => (1:ℝ)) ∧
    ind (labels U V) B = V.indicator (fun _ => (1:ℝ)) := by
  classical
  constructor <;> funext i
  · by_cases hi : i ∈ U <;> simp [labels,ind,hi,Set.indicator]; split <;> simp
  · by_cases hi : i ∈ U
    · have hn : i ∉ V := fun hv => Set.disjoint_left.mp hd hi hv
      simp [labels,ind,hi,hn,Set.indicator]
    · by_cases hv : i ∈ V <;> simp [labels,ind,hi,hv,Set.indicator]


end CellGame.Alphabet
end
end

-- Separation.lean
section

noncomputable section
namespace CellGame

theorem possible_iff {p q r : ℝ} (h : Params p q r) :
    (∃ μ : Law, Admissible μ p q r ∧ μ.ev (X*Y) = 0) ↔ threshold p q ≤ r := by
  have ht := (geometry h).2.2.2.2.2.1
  constructor
  · rintro ⟨μ,hm,hzero⟩
    by_contra! hn
    have hp : 0 < lowerCell p q r :=
      mul_pos h.hq (lt_max_of_lt_right (sub_pos.mpr ((div_lt_one ht).mpr hn)))
    exact (mul_pos h.hp hp).not_ge ((projection h hm).trans_eq hzero)
  · intro hr
    obtain ⟨μ,_,hm,_,he,_⟩ := simultaneously_attained h
    have h0 : max 0 (1-r/threshold p q) = 0 :=
      max_eq_left (sub_nonpos.mpr ((one_le_div ht).mpr hr))
    exact ⟨μ,hm,by simpa [moment,h0] using he 0⟩

theorem impossible_diagonal {p q r : ℝ} (h : Params p q r) {μ : Law} (hm : Admissible μ p q r) :
    0 < μ.ev (X^2) := by
  have hv := actual_nonneg μ p q 1 0 hm.mx hm.my
  have h1 : 0 ≤ μ.ev (X^2) - p^2 := by simpa [actual,form,Law.vx] using hv
  exact (pow_pos h.hp 2).trans_le (sub_nonneg.mp h1)



end CellGame
end
end

-- Kernel.lean
section


/-! # Secants and lower supports

The joint supporting plane is proved by differentiating a single interpolating
expression. The second-order divided difference is defined even on the diagonal.
Its monotonicity will give a second support at a boundary of the simplex. -/

noncomputable section
namespace CellGame

structure Kernel where
  g : ℝ → ℝ
  d : ℝ → ℝ
  e : ℝ → ℝ
  R : ℝ → ℝ → ℝ
  dg : ∀ x, HasDerivAt g (d x) x
  dd : ∀ x, HasDerivAt d (e x) x
  dtan : ∀ x y, 0 ≤ x → 0 ≤ y → d y + e y * (x-y) ≤ d x
  rem : ∀ x y, g x - g y - d y * (x-y) = R x y * (x-y)^2
  pos : ∀ x y, 0 ≤ x → 0 ≤ y → 0 ≤ R x y
  mono : ∀ x x' y, 0 ≤ x → x ≤ x' → 0 ≤ y → R x y ≤ R x' y

/-- Remainder for exponent n+1. -/
def rr : ℕ → ℝ → ℝ → ℝ
  | 0, _, _ => 0
  | n+1, x,y => x*rr n x y + ((n:ℝ)+1)*y^n

theorem rr_identity (n : ℕ) (x y : ℝ) :
    x^(n+1)-y^(n+1)-((n:ℝ)+1)*y^n*(x-y) = rr n x y * (x-y)^2 := by
  induction n with
  | zero => simp [rr]
  | succ n ih =>
    rw [rr]
    push_cast
    simp only [pow_succ] at ih ⊢
    linear_combination x*ih

theorem rr_nonneg (n : ℕ) {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    0 ≤ rr n x y := by
  induction n with
  | zero => simp [rr]
  | succ n ih => rw [rr]; positivity

theorem rr_increasing (n : ℕ) {x x' y : ℝ} (hx : 0 ≤ x) (h : x ≤ x') (hy : 0 ≤ y) :
    rr n x y ≤ rr n x' y := by
  induction n with
  | zero => simp [rr]
  | succ n ih =>
    rw [rr,rr]
    exact add_le_add_left (mul_le_mul h ih (rr_nonneg n hx hy) (hx.trans h)) _

namespace Kernel

def power (n : ℕ) : Kernel where
  g := fun x => x^(n+2)
  d := fun x => ((n:ℝ)+2)*x^(n+1)
  e := fun x => ((n:ℝ)+2)*(((n:ℝ)+1)*x^n)
  R := rr (n+1)
  dg := by
    intro x
    simpa only [Nat.cast_add, Nat.cast_ofNat, show n+2-1 = n+1 by omega] using hasDerivAt_pow (n+2) x
  dd := by
    intro x
    simpa only [Nat.cast_add, Nat.cast_one, Nat.add_sub_cancel] using
      (hasDerivAt_pow (n+1) x).const_mul ((n:ℝ)+2)
  dtan := by
    intro x y hx hy
    have h := mul_le_mul_of_nonneg_left (power_tangent n hx hy)
      (show 0 ≤ (n:ℝ)+2 by positivity)
    nlinarith only [h]
  rem := by
    intro x y
    have h := rr_identity (n+1) x y
    push_cast at h
    convert h using 1; ring
  pos := fun _ _ hx hy => rr_nonneg _ hx hy
  mono := fun _ _ _ hx he hy => rr_increasing _ hx he hy

variable (K : Kernel)

def F (a b : ℝ) : ℝ := (K.g (a+b)-K.g b)/a
def A (a b : ℝ) : ℝ := (K.d (a+b)-K.F a b)/a
def B (a b : ℝ) : ℝ := (K.d (a+b)-K.d b)/a

variable {x y a b : ℝ}

theorem tan (hx : 0 ≤ x) (hy : 0 ≤ y) :
    K.g y + K.d y * (x-y) ≤ K.g x := by
  linarith only [K.rem x y,mul_nonneg (K.pos x y hx hy) (sq_nonneg (x-y))]

theorem secant_bounds (ha : 0 < a) (hb : 0 ≤ b) :
    K.d b ≤ K.F a b ∧ K.F a b ≤ K.d (a+b) := by
  unfold F
  rw [le_div_iff₀ ha,div_le_iff₀ ha]
  constructor
  · linarith only [K.tan (add_nonneg ha.le hb) hb]
  · linarith only [K.tan hb (add_nonneg ha.le hb)]

theorem slopes (ha : 0 < a) (hb : 0 ≤ b) :
    0 ≤ K.A a b ∧ K.A a b ≤ K.B a b ∧ 0 ≤ K.B a b := by
  obtain ⟨h₁,h₂⟩ := K.secant_bounds ha hb
  exact ⟨div_nonneg (sub_nonneg.mpr h₂) ha.le,
    div_le_div_of_nonneg_right (sub_le_sub_left h₁ _) ha.le,
    div_nonneg (sub_nonneg.mpr (h₁.trans h₂)) ha.le⟩

theorem continuous_g : Continuous K.g := continuous_iff_continuousAt.mpr
  (fun z => (K.dg z).continuousAt)

/-- Joint support without differentiating a parameter integral. -/
theorem support (ha : 0 < a) (hb : 0 ≤ b) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    x*(K.F a b + K.A a b*(x-a) + K.B a b*(y-b)) ≤ K.g (x+y)-K.g y := by
  let u := fun t : ℝ => y+t*x
  let v := fun t : ℝ => b+t*a
  let Φ := fun t : ℝ => K.g (u t) - (x/a)*K.g (v t)
    - (x/a)*(K.d (v t)*(u t-v t)) + (x*(x-a)/a^2)*K.g (v t)
  let Ψ := fun t : ℝ => x*(K.d (u t)-K.d (v t)-K.e (v t)*(u t-v t))
  have hderiv (t : ℝ) : HasDerivAt Φ (Ψ t) t := by
    have du : HasDerivAt u x t := by
      simpa [u] using (((hasDerivAt_id' t).mul_const x).const_add y)
    have dv : HasDerivAt v a t := by
      simpa [v] using (((hasDerivAt_id' t).mul_const a).const_add b)
    have hgu := (K.dg (u t)).comp t du
    have hgv := (K.dg (v t)).comp t dv
    have hdv := (K.dd (v t)).comp t dv
    have h := ((hgu.sub (hgv.const_mul (x/a))).sub
      ((hdv.mul (du.sub dv)).const_mul (x/a))).add
      (hgv.const_mul (x*(x-a)/a^2))
    convert! h using 1
    simp only [Ψ,Function.comp_apply,Pi.sub_apply]
    field_simp
    ring
  have hm : MonotoneOn Φ (Set.Icc 0 1) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (f' := Ψ) (convex_Icc _ _)
    · exact fun z _ => (hderiv z).continuousAt.continuousWithinAt
    · exact fun z _ => (hderiv z).hasDerivWithinAt
    · intro z hz
      have ht : 0 ≤ z := (interior_subset hz : z ∈ Set.Icc (0:ℝ) 1).1
      apply mul_nonneg hx
      have htan := K.dtan (u z) (v z) (add_nonneg hy (mul_nonneg ht hx))
        (add_nonneg hb (mul_nonneg ht ha.le))
      exact sub_nonneg.mpr (by linarith only [htan])
  have he := hm (Set.left_mem_Icc.mpr zero_le_one) (Set.right_mem_Icc.mpr zero_le_one)
    zero_le_one
  simp only [Φ,u,v,zero_mul,one_mul,add_zero, add_comm y x,add_comm b a] at he
  unfold A B F
  field_simp at he ⊢
  linarith only [he]

theorem inc (ha : 0 < a) (hb : 0 ≤ b) (hx : a ≤ x) (hy : b ≤ y) :
    K.F a b ≤ K.F x y := by
  have hxp := ha.trans_le hx
  obtain ⟨hA,_,hB⟩ := K.slopes ha hb
  have he := K.support ha hb hxp.le (hb.trans hy)
  unfold F at *
  apply (le_div_iff₀ hxp).mpr
  linarith only [he, mul_nonneg hxp.le (mul_nonneg hA (sub_nonneg.mpr hx)),
    mul_nonneg hxp.le (mul_nonneg hB (sub_nonneg.mpr hy))]

end Kernel
end CellGame
end
end

-- Boundary.lean
section


/-! # The complementary lower bound when the usual tilted argument is loose -/

noncomputable section
namespace CellGame
namespace Kernel
variable (K : Kernel) {x y a b L : ℝ}

theorem d_mono (hx : 0 ≤ x) (hxy : x ≤ y) : K.d x ≤ K.d y := by
  rcases hxy.eq_or_lt with h | h
  · rw [h]
  apply le_of_mul_le_mul_right _ (sub_pos.mpr h)
  linarith only [K.tan hx (hx.trans hxy),K.tan (hx.trans hxy) hx]

theorem diffA (ha : 0 < a) (b : ℝ) :
    a^2*K.A a b = K.d (a+b)*a-K.g (a+b)+K.g b := by
  unfold A F; field_simp; ring

theorem diffB (ha : 0 < a) (b : ℝ) :
    a*K.B a b = K.d (a+b)-K.d b := by
  unfold B; exact mul_div_cancel₀ _ ha.ne'

/-- A line multiplied by 1-y supports the minimized kernel on [0,1]. -/
theorem line_support (ha : 0 < a) (hb : 0 ≤ b) (hw : a+b ≤ 1)
    {l m : ℝ} (hm : 0 ≤ m) (h₁ : l+m*(1-b) ≤ 0)
    (hl : (1-b)*l = K.g (a+b)-K.g b - K.d (a+b)*a)
    (hd : (1-b)*m-l = K.d (a+b)-K.d b)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hy1 : y ≤ 1) :
    K.d (a+b)*x + (1-y)*(l+m*(y-b)) ≤ K.g (x+y)-K.g y := by
  let w := a+b
  have hw0 : 0 ≤ w := add_nonneg ha.le hb
  have hsign (z : ℝ) (hz : z ≤ 1) : (1-z)*(l+m*(z-b)) ≤ 0 := by
    apply mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hz)
    linarith only [h₁,mul_le_mul_of_nonneg_left (show z-b ≤ 1-b by linarith) hm]
  have hdiff (z : ℝ) :
      K.g w-K.g z-K.d w*(w-z) - (1-z)*(l+m*(z-b)) =
        (m-K.R z b)*(z-b)^2 := by
    unfold w
    linear_combination -hl - (z-b)*hd - K.rem z b
  rcases le_total w y with hw'|hw'
  · have he := mul_le_mul_of_nonneg_right (K.d_mono hw0 hw') hx
    have ht := K.tan (add_nonneg hx hy) hy
    change K.d w*x + (1-y)*(l+m*(y-b)) ≤ _
    linarith only [ht,he,hsign y hy1]
  · have hma : K.R w b ≤ m := by
      have eq := hdiff w
      have hs := hsign w hw
      apply le_of_mul_le_mul_right _ (pow_pos (show 0 < w-b by unfold w; linarith) 2)
      linarith only [eq,hs]
    have hr : K.R y b ≤ m := (K.mono _ _ _ hy hw' hb).trans hma
    have he := mul_nonneg (sub_nonneg.mpr hr) (sq_nonneg (y-b))
    have ht := K.tan (add_nonneg hx hy) hw0
    change K.d w*x + (1-y)*(l+m*(y-b)) ≤ _
    linarith only [he,ht,hdiff y]

/-- The endpoint slope condition is the exact sign needed on the boundary. -/
theorem boundary (ha : 0 < a) (hb : 0 ≤ b) (hL : 1 ≤ L) (hab : 1-b = L*a)
    (hsgn : L * K.B a b ≤ 2 * K.A a b) :
    ∃ l m : ℝ, 0 ≤ m ∧ K.d (a+b)+L*l = K.F a b ∧
      ∀ x y : ℝ, 0 ≤ x → 0 ≤ y → y ≤ 1 →
        K.d (a+b)*x + (1-y)*(l+m*(y-b)) ≤ K.g (x+y)-K.g y := by
  have hL0 : 0 < L := by linarith
  have hw : a+b ≤ 1 := by nlinarith
  obtain ⟨hA,hAB,hB⟩ := K.slopes ha hb
  let l := -(a*K.A a b)/L
  let m := (L*K.B a b-K.A a b)/L^2
  have hm : 0 ≤ m := div_nonneg (by nlinarith) (sq_nonneg L)
  have hl : L*l = -(a*K.A a b) := mul_div_cancel₀ _ hL0.ne'
  have hd : L^2*m = L*K.B a b-K.A a b := mul_div_cancel₀ _ (by positivity)
  refine ⟨l,m,hm,?_,?_⟩
  · rw [hl]
    have h := mul_div_cancel₀ (K.d (a+b)-K.F a b) ha.ne'
    unfold A
    linarith only [h]
  · intro x y xn yn y1
    apply K.line_support ha hb hw hm _ _ _ xn yn y1
    · apply le_of_mul_le_mul_left _ hL0
      rw [hab]
      have eh : a*(L^2*m) = a*(L*K.B a b-K.A a b) := by rw [hd]
      linarith only [mul_le_mul_of_nonneg_left hsgn ha.le, hl, eh]
    · rw [hab]
      linear_combination a*hl - K.diffA ha b
    · apply mul_left_cancel₀ hL0.ne'
      rw [hab]
      linear_combination a*hd - hl + L*K.diffB ha b

end Kernel
end CellGame
end
end

-- Variance.lean
section


/-! # The sharp covariance envelope on the simplex -/
noncomputable section
namespace CellGame

def alpha (p q : ℝ) : ℝ := q/(1-p)
def limitSlope (p q : ℝ) : ℝ := (1-q)/p
def gamma (p q : ℝ) : ℝ := alpha p q * (limitSlope p q-alpha p q)
def topVar (p r : ℝ) : ℝ := r*(p*(1-p))
def lowVar (p q r : ℝ) : ℝ := r*p^2*q/(1-q)
def dropAt (p q r v : ℝ) : ℝ :=
  alpha p q*v + Real.sqrt (gamma p q*v*(topVar p r-v))
def ax (p v : ℝ) : ℝ := p + v/p
def byCell (p q r v : ℝ) : ℝ := max 0 (q-dropAt p q r v/p)

variable {p q r v t : ℝ} {μ : Law}

namespace Params
variable (h : Params p q r)
include h

theorem alpha_pos : 0 < alpha p q := div_pos h.hq (sub_pos.mpr h.p1)
theorem alpha_lt : alpha p q < 1 := (div_lt_one (sub_pos.mpr h.p1)).mpr (by linarith [h.hs])
theorem slope_gt : 1 < limitSlope p q := (one_lt_div h.hp).mpr (by linarith [h.hs])
theorem slope_pos : 0 < limitSlope p q := zero_lt_one.trans h.slope_gt
theorem gamma_pos : 0 < gamma p q :=
  mul_pos h.alpha_pos (sub_pos.mpr (h.alpha_lt.trans h.slope_gt))
theorem top_nonneg : 0 ≤ topVar p r :=
  mul_nonneg h.hr (mul_nonneg h.hp.le (sub_nonneg.mpr h.p1.le))
theorem top_le : topVar p r ≤ p*(1-p) := by
  exact mul_le_of_le_one_left (mul_nonneg h.hp.le (sub_nonneg.mpr h.p1.le)) h.hr1
theorem low_nonneg : 0 ≤ lowVar p q r :=
  div_nonneg (mul_nonneg (mul_nonneg h.hr (sq_nonneg p)) h.hq.le) (sub_nonneg.mpr h.q1.le)
theorem low_id : limitSlope p q * lowVar p q r = r*(p*q) := by
  have hp := h.hp
  have hq := sub_pos.mpr h.q1
  unfold limitSlope lowVar
  field_simp
theorem top_id : alpha p q * topVar p r = r*(p*q) := by
  have hp := sub_pos.mpr h.p1
  unfold alpha topVar
  field_simp
theorem low_le : lowVar p q r ≤ topVar p r := by
  apply le_of_mul_le_mul_left _ h.slope_pos
  rw [h.low_id,← h.top_id]
  exact mul_le_mul_of_nonneg_right (h.alpha_lt.trans h.slope_gt).le h.top_nonneg
theorem beta_identity : gamma p q = q*(1-p-q)/(p*(1-p)^2) := by
  have hp := h.hp
  have h1 := sub_pos.mpr h.p1
  unfold gamma alpha limitSlope
  field_simp
  ring
theorem diag (u z : ℝ) :
    r * base p q u z = topVar p r * ((u-alpha p q*z)^2 + gamma p q*z^2) := by
  have hp := h.hp
  have h1 := sub_pos.mpr h.p1
  unfold topVar base form gamma alpha limitSlope
  field_simp
  ring

theorem drop_line (hv : 0 ≤ v) (hu : v ≤ topVar p r) :
    2*dropAt p q r v ≤ r*(p*q)+limitSlope p q*v := by
  have hd := (h.alpha_lt.trans h.slope_gt).le
  have hpos := mul_nonneg h.alpha_pos.le (sub_nonneg.mpr hu)
  have hpos' := mul_nonneg (sub_nonneg.mpr hd) hv
  have hs := Real.sq_sqrt (mul_nonneg (mul_nonneg h.gamma_pos.le hv) (sub_nonneg.mpr hu))
  have hi : 2*Real.sqrt (gamma p q*v*(topVar p r-v)) ≤
      alpha p q*(topVar p r-v) + (limitSlope p q-alpha p q)*v := by
    apply le_of_sq_le_sq _ (add_nonneg hpos hpos')
    rw [mul_pow,hs]
    unfold gamma
    nlinarith only [sq_nonneg (alpha p q*topVar p r-limitSlope p q*v)]
  unfold dropAt
  linarith only [hi,h.top_id]

theorem drop_low : dropAt p q r (lowVar p q r) = r*(p*q) := by
  let v := lowVar p q r
  have hp := mul_nonneg (sub_nonneg.mpr (h.alpha_lt.trans h.slope_gt).le) h.low_nonneg
  have hs : gamma p q*v*(topVar p r-v) = ((limitSlope p q-alpha p q)*v)^2 := by
    unfold gamma
    have hid : alpha p q*topVar p r = limitSlope p q*v := h.top_id.trans h.low_id.symm
    linear_combination ((limitSlope p q-alpha p q)*v)*hid
  change alpha p q*v+Real.sqrt (gamma p q*v*(topVar p r-v)) = _
  rw [hs,Real.sqrt_sq hp]
  change alpha p q*v+(limitSlope p q-alpha p q)*v = _
  have he : limitSlope p q*v = r*(p*q) := h.low_id
  linarith

theorem low_b : byCell p q r (lowVar p q r) = q*(1-r) := by
  have hp := h.hp
  unfold byCell
  rw [h.drop_low]
  have he : q-r*(p*q)/p = q*(1-r) := by field_simp
  rw [he,max_eq_right (mul_nonneg h.hq.le (sub_nonneg.mpr h.hr1))]

theorem low_a : 1 - q*(1-r) = limitSlope p q * ax p (lowVar p q r) := by
  have hp := h.hp
  have hq1 := sub_pos.mpr h.q1
  unfold limitSlope ax lowVar
  field_simp
  ring

theorem xpos (hv : 0 ≤ v) : 0 < ax p v := add_pos_of_pos_of_nonneg h.hp (div_nonneg hv h.hp.le)
end Params

theorem variance_bounds (ha : Admissible μ p q r) :
    0 ≤ μ.vx p ∧ μ.vx p ≤ topVar p r ∧ μ.vy q ≤ r*(q*(1-q)) := by
  have hi := actual_nonneg μ p q 1 0 ha.mx ha.my
  have hu := ha.cap 1 0
  have hw := ha.cap 0 1
  simp only [actual, base, form, one_pow, mul_one, zero_pow (by decide : 2 ≠ 0),
    mul_zero, add_zero, zero_add] at hi hu hw
  exact ⟨hi,hu,hw⟩

/-- Combining the two determinant conditions without dividing by v. -/
theorem determinant_bound {v c w U A L : ℝ}
    (hv : 0 ≤ v) (hu : v ≤ U) (h1 : c^2 ≤ v*w)
    (h2 : (c+A*U)^2 ≤ (U-v)*(A*L*U-w)) :
    (c+A*v)^2 ≤ A*(L-A)*v*(U-v) := by
  rcases (hv.trans hu).eq_or_lt with hz|hz
  · have h : v = 0 := by linarith
    simpa [h] using h1
  · apply le_of_mul_le_mul_left _ hz
    linear_combination (U-v)*h1 + v*h2

theorem cov_envelope (h : Params p q r) (ha : Admissible μ p q r) :
    -dropAt p q r (μ.vx p) ≤ μ.cov p q := by
  obtain ⟨hv,hu,_⟩ := variance_bounds ha
  have h1 := disc (x := μ.vx p) (y := μ.cov p q) (z := μ.vy q)
    (fun u z => actual_nonneg μ p q u z ha.mx ha.my)
  have h2 : (μ.cov p q + alpha p q*topVar p r)^2 ≤
      (topVar p r-μ.vx p)*(alpha p q*limitSlope p q*topVar p r-μ.vy q) := by
    apply disc
    intro u z
    have ha' := ha.cap u (-z)
    rw [h.diag] at ha'
    unfold form
    unfold actual form gamma at ha'
    linarith only [ha']
  have he := determinant_bound hv hu h1 h2
  have hm : -(Real.sqrt (gamma p q*μ.vx p*(topVar p r-μ.vx p))) ≤
      μ.cov p q+alpha p q*μ.vx p := by
    have hm' := Real.sqrt_le_sqrt he
    rw [Real.sqrt_sq_eq_abs] at hm'
    change |μ.cov p q+alpha p q*μ.vx p| ≤
      Real.sqrt (gamma p q*μ.vx p*(topVar p r-μ.vx p)) at hm'
    exact (abs_le.mp hm').1
  unfold dropAt; linarith

theorem actual_by (h : Params p q r) (ha : Admissible μ p q r) :
    p*byCell p q r (μ.vx p) ≤ μ.ev (X*Y) := by
  have hp := h.hp
  unfold byCell
  rw [mul_max_of_nonneg _ _ hp.le,mul_zero,mul_sub,mul_div_cancel₀ _ hp.ne']
  refine max_le (μ.pos (fun z => mul_nonneg (X_nonneg z) (Y_nonneg z))) ?_
  have e := cov_envelope h ha
  unfold Law.cov at e
  linarith

end CellGame
end
end

-- Support.lean
section



/-! # Expected lower bounds, including below the feasible interval -/

noncomputable section
namespace CellGame
namespace Kernel

def payoff (K : Kernel) : Obs := earn K.g K.continuous_g
def cost (K : Kernel) (p q r v : ℝ) : ℝ := p*K.F (ax p v) (byCell p q r v)

variable (K : Kernel) {μ : Law} {p q r v a b : ℝ}

theorem tilted (ha : 0 < a) (hb : 0 ≤ b) (mx : μ.ev X = p) :
    p*K.F a b + K.A a b*(μ.ev (X^2)-p*a) + K.B a b*(μ.ev (X*Y)-p*b) ≤ μ.ev K.payoff := by
  have he := μ.compare
    (K.F a b • X + K.A a b • (X^2-a • X) + K.B a b • (X*Y-b • X)) K.payoff (by
    intro s
    change K.F a b*X s + K.A a b*((X s)^2-a*X s) + K.B a b*(X s*Y s-b*X s) ≤
      K.g (X s + Y s)-K.g (Y s)
    linarith only [K.support ha hb (X_nonneg s) (Y_nonneg s)])
  simp only [map_add,map_sub,map_smul,smul_eq_mul,mx] at he
  linarith only [he]

theorem pointwise_tilt (h : Params p q r) (ha : Admissible μ p q r) :
    K.cost p q r (μ.vx p) ≤ μ.ev K.payoff := by
  have hp := h.hp
  have hv := (variance_bounds ha).1
  have hh := h.xpos hv
  have hb : 0 ≤ byCell p q r (μ.vx p) := le_max_left _ _
  have hx : μ.ev (X^2) = p * ax p (μ.vx p) := by
    unfold ax
    rw [mul_add,mul_div_cancel₀ _ hp.ne']
    unfold Law.vx; ring
  have he := K.tilted hh hb ha.mx
  rw [← hx, sub_self, mul_zero,add_zero] at he
  have hB := (K.slopes hh hb).2.2
  unfold cost
  exact (le_add_of_nonneg_right (mul_nonneg hB (sub_nonneg.mpr (actual_by h ha)))).trans he

/-- If the ordinary supporting plane points into the feasible interval,
the discarded part gives no lower value. -/
theorem small_variance (h : Params p q r) (ha : Admissible μ p q r)
    (hv : μ.vx p ≤ lowVar p q r) (he : a = ax p (lowVar p q r))
    (hf : b = q*(1-r))
    (hsgn : 2*K.A a b ≤ limitSlope p q*K.B a b) :
    p*K.F a b ≤ μ.ev K.payoff := by
  have hp := h.hp
  have hx : 0 < a := he.symm ▸ h.xpos h.low_nonneg
  have hy : 0 ≤ b := hf.symm ▸ mul_nonneg h.hq.le (sub_nonneg.mpr h.hr1)
  have hB := (K.slopes hx hy).2.2
  have hh := K.tilted hx hy ha.mx
  have hvar : μ.ev (X^2)-p*a = μ.vx p-lowVar p q r := by
    rw [he]
    unfold ax Law.vx
    rw [mul_add,mul_div_cancel₀ _ hp.ne']
    ring
  rw [hvar] at hh
  have hcov : limitSlope p q*(lowVar p q r-μ.vx p) ≤ 2*(μ.ev (X*Y)-p*b) := by
    have hc := cov_envelope h ha
    unfold Law.cov at hc
    have hd := h.drop_line (variance_bounds ha).1 (variance_bounds ha).2.1
    rw [hf]
    linarith only [hd,hc,h.low_id]
  linarith only [hh,mul_le_mul_of_nonneg_right hsgn (sub_nonneg.mpr hv),
    mul_le_mul_of_nonneg_left hcov hB]

/-- The probability constraints on the whole simplex enter here. -/
theorem complementary (h : Params p q r) (ha : Admissible μ p q r)
    (he : a = ax p (lowVar p q r)) (hf : b = q*(1-r))
    (hsgn : limitSlope p q*K.B a b ≤ 2*K.A a b) :
    p*K.F a b ≤ μ.ev K.payoff := by
  have hp := h.hp
  have hx : 0 < a := he.symm ▸ h.xpos h.low_nonneg
  have hy : 0 ≤ b := hf.symm ▸ mul_nonneg h.hq.le (sub_nonneg.mpr h.hr1)
  have hab : 1-b = limitSlope p q*a := by rw [he,hf,h.low_a]
  obtain ⟨l,m,hm,hF,hs⟩ := K.boundary hx hy h.slope_gt.le hab hsgn
  have hh := μ.compare
    (K.d (a+b) • X + l • (1-Y) + m • (Y - b • (1:Obs) - Y^2 + b • Y)) K.payoff (by
      intro s
      change K.d (a+b)*X s + l*(1-Y s) + m*(Y s-b*1-(Y s)^2+b*Y s) ≤
        K.g (X s+Y s)-K.g (Y s)
      linarith only [hs (X s) (Y s) (X_nonneg s) (Y_nonneg s) (Y_le_one s)])
  simp only [map_add,map_sub,map_smul,smul_eq_mul,μ.norm,ha.mx,ha.my] at hh
  have hslope : limitSlope p q*p = 1-q := div_mul_cancel₀ _ hp.ne'
  have hyy : 0 ≤ q-b*1-μ.ev (Y^2)+b*q := by
    have hu := (variance_bounds ha).2.2
    unfold Law.vy at hu
    rw [hf]
    linarith
  have hs' : l*(limitSlope p q*p) = l*(1-q) := by rw [hslope]
  have hk : p*(K.d (a+b)+limitSlope p q*l) = p*K.F a b := by rw [hF]
  linarith only [hh,hs',hk,mul_nonneg hm hyy]

theorem below (h : Params p q r) (ha : Admissible μ p q r)
    (hv : μ.vx p ≤ lowVar p q r) :
    K.cost p q r (lowVar p q r) ≤ μ.ev K.payoff := by
  unfold cost
  rw [h.low_b]
  rcases le_total (2*K.A (ax p (lowVar p q r)) (q*(1-r)))
    (limitSlope p q*K.B (ax p (lowVar p q r)) (q*(1-r))) with hx|hx
  · exact K.small_variance h ha hv rfl rfl hx
  · exact K.complementary h ha rfl rfl hx

theorem lower (h : Params p q r) (ha : Admissible μ p q r) :
    ∃ v ∈ Set.Icc (lowVar p q r) (topVar p r), K.cost p q r v ≤ μ.ev K.payoff := by
  rcases le_total (μ.vx p) (lowVar p q r) with hv|hv
  · exact ⟨_,⟨le_rfl,h.low_le⟩,K.below h ha hv⟩
  · exact ⟨_,⟨hv,(variance_bounds ha).2.1⟩,K.pointwise_tilt h ha⟩

end Kernel
end CellGame
end
end

-- Witness.lean
section



/-! # Realizable witnesses on the restricted variance interval -/
noncomputable section
namespace CellGame

variable {p q r v t : ℝ}

/-- The matrix slack at a point of the covariance envelope is a square. -/
theorem tight_budget (h : Params p q r) (hv : 0 ≤ v)
    (ht : v*(t-alpha p q)^2 = gamma p q*(topVar p r-v)) (u z : ℝ) :
    v*(u-t*z)^2 ≤ r * base p q u z := by
  rw [h.diag]
  apply le_of_mul_le_mul_left _ h.gamma_pos
  let y := u-alpha p q*z
  have he : gamma p q * (topVar p r * (y^2 + gamma p q*z^2)) -
      gamma p q*(v*(u-t*z)^2) = v*((t-alpha p q)*y+gamma p q*z)^2 := by
    unfold y
    linear_combination -((u-alpha p q*z)^2+gamma p q*z^2)*ht
  exact sub_nonneg.mp (he.symm ▸ (mul_nonneg hv (sq_nonneg _)))

theorem envelope_slope (h : Params p q r)
    (hl : lowVar p q r ≤ v) (hu : v ≤ topVar p r) :
    ∃ t : ℝ, alpha p q ≤ t ∧ t ≤ limitSlope p q ∧
      dropAt p q r v = t*v ∧ ∀ u z, v*(u-t*z)^2 ≤ r*base p q u z := by
  have hv := h.low_nonneg.trans hl
  rcases hv.eq_or_lt with hzero | hv'
  · subst v
    refine ⟨alpha p q,le_rfl,(h.alpha_lt.trans h.slope_gt).le,by simp [dropAt],?_⟩
    intro u z
    rw [zero_mul]
    exact mul_nonneg h.hr (base_nonneg h u z)
  let t := dropAt p q r v/v
  have hid : dropAt p q r v = t*v := (div_mul_cancel₀ _ hv'.ne').symm
  have hd : alpha p q ≤ t := by
    apply (le_div_iff₀ hv').mpr
    exact le_add_of_nonneg_right (Real.sqrt_nonneg _)
  have he : t ≤ limitSlope p q := by
    apply le_of_mul_le_mul_right _ hv'
    linarith only [h.drop_line hv hu,hid,h.low_id,mul_le_mul_of_nonneg_left hl h.slope_pos.le]
  have hs : v*(t-alpha p q)^2 = gamma p q*(topVar p r-v) := by
    have hi : (t-alpha p q)*v = Real.sqrt (gamma p q*v*(topVar p r-v)) := by
      unfold dropAt at hid
      linarith
    apply mul_left_cancel₀ hv'.ne'
    calc
      v*(v*(t-alpha p q)^2) = ((t-alpha p q)*v)^2 := by ring
      _ = _ := by
        rw [hi,Real.sq_sqrt (mul_nonneg (mul_nonneg h.gamma_pos.le hv) (sub_nonneg.mpr hu))]
        ring
  exact ⟨t,hd,he,hid,tight_budget h hv hs⟩

/-- Move inward on the same ray when the variance would make the first
component's second mass negative. This can only decrease the first argument. -/
theorem clipped_ray (h : Params p q r) (hl : lowVar p q r ≤ v)
    (hu : v ≤ topVar p r) :
    ∃ (μ : Law) (a : ℝ), TwoAtom μ ∧ Admissible μ p q r ∧ 0 < a ∧ a ≤ ax p v ∧
      ∀ K : Kernel, μ.ev (earn K.g K.continuous_g) = p*K.F a (byCell p q r v) := by
  obtain ⟨t,htl,htu,hd,hc⟩ := envelope_slope h hl hu
  have ht := h.alpha_pos.trans_le htl
  have hp := h.hp
  have hv := h.low_nonneg.trans hl
  let w := min v (p*q/t)
  have hw0 : 0 ≤ w := le_min hv (div_nonneg (mul_pos hp h.hq).le ht.le)
  have hw1 : w ≤ v := min_le_left _ _
  have hw2 := hw1.trans (hu.trans h.top_le)
  have ha : p*ax p w = p^2+w := by unfold ax; rw [mul_add, mul_div_cancel₀ _ hp.ne',sq]
  have hb : p*byCell p q r v = p*q-t*w := by
    unfold byCell w
    rw [hd,mul_max_of_nonneg _ _ hp.le,mul_zero,mul_sub,mul_div_cancel₀ _ hp.ne',
      mul_min_of_nonneg _ _ ht.le,mul_div_cancel₀ _ ht.ne']
    rcases le_total (t*v) (p*q) with hle|hle
    · rw [min_eq_left hle,max_eq_right (sub_nonneg.mpr hle)]
    · rw [min_eq_right hle,max_eq_left (sub_nonpos.mpr hle),sub_self]
  have hl' : q ≤ t*(1-p) := (div_le_iff₀ (sub_pos.mpr h.p1)).mp htl
  have hu' : t*p ≤ 1-q := (le_div_iff₀ hp).mp htu
  have hbc : 0 ≤ byCell p q r v := le_max_left _ _
  obtain ⟨μ,hbin,had,_,_,_,_,_,hscore⟩ := line_law h hw0 hw2 hl' hu' ha hb hbc
    (fun u z => (mul_le_mul_of_nonneg_right hw1 (sq_nonneg _)).trans (hc u z))
  refine ⟨μ, ax p w, hbin, had, h.xpos hw0, ?_, fun K => hscore K.g K.continuous_g⟩
  unfold ax
  exact add_le_add_right (div_le_div_of_nonneg_right hw1 hp.le) _

end CellGame
end
end

-- GameValue.lean
section



/-! # The value on the entire open three-cell simplex

The optimizer is constructed from two explicit atoms. The minimum is taken
over the restricted variance interval. All admissible probability laws are
included in the lower bound. -/
noncomputable section
namespace CellGame

variable {p q r : ℝ}

namespace Kernel
variable (K : Kernel)

theorem continuous_cost (h : Params p q r) :
    ContinuousOn (K.cost p q r) (Set.Icc (lowVar p q r) (topVar p r)) := by
  have ha : Continuous (ax p) := by unfold ax; fun_prop
  have hb : Continuous (byCell p q r) := by unfold byCell dropAt; fun_prop
  have hc := K.continuous_g
  have hf := (hc.comp (ha.add hb)).sub (hc.comp hb)
  exact continuousOn_const.mul (hf.continuousOn.div ha.continuousOn
    (fun _ hv => (h.xpos (h.low_nonneg.trans hv.1)).ne'))

theorem witness (h : Params p q r) {v : ℝ}
    (hv : v ∈ Set.Icc (lowVar p q r) (topVar p r)) :
    ∃ μ : Law, TwoAtom μ ∧ Admissible μ p q r ∧ μ.ev K.payoff ≤ K.cost p q r v := by
  obtain ⟨μ,a,hbin,had,ha,hav,hcost⟩ := clipped_ray h hv.1 hv.2
  refine ⟨μ,hbin,had,?_⟩
  unfold payoff cost
  rw [hcost K]
  exact mul_le_mul_of_nonneg_left (K.inc ha (le_max_left _ _) hav le_rfl) h.hp.le

theorem minimum (h : Params p q r) :
    ∃ v ∈ Set.Icc (lowVar p q r) (topVar p r),
    ∃ μ : Law, TwoAtom μ ∧ Admissible μ p q r ∧ HGR μ p q r ∧
      μ.ev K.payoff = K.cost p q r v ∧
      (∀ w ∈ Set.Icc (lowVar p q r) (topVar p r), K.cost p q r v ≤ K.cost p q r w) ∧
      (∀ ν : Law, Admissible ν p q r → K.cost p q r v ≤ ν.ev K.payoff) := by
  obtain ⟨v,hv,hmin⟩ := isCompact_Icc.exists_isMinOn (Set.nonempty_Icc.mpr h.low_le)
    (K.continuous_cost h)
  have hlb (ν : Law) (hn : Admissible ν p q r) : K.cost p q r v ≤ ν.ev K.payoff := by
    obtain ⟨w,hw,he⟩ := K.lower h hn
    exact (hmin hw).trans he
  obtain ⟨μ,hbin,had,hμ⟩ := K.witness h hv
  exact ⟨v,hv,μ,hbin,had,(hgr_iff h had.mx had.my).mpr had,le_antisymm hμ (hlb μ had),
    fun _ hw => hmin hw,hlb⟩

end Kernel

/-- Single-arity full-domain value, including r = 0 and r = 1. -/
theorem full_domain (h : Params p q r) (n : ℕ) :
    ∃ v ∈ Set.Icc (lowVar p q r) (topVar p r),
    ∃ μ : Law, TwoAtom μ ∧ μ.ev X = p ∧ μ.ev Y = q ∧ HGR μ p q r ∧
      μ.ev (gain (n+2)) = p*secant (n+2) (ax p v) (byCell p q r v) ∧
      (∀ w ∈ Set.Icc (lowVar p q r) (topVar p r),
        μ.ev (gain (n+2)) ≤ p*secant (n+2) (ax p w) (byCell p q r w)) ∧
      (∀ ν : Law, ν.ev X = p → ν.ev Y = q → HGR ν p q r →
        μ.ev (gain (n+2)) ≤ ν.ev (gain (n+2))) := by
  let K := Kernel.power n
  obtain ⟨v,hv,μ,hbin,hμ,hg,hcost,hmin,hlb⟩ := K.minimum h
  have he : K.payoff = gain (n+2) := by ext z; rfl
  rw [he] at hcost
  refine ⟨v,hv,μ,hbin,hμ.mx,hμ.my,hg,hcost,?_,?_⟩
  · intro w hw
    rw [hcost]
    exact hmin w hw
  · intro ν hx hy hr
    rw [hcost, ← he]
    exact hlb ν ((hgr_iff h hx hy).mp hr)

theorem full_cap (h : Params p q 1) (n : ℕ) :
    ∃ μ : Law, TwoAtom μ ∧ Admissible μ p q 1 ∧ μ.ev (gain (n+2)) = p*(p/(1-q))^(n+1) ∧
      ∀ ν : Law, Admissible ν p q 1 → p*(p/(1-q))^(n+1) ≤ ν.ev (gain (n+2)) := by
  let k := Kernel.power n
  have hp := h.hp
  have hq1 := sub_pos.mpr h.q1
  have ha : ax p (lowVar p q 1) = p/(1-q) := by
    unfold ax lowVar; field_simp; ring
  have hb : byCell p q 1 (lowVar p q 1) = 0 := by rw [h.low_b]; ring
  have he : k.payoff = gain (n+2) := by ext z; rfl
  have ec : k.cost p q 1 (lowVar p q 1) = p*(p/(1-q))^(n+1) := by
    unfold Kernel.cost Kernel.F
    rw [ha,hb]
    change p*(((p/(1-q)+0)^(n+2)-(0:ℝ)^(n+2))/(p/(1-q))) = _
    have hz : p/(1-q) ≠ 0 := by positivity
    rw [add_zero, zero_pow (by omega : n+2 ≠ 0), sub_zero, pow_succ, mul_div_cancel_right₀ _ hz]
  have low (w : ℝ) (hw : w ∈ Set.Icc (lowVar p q 1) (topVar p 1)) :
      k.cost p q 1 (lowVar p q 1) ≤ k.cost p q 1 w := by
    apply mul_le_mul_of_nonneg_left _ hp.le
    refine k.inc (h.xpos h.low_nonneg) (le_max_left _ _) ?_ ?_
    · unfold ax; linarith only [div_le_div_of_nonneg_right hw.1 hp.le]
    · rw [hb]; exact le_max_left _ _
  obtain ⟨v,hv,μ,hbin,hμ,_,hc,hm,hl⟩ := k.minimum h
  have eq := (low v hv).antisymm (hm _ ⟨le_rfl,h.low_le⟩)
  rw [he,← eq,ec] at hc
  refine ⟨μ,hbin,hμ,hc,?_⟩
  intro ν hn
  rw [← he,← ec,eq]
  exact hl ν hn

theorem endpoint_counterexample : (8593779:ℝ)/15618304 < 27/49 ∧
    secant 3 (841/988) (7/1976) * (3/4) = 8593779/15618304 ∧
    (3:ℝ)/4*((3/4)/(1-1/8))^2 = 27/49 ∧ 1 < (1:ℝ)/8+6/5*(3/4) := by
  norm_num [secant]






end CellGame
end
end

-- UnionBit.lean
section


/-!
# The original conditional-entropy game

Each symbol encodes a conditional probability for one bit to be zero.
An admissible protocol supplies a full joint distribution of the bits
for every symbol word. The adversary supplies the law of the symbol
probabilities. Entropies use base two.
-/
noncomputable section
namespace CellGame.Bit
open Real

abbrev Letter := Fin 3
abbrev Word (k : ℕ) := Fin k → Letter
abbrev Bits (k : ℕ) := Fin k → Bool
variable {k : ℕ}

def prob (x : Letter) : ℝ := if x = 0 then 0 else if x = 1 then 2⁻¹ else 1
def mass (z : Pt) (x : Letter) : ℝ :=
  if x = 0 then 1-X z-Y z else if x = 1 then X z else Y z
def weight (z : Pt) (w : Word k) := ∏ i, mass z (w i)
def allZeros (k : ℕ) : Bits k := fun _ => true
def out (b : Bits k) (i : Fin k) : ℝ := if b i then 1 else 0

theorem mass_pos (z : Pt) (x : Letter) : 0 ≤ mass z x := by
  unfold mass
  split_ifs
  · linarith [sum_le_one z]
  · exact X_nonneg z
  · exact Y_nonneg z

theorem mass_total (z : Pt) : ∑ x, mass z x = 1 := by
  norm_num [Fin.sum_univ_succ,mass]

theorem weight_total (z : Pt) (k : ℕ) : ∑ w : Word k, weight z w = 1 := by
  unfold weight
  rw [← Fintype.sum_pow,mass_total,one_pow]

theorem weight_pos (z : Pt) (w : Word k) : 0 ≤ weight z w :=
  Finset.prod_nonneg (fun i _ => mass_pos z (w i))

structure Protocol (k : ℕ) where
  law : Word k → Bits k → ℝ
  pos : ∀ w b, 0 ≤ law w b
  total : ∀ w, ∑ b, law w b = 1
  marginal : ∀ w i, ∑ b, law w b * out b i = prob (w i)

def H (t : ℝ) : ℝ := binEntropy t / log 2
def Protocol.value (protocol : Protocol k) (w : Word k) := H (protocol.law w (allZeros k))
def Protocol.obs (protocol : Protocol k) : Obs :=
  ⟨fun z => ∑ w, weight z w * protocol.value w, by
    apply continuous_finsetSum
    intro w _
    apply Continuous.mul _ continuous_const
    apply continuous_finsetProd
    intro i _
    unfold mass
    split_ifs <;> fun_prop⟩

theorem H_zero : H 0 = 0 := by simp [H]
theorem H_one : H 1 = 0 := by simp [H]
theorem H_half : H 2⁻¹ = 1 := by
  have hp : 0 < log 2 := Real.log_pos (by norm_num)
  simp [H, hp.ne']

theorem H_le (t : ℝ) : H t ≤ 1 := by
  exact (div_le_one (Real.log_pos (by norm_num : (1:ℝ)<2))).mpr Real.binEntropy_le_log_two

def high (w : Word k) : Bits k := fun i => decide (w i ≠ 0)
def low (w : Word k) : Bits k := fun i => decide (w i = 2)
def point (b c : Bits k) : ℝ := if b = c then 1 else 0

theorem point_eval (c : Bits k) (u : Bits k → ℝ) :
    (∑ b, point b c * u b) = u c := by simp [point]

/-- All half-marginals use a common fair coin. -/
def shared (k : ℕ) : Protocol k where
  law w b := (point b (high w) + point b (low w))/2
  pos w b := by unfold point; split_ifs <;> norm_num
  total w := by rw [← Finset.sum_div, Finset.sum_add_distrib]; norm_num [point]
  marginal w i := by
    have aux (c : Bits k) := point_eval c (fun b => out b i)
    simp only [div_mul_eq_mul_div,add_mul,← Finset.sum_div,Finset.sum_add_distrib,aux]
    unfold out high low prob
    generalize w i = x
    fin_cases x <;> norm_num

def wide (w : Word k) : Prop := ∀ i, w i ≠ 0
def pure (w : Word k) : Prop := ∀ i, w i = 2
instance (w : Word k) : Decidable (wide w) := by unfold wide; infer_instance
instance (w : Word k) : Decidable (pure w) := by unfold pure; infer_instance

theorem pure_wide {w : Word k} (h : pure w) : wide w := by
  intro i; rw [h i]; decide

def reward (w : Word k) : ℝ := (if wide w then 1 else 0) - (if pure w then 1 else 0)

theorem shared_value (w : Word k) : (shared k).value w = reward w := by
  have he : allZeros k = high w ↔ wide w := by simp [funext_iff,allZeros,high,wide]
  have hl : allZeros k = low w ↔ pure w := by simp [funext_iff,allZeros,low,pure]
  change H ((point (allZeros k) (high w) + point (allZeros k) (low w))/2) = _
  unfold point reward
  rw [if_congr he rfl rfl,if_congr hl rfl rfl]
  by_cases hp : pure w
  · rw [ite_eq_left hp,ite_eq_left (pure_wide hp)]
    norm_num [H]
  · rw [ite_eq_right hp]
    by_cases hw : wide w
    · simpa [hw,one_div] using H_half
    · simp [hw,H_zero]

theorem any_value (protocol : Protocol k) (w : Word k) : protocol.value w ≤ reward w := by
  by_cases hw : wide w
  · rw [reward,ite_eq_left hw]
    by_cases hp : pure w
    · rw [ite_eq_left hp]
      have h0 (b : Bits k) (hb : b ≠ allZeros k) : protocol.law w b = 0 := by
        obtain ⟨i,hi⟩ : ∃ i, b i = false := by
          by_contra! h
          apply hb
          funext i
          simpa [allZeros] using h i
        have he : (∑ c, (protocol.law w c - protocol.law w c * out c i)) = 0 := by
          rw [Finset.sum_sub_distrib,protocol.total,protocol.marginal,hp i]; norm_num [prob]
        have hn (c : Bits k) : 0 ≤ protocol.law w c - protocol.law w c * out c i := by
          unfold out
          split <;> simp [protocol.pos]
        have hu := Finset.single_le_sum (fun c _ => hn c) (Finset.mem_univ b)
        rw [he] at hu
        exact le_antisymm (by simpa [out,hi] using hu) (protocol.pos w b)
      have hz := protocol.total w
      rw [Finset.sum_eq_single (allZeros k) (fun b _ hb => h0 b hb)
        (fun hn => (hn (Finset.mem_univ _)).elim)] at hz
      simp [Protocol.value,hz,H_one]
    · rw [ite_eq_right hp,sub_zero]
      exact H_le _
  · have hn : ¬pure w := fun h => hw (pure_wide h)
    rw [reward,ite_eq_right hw,ite_eq_right hn]
    unfold wide at hw
    push Not at hw
    obtain ⟨i,hi⟩ := hw
    have hn (b : Bits k) (_ : b ∈ Finset.univ) : 0 ≤ protocol.law w b*out b i :=
      mul_nonneg (protocol.pos w b) (by unfold out; split <;> norm_num)
    have hu := Finset.single_le_sum hn (Finset.mem_univ (allZeros k))
    rw [protocol.marginal,hi] at hu
    have hz : protocol.law w (allZeros k) = 0 := le_antisymm
      (by simpa [out,allZeros,prob] using hu) (protocol.pos _ _)
    simp [Protocol.value,hz,H_zero]

/-- The two events in the difference are all symbols allowed and all symbols 2. -/
theorem filtered (z : Pt) (k : ℕ) (P : Letter → Prop) [DecidablePred P] :
    (∑ w : Word k, weight z w * (if ∀ i, P (w i) then (1:ℝ) else 0)) =
    (∑ x : Letter, if P x then mass z x else 0)^k := by
  rw [Fintype.sum_pow]
  refine Finset.sum_congr rfl fun w _ => ?_
  by_cases h : ∀ i, P (w i)
  · rw [ite_eq_left h,mul_one]
    exact Finset.prod_congr rfl fun i _ => (ite_eq_left (h i)).symm
  · rw [ite_eq_right h,mul_zero]
    push Not at h
    obtain ⟨i,hi⟩ := h
    exact (Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right hi)).symm

theorem shared_obs (k : ℕ) : (shared k).obs = gain k := by
  ext z
  change (∑ w : Word k, weight z w * (shared k).value w) = (X z+Y z)^k-Y z^k
  simp only [shared_value,reward,wide,pure,mul_sub,Finset.sum_sub_distrib]
  rw [filtered z k (fun x => x ≠ 0),filtered z k (fun x => x = 2)]
  norm_num [Fin.sum_univ_succ,mass]

theorem optimal (μ : Law) (protocol : Protocol k) : μ.ev protocol.obs ≤ μ.ev (gain k) := by
  rw [← shared_obs]
  apply μ.compare
  intro z
  apply Finset.sum_le_sum
  intro w _
  exact mul_le_mul_of_nonneg_left ((any_value protocol w).trans_eq (shared_value w).symm)
    (weight_pos z w)

/-- A saddle point of the conditional entropy game. The lower and upper
bounds use the same latent two-point law and the same protocol. -/
theorem entropy_value {p q r : ℝ} (h : Params p q r) (n : ℕ) :
    ∃ v ∈ Set.Icc (lowVar p q r) (topVar p r),
    ∃ μ : Law, TwoAtom μ ∧ μ.ev X = p ∧ μ.ev Y = q ∧ HGR μ p q r ∧
      μ.ev (shared (n+2)).obs = p*secant (n+2) (ax p v) (byCell p q r v) ∧
      (∀ protocol : Protocol (n+2), μ.ev protocol.obs ≤ μ.ev (shared (n+2)).obs) ∧
      (∀ ν : Law, ν.ev X = p → ν.ev Y = q → HGR ν p q r →
        μ.ev (shared (n+2)).obs ≤ ν.ev (shared (n+2)).obs) ∧
      (∀ w ∈ Set.Icc (lowVar p q r) (topVar p r),
        μ.ev (shared (n+2)).obs ≤ p*secant (n+2) (ax p w) (byCell p q r w)) := by
  obtain ⟨v,hv,μ,hb,hx,hy,hg,hval,hm,hl⟩ := full_domain h n
  rw [shared_obs]
  exact ⟨v,hv,μ,hb,hx,hy,hg,hval,fun protocol => optimal μ protocol,hl,hm⟩



end CellGame.Bit
end
end

-- Weighted.lean
section


/-! # Mixed arities with one shared outer law -/
noncomputable section
namespace CellGame
open Bit

variable {ι : Type*} [Fintype ι]
variable (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i)

def Kernel.weighted (K : ι → Kernel) (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i) : Kernel where
  g x := ∑ i, w i*(K i).g x
  d x := ∑ i, w i*(K i).d x
  e x := ∑ i, w i*(K i).e x
  R x y := ∑ i, w i*(K i).R x y
  dg x := HasDerivAt.fun_sum fun i _ => ((K i).dg x).const_mul (w i)
  dd x := HasDerivAt.fun_sum fun i _ => ((K i).dd x).const_mul (w i)
  dtan x y hx hy := by
    rw [Finset.sum_mul,← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro i _
    simpa only [mul_add,mul_assoc] using
      mul_le_mul_of_nonneg_left ((K i).dtan x y hx hy) (hw i)
  rem x y := by
    simp only [Finset.sum_mul,← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    simpa only [mul_sub,mul_assoc] using congrArg (fun z => w i*z) ((K i).rem x y)
  pos x y hx hy := Finset.sum_nonneg fun i _ => mul_nonneg (hw i) ((K i).pos x y hx hy)
  mono x x' y hx he hy := Finset.sum_le_sum fun i _ =>
    mul_le_mul_of_nonneg_left ((K i).mono x x' y hx he hy) (hw i)

variable (n : ι → ℕ)

def totalScore (μ : Law) (π : ∀ i, Protocol (n i+2)) :=
  ∑ i, w i * μ.ev (π i).obs

def weightedSecant (a b : ℝ) := ∑ i, w i*secant (n i+2) a b

theorem weighted_score (μ : Law) :
    μ.ev (Kernel.weighted (fun i => Kernel.power (n i)) w hw).payoff =
      totalScore w n μ (fun i => shared (n i+2)) := by
  have he : (Kernel.weighted (fun i => Kernel.power (n i)) w hw).payoff =
      ∑ i, w i • gain (n i+2) := by
    ext z
    simp only [Kernel.weighted,Kernel.payoff,Kernel.power,earn,gain,
      ContinuousMap.coe_mk, ContinuousMap.sum_apply, ContinuousMap.smul_apply,
      ContinuousMap.sub_apply,ContinuousMap.pow_apply,ContinuousMap.add_apply,
      smul_eq_mul,mul_sub,Finset.sum_sub_distrib]
  simp only [he,map_sum,map_smul,smul_eq_mul,totalScore,shared_obs]

theorem weighted_cost (p q r v : ℝ) :
    (Kernel.weighted (fun i => Kernel.power (n i)) w hw).cost p q r v =
      p * weightedSecant w n (ax p v) (byCell p q r v) := by
  simp only [Kernel.cost,Kernel.F,Kernel.weighted,Kernel.power,weightedSecant,secant]
  rw [← Finset.sum_sub_distrib,Finset.sum_div]
  exact congrArg (fun t => p*t) (Finset.sum_congr rfl fun _ _ => by ring)

theorem weighted_value {p q r : ℝ} (h : Params p q r) (hw : ∀ i, 0 ≤ w i) :
    ∃ v ∈ Set.Icc (lowVar p q r) (topVar p r),
    ∃ μ : Law, TwoAtom μ ∧ Admissible μ p q r ∧ HGR μ p q r ∧
      totalScore w n μ (fun i => shared (n i+2)) =
        p*weightedSecant w n (ax p v) (byCell p q r v) ∧
      (∀ π, totalScore w n μ π ≤ totalScore w n μ (fun i => shared (n i+2))) ∧
      (∀ ν : Law, Admissible ν p q r →
        totalScore w n μ (fun i => shared (n i+2)) ≤
          totalScore w n ν (fun i => shared (n i+2))) ∧
      (∀ t ∈ Set.Icc (lowVar p q r) (topVar p r),
        totalScore w n μ (fun i => shared (n i+2)) ≤
          p*weightedSecant w n (ax p t) (byCell p q r t)) := by
  obtain ⟨v,hv,μ,hb,ha,hg,he,hm,hl⟩ :=
    (Kernel.weighted (fun i => Kernel.power (n i)) w hw).minimum h
  simp only [weighted_cost,weighted_score] at he hl hm
  refine ⟨v,hv,μ,hb,ha,hg,he,?_,?_,?_⟩
  · intro π
    apply Finset.sum_le_sum
    intro i _
    rw [shared_obs]
    exact mul_le_mul_of_nonneg_left (optimal μ (π i)) (hw i)
  · intro ν hn
    rw [he]
    exact hl ν hn
  · intro t ht
    rw [he]
    exact hm t ht


end CellGame
end
end

-- Crossing.lean
section

/-!
# A dual certificate at the zero second-mass endpoint

An exposed line for the covariance disk gives exact values without any
assumption that the marginal is in the original reduced domain.
-/
noncomputable section
namespace CellGame
set_option maxHeartbeats 1400000

variable {p q r t v w : ℝ}

structure Crossing (p q r t : ℝ) : Prop extends Params p q r where
  lo : alpha p q < t
  hi : t ≤ limitSlope p q
  equation : p*(1-p)*t^2+q*(1-q) = (r*(1-p-q)+2*p*q)*t

def vertex (p q t : ℝ) := p*q/t
def upperCell (p q t : ℝ) := p+q/t
def tangentN (p q t : ℝ) := t^2-alpha p q*limitSlope p q
def tangentD (p q t : ℝ) := 2*(t-alpha p q)

namespace Crossing

variable (h : Crossing p q r t)
include h

theorem tpos : 0 < t := h.toParams.alpha_pos.trans h.lo
theorem vpos : 0 < vertex p q t := div_pos (mul_pos h.hp h.hq) h.tpos
theorem apos : 0 < upperCell p q t := add_pos h.hp (div_pos h.hq h.tpos)
theorem dpos : 0 < tangentD p q t := mul_pos (by norm_num) (sub_pos.mpr h.lo)
theorem tv : t*vertex p q t = p*q := mul_div_cancel₀ _ h.tpos.ne'
omit h in
theorem av : p*upperCell p q t = p^2+vertex p q t := by
  unfold vertex upperCell
  ring

theorem tight : vertex p q t*(t-alpha p q)^2 = gamma p q*(topVar p r-vertex p q t) := by
  have hp := h.hp
  have ht := h.tpos
  have hp1 := sub_pos.mpr h.toParams.p1
  have he : vertex p q t*(t-alpha p q)^2 - gamma p q*(topVar p r-vertex p q t) =
      q*(p*(1-p)*t^2+q*(1-q)-(r*(1-p-q)+2*p*q)*t)/(t*(1-p)) := by
    rw [h.toParams.beta_identity]
    unfold vertex alpha topVar
    field_simp
    ring
  rw [h.equation,sub_self,mul_zero,zero_div] at he
  exact sub_eq_zero.mp he

theorem cap_slope (w : ℝ) (hw : 0 ≤ w) (hu : w ≤ topVar p r) :
    tangentD p q t*(dropAt p q r w-p*q) ≤ tangentN p q t*(w-vertex p q t) := by
  have hx : 0 ≤ t-alpha p q := (sub_nonneg.mpr h.lo.le)
  have hg := h.toParams.gamma_pos.le
  have hs : 2*(t-alpha p q)*Real.sqrt (gamma p q*w*(topVar p r-w)) ≤
      (t-alpha p q)^2*w+gamma p q*(topVar p r-w) := by
    apply le_of_sq_le_sq _ (add_nonneg (mul_nonneg (sq_nonneg _) hw)
      (mul_nonneg hg (sub_nonneg.mpr hu)))
    rw [mul_pow,Real.sq_sqrt (mul_nonneg (mul_nonneg hg hw) (sub_nonneg.mpr hu))]
    nlinarith only [sq_nonneg ((t-alpha p q)^2*w-gamma p q*(topVar p r-w))]
  have he := h.tight
  unfold gamma at he hs
  rw [← h.tv]
  unfold tangentD tangentN dropAt gamma
  linarith only [he,hs]

/-- All admissible laws lie on one side of this line. -/
theorem exposed {μ : Law} (hm : Admissible μ p q r) :
    tangentN p q t*(vertex p q t-μ.vx p) ≤ tangentD p q t*μ.ev (X*Y) := by
  have hc := cov_envelope h.toParams hm
  have hb := variance_bounds hm
  unfold Law.cov at hc
  linarith only [h.cap_slope _ hb.1 hb.2.1,mul_le_mul_of_nonneg_left hc h.dpos.le]

theorem feasible :
    ∃ μ : Law, TwoAtom μ ∧ Admissible μ p q r ∧
    ∀ K : Kernel, μ.ev K.payoff = p*K.F (upperCell p q t) 0 := by
  have hq := (div_lt_iff₀ (sub_pos.mpr h.toParams.p1)).mp h.lo
  have hh := (le_div_iff₀ h.hp).mp h.hi
  have hv : vertex p q t ≤ p*(1-p) := by
    apply (div_le_iff₀ h.tpos).mpr
    linarith only [mul_le_mul_of_nonneg_left hq.le h.hp.le]
  have he : p*0 = p*q-t*vertex p q t := by rw [h.tv,sub_self,mul_zero]
  obtain ⟨μ,hb,hm,_,_,_,_,_,hc⟩ := line_law h.toParams h.vpos.le hv hq.le hh
    (av (p:=p) (q:=q) (t:=t)) he le_rfl (tight_budget h.toParams h.vpos.le h.tight)
  exact ⟨μ,hb,hm,fun K => hc K.g K.continuous_g⟩

theorem bound (K : Kernel)
    (hs : tangentD p q t*K.A (upperCell p q t) 0 ≤ tangentN p q t*K.B (upperCell p q t) 0)
    {μ : Law} (hm : Admissible μ p q r) :
    p*K.F (upperCell p q t) 0 ≤ μ.ev K.payoff := by
  let a := upperCell p q t
  have ha : 0 < a := h.apos
  obtain ⟨hA,_,hB⟩ := K.slopes ha le_rfl
  have ht := K.tilted ha (le_refl 0) hm.mx
  have hh : μ.ev (X^2)-p*a = μ.vx p-vertex p q t := by
    rw [show p*a = _ from av (p:=p) (q:=q) (t:=t)]
    unfold Law.vx
    ring
  rw [hh,mul_zero,sub_zero] at ht
  have he : K.A a 0*(vertex p q t-μ.vx p) ≤ K.B a 0*μ.ev (X*Y) := by
    rcases le_total (vertex p q t) (μ.vx p) with hv|hv
    · have hp := μ.pos (f:=X*Y) (fun z => mul_nonneg (X_nonneg z) (Y_nonneg z))
      exact (mul_nonpos_of_nonneg_of_nonpos hA (sub_nonpos.mpr hv)).trans (mul_nonneg hB hp)
    · apply le_of_mul_le_mul_left _ h.dpos
      change tangentD p q t * K.A a 0 ≤ tangentN p q t*K.B a 0 at hs
      linarith only [mul_le_mul_of_nonneg_right hs (sub_nonneg.mpr hv),
        mul_le_mul_of_nonneg_left (h.exposed hm) hB]
  change p*K.F a 0 ≤ _
  linarith only [he,ht]

/-- Sufficient slope condition for one common optimizer of every kernel. -/
theorem uniform (hs : tangentD p q t ≤ tangentN p q t) :
    ∃ μ : Law, TwoAtom μ ∧ Admissible μ p q r ∧
      ∀ K : Kernel, μ.ev K.payoff = p*K.F (upperCell p q t) 0 ∧
        ∀ ν : Law, Admissible ν p q r → μ.ev K.payoff ≤ ν.ev K.payoff := by
  obtain ⟨μ,hb,hm,hf⟩ := h.feasible
  refine ⟨μ,hb,hm,fun K => ⟨hf K,fun ν hn => ?_⟩⟩
  rw [hf]
  have hslope := K.slopes h.apos le_rfl
  exact h.bound K (mul_le_mul hs hslope.2.1 hslope.1 (h.dpos.le.trans hs)) hn

end Crossing

theorem power_at_zero {x : ℝ} (hx : 0 < x) (n : ℕ) :
    (Kernel.power n).F x 0 = x^(n+1) ∧
    (Kernel.power n).A x 0 = ((n:ℝ)+1)*x^n ∧
    (Kernel.power n).B x 0 = ((n:ℝ)+2)*x^n := by
  have hf : (Kernel.power n).F x 0 = x^(n+1) := by
    change ((x+0)^(n+2)-(0:ℝ)^(n+2))/x = _
    rw [add_zero,zero_pow (by omega : n+2≠0),sub_zero,pow_succ,mul_div_cancel_right₀ _ hx.ne']
  refine ⟨hf,?_ ,?_⟩
  · rw [Kernel.A,hf]
    change (((n:ℝ)+2)*(x+0)^(n+1)-x^(n+1))/x = _
    rw [add_zero,pow_succ,div_eq_iff hx.ne']
    ring
  · change (((n:ℝ)+2)*(x+0)^(n+1)-((n:ℝ)+2)*(0:ℝ)^(n+1))/x = _
    rw [add_zero,zero_pow (by omega : n+1≠0),mul_zero,sub_zero,pow_succ,div_eq_iff hx.ne']
    ring

theorem Crossing.closed_form (h : Crossing p q r t) (n : ℕ)
    (hs : tangentD p q t*((n:ℝ)+1) ≤ tangentN p q t*((n:ℝ)+2)) :
    ∃ μ : Law, TwoAtom μ ∧ Admissible μ p q r ∧
      μ.ev (gain (n+2)) = p*(p+q/t)^(n+1) ∧
      ∀ ν : Law, Admissible ν p q r → μ.ev (gain (n+2)) ≤ ν.ev (gain (n+2)) := by
  obtain ⟨hf,ha,hb⟩ := power_at_zero h.apos n
  obtain ⟨μ,h2,hm,he⟩ := h.feasible
  have eq (ν : Law) : ν.ev (gain (n+2)) = ν.ev (Kernel.power n).payoff := rfl
  refine ⟨μ,h2,hm,?_,?_⟩
  · rw [eq,he,hf]; rfl
  · intro ν hn
    rw [eq μ,eq ν,he]
    refine h.bound _ ?_ hn
    rw [ha,hb,← mul_assoc,← mul_assoc]
    exact mul_le_mul_of_nonneg_right hs (pow_nonneg h.apos.le _)



end CellGame
end
end

-- ScaledRoot.lean
section



/-! # The large root in the natural scale

Write u = p*t with t the slope of a line through the means.
The crossing equation then has a nonsingular leading coefficient as
p tends to zero. This also gives a uniform fixed-cap formula.
-/
noncomputable section
namespace CellGame
open Real Filter Topology Bit
set_option maxHeartbeats 1350000

def axis (p q r : ℝ) := r*(1-p-q)+2*p*q
def discr (p q r : ℝ) := axis p q r ^ 2 - 4*p*(1-p)*q*(1-q)
def wideRoot (p q r : ℝ) :=
  (axis p q r + Real.sqrt (discr p q r))/(2*(1-p))

def margin (p q u : ℝ) :=
  (1-p)*u^2-p*q*(1-q) - 2*p*((1-p)*u-p*q)

variable {p q r u : ℝ}
structure LargeRoot (p q r : ℝ) : Prop extends Params p q r where
  pos : 0 < r
  real_root : 0 ≤ discr p q r

namespace LargeRoot
variable (h : LargeRoot p q r)
include h

theorem root_identity :
    2*(1-p)*wideRoot p q r = axis p q r + Real.sqrt (discr p q r) := by
  have hp1 := sub_pos.mpr h.toParams.p1
  unfold wideRoot
  exact mul_div_cancel₀ _ (by positivity)

theorem left : p*alpha p q < wideRoot p q r := by
  have hp1 := sub_pos.mpr h.toParams.p1
  apply lt_of_mul_lt_mul_left _ (show 0 ≤ 2*(1-p) by positivity)
  rw [h.root_identity]
  have he : 2*(1-p)*(p*alpha p q) = 2*p*q := by unfold alpha; field_simp
  rw [he,axis]
  linarith only [mul_pos h.pos (show 0 < 1-p-q by linarith only [h.hs]),Real.sqrt_nonneg (discr p q r)]

theorem root_pos : 0 < wideRoot p q r :=
  (mul_pos h.hp h.toParams.alpha_pos).trans h.left

theorem right : wideRoot p q r ≤ 1-q := by
  have hp := h.hp
  have hp1 := sub_pos.mpr h.toParams.p1
  have hq1 := sub_pos.mpr h.toParams.q1
  have hs : 0 < 1-p-q := by linarith only [h.hs]
  have hv : axis p q r ≤ (1-p)*(1-q)+p*q := by
    unfold axis
    linarith only [mul_le_mul_of_nonneg_right h.hr1 hs.le]
  have hn : 0 ≤ 2*(1-p)*(1-q) - axis p q r := by linarith only [hv,hs]
  have he : Real.sqrt (discr p q r) ≤ 2*(1-p)*(1-q) - axis p q r := by
    apply le_of_sq_le_sq _ hn
    rw [Real.sq_sqrt h.real_root,discr]
    linarith only [mul_le_mul_of_nonneg_left hv (mul_pos hp1 hq1).le]
  apply le_of_mul_le_mul_left _ (show 0 < 2*(1-p) by positivity)
  rw [h.root_identity]
  linarith only [he]

theorem root_equation :
    (1-p)*wideRoot p q r^2 + p*q*(1-q) = axis p q r * wideRoot p q r := by
  have hs : (2*(1-p)*wideRoot p q r-axis p q r)^2 = discr p q r := by
    rw [h.root_identity,add_sub_cancel_left,Real.sq_sqrt h.real_root]
  rw [discr] at hs
  have hp1 := sub_pos.mpr h.toParams.p1
  apply mul_left_cancel₀ (show 4*(1-p) ≠ 0 by positivity)
  linear_combination hs

theorem crossing : Crossing p q r (wideRoot p q r/p) := by
  have hp := h.hp
  refine ⟨h.toParams,?_,?_,?_⟩
  · rw [lt_div_iff₀ hp,mul_comm]
    exact h.left
  · exact div_le_div_of_nonneg_right h.right hp.le
  · have he := h.root_equation
    change p*(1-p)*(wideRoot p q r/p)^2+q*(1-q) = axis p q r*(wideRoot p q r/p)
    field_simp
    linarith only [he]

theorem all_slopes (hm : 0 ≤ margin p q (wideRoot p q r)) :
    tangentD p q (wideRoot p q r/p) ≤ tangentN p q (wideRoot p q r/p) := by
  have hp := h.hp
  have hp1 := sub_pos.mpr h.toParams.p1
  have he : (tangentN p q (wideRoot p q r/p)-tangentD p q (wideRoot p q r/p)) *
      (p^2*(1-p)) = margin p q (wideRoot p q r) := by
    unfold margin tangentN tangentD alpha limitSlope
    field_simp
  rw [← he] at hm
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_left hm (by positivity))

theorem universal (hm : 0 ≤ margin p q (wideRoot p q r)) :
    ∃ μ : Law, TwoAtom μ ∧ Admissible μ p q r ∧ HGR μ p q r ∧
    ∀ n : ℕ, μ.ev (shared (n+2)).obs =
        p^(n+2)*(1+q/wideRoot p q r)^(n+1) ∧
      (∀ P : Protocol (n+2), μ.ev P.obs ≤ μ.ev (shared (n+2)).obs) ∧
      (∀ ν : Law, Admissible ν p q r → μ.ev (shared (n+2)).obs ≤ ν.ev (shared (n+2)).obs) := by
  obtain ⟨μ,h2,had,hk⟩ := h.crossing.uniform (h.all_slopes hm)
  have hu := h.root_pos
  have hp := h.hp
  have he : upperCell p q (wideRoot p q r/p) = p*(1+q/wideRoot p q r) := by
    unfold upperCell
    field_simp
  refine ⟨μ,h2,had,(hgr_iff h.toParams had.mx had.my).mpr had,fun n => ?_⟩
  rw [shared_obs]
  have hv := hk (Kernel.power n)
  refine ⟨?_,fun P => optimal μ P,hv.2⟩
  change μ.ev (Kernel.power n).payoff = _
  rw [hv.1,(power_at_zero h.crossing.apos n).1,he,mul_pow,pow_succ p (n+1)]
  ring

end LargeRoot

namespace FixedCap
variable {m : ℝ}

theorem discriminant_limit (m r : ℝ) :
    Tendsto (fun p => discr p (m-p/2) r) (𝓝[>] 0) (𝓝 ((r*(1-m))^2)) := by
  have hc : Continuous (fun p => discr p (m-p/2) r) := by unfold discr axis;fun_prop
  simpa [discr,axis] using
    (hc.continuousWithinAt (x := 0) (s := Set.Ioi (0:ℝ))).tendsto

theorem root_limit (hm : m < 1) (hr : 0 < r) :
    Tendsto (fun p => wideRoot p (m-p/2) r) (𝓝[>] 0) (𝓝 (r*(1-m))) := by
  have hc : ContinuousAt (fun p => wideRoot p (m-p/2) r) 0 := by
    unfold wideRoot discr axis
    fun_prop (disch:=norm_num)
  have he : wideRoot 0 (m-0/2) r = r*(1-m) := by
    have hp := mul_pos hr (sub_pos.mpr hm)
    simp only [wideRoot,discr,axis,zero_div,sub_zero,mul_zero,zero_mul,add_zero,Real.sqrt_sq hp.le]
    ring
  exact he ▸ hc.continuousWithinAt.tendsto

theorem eventually_large (hm : m ∈ Set.Ioo (0:ℝ) 1) (hr : r ∈ Set.Ioc (0:ℝ) 1) :
    ∀ᶠ p in 𝓝[>] 0, LargeRoot p (m-p/2) r ∧
        0 ≤ margin p (m-p/2) (wideRoot p (m-p/2) r) := by
  have hh : 0 < r*(1-m) := mul_pos hr.1 (sub_pos.mpr hm.2)
  have h2 : 0 < (r*(1-m))^2 := pow_pos hh 2
  have hp : Tendsto (fun p : ℝ => p) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  have hq : Tendsto (fun p : ℝ => m-p/2) (𝓝[>] 0) (𝓝 m) := by
    simpa using (tendsto_const_nhds (x:=m)).sub (hp.div_const 2)
  have hu := root_limit hm.2 hr.1
  have hsum := hp.add hq
  rw [zero_add] at hsum
  have mar : Tendsto (fun p => margin p (m-p/2) (wideRoot p (m-p/2) r))
      (𝓝[>] 0) (𝓝 ((r*(1-m))^2)) := by
    have hc : Continuous (fun w : ℝ × ℝ × ℝ => margin w.1 w.2.1 w.2.2) :=
      by unfold margin;fun_prop
    simpa [margin,Function.comp_def] using
      hc.continuousAt.tendsto.comp (hp.prodMk_nhds (hq.prodMk_nhds hu))
  filter_upwards [self_mem_nhdsWithin,hq.eventually (lt_mem_nhds hm.1),
    hsum.eventually (gt_mem_nhds hm.2),(discriminant_limit m r).eventually (lt_mem_nhds h2),
    mar.eventually (lt_mem_nhds h2)] with p h0 h1 hs hd he
  exact ⟨⟨⟨h0,h1,hs,hr.1.le,hr.2⟩,hr.1,hd.le⟩,he.le⟩

end FixedCap
end CellGame
end
end

-- OneHalf.lean
section



/-! # A lower bound valid for every protocol

When exactly one symbol is the fair symbol, with all others deterministically
zero bits, the entropy is forced even for a protocol that minimizes entropy.
-/
noncomputable section
namespace CellGame.Bit
open Real
set_option maxHeartbeats 950000

variable {k : ℕ}
def single (i : Fin k) : Word k := fun j => if j=i then 1 else 2

theorem single_inj : Function.Injective (single (k:=k)) := by
  intro i j h
  by_contra hne
  have he := congrFun h i
  norm_num [single,hne] at he

theorem positive_value (P : Protocol k) (w : Word k) : 0 ≤ P.value w := by
  have h1 := Finset.single_le_sum (f := P.law w)
    (fun b _ => P.pos w b) (Finset.mem_univ (allZeros k))
  rw [P.total] at h1
  exact div_nonneg (Real.binEntropy_nonneg (P.pos w _) h1) (Real.log_pos (by norm_num : (1:ℝ) < 2)).le

theorem zero_out (P : Protocol k) {w : Word k} {i : Fin k} (hi : w i = 2)
    {b : Bits k} (hb : b i = false) : P.law w b = 0 := by
  have he : (∑ c, (P.law w c - P.law w c*out c i)) = 0 := by
    rw [Finset.sum_sub_distrib,P.total,P.marginal,hi]
    norm_num [prob]
  have hn (c : Bits k) : 0 ≤ P.law w c-P.law w c*out c i := by
    unfold out
    split <;> simp [P.pos]
  have hu := Finset.single_le_sum (fun c _ => hn c) (Finset.mem_univ b)
  rw [he] at hu
  exact le_antisymm (by simpa [out,hb] using hu) (P.pos w b)

theorem forced (P : Protocol k) (i : Fin k) : P.value (single i) = 1 := by
  have h0 (b : Bits k) (hb : b ≠ allZeros k) : P.law (single i) b*out b i = 0 := by
    by_cases hx : b i = false
    · simp [out,hx]
    obtain ⟨j,hj⟩ : ∃ j, b j = false := by
      by_contra! h
      exact hb (funext fun j => by simpa [allZeros] using h j)
    have hne : j ≠ i := by rintro rfl; exact hx hj
    rw [zero_out P (show single i j = 2 from ite_eq_right hne) hj,zero_mul]
  have he := P.marginal (single i) i
  rw [Finset.sum_eq_single (allZeros k) (fun b _ hb => h0 b hb)
    (fun h => (h (Finset.mem_univ _)).elim)] at he
  have hh : P.law (single i) (allZeros k) = 2⁻¹ := by
    simpa [out,allZeros,single,prob] using he
  rw [Protocol.value,hh,H_half]

theorem single_weight (z : Pt) (i : Fin k) :
    weight z (single i) = X z * (Y z)^(k-1) := by
  have h : (∏ j ∈ Finset.univ.erase i, mass z (single i j)) =
      ∏ _j ∈ Finset.univ.erase i, Y z := by
    apply Finset.prod_congr rfl
    intro j hj
    have hne := (Finset.mem_erase.mp hj).1
    norm_num [single,hne,mass]
  unfold weight
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i),h,Finset.prod_const,
    Finset.card_erase_of_mem (Finset.mem_univ _),Finset.card_univ,Fintype.card_fin]
  norm_num [mass,single]

theorem singleton_count (z : Pt) (P : Protocol k) :
    (k:ℝ)*(X z*(Y z)^(k-1)) ≤ P.obs z := by
  let f := fun w => weight z w * P.value w
  have hs : (∑ w ∈ Finset.univ.image (single (k:=k)), f w) ≤ ∑ w, f w :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun w _ _ =>
      mul_nonneg (weight_pos z w) (positive_value P w))
  rw [Finset.sum_image single_inj.injOn] at hs
  change _ ≤ ∑ w, f w
  simpa [f,single_weight,forced] using hs

theorem guaranteed {p q r : ℝ} (h : Params p q r) {μ : Law} (hm : Admissible μ p q r)
    {n : ℕ} (P : Protocol (n+2)) :
    ((n:ℝ)+2)*p*(lowerCell p q r)^(n+1) ≤ μ.ev P.obs := by
  have hl : p*(lowerCell p q r)^(n+1) ≤ μ.ev (moment (n+1)) :=
    moment_tilt hm.mx (mul_nonneg h.hq.le (le_max_left _ _)) (projection h hm) n
  have he : μ.ev (((n:ℝ)+2) • moment (n+1)) ≤ μ.ev P.obs := by
    apply μ.compare
    intro z
    change ((n:ℝ)+2)*(X z*Y z^(n+1)) ≤ _
    simpa using singleton_count z P
  rw [map_smul,smul_eq_mul] at he
  rw [mul_assoc]
  exact (mul_le_mul_of_nonneg_left hl (by positivity)).trans he


end CellGame.Bit
end
end

-- Transition.lean
section

/-!
# An explicit uniform error bar

A single pair of latent distributions works for all protocols and all
arities at once. The upper bound keeps the damping factor from the other
coordinates. It can also be weakened to the purely quadratic bound.
-/
noncomputable section
namespace CellGame
open Bit
set_option maxHeartbeats 1050000

def pairs (n : ℕ) : ℝ := ((n:ℝ)+2)*((n:ℝ)+1)/2

theorem pairs_pos (n : ℕ) : 0 < pairs n := by unfold pairs; positivity

theorem rr_second (n : ℕ) {x y z : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (he : y ≤ z) :
    rr n x y ≤ rr n x z := by
  induction n with
  | zero => simp [rr]
  | succ n ih =>
    rw [rr,rr]
    exact add_le_add (mul_le_mul_of_nonneg_left ih hx)
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hy he _) (by positivity))

theorem rr_diagonal (n : ℕ) (x : ℝ) :
    rr (n+1) x x = pairs n*x^n := by
  induction n with
  | zero => norm_num [rr,pairs]
  | succ n ih =>
    rw [rr,ih]
    unfold pairs
    push_cast
    rw [pow_succ]
    ring

theorem secant_error (n : ℕ) {a b : ℝ} (ha : 0 < a) (hb : 0 ≤ b) :
    secant (n+2) a b ≤ ((n:ℝ)+2)*b^(n+1) + pairs n*a*(a+b)^n := by
  have hr := rr_second (n+1) (add_nonneg ha.le hb) hb (le_add_of_nonneg_left ha.le)
  rw [rr_diagonal] at hr
  have hid := rr_identity (n+1) (a+b) b
  rw [add_sub_cancel_right] at hid
  push_cast at hid
  rw [secant,div_le_iff₀ ha]
  linarith only [hid,mul_le_mul_of_nonneg_right hr (sq_nonneg a)]

variable {p q r : ℝ}

theorem transition (h : Params p q r) :
    (∀ (μ : Law), Admissible μ p q r → ∀ (n : ℕ) (P : Protocol (n+2)),
      ((n:ℝ)+2)*lowerCell p q r^(n+1) ≤ μ.ev P.obs/p) ∧
    ∃ ν : Law, TwoAtom ν ∧ Admissible ν p q r ∧
      ∀ (n : ℕ) (P : Protocol (n+2)),
      ν.ev P.obs/p ≤ ((n:ℝ)+2)*lowerCell p q r^(n+1) +
        pairs n * burst p q * (min 1 (q+burst p q))^n := by
  constructor
  · intro μ hm n P
    rw [le_div_iff₀ h.hp]
    linarith only [guaranteed h hm P]
  · obtain ⟨a,ha,hab,h1,ν,h2,had,_,he⟩ := moment_witness h
    refine ⟨ν,h2,had,fun n P => ?_⟩
    have hb : 0 ≤ lowerCell p q r := mul_nonneg h.hq.le (le_max_left _ _)
    have hq : lowerCell p q r ≤ q := by
      unfold lowerCell
      apply mul_le_of_le_one_right h.hq.le
      exact max_le zero_le_one (sub_le_self _ (div_nonneg h.hr (geometry h).2.2.2.2.2.1.le))
    have hd : a + lowerCell p q r ≤ min 1 (q+burst p q) :=
      le_min h1 (by linarith only [hab,hq])
    calc
      ν.ev P.obs/p ≤ ν.ev (gain (n+2))/p :=
        div_le_div_of_nonneg_right (optimal ν P) h.hp.le
      _ = secant (n+2) a (lowerCell p q r) := by
        rw [he,mul_div_cancel_left₀ _ h.hp.ne']
      _ ≤ _ := (secant_error n ha hb).trans (add_le_add le_rfl
        (mul_le_mul (mul_le_mul_of_nonneg_left hab (pairs_pos _).le)
          (pow_le_pow_left₀ (add_nonneg ha.le hb) hd n)
          (pow_nonneg (add_nonneg ha.le hb) n)
          (mul_nonneg (pairs_pos _).le (ha.le.trans hab))))


end CellGame
end
end

-- Maximin.lean
section



/-! # The game as sup–inf and inf–sup, with the fixed-cap limit -/
noncomputable section
namespace CellGame.Bit
open Set Filter Topology
set_option maxHeartbeats 1100000

variable {p q r m : ℝ} {k : ℕ}

def scores (P : Protocol k) (p q r : ℝ) : Set ℝ :=
  {x | ∃ μ : Law, Admissible μ p q r ∧ x = μ.ev P.obs}

def guarantee (P : Protocol k) (p q r : ℝ) : ℝ := sInf (scores P p q r)

def game (p q r : ℝ) (k : ℕ) := sSup (Set.range fun P : Protocol k => guarantee P p q r)

def switched (p q r : ℝ) (k : ℕ) :=
  sInf {x | ∃ μ : Law, Admissible μ p q r ∧
    x = sSup (Set.range fun P : Protocol k => μ.ev P.obs)}

theorem score_lower (P : Protocol k) (p q r : ℝ) : BddBelow (scores P p q r) := by
  refine ⟨0,?_⟩
  rintro x ⟨μ,_,rfl⟩
  apply μ.pos
  intro z
  change 0 ≤ ∑ w, weight z w * P.value w
  exact Finset.sum_nonneg fun w _ => mul_nonneg (weight_pos _ _) (positive_value _ _)

theorem best_response (μ : Law) (k : ℕ) :
    sSup (Set.range (fun P : Protocol k => μ.ev P.obs)) = μ.ev (gain k) := by
  apply IsGreatest.csSup_eq
  refine ⟨⟨shared k,by exact congrArg μ.ev (shared_obs k)⟩,?_⟩
  rintro _ ⟨P,rfl⟩
  exact optimal μ P

theorem saddle {μ : Law} (hm : Admissible μ p q r)
    (hmin : ∀ ν : Law, Admissible ν p q r → μ.ev (gain k) ≤ ν.ev (gain k)) :
    game p q r k = μ.ev (gain k) ∧ switched p q r k = μ.ev (gain k) := by
  have hs : guarantee (shared k) p q r = μ.ev (gain k) := by
    apply IsLeast.csInf_eq
    refine ⟨⟨μ,hm,by rw [shared_obs]⟩,?_⟩
    rintro _ ⟨ν,hν,rfl⟩
    rw [shared_obs]; exact hmin ν hν
  constructor
  · apply IsGreatest.csSup_eq
    refine ⟨⟨shared k,hs⟩,?_⟩
    rintro _ ⟨P,rfl⟩
    exact (csInf_le (score_lower P p q r) ⟨μ,hm,rfl⟩).trans (optimal μ P)
  · apply IsLeast.csInf_eq
    refine ⟨⟨μ,hm,(best_response μ k).symm⟩,?_⟩
    rintro _ ⟨ν,hν,rfl⟩
    rw [best_response]
    exact hmin ν hν

theorem exact_game (h : Params p q r) (n : ℕ) :
    game p q r (n+2) = switched p q r (n+2) ∧
    IsLeast ((fun v => p*secant (n+2) (ax p v) (byCell p q r v)) ''
        Icc (lowVar p q r) (topVar p r)) (game p q r (n+2)) ∧
    ∃ μ : Law, TwoAtom μ ∧ Admissible μ p q r ∧
      game p q r (n+2) = μ.ev (shared (n+2)).obs := by
  obtain ⟨v,hv,μ,h2,mx,my,hg,he,hm,hl⟩ := full_domain h n
  have hf := (hgr_iff h mx my).mp hg
  obtain ⟨hg₁,hg₂⟩ := saddle hf (k:=n+2)
    (fun ν hν => hl ν hν.mx hν.my ((hgr_iff h hν.mx hν.my).mpr hν))
  rw [hg₁,hg₂]
  refine ⟨rfl,⟨⟨v,hv,he.symm⟩,?_⟩,⟨μ,h2,hf,by rw [shared_obs]⟩⟩
  rintro _ ⟨w,hw,rfl⟩
  exact hm w hw

theorem fixed_cap_formula (hm : m ∈ Ioo (0:ℝ) 1) (hr : r ∈ Ioc (0:ℝ) 1) :
    ∀ᶠ p in 𝓝[>] 0, ∀ n : ℕ,
      game p (m-p/2) r (n+2) = p^(n+2)*(1+(m-p/2)/wideRoot p (m-p/2) r)^(n+1) := by
  filter_upwards [FixedCap.eventually_large hm hr] with p h
  obtain ⟨μ,_,hf,_,he⟩ := h.1.universal h.2
  intro n
  obtain ⟨hv,_,hg⟩ := he n
  simp only [shared_obs] at hv hg
  exact (saddle hf hg).1.trans hv

theorem fixed_cap_limit (hm : m ∈ Ioo (0:ℝ) 1) (hr : r ∈ Ioc (0:ℝ) 1) (n : ℕ) :
    Tendsto (fun p => game p (m-p/2) r (n+2)/p^(n+2)) (𝓝[>] 0)
      (𝓝 ((1+m/(r*(1-m)))^(n+1))) := by
  have hp : Tendsto (fun p : ℝ => p) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  have hq : Tendsto (fun p : ℝ => m-p/2) (𝓝[>] 0) (𝓝 m) := by
    simpa using (tendsto_const_nhds (x:=m)).sub (hp.div_const 2)
  have hu := FixedCap.root_limit hm.2 hr.1
  have hn := (mul_pos hr.1 (sub_pos.mpr hm.2)).ne'
  apply (((hq.div hu hn).const_add 1).pow (n+1)).congr'
  filter_upwards [fixed_cap_formula hm hr,self_mem_nhdsWithin] with p he hpos
  dsimp
  rw [he n,mul_div_cancel_left₀ _ (pow_ne_zero _ (show (0:ℝ)<p from hpos).ne')]




end CellGame.Bit
end
end

-- Critical.lean
section


/-! # The critical cap

A second polarization uses the event X and its union with Y.
It gives a lower estimate matching the two-atom upper estimate to
leading order without locating a differentiable minimizer. -/
noncomputable section
namespace CellGame
open Bit Set Filter Topology
set_option maxHeartbeats 1800000

variable {p q r m : ℝ} {μ : Law}

def criticalBase (p q : ℝ) :=
  p + threshold p q/2*((1-p)-(1-p-2*q)/(2*bestSlope p q))

theorem threshold_id (h : Params p q r) :
    2*q = threshold p q * (q+(1-p)*bestSlope p q) := by
  have hp := h.hp
  have hq := h.hq
  have hp1 := sub_pos.mpr h.p1
  unfold threshold bestSlope
  field_simp


theorem critical_projection (h : Params p q (threshold p q))
    (ha : Admissible μ p q (threshold p q)) :
    p*criticalBase p q ≤ μ.ev (X^2) + μ.ev (X*Y) := by
  let t := bestSlope p q
  obtain ⟨ht,he,_⟩ := geometry h
  change 0 < t at ht
  change p*(1-p)*t^2 = q*(1-q) at he
  have he' : 2*q = threshold p q * (q+(1-p)*t) := threshold_id h
  have hu := ha.cap (t-1) (-1)
  have hl := actual_nonneg μ p q (t+1) 1 ha.mx ha.my
  unfold actual base form Law.cov Law.vx at hu
  unfold actual form Law.cov Law.vx at hl
  have ha' : 4*t*(p*criticalBase p q) =
      4*t*p^2 + 2*p*threshold p q*t*(1-p) - p*threshold p q*(1-p-2*q) := by
    change 4*t*(p*(p+threshold p q/2*((1-p)-(1-p-2*q)/(2*t)))) = _
    field_simp
    ring
  apply le_of_mul_le_mul_left _ (show 0 < 4*t by positivity)
  rw [ha']
  linarith only [hu,hl,congrArg (fun z => threshold p q*z) he,
    congrArg (fun z => 2*p*t*z) he']

theorem union_tilt {b : ℝ} (mx : μ.ev X = p) (hb : 0 ≤ b)
    (hm : p*b ≤ μ.ev (X^2)+μ.ev (X*Y)) (n : ℕ) :
    p*b^(n+1) ≤ μ.ev (gain (n+2)) := by
  let c : ℝ := (n+1:ℝ)*b^n
  have hc : 0 ≤ c := by unfold c; positivity
  have ht := μ.compare (b^(n+1) • X + c • (X^2+X*Y-b • X)) (gain (n+2)) (by
    intro t
    simp only [gain, ContinuousMap.add_apply, ContinuousMap.sub_apply,
      ContinuousMap.smul_apply, ContinuousMap.mul_apply, ContinuousMap.pow_apply, smul_eq_mul]
    have hx := X_nonneg t
    have hy := Y_nonneg t
    have e := mul_le_mul_of_nonneg_left (power_tangent n (add_nonneg hx hy) hb) hx
    have f := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ hy (le_add_of_nonneg_left hx) (n+1)) hy
    unfold c
    rw [pow_succ _ (n+1), pow_succ (Y t) (n+1)]
    linarith only [e,f])
  simp only [map_add,map_sub,map_smul,smul_eq_mul,mx] at ht
  nlinarith only [ht,mul_le_mul_of_nonneg_left hm hc]

theorem critical_bounds (h : Params p q (threshold p q)) (n : ℕ) :
    p*(max 0 (criticalBase p q))^(n+1) ≤ game p q (threshold p q) (n+2) ∧
    game p q (threshold p q) (n+2) ≤ p*(burst p q)^(n+1) := by
  obtain ⟨_,_,μ,_,mx,my,hg,_,_,hbest⟩ := full_domain h n
  have ha := (hgr_iff h mx my).mp hg
  have best (ν : Law) (had : Admissible ν p q (threshold p q)) :
      μ.ev (gain (n+2)) ≤ ν.ev (gain (n+2)) :=
    hbest ν had.mx had.my ((hgr_iff h had.mx had.my).mpr had)
  rw [(saddle ha best).1]
  constructor
  · refine union_tilt ha.mx (le_max_left _ _) ?_ n
    rw [mul_max_of_nonneg _ _ h.hp.le,mul_zero]
    refine max_le (add_nonneg ?_ ?_) (critical_projection h ha)
    · exact μ.pos fun z => by simp only [ContinuousMap.pow_apply]; exact sq_nonneg _
    · exact μ.pos fun z => mul_nonneg (X_nonneg z) (Y_nonneg z)
  · obtain ⟨a,ha',hb,_,ν,_,hν,_,hv⟩ := moment_witness h
    have ht := (geometry h).2.2.2.2.2.1
    have h0 : lowerCell p q (threshold p q) = 0 := by simp [lowerCell,ht.ne']
    apply (best ν hν).trans
    rw [hv,h0,secant,add_zero,zero_pow (by omega),sub_zero,pow_succ _ (n+1),
      mul_div_cancel_right₀ _ ha'.ne']
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ha'.le hb _) h.hp.le

end CellGame
end
end

-- Rates.lean
section

/-! # Threshold and critical asymptotics at fixed mean -/
noncomputable section
namespace CellGame.Scale
open Bit Real Set Filter Topology
set_option maxHeartbeats 2000000
variable {p q r m : ℝ}

def scale (p q : ℝ) := √((1-p)*(q*(1-q)))
def ts (p q : ℝ) := scale p q/(1-p)
def cap (p q : ℝ) := 2*q/(√p*q+scale p q)
def bot (p q : ℝ) := √p + cap p q/2*((1-p)-(1-p-2*q)*√p/(2*ts p q))
def top (p q : ℝ) := √p+q/ts p q
def amp (m : ℝ) := √(m/(1-m))

theorem positive (h : Params p q r) : 0 < scale p q :=
  sqrt_pos.2 (mul_pos (sub_pos.mpr h.p1) (mul_pos h.hq (sub_pos.mpr h.q1)))

theorem factor (h : Params p q r) :
    √(p*(1-p)*(q*(1-q))) = √p*scale p q := by
  rw [mul_assoc,sqrt_mul h.hp.le];rfl

theorem scale_t (h : Params p q r) :
    ts p q = √p*bestSlope p q := by
  rw [ts,bestSlope,factor h,← mul_div_assoc,← mul_assoc,← sq,sq_sqrt h.hp.le]
  have hp := h.hp
  have hp1 := sub_pos.mpr h.p1
  field_simp

theorem scale_cap (h : Params p q r) :
    threshold p q / √p = cap p q := by
  have hp := h.hp
  have hq := h.hq
  have hs := positive h
  have he := Real.sq_sqrt hp.le
  rw [threshold,cap,factor h]
  field_simp
  linear_combination -(scale p q)*he

theorem scale_bot (h : Params p q r) :
    criticalBase p q / √p = bot p q := by
  have hp := h.hp
  have ht := (geometry h).1
  rw [bot,← scale_cap h,scale_t h,criticalBase]
  field_simp
  rw [Real.sq_sqrt hp.le]
  ring

theorem scale_top (h : Params p q r) :
    burst p q / √p = top p q := by
  have hp := h.hp
  have ht := (geometry h).1
  rw [top,scale_t h,burst]
  field_simp
  rw [Real.sq_sqrt hp.le]
  ring

theorem eventual (hm : m ∈ Ioo (0:ℝ) 1) :
    ∀ᶠ p in 𝓝[>] 0, Params p (m-p/2) (threshold p (m-p/2)) := by
  filter_upwards [FixedCap.eventually_large hm (show (1:ℝ) ∈ Ioc 0 1 from
    ⟨zero_lt_one,le_rfl⟩)] with p h
  have H := h.1.toParams
  have ht := (geometry H).2.2.2.2.2
  exact ⟨H.hp,H.hq,H.hs,ht.1.le,ht.2.le⟩

theorem amp_eq (hm : m ∈ Ioo (0:ℝ) 1) : m/scale 0 m = amp m := by
  have h := hm.1
  have h1 := sub_pos.mpr hm.2
  simp only [scale,sub_zero,one_mul,amp,sqrt_div h.le, sqrt_mul h.le]
  field_simp
  rw [sq_sqrt h.le]

theorem continuous_data (hm : m ∈ Ioo (0:ℝ) 1) :
    ContinuousAt (fun p => cap p (m-p/2)) (0:ℝ) ∧
    ContinuousAt (fun p => bot p (m-p/2)) (0:ℝ) ∧
    ContinuousAt (fun p => top p (m-p/2)) (0:ℝ) := by
  have hp := hm.1
  have hq := sub_pos.mpr hm.2
  have he : 0 < scale 0 m := by simp [scale]; positivity
  simp only [bot,top,cap,ts,scale]
  split_ands <;> fun_prop (disch := norm_num <;> positivity)

theorem threshold_rate (hm : m ∈ Ioo (0:ℝ) 1) :
    Tendsto (fun p => threshold p (m-p/2)/√p) (𝓝[>] 0) (𝓝 (2*amp m)) := by
  have hc := (continuous_data hm).1
  have he : cap 0 (m-0/2) = 2*amp m := by
    rw [← amp_eq hm]
    simp only [cap,zero_div,sub_zero,sqrt_zero,zero_mul,zero_add,mul_div_assoc]
  rw [← he]
  apply hc.continuousWithinAt.tendsto.congr'
  filter_upwards [eventual hm] with p h
  exact (scale_cap h).symm

theorem peak_rate (hm : m ∈ Ioo (0:ℝ) 1) :
    Tendsto (fun p => burst p (m-p/2)/√p) (𝓝[>] 0) (𝓝 (amp m)) := by
  have hc := (continuous_data hm).2.2
  have he : top 0 (m-0/2) = amp m := by simp [top,ts,amp_eq hm]
  rw [← he]
  apply hc.continuousWithinAt.tendsto.congr'
  filter_upwards [eventual hm] with p h
  exact (scale_top h).symm

theorem floor_rate (hm : m ∈ Ioo (0:ℝ) 1) :
    Tendsto (fun p => max 0 (criticalBase p (m-p/2))/√p) (𝓝[>] 0) (𝓝 (amp m)) := by
  have hc := (continuous_data hm).2.1
  have he : max 0 (bot 0 (m-0/2)) = amp m := by
    have ha : 0 ≤ amp m := Real.sqrt_nonneg _
    have hv : bot 0 (m-0/2) = amp m := by
      rw [← amp_eq hm]
      simp only [bot,cap,zero_div,sub_zero,sqrt_zero,zero_mul,zero_add,mul_zero,mul_one]
      ring
    rw [hv,max_eq_right ha]
  rw [← he]
  have hr : ContinuousAt (fun p => max 0 (bot p (m-p/2))) 0 :=
    continuousAt_const.max hc
  apply hr.continuousWithinAt.tendsto.congr'
  filter_upwards [eventual hm] with p h
  rw [← scale_bot h, ← max_div_div_right (sqrt_nonneg _),zero_div]

theorem critical_limit (hm : m ∈ Ioo (0:ℝ) 1) (n : ℕ) :
    Tendsto (fun p => game p (m-p/2) (threshold p (m-p/2)) (n+2) /
      (p*(√p)^(n+1))) (𝓝[>] 0) (𝓝 ((√(m/(1-m)))^(n+1))) := by
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le'
    ((floor_rate hm).pow (n+1)) ((peak_rate hm).pow (n+1))
  · filter_upwards [eventual hm] with p h
    have hp := h.hp
    simp only [div_pow]
    rw [← mul_div_mul_left ((max 0 (criticalBase p (m-p/2))) ^ (n+1)) _ hp.ne']
    exact div_le_div_of_nonneg_right (critical_bounds h n).1 (by positivity)
  · filter_upwards [eventual hm] with p h
    have hp := h.hp
    simp only [div_pow]
    rw [← mul_div_mul_left (burst _ _ ^ _) _ hp.ne']
    exact div_le_div_of_nonneg_right (critical_bounds h n).2 (by positivity)



end CellGame.Scale
end
end

-- Uniform.lean
section

/-!
# Uniform all-arity bound

A telescoping polynomial bounds the pair count times the geometric
factor for all arities simultaneously. It also controls the leading term.
-/
noncomputable section
namespace CellGame.Scale
open Bit Set Filter Topology
set_option maxHeartbeats 1500000
variable {p q r d m : ℝ}

def remainder (d : ℝ) (n : ℕ) :=
  d^n*(1+n*(1-d)+(n:ℝ)*(n+1)/2*(1-d)^2)

theorem step (d : ℝ) (n : ℕ) :
    remainder d n = remainder d (n+1) + pairs n*d^n*(1-d)^3 := by
  unfold remainder pairs
  push_cast
  rw [pow_succ]
  ring

theorem rem_bounds (hd : d ∈ Ico (0:ℝ) 1) (n : ℕ) :
    0 ≤ remainder d n ∧ remainder d n ≤ 1 := by
  have hp := hd.1
  have hq := sub_pos.mpr hd.2
  constructor
  · unfold remainder; positivity
  · induction n with
    | zero => simp [remainder]
    | succ n ih =>
      rw [step] at ih
      exact le_trans (le_add_of_nonneg_right
        (mul_nonneg (mul_nonneg (pairs_pos n).le (pow_nonneg hp _)) (by positivity))) ih

theorem dominated (hd : d ∈ Ico (0:ℝ) 1) (n : ℕ) :
    pairs n*d^n ≤ 1/(1-d)^3 ∧ ((n:ℝ)+2)*d^(n+1) ≤ 1/(1-d) := by
  have hp := hd.1
  have hq := sub_pos.mpr hd.2
  constructor
  · rw [le_div_iff₀ (by positivity)]
    exact (le_add_of_nonneg_left (rem_bounds hd (n+1)).1).trans
      ((step d n).symm.trans_le (rem_bounds hd n).2)
  · rw [le_div_iff₀ hq]
    apply le_trans _ (rem_bounds hd (n+1)).2
    unfold remainder
    push_cast
    rw [mul_right_comm]
    rw [mul_comm (d^(n+1))]
    apply mul_le_mul_of_nonneg_right _ (pow_nonneg hp _)
    have hx : 0 ≤ ((n:ℝ)+1)*((n:ℝ)+1+1)/2*(1-d)^2 := by positivity
    linarith only [hp,hx]

def term (p q r : ℝ) (n : ℕ) := ((n:ℝ)+2)*lowerCell p q r^(n+1)
def error (p q _r : ℝ) (n : ℕ) := pairs n*burst p q*(min 1 (q+burst p q))^n

def Works (p q r : ℝ) (μ : Law) : Prop :=
  TwoAtom μ ∧ Admissible μ p q r ∧
  ∀ (n : ℕ) (P : Protocol (n+2)), μ.ev P.obs/p ≤ term p q r n + error p q r n

theorem works (h : Params p q r) : ∃ μ, Works p q r μ := (transition h).2

theorem peak_pos (h : Params p q r) : 0 < burst p q :=
  add_pos h.hp (div_pos h.hq (geometry h).1)

theorem term_bounds (h : Params p q r) (hd : d ∈ Ico (0:ℝ) 1)
    (hu : q+burst p q ≤ d) (n : ℕ) :
    0 ≤ term p q r n ∧ term p q r n ≤ 1/(1-d) := by
  have hn : 0 ≤ lowerCell p q r := mul_nonneg h.hq.le (le_max_left _ _)
  have he : lowerCell p q r ≤ d := by
    have ha : lowerCell p q r ≤ q := by
      apply mul_le_of_le_one_right h.hq.le
      exact max_le zero_le_one (sub_le_self _ (div_nonneg h.hr (geometry h).2.2.2.2.2.1.le))
    exact ha.trans ((le_add_of_nonneg_right (peak_pos h).le).trans hu)
  exact ⟨mul_nonneg (by positivity) (pow_nonneg hn _),
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hn he (n+1))
      (by positivity : 0 ≤ (n:ℝ)+2)).trans (dominated hd n).2⟩

theorem error_bound (h : Params p q r) (hd : d ∈ Ico (0:ℝ) 1)
    (hu : q+burst p q ≤ d) (n : ℕ) : error p q r n ≤ burst p q/(1-d)^3 := by
  have hx := peak_pos h
  have hm := add_pos h.hq hx
  unfold error
  rw [min_eq_right (hu.trans hd.2.le),mul_right_comm]
  calc
    _ ≤ (pairs n*d^n)*burst p q := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hm.le hu _) (pairs_pos n).le) hx.le
    _ ≤ _ := by
      have he := mul_le_mul_of_nonneg_right (dominated hd n).1 hx.le
      simpa [one_div,div_eq_mul_inv,mul_comm] using he

theorem all_arities (h : Params p q r) {μ : Law} (hm : Works p q r μ)
    (hd : d ∈ Ico (0:ℝ) 1) (hu : q+burst p q ≤ d) (n : ℕ) (P : Protocol (n+2)) :
    0 ≤ μ.ev P.obs/p-term p q r n ∧
    μ.ev P.obs/p-term p q r n ≤ burst p q/(1-d)^3 :=
  ⟨sub_nonneg.mpr ((transition h).1 μ hm.2.1 n P),
    by linarith only [hm.2.2 n P,error_bound h hd hu n]⟩

theorem guarantee_bounds (h : Params p q r) (n : ℕ) (P : Protocol (n+2)) :
    term p q r n ≤ guarantee P p q r / p ∧
    guarantee P p q r / p ≤ term p q r n + error p q r n := by
  obtain ⟨μ,_,ha,hμ⟩ := works h
  constructor
  · rw [le_div_iff₀ h.hp]
    apply le_csInf (show (scores P p q r).Nonempty from ⟨_,μ,ha,rfl⟩)
    rintro _ ⟨ν,hd,rfl⟩
    exact (le_div_iff₀ h.hp).mp ((transition h).1 ν hd n P)
  · exact (div_le_div_of_nonneg_right
      (csInf_le (score_lower P p q r) ⟨μ,ha,rfl⟩) h.hp.le).trans (hμ n P)

theorem burst_small (hm : m ∈ Ioo (0:ℝ) 1) :
    Tendsto (fun p => burst p (m-p/2)) (𝓝[>] 0) (𝓝 0) := by
  have hp : Tendsto (fun p : ℝ => p) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  have he := (peak_rate hm).mul hp.sqrt
  rw [Real.sqrt_zero,mul_zero] at he
  apply he.congr'
  filter_upwards [eventual hm] with p h
  exact div_mul_cancel₀ _ (Real.sqrt_pos.mpr h.hp).ne'

theorem room (hm : m ∈ Ioo (0:ℝ) 1) :
    ∀ᶠ p in 𝓝[>] 0, m-p/2+burst p (m-p/2) ≤ (1+m)/2 := by
  have hp : Tendsto (fun p : ℝ => p) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  have hq := ((tendsto_const_nhds (x:=m)).sub (hp.div_const 2)).add (burst_small hm)
  simp only [zero_div,sub_zero,add_zero] at hq
  exact hq.eventually (ge_mem_nhds (by linarith only [hm.2] : m < (1+m)/2))


end CellGame.Scale
end
end

-- Countable.lean
section


/-! # Summable weighted tests

All guarantees are normalized by the rare mass. The joint result
allows one shared law for the whole countable family. A protocol may
vary with the rare mass and may differ from copy to copy.
-/
noncomputable section
namespace CellGame.Scale
open Set Bit Filter Topology
set_option maxHeartbeats 1400000

variable {m ℓ c : ℝ} {r : ℝ → ℝ} {M : ℝ → Law}

def attenuation (m : ℝ) (r : ℝ → ℝ) (p : ℝ) :=
  max 0 (1-r p/threshold p (m-p/2))

theorem finite_ratio (h : Tendsto (fun p => r p/threshold p (m-p/2)) (𝓝[>] 0) (𝓝 ℓ)) :
    Tendsto (attenuation m r) (𝓝[>] 0) (𝓝 (max 0 (1-ℓ))) :=
  tendsto_const_nhds.max (tendsto_const_nhds.sub h)

theorem large_ratio (h : Tendsto (fun p => r p/threshold p (m-p/2)) (𝓝[>] 0) atTop) :
    Tendsto (attenuation m r) (𝓝[>] 0) (𝓝 0) := by
  apply tendsto_const_nhds.congr'
  filter_upwards [h.eventually (eventually_ge_atTop 1)] with p hp
  exact (max_eq_left (sub_nonpos.mpr hp)).symm

theorem choose_laws (hm : m ∈ Ioo (0:ℝ) 1)
    (hr : ∀ᶠ p in 𝓝[>] 0, r p ∈ Icc 0 1) :
    ∃ μ : ℝ → Law, ∀ᶠ p in 𝓝[>] 0, Works p (m-p/2) (r p) (μ p) := by
  classical
  let o : Pt := ⟨(0,0),le_rfl,le_rfl,by norm_num⟩
  let M := fun p => if h : Params p (m-p/2) (r p) then
      Classical.choose (works h) else Law.mix o o 0 le_rfl zero_le_one
  refine ⟨M,?_⟩
  filter_upwards [hr,eventual hm] with p hp hh
  have h : Params p (m-p/2) (r p) := ⟨hh.hp,hh.hq,hh.hs,hp.1,hp.2⟩
  unfold M
  rw [dite_eq_left h]
  exact Classical.choose_spec (works h)

theorem term_limit (ht : Tendsto (attenuation m r) (𝓝[>] 0) (𝓝 c)) (n : ℕ) :
    Tendsto (fun p => term p (m-p/2) (r p) n) (𝓝[>] 0) (𝓝 (((n:ℝ)+2)*(m*c)^(n+1))) := by
  have hp : Tendsto (fun p : ℝ => p) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  have hq : Tendsto (fun p : ℝ => m-p/2) (𝓝[>] 0) (𝓝 m) := by
    simpa using (tendsto_const_nhds (x:=m)).sub (hp.div_const 2)
  exact tendsto_const_nhds.mul ((hq.mul ht).pow (n+1))

theorem room_spec (hm : m ∈ Ioo (0:ℝ) 1) : (1+m)/2 ∈ Ico (0:ℝ) 1 :=
  ⟨by linarith only [hm.1],by linarith only [hm.2]⟩

theorem protocol_limit (hm : m ∈ Ioo (0:ℝ) 1)
    (hr : ∀ᶠ p in 𝓝[>] 0, r p ∈ Icc 0 1)
    (ht : Tendsto (attenuation m r) (𝓝[>] 0) (𝓝 c))
    (n : ℕ) (P : ℝ → Protocol (n+2)) :
    Tendsto (fun p => guarantee (P p) p (m-p/2) (r p)/p)
       (𝓝[>] 0) (𝓝 (((n:ℝ)+2)*(m*c)^(n+1))) := by
  have hl := term_limit ht n
  have hu := hl.add ((burst_small hm).div_const ((1-(1+m)/2)^3))
  rw [zero_div,add_zero] at hu
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hl hu ?_ ?_
  · filter_upwards [hr,eventual hm] with p hp hh
    exact (guarantee_bounds ⟨hh.hp,hh.hq,hh.hs,hp.1,hp.2⟩ n (P p)).1
  · filter_upwards [hr,eventual hm,room hm] with p hp hh hq
    have h : Params p (m-p/2) (r p) := ⟨hh.hp,hh.hq,hh.hs,hp.1,hp.2⟩
    exact (guarantee_bounds h n (P p)).2.trans
      (add_le_add le_rfl (error_bound h (room_spec hm) hq n))

theorem latent_limit (hm : m ∈ Ioo (0:ℝ) 1)
    (hr : ∀ᶠ p in 𝓝[>] 0, r p ∈ Icc 0 1)
    (hM : ∀ᶠ p in 𝓝[>] 0, Works p (m-p/2) (r p) (M p))
    (ht : Tendsto (attenuation m r) (𝓝[>] 0) (𝓝 c))
    (n : ℕ) (P : ℝ → Protocol (n+2)) :
    Tendsto (fun p => (M p).ev (P p).obs/p)
       (𝓝[>] 0) (𝓝 (((n:ℝ)+2)*(m*c)^(n+1))) := by
  have hu := (term_limit ht n).add ((burst_small hm).div_const ((1-(1+m)/2)^3))
  rw [zero_div,add_zero] at hu
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (term_limit ht n) hu ?_ ?_
  · filter_upwards [hr,eventual hm,hM] with p hp hh hμ
    have h : Params p (m-p/2) (r p) := ⟨hh.hp,hh.hq,hh.hs,hp.1,hp.2⟩
    exact (transition h).1 (M p) hμ.2.1 n (P p)
  · filter_upwards [hr,eventual hm,hM,room hm] with p hp hh hμ hq
    have h : Params p (m-p/2) (r p) := ⟨hh.hp,hh.hq,hh.hs,hp.1,hp.2⟩
    exact (hμ.2.2 n (P p)).trans (add_le_add le_rfl (error_bound h (room_spec hm) hq n))

theorem bounded (hm : m ∈ Ioo (0:ℝ) 1)
    (hr : ∀ᶠ p in 𝓝[>] 0, r p ∈ Icc 0 1)
    (hM : ∀ᶠ p in 𝓝[>] 0, Works p (m-p/2) (r p) (M p)) :
    ∀ᶠ p in 𝓝[>] 0, ∀ (n : ℕ) (P : Protocol (n+2)), ‖(M p).ev P.obs/p‖ ≤
      1/(1-(1+m)/2) + 1/(1-(1+m)/2)^3 := by
  filter_upwards [hr,eventual hm,hM,room hm] with p hp hh hμ hq
  have h : Params p (m-p/2) (r p) := ⟨hh.hp,hh.hq,hh.hs,hp.1,hp.2⟩
  intro n P
  obtain ⟨hn,he⟩ := term_bounds h (room_spec hm) hq n
  rw [Real.norm_eq_abs,abs_of_nonneg (hn.trans ((transition h).1 (M p) hμ.2.1 n P))]
  refine (hμ.2.2 n P).trans (add_le_add he ((error_bound h (room_spec hm) hq n).trans ?_))
  have hd := (room_spec hm).2
  exact div_le_div_of_nonneg_right (by linarith only [h.hq,hq,hd]) (pow_nonneg (sub_nonneg.mpr hd.le) _)

variable {ι : Type*} {w : ι → ℝ} (n : ι → ℕ)

theorem weighted_limit (hm : m ∈ Ioo (0:ℝ) 1)
    (hr : ∀ᶠ p in 𝓝[>] 0, r p ∈ Icc 0 1)
    (hM : ∀ᶠ p in 𝓝[>] 0, Works p (m-p/2) (r p) (M p))
    (ht : Tendsto (attenuation m r) (𝓝[>] 0) (𝓝 c))
    (hw : Summable w) (P : ∀ i, ℝ → Protocol (n i+2)) :
    Tendsto (fun p => ∑' i, w i*((M p).ev (P i p).obs/p))
      (𝓝[>] 0) (𝓝 (∑' i, w i*(((n i:ℝ)+2)*(m*c)^(n i+1)))) := by
  let B := 1/(1-(1+m)/2) + 1/(1-(1+m)/2)^3
  refine tendsto_tsum_of_dominated_convergence (f := fun p i => w i*((M p).ev (P i p).obs/p))
    (g := fun i => w i*(((n i:ℝ)+2)*(m*c)^(n i+1))) (hw.norm.mul_right B)
    (fun i => (latent_limit hm hr hM ht (n i) (P i)).const_mul (w i)) ?_
  filter_upwards [bounded hm hr hM] with p hb
  intro i
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (hb _ _) (norm_nonneg _)

theorem obstruction (hm : m ∈ Ioo (0:ℝ) 1)
    (hr : ∀ᶠ p in 𝓝[>] 0, r p ∈ Icc 0 1)
    (ht : Tendsto (attenuation m r) (𝓝[>] 0) (𝓝 c))
    (hw : Summable w) (P : ∀ i, ℝ → Protocol (n i+2)) {g : ℝ}
    (h : ∀ᶠ p in 𝓝[>] 0, ∀ μ : Law, Admissible μ p (m-p/2) (r p) →
      g ≤ ∑' i, w i*(μ.ev (P i p).obs/p)) :
    g ≤ ∑' i, w i*(((n i:ℝ)+2)*(m*c)^(n i+1)) := by
  obtain ⟨M,hM⟩ := choose_laws hm hr
  apply ge_of_tendsto (weighted_limit n hm hr hM ht hw P)
  filter_upwards [h,hM] with p hp hμ
  exact hp (M p) hμ.2.1



end CellGame.Scale
end
end

-- Probability.lean
section



/-! # Representation by ordinary Borel probabilities

The two-element construction suffices for attainment. This separate
bridge verifies that every allowed expectation has an ordinary latent
distribution, even if no support restriction is imposed. -/
noncomputable section
namespace CellGame
open MeasureTheory
open scoped CompactlySupported

theorem representation {Ω : Type*} [TopologicalSpace Ω] [T2Space Ω] [CompactSpace Ω]
    [MeasurableSpace Ω] [BorelSpace Ω] (E : C(Ω,ℝ) →ₗ[ℝ] ℝ)
    (hn : E 1 = 1) (hm : Monotone E) :
    ∃! M : Measure Ω, M.Regular ∧ IsProbabilityMeasure M ∧
      ∀ f : C(Ω,ℝ), (∫ x, f x ∂M) = E f := by
  let L : C_c(Ω,ℝ) →ₚ[ℝ] ℝ :=
    { toFun f := E f.toContinuousMap
      map_add' f g := map_add E f.toContinuousMap g.toContinuousMap
      map_smul' c f := map_smul E c f.toContinuousMap
      monotone' f g h := hm (show f.toContinuousMap ≤ g.toContinuousMap from h) }
  let M := RealRMK.rieszMeasure L
  have he (f : C(Ω,ℝ)) : (∫ x, f x ∂M) = E f :=
    RealRMK.integral_rieszMeasure L ⟨f, HasCompactSupport.of_compactSpace _⟩
  have hp : IsProbabilityMeasure M := by
    have hh : (∫ _ : Ω, (1:ℝ) ∂M) = 1 := (he 1).trans hn
    rw [integral_const,smul_eq_mul,mul_one,Measure.real] at hh
    constructor
    rw [← ENNReal.ofReal_toReal (measure_ne_top M Set.univ),hh,ENNReal.ofReal_one]
  refine ⟨M,⟨by infer_instance,hp,he⟩,?_⟩
  rintro ν ⟨hν,hν',hf⟩
  apply Measure.ext_of_integral_eq_on_compactlySupported
  intro f
  exact (hf f.toContinuousMap).trans (he f.toContinuousMap).symm

theorem Law.probability (μ : Law) :
    ∃! M : Measure Pt, M.Regular ∧ IsProbabilityMeasure M ∧
      ∀ f : Obs, (∫ x, f x ∂M) = μ.ev f :=
  representation μ.ev μ.norm μ.mono

theorem Alphabet.Ensemble.probability {Ω : Type*} [Fintype Ω] (μ : Alphabet.Ensemble Ω) :
    ∃! M : Measure (Alphabet.Dist Ω), M.Regular ∧ IsProbabilityMeasure M ∧
      ∀ f : C(Alphabet.Dist Ω,ℝ), (∫ x, f x ∂M) = μ.ev f :=
  representation μ.ev μ.norm μ.mono

theorem Law.from_probability (μ : Law) :
    ∃ (M : Measure Pt) (_ : IsProbabilityMeasure M), Law.ofMeasure M = μ := by
  obtain ⟨M,⟨_,hd,he⟩,_⟩ := μ.probability
  refine ⟨M,hd,?_⟩
  have eq : (Law.ofMeasure M).ev = μ.ev := LinearMap.ext he
  generalize Law.ofMeasure M = ν at *
  cases μ
  cases ν
  congr

end CellGame
end
end

-- EndSlope.lean
section

/-!
# Explicit threshold for the endpoint formula

Solving the quadratic for the contact slope gives a cutoff for every
finite arity. The condition used here is the exact one for the cutoff
slope to lie below the last permitted slope.
-/
noncomputable section
namespace CellGame.Endpoint
open Bit Real
set_option maxHeartbeats 1600000
variable {p q r z t : ℝ}

def ratio (n : ℕ) := ((n:ℝ)+1)/((n:ℝ)+2)
def contact (p q z : ℝ) := z + √((z-alpha p q)^2 + gamma p q)
def price (p q t : ℝ) :=
  (p*(1-p)*t^2+q*(1-q)-2*p*q*t)/((1-p-q)*t)

theorem ratio_spec (n : ℕ) : 0 < ratio n ∧ ratio n < 1 := by
  unfold ratio
  constructor
  · positivity
  · rw [div_lt_one (by positivity)]
    linarith

theorem spec (h : Params p q r) (z : ℝ) :
    max z (alpha p q) < contact p q z ∧
    tangentN p q (contact p q z) = z*tangentD p q (contact p q z) := by
  let d := (z-alpha p q)^2 + gamma p q
  have hs : (z-alpha p q)^2 < d := lt_add_of_pos_right _ h.gamma_pos
  have hd := (sq_nonneg _).trans_lt hs
  have he : √d ^ 2 = d := sq_sqrt hd.le
  constructor
  · change _ < z+√d
    refine max_lt (lt_add_of_pos_right _ (sqrt_pos.mpr hd)) ?_
    nlinarith only [he,hs,sqrt_nonneg d]
  · change (z+√d)^2-alpha p q*limitSlope p q = z*(2*(z+√d-alpha p q))
    unfold d gamma at he ⊢
    linarith only [he]

theorem in_range (h : Params p q r) (hz : 2*z ≤ limitSlope p q) :
    contact p q z ≤ limitSlope p q := by
  have hL := h.slope_pos
  have ha := h.alpha_lt.trans h.slope_gt
  rw [contact,add_comm,← le_sub_iff_add_le]
  apply (Real.sqrt_le_iff).mpr
  refine ⟨by linarith,?_⟩
  unfold gamma
  linarith only [mul_nonneg (sub_nonneg.mpr hz) (sub_nonneg.mpr ha.le)]

theorem price_id (h : Params p q r) (t : ℝ) :
    p*(1-p)*t^2+q*(1-q)-2*p*q*t =
      p*(1-p)*((t-alpha p q)^2+gamma p q) := by
  have hp := h.hp
  have hp1 := sub_pos.mpr h.p1
  unfold gamma alpha limitSlope
  field_simp
  ring

theorem price_spec (h : Params p q r) (ht : alpha p q < t)
    (hl : t ≤ limitSlope p q) : Crossing p q (price p q t) t := by
  have hp := h.hp
  have h1 := sub_pos.mpr h.p1
  have hs : 0 < 1-p-q := by linarith only [h.hs]
  have ht0 := h.alpha_pos.trans ht
  have he : price p q t * ((1-p-q)*t) = p*(1-p)*t^2+q*(1-q)-2*p*q*t :=
    div_mul_cancel₀ _ (by positivity)
  have hr : 0 < price p q t := by
    rw [price,price_id h]
    have hg := h.gamma_pos
    positivity
  have hu : price p q t ≤ 1 := by
    have hb : p*(1-p)*(t-alpha p q)*(limitSlope p q-t) =
        (1-p-q)*t-(p*(1-p)*t^2+q*(1-q)-2*p*q*t) := by
      unfold alpha limitSlope
      field_simp
      ring
    rw [price,div_le_one (by positivity)]
    have hn := mul_nonneg (mul_nonneg (mul_pos hp h1).le (sub_nonneg.mpr ht.le))
      (sub_nonneg.mpr hl)
    linarith only [hb,hn]
  exact ⟨⟨h.hp,h.hq,h.hs,hr.le,hu⟩,ht,hl,by linarith only [he]⟩

theorem above (h : Params p q r) (ht : alpha p q < t) (hr : price p q t ≤ r) :
    LargeRoot p q r ∧ t ≤ wideRoot p q r/p := by
  have ht0 := h.alpha_pos.trans ht
  have hp := h.hp
  have h1 := sub_pos.mpr h.p1
  have hs : 0 < 1-p-q := by linarith only [h.hs]
  have hpos : 0 < price p q t := by
    rw [price,price_id h]
    have hg := h.gamma_pos
    positivity
  have he : p*(1-p)*t^2+q*(1-q) ≤ axis p q r*t := by
    rw [price,div_le_iff₀ (by positivity)] at hr
    unfold axis
    linarith only [hr]
  have hb : (2*(1-p)*(t*p) - axis p q r)^2 ≤ discr p q r := by
    unfold discr
    linarith only [mul_le_mul_of_nonneg_left he (show 0 ≤ 4*p*(1-p) by positivity)]
  have hd : 0 ≤ discr p q r := (sq_nonneg _).trans hb
  refine ⟨⟨h,hpos.trans_le hr,hd⟩,?_⟩
  rw [le_div_iff₀ hp,wideRoot,le_div_iff₀ (by positivity)]
  have hl := Real.le_sqrt_of_sq_le hb
  linarith only [hl]

theorem formula (h : Params p q r) (n : ℕ)
    (hr : price p q (contact p q (ratio n)) ≤ r) :
    game p q r (n+2) = p*(p+q/(wideRoot p q r/p))^(n+1) := by
  let z := ratio n
  let t := contact p q z
  let u := wideRoot p q r/p
  obtain ⟨hm,he⟩ := spec h z
  obtain ⟨hl,ht⟩ := above h (lt_of_le_of_lt (le_max_right _ _) hm) hr
  have hz : z < t := lt_of_le_of_lt (le_max_left _ _) hm
  have hm' : t ≤ u := ht
  have hv : z*tangentD p q u ≤ tangentN p q u := by
    have ha : tangentN p q t = z*tangentD p q t := he
    unfold tangentN tangentD at ha ⊢
    linarith only [ha,mul_nonneg (sub_nonneg.mpr hm')
      (show 0 ≤ u+t-2*z by linarith only [hz,hm'])]
  have htest : tangentD p q u*((n:ℝ)+1) ≤ tangentN p q u*((n:ℝ)+2) := by
    unfold z ratio at hv
    rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)] at hv
    rwa [mul_comm (tangentD p q u)]
  obtain ⟨μ,_,hm,hx,hd⟩ := hl.crossing.closed_form n htest
  exact (saddle hm hd).1.trans hx

theorem exists_range (h : Params p q r) (n : ℕ) (hpq : 2*p+q ≤ 1) :
    Crossing p q (price p q (contact p q (ratio n))) (contact p q (ratio n)) := by
  have hl : 2*ratio n ≤ limitSlope p q := by
    have hb : 2 ≤ limitSlope p q := (le_div_iff₀ h.hp).mpr (by linarith only [hpq])
    linarith only [hb,(ratio_spec n).2]
  exact price_spec h ((le_max_right _ _).trans_lt (spec h _).1) (in_range h hl)


end CellGame.Endpoint
end
end

-- TwoCopies.lean
section

/-!
# The complete two-copy formula

Below the endpoint the same slope works at every budget. Its direction
makes the difference of two variance inequalities a certificate.
-/
noncomputable section
namespace CellGame.Endpoint
open Bit Real
set_option maxHeartbeats 1600000
variable {p q r t v : ℝ}

def tuned (p q r t : ℝ) := (r/price p q t)*vertex p q t

theorem radial (h : Params p q r) (ht : alpha p q < t) (hl : t ≤ limitSlope p q)
    (hr : r ≤ price p q t) :
    0 ≤ tuned p q r t ∧ tuned p q r t*(t-alpha p q)^2 =
     gamma p q*(topVar p r-tuned p q r t) ∧
    ∃ μ : Law, TwoAtom μ ∧ Admissible μ p q r ∧
      μ.vx p = tuned p q r t ∧ μ.cov p q = -t*tuned p q r t := by
  have hp := h.hp
  have hq := h.hq
  have ho := price_spec h ht hl
  have hc : 0 < price p q t := by
    have hs : 0 < 1-p-q := by linarith only [h.hs]
    have ht0 := ho.tpos
    have h1 := sub_pos.mpr h.p1
    have hg := h.gamma_pos
    rw [price,price_id h]
    positivity
  let c := r/price p q t
  let v := tuned p q r t
  have h0 : 0 ≤ c := div_nonneg h.hr hc.le
  have h1 : c ≤ 1 := (div_le_one hc).mpr hr
  have hv : 0 ≤ v := mul_nonneg h0 ho.vpos.le
  have he : v*(t-alpha p q)^2 = gamma p q*(topVar p r-v) := by
    have hh : topVar p r = c*topVar p (price p q t) := by
      unfold topVar c
      rw [← mul_assoc (r/price p q t) (price p q t),div_mul_cancel₀ _ hc.ne']
    rw [hh]
    change c*vertex p q t*_ = gamma p q*(_-c*vertex p q t)
    linear_combination c*ho.tight
  have ha : v ≤ topVar p r := sub_nonneg.mp
    (nonneg_of_mul_nonneg_right ((mul_nonneg hv (sq_nonneg _)).trans_eq he) h.gamma_pos)
  have hb : t*v ≤ p*q := by
    change t*(c*vertex p q t) ≤ _
    rw [mul_left_comm,ho.tv]
    exact mul_le_of_le_one_left (mul_pos hp hq).le h1
  let b := (p*q-t*v)/p
  have hx : p*ax p v = p^2+v := by rw [ax,mul_add,mul_div_cancel₀ _ hp.ne',sq]
  have hy : p*b = p*q-t*v := mul_div_cancel₀ _ hp.ne'
  obtain ⟨μ,hb',ha',he1,he2,_⟩ := line_law h hv (ha.trans h.top_le)
    ((div_lt_iff₀ (sub_pos.mpr h.p1)).mp ht).le ((le_div_iff₀ hp).mp hl) hx hy
    (div_nonneg (sub_nonneg.mpr hb) hp.le) (tight_budget h hv he)
  exact ⟨hv,he,μ,hb',ha',he1,he2⟩

theorem saturation (h : Params p q r) (hv : v*(t-alpha p q)^2 =
     gamma p q*(topVar p r-v)) (ht : tangentN p q t = 1/2*tangentD p q t) :
    r*base p q (t-1) (-1) = v*(2*t-1)^2 := by
  have hh : (t-alpha p q)*((t-1)+alpha p q)-gamma p q = 0 := by
    unfold tangentN tangentD at ht
    unfold gamma
    linarith only [ht]
  rw [h.diag]
  apply mul_left_cancel₀ h.gamma_pos.ne'
  have hh2 := congrArg (fun x : ℝ => v*x^2) hh
  linear_combination hh2 - (((t-1)+alpha p q)^2+gamma p q)*hv

theorem pair_gain (μ : Law) (p q : ℝ) :
    μ.ev (gain 2) = p^2+2*p*q+(μ.vx p+2*μ.cov p q) := by
  have hg : gain 2 = X^2+(2:ℝ) • (X*Y) := by
    ext z
    change (X z+Y z)^2-Y z^2 = X z^2+2*(X z*Y z)
    ring
  rw [hg,map_add,map_smul,smul_eq_mul]
  unfold Law.vx Law.cov
  ring

theorem below (h : Params p q r)
    (hr : r ≤ price p q (contact p q (1/2))) :
    let t := contact p q (1/2)
    game p q r 2 = p^2+2*p*q+(1-2*t)*tuned p q r t := by
  let t := contact p q (1/2)
  obtain ⟨hm,he⟩ := spec h (1/2)
  have ht : 1/2 < t := (le_max_left _ _).trans_lt hm
  have ht' : alpha p q < t := (le_max_right _ _).trans_lt hm
  have hl : t ≤ limitSlope p q := in_range h (by linarith only [h.slope_gt])
  let v := tuned p q r t
  obtain ⟨hv,hv',μ,_,had,h1,h2⟩ := radial h ht' hl hr
  have Hu : r*base p q (t-1) (-1) = v*(2*t-1)^2 := saturation h hv' he
  have hx : μ.ev (gain 2) = p^2+2*p*q+(1-2*t)*v := by
    rw [pair_gain μ p q,h1,h2]
    unfold v
    ring
  have hh (ν : Law) (hn : Admissible ν p q r) : μ.ev (gain 2) ≤ ν.ev (gain 2) := by
    have hu := hn.cap (t-1) (-1)
    have hl' := actual_nonneg ν p q t 1 hn.mx hn.my
    rw [Hu] at hu
    unfold actual form at hu hl'
    rw [hx,pair_gain ν p q]
    apply le_of_mul_le_mul_left _ (show 0 < 2*t-1 by linarith only [ht])
    linarith only [hu,hl']
  exact (saddle had hh).1.trans hx

theorem two_copies (h : Params p q r) :
    let t := contact p q (1/2)
    game p q r 2 = if r ≤ price p q t then p^2+2*p*q+(1-2*t)*tuned p q r t
      else p*(p+q/(wideRoot p q r/p)) := by
  dsimp only
  split
  · exact below h ‹_›
  · rename_i hr
    have he : ratio 0 = 1/2 := by norm_num [ratio]
    have hh := formula h 0 (by rw [he]; exact (lt_of_not_ge hr).le)
    simpa using hh


end CellGame.Endpoint
end
end

-- Hiding.lean
section

/-! # The original rare-cell example and its precise cap

The mixing weight and the mass of the half-symbol in the first
component both equal w. Thus the marginal rare mass is w squared.
-/
noncomputable section
namespace CellGame.Endpoint
open Bit Real
set_option maxHeartbeats 2000000
variable {p q r t w : ℝ}

theorem compulsory (h : Params p q r) {μ : Law} (ha : Admissible μ p q r)
    (ht : alpha p q < t) (hl : t ≤ limitSlope p q)
    (hv : μ.vx p = vertex p q t) (hc : μ.cov p q = -p*q) :
    price p q t ≤ r := by
  have ho := price_spec h ht hl
  have he := ho.tight
  have ha' := cov_envelope h ha
  have hu := (variance_bounds ha).2.1
  rw [hv,hc] at ha'
  rw [hv] at hu
  have h1 : vertex p q t*(t-alpha p q) ≤
      √(gamma p q*vertex p q t*(topVar p r-vertex p q t)) := by
    unfold dropAt at ha'
    linarith only [ha',ho.tv]
  have h2 := pow_le_pow_left₀ (mul_nonneg ho.vpos.le (sub_nonneg.mpr ht.le)) h1 2
  rw [sq_sqrt (mul_nonneg (mul_nonneg h.gamma_pos.le ho.vpos.le)
     (sub_nonneg.mpr hu))] at h2
  have h3 : gamma p q*(topVar p (price p q t)-vertex p q t) ≤
      gamma p q*(topVar p r-vertex p q t) := by
    rw [← he]
    apply le_of_mul_le_mul_left _ ho.vpos
    linarith only [h2]
  have h4 := le_of_mul_le_mul_left h3 h.gamma_pos
  apply le_of_mul_le_mul_right _ (mul_pos h.hp (sub_pos.mpr h.p1))
  exact (sub_le_sub_iff_right _).mp h4

def hideCap (w q : ℝ) := w*(1-w)/(1-w^2-q)

theorem hidden (hw : 0 < w) (hq : 0 < q) (hs : w+q ≤ 1) :
    ∃ (o e : Pt) (hl : w ≤ 1),
      X o = w ∧ Y o = 0 ∧ X e = 0 ∧ Y e = q/(1-w) ∧
      let μ := Law.mix o e w hw.le hl
      μ.ev X = w^2 ∧ μ.ev Y = q ∧ Admissible μ (w^2) q (hideCap w q) ∧
      (∀ r, r ∈ Set.Icc (0:ℝ) 1 → Admissible μ (w^2) q r → hideCap w q ≤ r) ∧
      (∀ k : ℕ, μ.ev (shared k).obs = w^(k+1) - (if k = 0 then w else 0)) := by
  have hw1 : w < 1 := by linarith only [hq,hs]
  have h1 := sub_pos.mpr hw1
  have h2 : w^2 < w := by nlinarith only [mul_pos hw h1]
  have h3 : w^2+q < 1 := by linarith only [h2,hs]
  have h : Params (w^2) q 1 := ⟨pow_pos hw 2,hq,h3,zero_le_one,le_rfl⟩
  have h4 := sub_pos.mpr h.p1
  have h5 : 0 < 1-w^2-q := by linarith only [h3]
  let t := q/(w*(1-w))
  have ht0 : 0 < t := by unfold t;positivity
  have ht : alpha (w^2) q < t := by
    unfold alpha t
    apply div_lt_div_of_pos_left hq (by positivity)
    linarith only [hw1]
  have hl : t ≤ limitSlope (w^2) q := by
    unfold t limitSlope
    field_simp
    linarith only [hs]
  have hp : price (w^2) q t = hideCap w q := by
    unfold price hideCap t
    field_simp
    ring
  have ho := price_spec h ht hl
  rw [hp] at ho
  let o : Pt := ⟨(w,0),hw.le,le_rfl,by simpa using hw1.le⟩
  let e : Pt := ⟨(0,q/(1-w)),le_rfl,(div_nonneg hq.le h1.le),by
    simp only [zero_add];exact (div_le_one h1).mpr (by linarith only [hs])⟩
  let μ := Law.mix o e w hw.le hw1.le
  have he (f : Obs) : μ.ev f = w*f o+(1-w)*f e := rfl
  have mx : μ.ev X = w^2 := by change w*w+(1-w)*0 = w^2;ring
  have my : μ.ev Y = q := by
    change w*0+(1-w)*(q/(1-w)) = q
    rw [mul_zero,zero_add,mul_div_cancel₀ _ h1.ne']
  have hv : μ.vx (w^2) = vertex (w^2) q t := by
    change w*w^2+(1-w)*0^2-(w^2)^2 = w^2*q/t
    unfold t
    field_simp
    ring
  have hc : μ.cov (w^2) q = -(w^2)*q := by
    change w*(w*0)+(1-w)*(0*(q/(1-w)))-w^2*q = _
    ring
  have hy : μ.vy q = t^2*vertex (w^2) q t := by
    change w*0^2+(1-w)*(q/(1-w))^2-q^2 = t^2*(w^2*q/t)
    unfold t
    field_simp
    ring
  refine ⟨o,e,hw1.le,rfl,rfl,rfl,rfl,mx,my,⟨mx,my,?_⟩,?_,?_⟩
  · intro u z
    change actual μ (w^2) q u z ≤ _
    rw [actual,hv,hc,hy,neg_mul,← ho.tv]
    have hb := tight_budget ho.toParams ho.vpos.le ho.tight u z
    unfold form
    linarith only [hb]
  · intro r hr ha
    rw [← hp]
    exact compulsory ⟨h.hp,h.hq,h.hs,hr.1,hr.2⟩ ha ht hl hv hc
  · intro k
    rw [shared_obs]
    change w*((w+0)^k-0^k)+(1-w)*((0+q/(1-w))^k-(q/(1-w))^k) = _
    cases k <;> simp [pow_succ]
    ring

theorem corrected_exponent (hw : 0 < w) (hq : 0 < q) (hs : w+q ≤ 1) :
    ∃ μ : Law, TwoAtom μ ∧ Admissible μ (w^2) q (hideCap w q) ∧
    ∀ k : ℕ, 0 < k → μ.ev (shared k).obs = w^(k+1) ∧
      ∀ P : Protocol k, μ.ev P.obs ≤ w^(k+1) := by
  obtain ⟨o,e,hl,_,_,_,_,_,_,ha,_,he⟩ := hidden hw hq hs
  refine ⟨_,⟨o,e,w,hw.le,hl,rfl⟩,ha,?_⟩
  intro k hk
  have hv := he k
  rw [ite_eq_right hk.ne', sub_zero] at hv
  refine ⟨hv,fun P => ?_⟩
  rw [← hv,shared_obs]
  exact optimal _ P


end CellGame.Endpoint
end
end

-- Counterexample.lean
section

/-! # A strict failure of the unrestricted scalar reduction

The point lies inside the naive variance interval. Evaluating the
actual square root there gives a score below the value of the game.
-/
noncomputable section
namespace CellGame.Bit
open Set
set_option maxHeartbeats 1400000

theorem full_budget_value {p q : ℝ} (h : Params p q 1) (n : ℕ) :
    game p q 1 (n+2) = p*(p/(1-q))^(n+1) := by
  obtain ⟨μ,_,had,he,hb⟩ := full_cap h n
  exact (saddle (k:=n+2) had (fun ν hν => he.trans_le (hb ν hν))).1.trans he

theorem exact_counterexample :
    let p : ℝ := 3/4
    let q : ℝ := 1/8
    let v : ℝ := 75/988
    Params p q 1 ∧ v ∈ Icc 0 (topVar p 1) ∧ v < lowVar p q 1 ∧
    dropAt p q 1 v = (6/5)*v ∧ q+(6/5)*p = 41/40 ∧ 1 < q+(6/5)*p ∧
    p*secant 3 (ax p v) (byCell p q 1 v) = 8593779/15618304 ∧
    8593779/15618304 < game p q 1 3 ∧ game p q 1 3 = 27/49 := by
  intro p q v
  have hr : Params p q 1 := by constructor <;> norm_num [p,q]
  have he : game p q 1 3 = 27/49 := by rw [full_budget_value hr 1]; norm_num [p,q]
  have hd : dropAt p q 1 v = (6/5)*v := by
    have hh : Real.sqrt (gamma p q*v*(topVar p 1-v)) = 105/1976 := by
      apply (Real.sqrt_eq_iff_mul_self_eq_of_pos (by norm_num : (0:ℝ) < 105/1976)).mpr
      norm_num [gamma,alpha,limitSlope,topVar,p,q,v]
    rw [dropAt,hh]
    norm_num [alpha,p,q,v]
  refine ⟨hr,?_,?_,hd,?_,?_,?_,?_,he⟩
  · norm_num [Icc,topVar,p,v]
  · norm_num [lowVar,p,q,v]
  · norm_num [p,q]
  · norm_num [p,q]
  · rw [byCell,hd]
    norm_num [secant,ax,p,q,v,max_def]
  · rw [he]; norm_num


end CellGame.Bit
end
end

-- EndpointRates.lean
section



/-! # The distance between the two thresholds

The first cap allows disjoint cells. The second suffices for the
closed formula at a given arity. Their gap is of order p^(3/2).
-/
noncomputable section
namespace CellGame.Scale
open Filter Set Topology Real Endpoint
set_option maxHeartbeats 1900000
variable {p q r t m : ℝ}

theorem axis_identity (h : Params p q r) :
    threshold p q * (1-p-q)+2*p*q = 2*p*(1-p)*bestSlope p q := by
  obtain ⟨ht,he,_⟩ := geometry h
  have hq := h.hq
  have h1 := sub_pos.mpr h.p1
  apply mul_left_cancel₀ (show q+(1-p)*bestSlope p q ≠ 0 by positivity)
  linear_combination -(1-p-q)*(threshold_id h) - 2*(1-p)*he

theorem price_gap (h : Params p q r) (ht : 0 < t) :
    price p q t - threshold p q =
      p*(1-p)*(t-bestSlope p q)^2/((1-p-q)*t) := by
  obtain ⟨_,he,_⟩ := geometry h
  have hs : 0 < 1-p-q := by linarith only [h.hs]
  rw [price,div_sub' (by positivity)]
  congr 1
  linear_combination -he - t*(axis_identity h)

def u (p q z : ℝ) :=
  √p*z+√(p*(z-alpha p q)^2+alpha p q*(1-q-p*alpha p q))
def shift (p q z : ℝ) :=
  z*2*(u p q z-√p*alpha p q)/(u p q z+ts p q)
def gap (p q z : ℝ) :=
  (1-p)*shift p q z^2/((1-p-q)*u p q z)

theorem scale_u (h : Params p q r) (z : ℝ) :
    u p q z = √p * contact p q z := by
  have hp := h.hp
  rw [contact,mul_add,← sqrt_mul hp.le]
  unfold u
  congr 2
  unfold gamma limitSlope
  field_simp


theorem shift_eq (h : Params p q r) (z : ℝ) :
    shift p q z = contact p q z - bestSlope p q := by
  have hp := h.hp
  have h1 := sub_pos.mpr h.p1
  obtain ⟨ht,he,_⟩ := geometry h
  obtain ⟨ht',ho⟩ := spec h z
  have hx := h.alpha_pos.trans ((le_max_right _ _).trans_lt ht')
  have hy : (bestSlope p q)^2 = alpha p q*limitSlope p q := by
    unfold alpha limitSlope
    field_simp
    linarith only [he]
  rw [shift,scale_t h,scale_u h]
  apply (div_eq_iff (by positivity)).mpr
  unfold tangentN tangentD at ho
  rw [← hy] at ho
  linear_combination -√p*ho

theorem scale_gap (h : Params p q r) (z : ℝ) :
    (price p q (contact p q z)-threshold p q)/(p*√p) = gap p q z := by
  have hp := h.hp
  have ht := h.alpha_pos.trans ((le_max_right _ _).trans_lt (spec h z).1)
  have hs : 0 < 1-p-q := by linarith only [h.hs]
  rw [price_gap h ht,gap,shift_eq h,scale_u h]
  field_simp

theorem u_zero (m z : ℝ) : u 0 m z = scale 0 m := by
  simp [u,scale,alpha]

theorem positive_zero (hm : m ∈ Ioo (0:ℝ) 1) : 0 < scale 0 m := by
  have h := hm.1
  have h' := sub_pos.mpr hm.2
  simp [scale]
  positivity

theorem shift_zero (hm : m ∈ Ioo (0:ℝ) 1) (z : ℝ) :
    shift 0 m z = z := by
  have he := positive_zero hm
  simp only [shift,u_zero,ts,sub_zero,sqrt_zero,zero_mul,div_one]
  field_simp
  ring

theorem continuous_u (m z : ℝ) :
    ContinuousAt (fun p => u p (m-p/2) z) (0:ℝ) := by
  unfold u alpha
  fun_prop (disch := norm_num)

theorem continuous_shift (hm : m ∈ Ioo (0:ℝ) 1) (z : ℝ) :
    ContinuousAt (fun p => shift p (m-p/2) z) (0:ℝ) := by
  have hu := continuous_u m z
  have ht : ContinuousAt (fun p => ts p (m-p/2)) (0:ℝ) := by
    unfold ts scale
    fun_prop (disch := norm_num)
  have ha : ContinuousAt (fun p => alpha p (m-p/2)) (0:ℝ) := by
    unfold alpha
    fun_prop (disch := norm_num)
  refine (continuousAt_const.mul (hu.sub
    ((continuousAt_id.sqrt).mul ha))).div (hu.add ht) ?_
  have he := positive_zero hm
  simp only [zero_div,sub_zero,u_zero,ts,div_one]
  positivity

theorem shift_limit (hm : m ∈ Ioo (0:ℝ) 1) (z : ℝ) :
    Tendsto (fun p => contact p (m-p/2) z-bestSlope p (m-p/2)) (𝓝[>] 0) (𝓝 z) := by
  have hc : Tendsto (fun p => shift p (m-p/2) z) (𝓝[>] 0) (𝓝 (shift 0 (m-0/2) z)) :=
    (continuous_shift hm z).continuousWithinAt.tendsto
  rw [zero_div,sub_zero,shift_zero hm] at hc
  apply hc.congr'
  filter_upwards [eventual hm] with p h
  exact shift_eq h z

theorem gap_limit (hm : m ∈ Ioo (0:ℝ) 1) (z : ℝ) :
    Tendsto (fun p => (price p (m-p/2) (contact p (m-p/2) z)-threshold p (m-p/2))/(p*√p))
      (𝓝[>] 0) (𝓝 (z^2/((1-m)*√(m*(1-m))))) := by
  have hc : ContinuousAt (fun p => gap p (m-p/2) z) (0:ℝ) := by
    refine ((continuousAt_const.sub continuousAt_id).mul
      ((continuous_shift hm z).pow 2)).div (((continuousAt_const.sub continuousAt_id).sub
        (continuousAt_const.sub (continuousAt_id.div_const 2))).mul (continuous_u m z)) ?_
    have hq := sub_pos.mpr hm.2
    have he := positive_zero hm
    simp only [zero_div,sub_zero,u_zero]
    positivity
  have hg : gap 0 (m-0/2) z = z^2/((1-m)*√(m*(1-m))) := by
    simp [gap,shift_zero hm,u_zero,scale]
  rw [← hg]
  apply hc.continuousWithinAt.tendsto.congr'
  filter_upwards [eventual hm] with p h
  exact (scale_gap h z).symm


end CellGame.Scale
end
end

-- Dual.lean
section

/-! # A posteriori certificates for the scalar minimization

A feasible rational contact and two rational multipliers certify an
interval for the true game value. The certificate is independent of
the search procedure that proposed the contact.
-/
noncomputable section
namespace CellGame.Certificate
open Bit Set
set_option maxHeartbeats 2100000
variable {p q r t v c w a b d : ℝ}

structure Contact (p q r t v a b c : ℝ) : Prop extends Params p q r where
  slope : alpha p q < t
  feasible : v ∈ Icc (lowVar p q r) (topVar p r)
  cap : v*(t-alpha p q)^2 = gamma p q*(topVar p r-v)
  first : p*a = p^2+v
  second : p*b = p*q-t*v
  good : 0 ≤ b
  tangent : tangentD p q t*c = tangentN p q t

variable (h : Contact p q r t v a b c)
include h
theorem first_eq : a = ax p v := by
  apply mul_left_cancel₀ h.hp.ne'
  rw [h.first,ax,mul_add,mul_div_cancel₀ _ h.hp.ne',sq]

theorem second_eq : b = byCell p q r v := by
  have hv := h.toParams.low_nonneg.trans h.feasible.1
  have hc : gamma p q*v*(topVar p r-v) = ((t-alpha p q)*v)^2 := by
    linear_combination -v*h.cap
  have hd : dropAt p q r v = t*v := by
    rw [dropAt,hc,Real.sqrt_sq (mul_nonneg (sub_nonneg.mpr h.slope.le) hv)]
    ring
  have he : q-dropAt p q r v/p = b := by
    apply mul_left_cancel₀ h.hp.ne'
    rw [mul_sub,mul_div_cancel₀ _ h.hp.ne',hd,h.second]
  rw [byCell,he,max_eq_right h.good]

theorem drop_tangent (hw : w ∈ Icc (lowVar p q r) (topVar p r)) :
    dropAt p q r w-t*v ≤ c*(w-v) := by
  have hs := h.slope
  have hg := h.toParams.gamma_pos.le
  have hx := h.toParams.low_nonneg.trans hw.1
  have hy := sub_nonneg.mpr hw.2
  have he : 2*(t-alpha p q)*Real.sqrt (gamma p q*w*(topVar p r-w)) ≤
      (t-alpha p q)^2*w+gamma p q*(topVar p r-w) := by
    apply le_of_sq_le_sq _ (add_nonneg (mul_nonneg (sq_nonneg _) hx) (mul_nonneg hg hy))
    rw [mul_pow,Real.sq_sqrt (mul_nonneg (mul_nonneg hg hx) hy)]
    nlinarith only [sq_nonneg ((t-alpha p q)^2*w-gamma p q*(topVar p r-w))]
  have hc := h.cap
  have ht := h.tangent
  have hu := congrArg (fun z : ℝ => z*(w-v)) ht
  unfold tangentD tangentN at hu
  unfold dropAt
  apply le_of_mul_le_mul_left _ (show 0 < 2*(t-alpha p q) by linarith only [hs])
  unfold gamma at hc he ⊢
  linarith only [hu,hc,he]

theorem constraints (hw : w ∈ Icc (lowVar p q r) (topVar p r)) :
    p*(ax p w-a) = w-v ∧ -c*(w-v) ≤ p*(byCell p q r w-b) := by
  constructor
  · rw [mul_sub,h.first,ax,mul_add,mul_div_cancel₀ _ h.hp.ne']
    ring
  · have hy := mul_le_mul_of_nonneg_left (le_max_right (0:ℝ) (q-dropAt p q r w/p)) h.hp.le
    rw [mul_sub,mul_div_cancel₀ _ h.hp.ne'] at hy
    rw [mul_sub p (byCell p q r w) b,h.second,byCell]
    linarith only [hy,drop_tangent h hw]

def slack (K : Kernel) (p q r v a b c d : ℝ) :=
  (K.A a b-d*c)*(v-lowVar p q r)+(K.B a b-d)*p*b

theorem lower (K : Kernel) (hd : 0 ≤ d) (hle : d ≤ K.B a b) (hdc : d*c ≤ K.A a b)
    (hw : w ∈ Icc (lowVar p q r) (topVar p r)) :
    p*K.F a b - slack K p q r v a b c d ≤ K.cost p q r w := by
  let x := ax p w
  let y := byCell p q r w
  have hp := h.hp
  have ha : 0 < a := by
    rw [first_eq h]
    exact h.toParams.xpos (h.toParams.low_nonneg.trans h.feasible.1)
  have hx : 0 < x := h.toParams.xpos (h.toParams.low_nonneg.trans hw.1)
  have hy : 0 ≤ y := le_max_left _ _
  have hs : K.F a b + K.A a b*(x-a) + K.B a b*(y-b) ≤ K.F x y := by
    rw [show K.F x y = (K.g (x+y)-K.g y)/x from rfl,le_div_iff₀ hx,mul_comm _ x]
    exact K.support ha h.good hx.le hy
  obtain ⟨hu,hz⟩ := constraints h hw
  change p*(x-a) = w-v at hu
  change -c*(w-v) ≤ p*(y-b) at hz
  have h1 := mul_nonneg (sub_nonneg.mpr hdc) (sub_nonneg.mpr hw.1)
  have h2 := mul_nonneg (sub_nonneg.mpr hle) (mul_nonneg hp.le hy)
  have h3 := mul_le_mul_of_nonneg_left hz hd
  have h4 := congrArg (fun z => K.A a b*z) hu
  change _ ≤ p*K.F x y
  unfold slack
  linarith only [h1,h2,h3,h4,mul_le_mul_of_nonneg_left hs hp.le]

theorem enclose (n : ℕ) (hd : 0 ≤ d) (hle : d ≤ (Kernel.power n).B a b)
    (hdc : d*c ≤ (Kernel.power n).A a b) :
    game p q r (n+2) ∈ Icc
      (p*secant (n+2) a b - slack (Kernel.power n) p q r v a b c d)
      (p*secant (n+2) a b) := by
  obtain ⟨⟨w,hw,he⟩,hl⟩ := (exact_game h.toParams n).2.1
  constructor
  · rw [← he]
    exact lower h (Kernel.power n) hd hle hdc hw
  · rw [first_eq h,second_eq h]
    exact hl ⟨v,h.feasible,rfl⟩


end CellGame.Certificate
end
end

-- Check every theorem in this unit.
#print axioms CellGame.X_nonneg
#print axioms CellGame.Y_nonneg
#print axioms CellGame.sum_le_one
#print axioms CellGame.Y_le_one
#print axioms CellGame.simplex_compact
#print axioms CellGame.Law.pos
#print axioms CellGame.Law.compare
#print axioms CellGame.Law.obs_integrable
#print axioms CellGame.Law.mix_ev
#print axioms CellGame.Params.p1
#print axioms CellGame.Params.q1
#print axioms CellGame.form_of_centering
#print axioms CellGame.actual_nonneg
#print axioms CellGame.base_nonneg
#print axioms CellGame.disc
#print axioms CellGame.bil_sq
#print axioms CellGame.hgr_iff
#print axioms CellGame.in_simplex
#print axioms CellGame.line_law
#print axioms CellGame.power_tangent
#print axioms CellGame.moment_tilt
#print axioms CellGame.geometry
#print axioms CellGame.loss_id
#print axioms CellGame.projection
#print axioms CellGame.moment_lower
#print axioms CellGame.line_budget
#print axioms CellGame.moment_witness
#print axioms CellGame.simultaneously_attained
#print axioms CellGame.Alphabet.mean_def
#print axioms CellGame.Alphabet.mean_one
#print axioms CellGame.Alphabet.mean_nonneg
#print axioms CellGame.Alphabet.Ensemble.integrable
#print axioms CellGame.Alphabet.sum_ind
#print axioms CellGame.Alphabet.ind_nonneg
#print axioms CellGame.Alphabet.mass_nonneg
#print axioms CellGame.Alphabet.mass_total
#print axioms CellGame.Alphabet.point_ok
#print axioms CellGame.Alphabet.test_sq
#print axioms CellGame.Alphabet.test_mean
#print axioms CellGame.Alphabet.test_var
#print axioms CellGame.Alphabet.score_sq
#print axioms CellGame.Alphabet.projected_cross
#print axioms CellGame.Alphabet.admissible
#print axioms CellGame.Alphabet.positive
#print axioms CellGame.Alphabet.variance_nonneg
#print axioms CellGame.Alphabet.Positive.given_mean
#print axioms CellGame.Alphabet.Positive.given_cell
#print axioms CellGame.Alphabet.Positive.total
#print axioms CellGame.Alphabet.Positive.center
#print axioms CellGame.Alphabet.Positive.contraction
#print axioms CellGame.Alphabet.Positive.restored_mean
#print axioms CellGame.Alphabet.Positive.restored_affine
#print axioms CellGame.Alphabet.Positive.project_restore
#print axioms CellGame.Alphabet.affine_value
#print axioms CellGame.Alphabet.affine_ev
#print axioms CellGame.Alphabet.affine_prod
#print axioms CellGame.Alphabet.affine_bil
#print axioms CellGame.Alphabet.Positive.pair_proj
#print axioms CellGame.Alphabet.Positive.lifted_score
#print axioms CellGame.Alphabet.Positive.restored_feasible
#print axioms CellGame.Alphabet.realize
#print axioms CellGame.Alphabet.runEvent_eq
#print axioms CellGame.Alphabet.full_moment
#print axioms CellGame.Alphabet.labels_spec
#print axioms CellGame.possible_iff
#print axioms CellGame.impossible_diagonal
#print axioms CellGame.rr_identity
#print axioms CellGame.rr_nonneg
#print axioms CellGame.rr_increasing
#print axioms CellGame.Kernel.tan
#print axioms CellGame.Kernel.secant_bounds
#print axioms CellGame.Kernel.slopes
#print axioms CellGame.Kernel.continuous_g
#print axioms CellGame.Kernel.support
#print axioms CellGame.Kernel.inc
#print axioms CellGame.Kernel.d_mono
#print axioms CellGame.Kernel.diffA
#print axioms CellGame.Kernel.diffB
#print axioms CellGame.Kernel.line_support
#print axioms CellGame.Kernel.boundary
#print axioms CellGame.Params.alpha_pos
#print axioms CellGame.Params.alpha_lt
#print axioms CellGame.Params.slope_gt
#print axioms CellGame.Params.slope_pos
#print axioms CellGame.Params.gamma_pos
#print axioms CellGame.Params.top_nonneg
#print axioms CellGame.Params.top_le
#print axioms CellGame.Params.low_nonneg
#print axioms CellGame.Params.low_id
#print axioms CellGame.Params.top_id
#print axioms CellGame.Params.low_le
#print axioms CellGame.Params.beta_identity
#print axioms CellGame.Params.diag
#print axioms CellGame.Params.drop_line
#print axioms CellGame.Params.drop_low
#print axioms CellGame.Params.low_b
#print axioms CellGame.Params.low_a
#print axioms CellGame.Params.xpos
#print axioms CellGame.variance_bounds
#print axioms CellGame.determinant_bound
#print axioms CellGame.cov_envelope
#print axioms CellGame.actual_by
#print axioms CellGame.Kernel.tilted
#print axioms CellGame.Kernel.pointwise_tilt
#print axioms CellGame.Kernel.small_variance
#print axioms CellGame.Kernel.complementary
#print axioms CellGame.Kernel.below
#print axioms CellGame.Kernel.lower
#print axioms CellGame.tight_budget
#print axioms CellGame.envelope_slope
#print axioms CellGame.clipped_ray
#print axioms CellGame.Kernel.continuous_cost
#print axioms CellGame.Kernel.witness
#print axioms CellGame.Kernel.minimum
#print axioms CellGame.full_domain
#print axioms CellGame.full_cap
#print axioms CellGame.endpoint_counterexample
#print axioms CellGame.Bit.mass_pos
#print axioms CellGame.Bit.mass_total
#print axioms CellGame.Bit.weight_total
#print axioms CellGame.Bit.weight_pos
#print axioms CellGame.Bit.H_zero
#print axioms CellGame.Bit.H_one
#print axioms CellGame.Bit.H_half
#print axioms CellGame.Bit.H_le
#print axioms CellGame.Bit.point_eval
#print axioms CellGame.Bit.pure_wide
#print axioms CellGame.Bit.shared_value
#print axioms CellGame.Bit.any_value
#print axioms CellGame.Bit.filtered
#print axioms CellGame.Bit.shared_obs
#print axioms CellGame.Bit.optimal
#print axioms CellGame.Bit.entropy_value
#print axioms CellGame.weighted_score
#print axioms CellGame.weighted_cost
#print axioms CellGame.weighted_value
#print axioms CellGame.Crossing.tpos
#print axioms CellGame.Crossing.vpos
#print axioms CellGame.Crossing.apos
#print axioms CellGame.Crossing.dpos
#print axioms CellGame.Crossing.tv
#print axioms CellGame.Crossing.av
#print axioms CellGame.Crossing.tight
#print axioms CellGame.Crossing.cap_slope
#print axioms CellGame.Crossing.exposed
#print axioms CellGame.Crossing.feasible
#print axioms CellGame.Crossing.bound
#print axioms CellGame.Crossing.uniform
#print axioms CellGame.power_at_zero
#print axioms CellGame.Crossing.closed_form
#print axioms CellGame.LargeRoot.root_identity
#print axioms CellGame.LargeRoot.left
#print axioms CellGame.LargeRoot.root_pos
#print axioms CellGame.LargeRoot.right
#print axioms CellGame.LargeRoot.root_equation
#print axioms CellGame.LargeRoot.crossing
#print axioms CellGame.LargeRoot.all_slopes
#print axioms CellGame.LargeRoot.universal
#print axioms CellGame.FixedCap.discriminant_limit
#print axioms CellGame.FixedCap.root_limit
#print axioms CellGame.FixedCap.eventually_large
#print axioms CellGame.Bit.single_inj
#print axioms CellGame.Bit.positive_value
#print axioms CellGame.Bit.zero_out
#print axioms CellGame.Bit.forced
#print axioms CellGame.Bit.single_weight
#print axioms CellGame.Bit.singleton_count
#print axioms CellGame.Bit.guaranteed
#print axioms CellGame.pairs_pos
#print axioms CellGame.rr_second
#print axioms CellGame.rr_diagonal
#print axioms CellGame.secant_error
#print axioms CellGame.transition
#print axioms CellGame.Bit.score_lower
#print axioms CellGame.Bit.best_response
#print axioms CellGame.Bit.saddle
#print axioms CellGame.Bit.exact_game
#print axioms CellGame.Bit.fixed_cap_formula
#print axioms CellGame.Bit.fixed_cap_limit
#print axioms CellGame.threshold_id
#print axioms CellGame.critical_projection
#print axioms CellGame.union_tilt
#print axioms CellGame.critical_bounds
#print axioms CellGame.Scale.positive
#print axioms CellGame.Scale.factor
#print axioms CellGame.Scale.scale_t
#print axioms CellGame.Scale.scale_cap
#print axioms CellGame.Scale.scale_bot
#print axioms CellGame.Scale.scale_top
#print axioms CellGame.Scale.eventual
#print axioms CellGame.Scale.amp_eq
#print axioms CellGame.Scale.continuous_data
#print axioms CellGame.Scale.threshold_rate
#print axioms CellGame.Scale.peak_rate
#print axioms CellGame.Scale.floor_rate
#print axioms CellGame.Scale.critical_limit
#print axioms CellGame.Scale.step
#print axioms CellGame.Scale.rem_bounds
#print axioms CellGame.Scale.dominated
#print axioms CellGame.Scale.works
#print axioms CellGame.Scale.peak_pos
#print axioms CellGame.Scale.term_bounds
#print axioms CellGame.Scale.error_bound
#print axioms CellGame.Scale.all_arities
#print axioms CellGame.Scale.guarantee_bounds
#print axioms CellGame.Scale.burst_small
#print axioms CellGame.Scale.room
#print axioms CellGame.Scale.finite_ratio
#print axioms CellGame.Scale.large_ratio
#print axioms CellGame.Scale.choose_laws
#print axioms CellGame.Scale.term_limit
#print axioms CellGame.Scale.room_spec
#print axioms CellGame.Scale.protocol_limit
#print axioms CellGame.Scale.latent_limit
#print axioms CellGame.Scale.bounded
#print axioms CellGame.Scale.weighted_limit
#print axioms CellGame.Scale.obstruction
#print axioms CellGame.representation
#print axioms CellGame.Law.probability
#print axioms CellGame.Alphabet.Ensemble.probability
#print axioms CellGame.Law.from_probability
#print axioms CellGame.Endpoint.ratio_spec
#print axioms CellGame.Endpoint.spec
#print axioms CellGame.Endpoint.in_range
#print axioms CellGame.Endpoint.price_id
#print axioms CellGame.Endpoint.price_spec
#print axioms CellGame.Endpoint.above
#print axioms CellGame.Endpoint.formula
#print axioms CellGame.Endpoint.exists_range
#print axioms CellGame.Endpoint.radial
#print axioms CellGame.Endpoint.saturation
#print axioms CellGame.Endpoint.pair_gain
#print axioms CellGame.Endpoint.below
#print axioms CellGame.Endpoint.two_copies
#print axioms CellGame.Endpoint.compulsory
#print axioms CellGame.Endpoint.hidden
#print axioms CellGame.Endpoint.corrected_exponent
#print axioms CellGame.Bit.full_budget_value
#print axioms CellGame.Bit.exact_counterexample
#print axioms CellGame.Scale.axis_identity
#print axioms CellGame.Scale.price_gap
#print axioms CellGame.Scale.scale_u
#print axioms CellGame.Scale.shift_eq
#print axioms CellGame.Scale.scale_gap
#print axioms CellGame.Scale.u_zero
#print axioms CellGame.Scale.positive_zero
#print axioms CellGame.Scale.shift_zero
#print axioms CellGame.Scale.continuous_u
#print axioms CellGame.Scale.continuous_shift
#print axioms CellGame.Scale.shift_limit
#print axioms CellGame.Scale.gap_limit
#print axioms CellGame.Certificate.first_eq
#print axioms CellGame.Certificate.second_eq
#print axioms CellGame.Certificate.drop_tangent
#print axioms CellGame.Certificate.constraints
#print axioms CellGame.Certificate.lower
#print axioms CellGame.Certificate.enclose
