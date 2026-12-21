import Mathlib
import CheckedTable

set_option maxHeartbeats 1800000

-- Action.lean
section


/-!
# Radial action on a fixed-area arc
For K² = μ² + C the action has no interior minimum below the endpoint values.
The proof also gives a monotone representation by arctan, including the turning point.
-/
noncomputable section
open Set Real Filter Topology
namespace PlanarAnnulus.Action

def G (K z : ℝ) : ℝ :=
  if z < K then (Real.sqrt (K^2-z^2) - z * Real.arccos (z/K)) / Real.pi else 0
def A (K μ z : ℝ) : ℝ := G K z - G μ z
def sample (j : ℕ) : ℝ := (j:ℝ) + 1/4

def U (m t : ℝ) := t - m * Real.arctan (t/m)
def arc (C m x : ℝ) := A (Real.sqrt (x^2+C)) x m
def signPoly (C m x : ℝ) := m^2*(2*x^2+C) - x^2*(x^2+C)

variable {C u μ v K m x y t : ℝ}

theorem G_atan (hK : 0 ≤ K) (hm : 0 ≤ m) :
    G K m = U m (Real.sqrt (K^2-m^2))/Real.pi := by
  by_cases h : m < K
  · rw [G, ite_eq_left h, U]
    rcases hm.eq_or_lt with h0 | h0
    · simp [← h0]
    have hK0 := h0.trans h
    have hh : 1 - (m/K)^2 = (K^2-m^2)/K^2 := by field_simp
    have hh' : Real.sqrt (1 - (m/K)^2) / (m/K) = Real.sqrt (K^2-m^2)/m := by
      rw [hh, Real.sqrt_div' _ (sq_nonneg K), Real.sqrt_sq hK]
      field_simp
    rw [Real.arccos_eq_arctan (div_pos h0 hK0), hh']
  · have hle : K^2-m^2 ≤ 0 := by nlinarith
    rw [G, ite_eq_right h, Real.sqrt_eq_zero_of_nonpos hle]
    simp [U]

theorem U_deriv (hm : 0 ≤ m) (ht : 0 < t) :
    HasDerivAt (U m) (t^2/(m^2+t^2)) t := by
  rcases hm.eq_or_lt with h | h
  · subst m
    unfold U
    simpa [div_self (pow_ne_zero 2 ht.ne')] using hasDerivAt_id' t
  have hd := (Real.hasDerivAt_arctan (t/m)).comp t ((hasDerivAt_id' t).div_const m)
  convert! (hasDerivAt_id' t).sub (hd.const_mul m) using 1
  field_simp; ring


theorem U_mono (hm : 0 ≤ m) : MonotoneOn (U m) (Ici 0) := by
  apply monotoneOn_of_deriv_nonneg (convex_Ici _)
  · unfold U; fun_prop
  · rw [interior_Ici]
    exact fun t ht => (U_deriv hm ht).differentiableAt.differentiableWithinAt
  · rw [interior_Ici]
    intro t ht
    rw [(U_deriv hm ht).deriv]
    positivity

theorem G_mono (hm : 0 ≤ m) (hx : 0 ≤ x) (hxy : x ≤ y) : G x m ≤ G y m := by
  rw [G_atan hx hm, G_atan (hx.trans hxy) hm]
  exact div_le_div_of_nonneg_right
    (U_mono hm (Real.sqrt_nonneg _) (Real.sqrt_nonneg _) (by gcongr)) Real.pi_pos.le

theorem G_nonneg (hK : 0 ≤ K) (hm : 0 ≤ m) : 0 ≤ G K m := by
  have h := G_mono hm (le_refl (0:ℝ)) hK
  simpa [G, not_lt.mpr hm] using h

theorem G_cont (hm : 0 ≤ m) : ContinuousOn (fun K => G K m) (Ici 0) := by
  have h : Continuous (fun K => U m (Real.sqrt (K^2-m^2))/Real.pi) := by
    unfold U
    fun_prop
  exact h.continuousOn.congr (fun _ hx => G_atan hx hm)

theorem G_deriv (hm : 0 ≤ m) (h : m < K) :
    HasDerivAt (fun b => G b m) (Real.sqrt (K^2-m^2)/(Real.pi*K)) K := by
  have hK := hm.trans_lt h
  have hq : 0 < K^2-m^2 := by nlinarith
  have hp := Real.sqrt_pos.mpr hq
  have hinner := ((hasDerivAt_pow 2 K).sub_const (m^2)).sqrt hq.ne'
  have hd := ((U_deriv hm hp).comp K hinner).div_const Real.pi
  have he : HasDerivAt (fun b => U m (Real.sqrt (b^2-m^2))/Real.pi)
      (Real.sqrt (K^2-m^2)/(Real.pi*K)) K := by
    convert! hd using 1
    norm_num
    rw [Real.sq_sqrt hq.le, show m^2+(K^2-m^2) = K^2 by ring]
    field_simp
    nlinarith only [Real.sq_sqrt hq.le, congrArg (fun z : ℝ => z*K) (Real.sq_sqrt hq.le)]
  apply he.congr_of_eventuallyEq
  filter_upwards [Ioi_mem_nhds hK] with b hb
  exact G_atan (le_of_lt hb) hm

theorem arc_cont (hm : 0 ≤ m) {l r : ℝ} (hl : 0 ≤ l) :
    ContinuousOn (arc C m) (Icc l r) := by
  have ho : ContinuousOn (fun x : ℝ => Real.sqrt (x^2+C)) (Icc l r) := by fun_prop
  exact ((G_cont hm).comp ho (fun _ _ => Real.sqrt_nonneg _)).sub
    ((G_cont hm).mono (fun _ hx => hl.trans hx.1))

theorem arc_deriv (hC : 0 ≤ C) (hm : 0 ≤ m) (hx : m < x) :
    HasDerivAt (arc C m)
      ((x * Real.sqrt (x^2+C-m^2) / (x^2+C) - Real.sqrt (x^2-m^2)/x)/Real.pi) x := by
  have hp := hm.trans_lt hx
  have hc : 0 < x^2+C := by positivity
  have hs := Real.sqrt_pos.mpr hc
  have he := Real.sq_sqrt hc.le
  have hmx : m < Real.sqrt (x^2+C) := by nlinarith
  have hd := ((hasDerivAt_pow 2 x).add_const C).sqrt hc.ne'
  have hh := ((G_deriv hm hmx).comp x hd).sub (G_deriv hm hx)
  convert! hh using 1
  norm_num
  rw [he]
  have hπ := Real.pi_pos
  field_simp
  try simp only [he]
  ring

theorem sign_anti (hC : 0 ≤ C) (hm : 0 ≤ m) (hmx : m ≤ x) (hxy : x ≤ y) :
    signPoly C m y ≤ signPoly C m x := by
  have hs : 0 ≤ y^2-x^2 := by nlinarith
  have ht : 0 ≤ x^2+y^2+C-2*m^2 := by nlinarith
  unfold signPoly
  nlinarith only [mul_nonneg hs ht]

theorem arc_sign (hC : 0 ≤ C) (hm : 0 ≤ m) (hx : m < x) :
    (0 ≤ signPoly C m x → 0 ≤ deriv (arc C m) x) ∧
    (signPoly C m x ≤ 0 → deriv (arc C m) x ≤ 0) := by
  have hp := hm.trans_lt hx
  have hc : 0 < x^2+C := by positivity
  have ht : 0 < x^2-m^2 := by nlinarith
  have hs : 0 < x^2+C-m^2 := by linarith
  have hπ := Real.pi_pos
  let X := x * Real.sqrt (x^2+C-m^2) * x
  let Y := Real.sqrt (x^2-m^2)*(x^2+C)
  have hX : 0 ≤ X := by dsimp [X]; positivity
  have hY : 0 ≤ Y := by dsimp [Y]; positivity
  have hid : X^2-Y^2 = C * signPoly C m x := by
    dsimp [X,Y,signPoly]
    simp only [mul_pow, Real.sq_sqrt ht.le, Real.sq_sqrt hs.le]
    ring
  rw [(arc_deriv hC hm hx).deriv]
  constructor
  · intro h
    have he : Y ≤ X := by nlinarith only [hX, hY, hid, mul_nonneg hC h]
    exact div_nonneg (sub_nonneg.mpr ((div_le_div_iff₀ hp hc).mpr he)) hπ.le
  · intro h
    have he : X ≤ Y := by nlinarith only [hX, hY, hid, mul_nonpos_of_nonneg_of_nonpos hC h]
    exact div_nonpos_of_nonpos_of_nonneg
      (sub_nonpos.mpr ((div_le_div_iff₀ hc hp).mpr he)) hπ.le

theorem arc_left (hm : 0 ≤ m) (hu : 0 ≤ u) (hum : u ≤ μ) (hμ : μ ≤ m) :
    arc C m u ≤ arc C m μ := by
  unfold arc A
  have hl : G u m = 0 := ite_eq_right (not_lt.mpr (hum.trans hμ))
  have hr : G μ m = 0 := ite_eq_right (not_lt.mpr hμ)
  rw [hl,hr,sub_zero,sub_zero]
  exact G_mono hm (Real.sqrt_nonneg _) (by gcongr)

theorem arc_rising (hC : 0 ≤ C) (hm : 0 ≤ m) (hmu : m ≤ u) (hum : u ≤ μ)
    (hs : 0 ≤ signPoly C m μ) : arc C m u ≤ arc C m μ := by
  have hmon : MonotoneOn (arc C m) (Icc u μ) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _) (arc_cont hm (hm.trans hmu))
    · rw [interior_Icc]
      exact fun x hx => (arc_deriv hC hm (hmu.trans_lt hx.1)).differentiableAt.differentiableWithinAt
    · rw [interior_Icc]
      intro x hx
      have hmx := hmu.trans_lt hx.1
      exact (arc_sign hC hm hmx).1 (hs.trans (sign_anti hC hm hmx.le hx.2.le))
  exact hmon ⟨le_rfl,hum⟩ ⟨hum,le_rfl⟩ hum

theorem arc_falling (hC : 0 ≤ C) (hm : 0 ≤ m) (hmμ : m ≤ μ) (hmv : μ ≤ v)
    (hs : signPoly C m μ ≤ 0) : arc C m v ≤ arc C m μ := by
  have hmon : AntitoneOn (arc C m) (Icc μ v) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc _ _) (arc_cont hm (hm.trans hmμ))
    · rw [interior_Icc]
      exact fun x hx => (arc_deriv hC hm (hmμ.trans_lt hx.1)).differentiableAt.differentiableWithinAt
    · rw [interior_Icc]
      intro x hx
      exact (arc_sign hC hm (hmμ.trans_lt hx.1)).2 ((sign_anti hC hm hmμ hx.1.le).trans hs)
  exact hmon ⟨le_rfl,hmv⟩ ⟨hmv,le_rfl⟩ hmv

theorem fixed_min {C u μ v K m : ℝ} (hC : 0 ≤ C) (hu : 0 ≤ u) (hum : u ≤ μ)
    (hmv : μ ≤ v) (hK : 0 ≤ K) (hE : K^2 = μ^2+C) (hm : 0 ≤ m) :
    min (A (Real.sqrt (u^2+C)) u m) (A (Real.sqrt (v^2+C)) v m) ≤ A K μ m := by
  have he : Real.sqrt (μ^2+C) = K := by rw [← hE, Real.sqrt_sq hK]
  rw [← he]
  change min (arc C m u) (arc C m v) ≤ arc C m μ
  rcases le_total μ m with h | h
  · exact (min_le_left _ _).trans (arc_left hm hu hum h)
  rcases le_total (signPoly C m μ) 0 with hs | hs
  · exact (min_le_right _ _).trans (arc_falling hC hm h hmv hs)
  apply le_trans (min_le_left _ _)
  rcases le_total m u with hh | hh
  · exact arc_rising hC hm hh hum hs
  · exact (arc_left hm hu hh le_rfl).trans (arc_rising hC hm le_rfl h hs)

end PlanarAnnulus.Action

end
end

-- Shoot.lean
section


/-! # Shooting at a regular inner radius
The equation is written for the continuously unwrapped angle of
the vector (f, -s f'). The endpoint is continuous in the spectral
parameter by Grönwall's inequality. -/

noncomputable section
namespace PlanarAnnulus.Shoot
open Set Real Filter Topology
open scoped NNReal

def coeff (m : ℕ) (E s : ℝ) : ℝ := E*s - ((m:ℝ)^2+1)/s
def speed (m : ℕ) (E s θ : ℝ) : ℝ := 1/s + coeff m E s * cos θ ^ 2

variable {a b E F s t x y : ℝ} {m : ℕ}

theorem speed_form (m : ℕ) (E s θ : ℝ) :
    speed m E s θ = sin θ ^ 2 / s + (E*s-(m:ℝ)^2/s) * cos θ ^ 2 := by
  rw [show sin θ ^ 2 = 1 - cos θ ^ 2 by linarith [Real.sin_sq_add_cos_sq θ]]
  unfold speed coeff
  ring

theorem cos_sq_lip (x y : ℝ) : |cos x ^ 2 - cos y ^ 2| ≤ 2*|x-y| := by
  rw [sq_sub_sq,abs_mul]
  exact mul_le_mul ((abs_add_le _ _).trans (by linarith [abs_cos_le_one x,abs_cos_le_one y]))
    (Real.abs_cos_sub_cos_le x y) (abs_nonneg _) (by norm_num)

theorem cos_sq_bound (x : ℝ) : cos x ^ 2 ≤ 1 := by
  nlinarith [sq_nonneg (sin x), Real.sin_sq_add_cos_sq x]

theorem speed_bounds (ha : a ∈ Ioo 0 1) (m : ℕ) (E : ℝ) :
    ∃ L K : ℝ≥0, (∀ s ∈ Icc a 1, LipschitzWith K (speed m E s)) ∧
      (∀ x, ContinuousOn (fun s => speed m E s x) (Icc a 1)) ∧
      ∀ s ∈ Icc a 1, ∀ x, ‖speed m E s x‖ ≤ L := by
  have hz : ∀ s ∈ Icc a 1, id s ≠ (0:ℝ) := fun s hs => (ha.1.trans_le hs.1).ne'
  have hc : ContinuousOn (coeff m E) (Icc a 1) :=
    (continuousOn_const.mul continuousOn_id).sub (continuousOn_const.div continuousOn_id hz)
  obtain ⟨s,hs,hmax⟩ := isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.mpr ha.2.le) hc.abs
  let M := |coeff m E s|
  have hM : 0 ≤ M := abs_nonneg _
  have hp := ha.1
  refine ⟨⟨1/a+M,by positivity⟩,⟨M*2,by positivity⟩,?_,?_,?_⟩
  · intro t ht
    apply LipschitzWith.of_dist_le_mul
    intro x y
    simp only [dist_eq_norm,Real.norm_eq_abs,speed,add_sub_add_left_eq_sub,← mul_sub,abs_mul]

    calc
      _ ≤ M * (2*|x-y|) := mul_le_mul (show |coeff m E t| ≤ M from hmax ht)
         (cos_sq_lip x y) (abs_nonneg _) hM
      _ = _ := by change M * (2 * |x-y|) = M * 2 * |x-y|; ring
  · exact fun x => (continuousOn_const.div continuousOn_id hz).add (hc.mul continuousOn_const)
  · intro t ht x
    have hp' := hp.trans_le ht.1
    rw [Real.norm_eq_abs,speed]
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_of_pos (one_div_pos.mpr hp')]
      exact one_div_le_one_div_of_le hp ht.1
    · rw [abs_mul,abs_of_nonneg (sq_nonneg (cos x))]
      exact (mul_le_of_le_one_right (abs_nonneg _) (cos_sq_bound x)).trans (hmax ht)

structure Angle (a : ℝ) (m : ℕ) (E : ℝ) where
  val : ℝ → ℝ
  initial : val a = 0
  diff : ∀ s ∈ Icc a 1, HasDerivWithinAt val (speed m E s (val s)) (Icc a 1) s

theorem angle_exists (ha : a ∈ Ioo 0 1) (m : ℕ) (E : ℝ) : Nonempty (Angle a m E) := by
  obtain ⟨L,K,hl,hc,hL⟩ := speed_bounds ha m E
  let A : ℝ≥0 := ⟨(L:ℝ)*(1-a), mul_nonneg L.coe_nonneg (sub_nonneg.mpr ha.2.le)⟩
  let t₀ : Icc a (1:ℝ) := ⟨a,le_rfl,ha.2.le⟩
  have H : IsPicardLindelof (speed m E) t₀ 0 A 0 L K := by
    refine ⟨fun t ht => (hl t ht).lipschitzOnWith,fun x _ => hc x,fun t ht x _ => hL t ht x,?_⟩
    change (L:ℝ)*max (1-a) (a-a) ≤ (L:ℝ)*(1-a) - ((0:ℝ≥0):ℝ)
    rw [sub_self, max_eq_left (sub_nonneg.mpr ha.2.le)]
    simp
  obtain ⟨φ,hφ,hφ'⟩ := H.exists_eq_forall_mem_Icc_hasDerivWithinAt₀
  exact ⟨φ,hφ,hφ'⟩

def angle (ha : a ∈ Ioo 0 1) (m : ℕ) (E : ℝ) : Angle a m E :=
  Classical.choice (angle_exists ha m E)

namespace Angle

theorem cont (θ : Angle a m E) : ContinuousOn θ.val (Icc a 1) :=
  fun s hs => (θ.diff s hs).continuousWithinAt

theorem right (θ : Angle a m E) (s : ℝ) (hs : s ∈ Ico a 1) :
    HasDerivWithinAt θ.val (speed m E s (θ.val s)) (Ici s) s :=
  (θ.diff s (Ico_subset_Icc_self hs)).mono_of_mem_nhdsWithin (Icc_mem_nhdsGE_of_mem hs)

theorem inner (θ : Angle a m E) (s : ℝ) (hs : s ∈ Ioo a 1) :
    HasDerivAt θ.val (speed m E s (θ.val s)) s :=
  (θ.diff s (Ioo_subset_Icc_self hs)).hasDerivAt (Icc_mem_nhds hs.1 hs.2)

theorem low (ha : a ∈ Ioo 0 1) (θ : Angle a m (-1)) : θ.val 1 ≤ 0 := by
  apply image_le_of_deriv_right_lt_deriv_boundary θ.cont θ.right
    (B := fun _ => 0) (B' := fun _ => 0) θ.initial.le (fun x => hasDerivAt_const x 0) _
    (show (1:ℝ) ∈ Icc a 1 from ⟨ha.2.le,le_rfl⟩)
  intro s hs h
  rw [h,speed_form]
  simp only [Real.sin_zero,Real.cos_zero,ne_eq,OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow,zero_div,one_pow,mul_one,zero_add,neg_mul,one_mul]
  have hp := ha.1.trans_le hs.1
  linarith [div_nonneg (sq_nonneg (m:ℝ)) hp.le]

end Angle

theorem speed_gap (hs : s ∈ Icc (0:ℝ) 1) (x : ℝ) (E F : ℝ) :
    ‖speed m E s x - speed m F s x‖ ≤ |E-F| := by
  rw [show speed m E s x - speed m F s x = (E-F)*s*cos x^2 by unfold speed coeff; ring]
  rw [Real.norm_eq_abs,abs_mul,abs_mul,abs_of_nonneg hs.1,abs_of_nonneg (sq_nonneg (cos x))]
  exact (mul_le_of_le_one_right (mul_nonneg (abs_nonneg _) hs.1) (cos_sq_bound x)).trans
    (mul_le_of_le_one_right (abs_nonneg _) hs.2)

theorem endpoint_cont (ha : a ∈ Ioo 0 1) (m : ℕ) :
    Continuous (fun E => (angle ha m E).val 1) := by
  apply continuous_iff_continuousAt.mpr
  intro E
  obtain ⟨L,K,hK,_,_⟩ := speed_bounds ha m E
  let θ := angle ha m E
  have est (F : ℝ) :
      ‖(angle ha m F).val 1 - θ.val 1‖ ≤ gronwallBound 0 K |F-E| (1-a) := by
    let φ := angle ha m F
    have d := fun s (hs : s ∈ Ico a 1) => (φ.right s hs).sub (θ.right s hs)
    apply norm_le_gronwallBound_of_norm_deriv_right_le (φ.cont.sub θ.cont) d
      (by simp only [Pi.sub_apply,φ.initial,θ.initial,sub_zero,norm_zero,le_refl]) _ 1 ⟨ha.2.le,le_rfl⟩
    intro s hs
    have hs' := Ico_subset_Icc_self hs
    have h1 := (hK s hs').dist_le_mul (φ.val s) (θ.val s)
    simp only [dist_eq_norm] at h1
    have h2 := speed_gap (m := m) (show s ∈ Icc (0:ℝ) 1 from
      ⟨ha.1.le.trans hs.1,hs.2.le⟩) (φ.val s) F E
    rw [add_comm]
    have ht := dist_triangle (speed m F s (φ.val s)) (speed m E s (φ.val s))
      (speed m E s (θ.val s))
    simp only [dist_eq_norm] at ht
    exact ht.trans (add_le_add h2 h1)
  have hc : Continuous (fun F => gronwallBound 0 K |F-E| (1-a)) :=
    (gronwallBound_continuous_ε 0 K (1-a)).comp (continuous_id.sub continuous_const).abs
  have hz : Tendsto (fun F => gronwallBound 0 K |F-E| (1-a)) (𝓝 E) (𝓝 0) := by
    simpa only [sub_self,abs_zero,gronwallBound_ε0_δ0] using hc.tendsto E
  rw [ContinuousAt,tendsto_iff_norm_sub_tendsto_zero]
  exact squeeze_zero (fun _ => norm_nonneg _) est hz

theorem level (ha : a ∈ Ioo 0 1) (hE : 0 < E) {j : ℕ}
    (hj : (j:ℝ)*Real.pi < (angle ha m E).val 1) :
    ∃ L < E, (angle ha m L).val 1 = (j:ℝ)*Real.pi := by
  have h0 := (angle ha m (-1)).low ha
  have h1 : (angle ha m (-1)).val 1 ≤ (j:ℝ)*Real.pi := h0.trans (by positivity)
  obtain ⟨L,hL,h⟩ := intermediate_value_Icc (show -1 ≤ E by linarith)
    (endpoint_cont ha m).continuousOn (show (j:ℝ)*Real.pi ∈
      Icc ((angle ha m (-1)).val 1) ((angle ha m E).val 1) from ⟨h1,hj.le⟩)
  exact ⟨L,hL.2.lt_of_ne (fun he => by subst L; exact hj.ne h.symm),h⟩

end PlanarAnnulus.Shoot
end
end

-- Turn.lean
section


/-! # The angle of a triangular transform

The two vectors have the same sign of their second coordinates and
coincide in direction at each horizontal ray. This gives a continuous
lift without any choice of an integer winding number. -/

noncomputable section
namespace PlanarAnnulus.Turn
open Real
set_option maxHeartbeats 1000000

def rot (θ u v : ℝ) : ℂ :=
  ⟨u*cos θ + v*sin θ,v*cos θ - u*sin θ⟩

def lift (θ u v : ℝ) : ℝ := θ + (rot θ u v).arg
def xcoord (p h θ : ℝ) := p*cos θ - h*sin θ
def tilt (p h θ : ℝ) := lift θ (xcoord p h θ) (sin θ)

variable {s x y a b p h θ u v : ℝ}

theorem safe (hp : 0 < p) (h θ : ℝ) :
    rot θ (xcoord p h θ) (sin θ) ∈ Complex.slitPlane := by
  apply Complex.mem_slitPlane_iff.mpr
  change 0 < xcoord p h θ * cos θ + sin θ * sin θ ∨
    sin θ * cos θ - xcoord p h θ * sin θ ≠ 0
  by_cases he : sin θ * cos θ - xcoord p h θ * sin θ = 0
  · left
    have hh : sin θ * (cos θ - xcoord p h θ) = 0 := by linarith
    rcases mul_eq_zero.mp hh with hs|hc
    · have he1 : cos θ^2 = 1 := by simpa [hs] using sin_sq_add_cos_sq θ
      unfold xcoord
      rw [hs]
      nlinarith [congrArg (fun t => p*t) he1]
    · rw [← sub_eq_zero.mp hc]
      nlinarith [sin_sq_add_cos_sq θ]
  · exact Or.inr he

theorem rot_sq (θ u v : ℝ) : Complex.normSq (rot θ u v) = u^2 + v^2 := by
  rw [rot,Complex.normSq_mk]
  linear_combination (u^2+v^2) * (sin_sq_add_cos_sq θ)

theorem sin_lift (hs : rot θ u v ∈ Complex.slitPlane) :
    sin (lift θ u v) = v / ‖rot θ u v‖ := by
  have hn := (Complex.mem_slitPlane_iff_arg.mp hs).2
  rw [lift,sin_add,Complex.sin_arg,Complex.cos_arg hn]
  simp only [rot]
  rw [← mul_div_assoc,← mul_div_assoc,← add_div]
  congr 1
  linear_combination v * (sin_sq_add_cos_sq θ)

theorem cos_lift (hs : rot θ u v ∈ Complex.slitPlane) :
    cos (lift θ u v) = u / ‖rot θ u v‖ := by
  have hn := (Complex.mem_slitPlane_iff_arg.mp hs).2
  rw [lift,cos_add,Complex.sin_arg,Complex.cos_arg hn]
  simp only [rot]
  rw [← mul_div_assoc,← mul_div_assoc,← sub_div]
  congr 1
  linear_combination u * (sin_sq_add_cos_sq θ)

theorem lift_lt (hs : rot θ u v ∈ Complex.slitPlane) : lift θ u v < θ + Real.pi := by
  exact add_lt_add_right ((Complex.arg_le_pi _).lt_of_ne
    (Complex.mem_slitPlane_iff_arg.mp hs).1) _

theorem tilt_int_iff (hp : 0 < p) (h θ : ℝ) (j : ℤ) :
    j*Real.pi < tilt p h θ ↔ j*Real.pi < θ := by
  have hs := safe hp h θ
  have hn := norm_pos_iff.mpr (Complex.mem_slitPlane_iff_arg.mp hs).2
  have hl : θ - Real.pi < tilt p h θ := by
    unfold tilt lift
    linarith only [Complex.neg_pi_lt_arg (rot θ (xcoord p h θ) (sin θ))]
  have hh : tilt p h θ < θ + Real.pi := lift_lt hs
  have he : sin (tilt p h θ - j*Real.pi) =
      sin (θ-j*Real.pi) / ‖rot θ (xcoord p h θ) (sin θ)‖ := by
    rw [sin_sub_int_mul_pi,sin_sub_int_mul_pi,tilt,sin_lift hs,mul_div_assoc]
  constructor
  · intro ht
    by_contra! hθ
    have h1 := sin_pos_of_pos_of_lt_pi (sub_pos.mpr ht)
      (show tilt p h θ - j*Real.pi < Real.pi by linarith)
    have h2 := sin_nonpos_of_nonpos_of_neg_pi_le (sub_nonpos.mpr hθ)
      (show -Real.pi ≤ θ - j*Real.pi by linarith)
    exact (not_le.mpr h1) (he.trans_le (div_nonpos_of_nonpos_of_nonneg h2 hn.le))
  · intro hθ
    by_contra! ht
    have h1 := sin_pos_of_pos_of_lt_pi (sub_pos.mpr hθ)
      (show θ - j*Real.pi < Real.pi by linarith)
    have h2 := sin_nonpos_of_nonpos_of_neg_pi_le (sub_nonpos.mpr ht)
      (show -Real.pi ≤ tilt p h θ - j*Real.pi by linarith)
    exact (not_le.mpr (div_pos h1 hn)) (he.symm.trans_le h2)

theorem tilt_lt_iff (hp : 0 < p) (h θ : ℝ) (j : ℕ) :
    j*Real.pi < tilt p h θ ↔ j*Real.pi < θ := by
  simpa using tilt_int_iff hp h θ (j:ℤ)

theorem tilt_first (hp : 0 < p) (h θ : ℝ) :
    -Real.pi < tilt p h θ ↔ -Real.pi < θ := by
  simpa using tilt_int_iff hp h θ (-1)

theorem tilt_zero (hp : 0 < p) (h : ℝ) : tilt p h 0 = 0 := by
  rw [tilt,lift,zero_add,Complex.arg_eq_zero_iff]
  simp [rot,xcoord,hp.le]

theorem tilt_cont {f g t : ℝ → ℝ} {S : Set ℝ} (hf : ContinuousOn f S)
    (hg : ContinuousOn g S) (ht : ContinuousOn t S) (hp : ∀ s ∈ S, 0 < f s) :
    ContinuousOn (fun s => tilt (f s) (g s) (t s)) S := by
  have hc : ContinuousOn (fun s => rot (t s) (xcoord (f s) (g s) (t s)) (sin (t s))) S := by
    simp only [rot,xcoord,Complex.mk_eq_add_mul_I]
    fun_prop
  exact ht.add (fun s hs => (Complex.continuousAt_arg (safe (hp s hs) (g s) (t s))).comp_continuousWithinAt
    (f := fun t' => rot (t t') (xcoord (f t') (g t') (t t')) (sin (t t'))) (hc s hs))

theorem arg_deriv {X Y : ℝ → ℝ} (hx : HasDerivAt X a s) (hy : HasDerivAt Y b s)
    (hs : Complex.mk (X s) (Y s) ∈ Complex.slitPlane) :
    HasDerivAt (fun t => (Complex.mk (X t) (Y t)).arg)
      ((X s*b-Y s*a)/(X s^2+Y s^2)) s := by
  have h : HasDerivAt (fun t => Complex.mk (X t) (Y t)) (Complex.mk a b) s := by
    simp only [Complex.mk_eq_add_mul_I]
    exact hx.ofReal_comp.add (hy.ofReal_comp.mul_const _)
  have d := Complex.imCLM.hasFDerivAt.comp_hasDerivAt s (h.clog_real hs)
  have he : (Complex.mk a b / Complex.mk (X s) (Y s)).im =
      (X s*b-Y s*a)/(X s^2+Y s^2) := by
    rw [Complex.div_im,Complex.normSq_mk,← sub_div]
    simp only [pow_two]
    congr 1 ; ring
  rw [← he]
  simpa only [Function.comp_def,Complex.imCLM_apply,Complex.log_im] using d

theorem lift_deriv {T X Y : ℝ → ℝ} {d : ℝ}
    (ht : HasDerivAt T d s) (hx : HasDerivAt X a s) (hy : HasDerivAt Y b s)
    (hs : rot (T s) (X s) (Y s) ∈ Complex.slitPlane) :
    HasDerivAt (fun t => lift (T t) (X t) (Y t))
      ((X s*b-Y s*a)/(X s^2+Y s^2)) s := by
  have h1 := (hx.mul ht.cos).add (hy.mul ht.sin)
  have h2 := (hy.mul ht.cos).sub (hx.mul ht.sin)
  have h := ht.add (arg_deriv h1 h2 hs)
  have hn := (Complex.mem_slitPlane_iff_arg.mp hs).2
  have hq : 0 < X s^2+Y s^2 := by
    rw [← rot_sq (T s)]
    exact Complex.normSq_pos.mpr hn
  have he : (X s*cos (T s)+Y s*sin (T s))^2+(Y s*cos (T s)-X s*sin (T s))^2 =
      X s^2+Y s^2 := by
    linear_combination (X s^2+Y s^2)*(sin_sq_add_cos_sq (T s))
  convert! h using 1
  simp only [Pi.mul_apply,Pi.add_apply,Pi.sub_apply]
  rw [he]
  field_simp
  linear_combination (d*(X s^2+Y s^2)-X s*b+Y s*a) * (sin_sq_add_cos_sq (T s))

theorem tilt_deriv {T P H : ℝ → ℝ} {d : ℝ}
    (ht : HasDerivAt T d s) (hp : HasDerivAt P a s) (hh : HasDerivAt H b s)
    (hs : 0 < P s) :
    HasDerivAt (fun t => tilt (P t) (H t) (T t))
      ((P s*d-a*sin (T s)*cos (T s)+b*sin (T s)^2) /
        ((xcoord (P s) (H s) (T s))^2 + sin (T s)^2)) s := by
  have hd := (hp.mul ht.cos).sub (hh.mul ht.sin)
  convert! lift_deriv ht hd ht.sin (safe hs (H s) (T s)) using 1
  unfold xcoord
  simp only [Pi.mul_apply,Pi.sub_apply]
  congr 1
  linear_combination -(P s*d) * (sin_sq_add_cos_sq (T s))

theorem tilt_sq (hp : 0 < p) (h θ : ℝ) :
    sin (tilt p h θ)^2 = sin θ^2 / ((xcoord p h θ)^2 + sin θ^2) := by
  rw [tilt,sin_lift (safe hp h θ),div_pow,← Complex.normSq_eq_norm_sq,rot_sq]

end PlanarAnnulus.Turn
end
end

-- ActionPotential.lean
section




/-! # Radial action and the Liouville transform of the flux

The time variable is sqrt(x²-m²) - m atan(sqrt(x²-m²)/m). The effective
potential of the differentiated equation is positive, bounded by the
order-zero potential at the same action. -/
noncomputable section
namespace PlanarAnnulus.Phase
open Real Set Filter Topology _root_.PlanarAnnulus.Action Shoot Turn
set_option maxHeartbeats 1400000

def P (m : ℕ) (x : ℝ) := Real.sqrt (x^2-(m:ℝ)^2)
def H (m : ℕ) (x : ℝ) := x^2/(2*P m x^3)
def time (m : ℕ) (x : ℝ) := Real.pi * G x m
def V (m : ℕ) (x : ℝ) := x^2*(3*x^2+4*(m:ℝ)^2)/(4*(P m x)^6)
def beta (m : ℕ) (f : ℝ → ℝ) (x : ℝ) := tilt (P m x) (H m x) (f x)
def solves (m : ℕ) (f : ℝ → ℝ) (x : ℝ) := HasDerivAt f (speed m 1 x (f x)) x

variable {x w y r a K : ℝ} {m : ℕ} {f : ℝ → ℝ}

theorem arctan_lower (hx : 0 ≤ x) : 3*x/(3+x^2) ≤ arctan x := by
  let F := fun t : ℝ => arctan t - 3*t/(3+t^2)
  have h (s : ℝ) : HasDerivAt F (4*s^4/((1+s^2)*(3+s^2)^2)) s := by
    have hp : 0 < 3+s^2 := by positivity
    have hd := ((hasDerivAt_id' s).const_mul 3).div
      ((hasDerivAt_pow 2 s).const_add 3) hp.ne'
    convert! (hasDerivAt_arctan s).sub hd using 1
    norm_num
    field_simp
    ring
  have hm : Monotone F := monotone_of_deriv_nonneg
    (fun t => (h t).differentiableAt) fun t => by rw [(h t).deriv]; positivity
  have hz : F 0 = 0 := by simp [F]
  exact sub_nonneg.mp (hz.symm.trans_le (hm hx))

theorem U_bound (hm : 0 ≤ r) (hw : 0 < w) : U r w ≤ w^3/(w^2+3*r^2) := by
  rcases hm.eq_or_lt with h|h
  · subst r
    simp only [U,zero_mul,sub_zero,zero_pow (by decide : 2 ≠ 0),mul_zero,add_zero]
    exact le_of_eq (by field_simp)
  · have he : w-r*(3*(w/r)/(3+(w/r)^2)) = w^3/(w^2+3*r^2) := by
      field_simp
      ring
    rw [U,← he]
    linarith only [mul_le_mul_of_nonneg_left (arctan_lower (div_pos hw h).le) h.le]

theorem U_pos (hm : 0 ≤ r) (hw : 0 < w) : 0 < U r w := by
  rcases hm.eq_or_lt with h|h
  · subst r; simpa [U] using hw
  have h1 := mul_lt_mul_of_pos_left (Real.arctan_lt_self (div_pos hw h)) h
  rw [mul_div_cancel₀ _ h.ne'] at h1
  exact sub_pos.mpr h1

theorem x_pos (h : (m:ℝ) < x) : 0 < x := (Nat.cast_nonneg _).trans_lt h

theorem p_sq (h : (m:ℝ) < x) : P m x^2 = x^2-(m:ℝ)^2 :=
  Real.sq_sqrt (by nlinarith [Nat.cast_nonneg (α := ℝ) m])

theorem p_pos (h : (m:ℝ) < x) : 0 < P m x :=
  Real.sqrt_pos.mpr (by nlinarith [Nat.cast_nonneg (α := ℝ) m])

theorem action_eq (hx : 0 ≤ x) (m : ℕ) : time m x = U m (P m x) := by
  rw [time,G_atan hx (Nat.cast_nonneg _),mul_div_cancel₀ _ Real.pi_ne_zero]
  rfl

theorem action_pos (h : (m:ℝ) < x) : 0 < time m x := by
  rw [action_eq (x_pos h).le]
  exact U_pos (Nat.cast_nonneg _) (p_pos h)

theorem action_zero (h : x ≤ (m:ℝ)) : time m x = 0 := by
  rw [time,G,ite_eq_right (not_lt.mpr h),mul_zero]

theorem action_zero_order (hx : 0 ≤ x) : time 0 x = x := by
  rw [action_eq hx]
  simp [U,P,Real.sqrt_sq hx]

theorem action_cont (m : ℕ) : ContinuousOn (time m) (Ici 0) :=
  continuousOn_const.mul (G_cont (Nat.cast_nonneg _))

theorem time_der (h : (m:ℝ) < x) : HasDerivAt (time m) (P m x/x) x := by
  convert! (G_deriv (Nat.cast_nonneg m) h).const_mul Real.pi using 1
  have hp := Real.pi_pos
  unfold P
  field_simp

theorem time_strict (m : ℕ) : StrictMonoOn (time m) (Ioi (m:ℝ)) := by
  apply strictMonoOn_of_deriv_pos (convex_Ioi _)
  · exact (action_cont m).mono (fun _ h => (x_pos h).le)
  · rw [interior_Ioi]
    intro x hx
    rw [(time_der hx).deriv]
    exact div_pos (p_pos hx) (x_pos hx)

theorem V_pos (h : (m:ℝ) < x) : 0 < V m x := by
  have h1 := x_pos h
  have h2 := p_pos h
  unfold V
  positivity

theorem V_zero (hx : 0 < x) : V 0 x = 3/(4*x^2) := by
  simp only [V,P,Nat.cast_zero,zero_pow (by decide : 2 ≠ 0),mul_zero,add_zero,sub_zero,
    Real.sqrt_sq hx.le]
  field_simp

theorem envelope (h : (m:ℝ) < x) : V m x * time m x^2 ≤ 3/4 := by
  have hp := p_pos h
  have hu := U_bound (Nat.cast_nonneg (α := ℝ) m) hp
  rw [← action_eq (x_pos h).le] at hu
  refine le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (action_pos h).le hu 2)
    (V_pos h).le) ?_
  have he : x^2 = (P m x)^2 + (m:ℝ)^2 := by linarith [p_sq h]
  unfold V
  rw [he]
  field_simp
  nlinarith only [sq_nonneg (P m x*m),sq_nonneg ((m:ℝ)^2)]

theorem V_bound (h : (m:ℝ) < x) (hy : 0 < y) (hy' : y ≤ time m x) :
    V m x ≤ 3/(4*y^2) := by
  apply (le_div_iff₀ (by positivity)).mpr
  have h1 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hy.le hy' 2) (V_pos h).le
  linarith only [envelope h,h1]

theorem p_der (h : (m:ℝ) < x) : HasDerivAt (P m) (x/P m x) x := by
  have hd : 0 < x^2-(m:ℝ)^2 := by nlinarith [Nat.cast_nonneg (α := ℝ) m]
  convert! ((hasDerivAt_pow 2 x).sub_const ((m:ℝ)^2)).sqrt hd.ne' using 1
  unfold P
  norm_num
  ring

theorem H_der (h : (m:ℝ) < x) :
    HasDerivAt (H m) (-(x*(x^2+2*(m:ℝ)^2))/(2*(P m x)^5)) x := by
  have hp := p_pos h
  have hn : 2*P m x^3 ≠ 0 := by positivity
  convert! (hasDerivAt_pow 2 x).div (((p_der h).pow 3).const_mul 2) hn using 1
  norm_num
  field_simp
  have he : (m:ℝ)^2 = x^2 - P m x^2 := by linarith [p_sq h]
  rw [he]
  ring

theorem rotate_nonzero (h : (m:ℝ) < x) (θ : ℝ) :
    0 < xcoord (P m x) (H m x) θ^2 + sin θ^2 := by
  rw [← rot_sq θ]
  exact Complex.normSq_pos.mpr (Complex.mem_slitPlane_iff_arg.mp (safe (p_pos h) (H m x) θ)).2

theorem speed_id (h : (m:ℝ) < x) (θ : ℝ) :
    P m x * speed m 1 x θ - x/P m x*sin θ*cos θ +
       (-(x*(x^2+2*(m:ℝ)^2))/(2*P m x^5))*sin θ^2 =
    P m x/x * ((xcoord (P m x) (H m x) θ)^2+sin θ^2-V m x*sin θ^2) := by
  have hx := x_pos h
  have hp := p_pos h
  rw [speed_form,one_mul]
  have hd : x-(m:ℝ)^2/x = P m x^2/x := by rw [p_sq h]; field_simp
  rw [hd]
  have he : x^2+2*(m:ℝ)^2 = 3*x^2-2*P m x^2 := by linarith [p_sq h]
  have he' : 3*x^2+4*(m:ℝ)^2 = 7*x^2-4*P m x^2 := by linarith [p_sq h]
  unfold xcoord H V
  rw [he,he']
  field_simp
  ring

theorem beta_der (h : (m:ℝ) < x) (hf : solves m f x) :
    HasDerivAt (beta m f) (P m x/x*(1-V m x*sin (beta m f x)^2)) x := by
  have hd := tilt_deriv hf (p_der h) (H_der h) (p_pos h)
  have hn := rotate_nonzero h (f x)
  unfold beta
  convert! hd using 1
  rw [tilt_sq (p_pos h),speed_id h]
  field_simp

theorem beta_cont {S : Set ℝ} (hf : ContinuousOn f S)
    (h : ∀ x ∈ S, (m:ℝ) < x) : ContinuousOn (beta m f) S :=
  tilt_cont (fun _ hx => (p_der (h _ hx)).continuousAt.continuousWithinAt)
    (fun _ hx => (H_der (h _ hx)).continuousAt.continuousWithinAt) hf
    (fun _ hx => p_pos (h _ hx))

end PlanarAnnulus.Phase
end
end

-- Barrier.lean
section

/-! # Scalar comparison with continuous endpoints
The competing fields can be singular at the left endpoint. Only the
larger field needs a bounded Lipschitz coefficient on the interval. -/
noncomputable section
namespace PlanarAnnulus.Phase
open Real Set Filter Topology Shoot Turn
set_option maxHeartbeats 1000000

variable {a b x y C : ℝ} {m : ℕ} {f g : ℝ → ℝ}

theorem barrier (hab : a ≤ b) (hc : ContinuousOn f (Icc a b)) (ha : f a ≤ 0)
    (hd : ∀ x ∈ Ioo a b, 0 < f x → ∃ d, HasDerivAt f d x ∧ d ≤ C*f x) : f b ≤ 0 := by
  let S := {x ∈ Icc a b | f x ≤ 0}
  have hcs : IsClosed S := isClosed_Icc.isClosed_le hc continuousOn_const
  have hs : IsCompact S := isCompact_Icc.of_isClosed_subset hcs (fun _ hx => hx.1)
  obtain ⟨z,hz,hmax⟩ := hs.exists_isGreatest ⟨a,⟨le_rfl,hab⟩,ha⟩
  let F := fun t => f t * Real.exp (-(C*t))
  have hFc : ContinuousOn F (Icc z b) :=
    (hc.mono (Icc_subset_Icc hz.1.1 le_rfl)).mul (by fun_prop)
  have hFd (t : ℝ) (ht : t ∈ Ioo z b) : ∃ d, HasDerivAt F d t ∧ d ≤ 0 := by
    have hh : t ∈ Ioo a b := ⟨hz.1.1.trans_lt ht.1,ht.2⟩
    have hp : 0 < f t := lt_of_not_ge fun hn => (not_le.mpr ht.1)
      (hmax (show t ∈ S from ⟨Ioo_subset_Icc_self hh,hn⟩))
    obtain ⟨d,H,hd⟩ := hd t hh hp
    refine ⟨_,H.mul (((hasDerivAt_id' t).const_mul C).neg.exp),?_⟩
    simp only [Pi.neg_apply,mul_one]
    nlinarith only [mul_le_mul_of_nonneg_right hd (Real.exp_pos (-(C*t))).le]
  have hm : AntitoneOn F (Icc z b) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc _ _) hFc
    · rw [interior_Icc]
      intro t ht
      obtain ⟨_,H,_⟩ := hFd t ht
      exact H.differentiableAt.differentiableWithinAt
    · rw [interior_Icc]
      intro t ht
      obtain ⟨_,H,h⟩ := hFd t ht
      exact H.deriv.trans_le h
  have h1 := hm (show z ∈ Icc z b from ⟨le_rfl,hz.1.2⟩)
    (show b ∈ Icc z b from ⟨hz.1.2,le_rfl⟩) hz.1.2
  have h2 : F z ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hz.2 (Real.exp_pos _).le
  exact nonpos_of_mul_nonpos_left (h1.trans h2) (Real.exp_pos _)

theorem compare (hab : a ≤ b) (hf : ContinuousOn f (Icc a b)) (hg : ContinuousOn g (Icc a b))
    (ha : f a ≤ g a)
    (hd : ∀ x ∈ Ioo a b, g x < f x → ∃ u v, HasDerivAt f u x ∧ HasDerivAt g v x ∧
      u-v ≤ C*(f x-g x)) : f b ≤ g b := by
  apply sub_nonpos.mp
  refine barrier (f := f - g) (C := C) hab (hf.sub hg) (sub_nonpos.mpr ha) ?_
  intro x hx hx'
  obtain ⟨u,v,hu,hv,he⟩ := hd x hx (sub_pos.mp hx')
  exact ⟨_,hu.sub hv,he⟩

theorem speed_comparison (ha : 0 < a) (hab : a ≤ b) (m : ℕ)
    (hf : ContinuousOn f (Icc a b)) (hg : ContinuousOn g (Icc a b))
    (hf' : ∀ x ∈ Ioo a b, solves m f x)
    (hg' : ∀ x ∈ Ioo a b, solves m g x)
    (h : f a ≤ g a) : f b ≤ g b := by
  have hz : ∀ s ∈ Icc a b, id s ≠ (0:ℝ) := fun s hs => (ha.trans_le hs.1).ne'
  have hc : ContinuousOn (coeff m 1) (Icc a b) :=
    (continuousOn_const.mul continuousOn_id).sub (continuousOn_const.div continuousOn_id hz)
  obtain ⟨w,_,hw⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hab) hc.abs
  refine compare (C := |coeff m 1 w| * 2) hab hf hg h ?_
  intro x hx he
  refine ⟨_,_,hf' x hx,hg' x hx,?_⟩
  rw [speed,speed,add_sub_add_left_eq_sub,← mul_sub]
  apply (le_abs_self _).trans
  rw [abs_mul,mul_assoc]
  have ht := cos_sq_lip (f x) (g x)
  rw [abs_of_pos (sub_pos.mpr he)] at ht
  exact mul_le_mul (hw (Ioo_subset_Icc_self hx)) ht (abs_nonneg _) (abs_nonneg _)

theorem sin_lip (x y : ℝ) : |sin x^2-sin y^2| ≤ 2*|x-y| := by
  rw [show sin x^2-sin y^2 = -(cos x^2-cos y^2) by
    linarith [sin_sq_add_cos_sq x,sin_sq_add_cos_sq y],abs_neg]
  exact cos_sq_lip x y

def flow (m : ℕ) (x θ : ℝ) := P m x/x*(1-V m x*sin θ^2)

theorem flow_comparison (ha : (m:ℝ) < a) (hab : a ≤ b)
    (hf : ContinuousOn f (Icc a b)) (hg : ContinuousOn g (Icc a b))
    (hf' : ∀ x ∈ Ioo a b, ∃ d, HasDerivAt f d x ∧ d ≤ flow m x (f x))
    (hg' : ∀ x ∈ Ioo a b, HasDerivAt g (flow m x (g x)) x)
    (h : f a ≤ g a) : f b ≤ g b := by
  have hp (t : ℝ) (ht : t ∈ Icc a b) := ha.trans_le ht.1
  have hv : ContinuousOn (fun t => P m t/t*V m t) (Icc a b) := by
    have hz : ∀ t ∈ Icc a b, 0 < t := fun _ ht => x_pos (hp _ ht)
    have hP : ContinuousOn (P m) (Icc a b) :=
      fun _ ht => (p_der (hp _ ht)).continuousAt.continuousWithinAt
    have hz' : ∀ t ∈ Icc a b, 0 < P m t := fun _ ht => p_pos (hp _ ht)
    unfold V
    fun_prop (disch := intro t ht; have htx := hz t ht; have htp := hz' t ht; positivity)
  obtain ⟨w,hw,hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hab) hv
  refine compare (C := P m w/w*V m w*2) hab hf hg h ?_
  intro t ht he
  obtain ⟨d,hd,hu⟩ := hf' t ht
  refine ⟨_,_,hd,hg' t ht,?_⟩
  have ht' := Ioo_subset_Icc_self ht
  have h1 := (mul_pos (div_pos (p_pos (hp t ht')) (x_pos (hp t ht'))) (V_pos (hp t ht'))).le
  have h2 := sin_lip (g t) (f t)
  rw [abs_sub_comm (g t) (f t), abs_of_pos (sub_pos.mpr he)] at h2
  calc
    _ ≤ flow m t (f t)-flow m t (g t) := by linarith only [hu]
    _ = P m t/t*V m t*(sin (g t)^2-sin (f t)^2) := by unfold flow; ring
    _ ≤ P m t/t*V m t*(2*(f t-g t)) :=
      mul_le_mul_of_nonneg_left ((le_abs_self _).trans h2) h1
    _ ≤ P m w/w*V m w*2*(f t-g t) := by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hmax ht') (by norm_num))
        (sub_nonneg.mpr he.le)

end PlanarAnnulus.Phase
end
end

-- Quarter.lean
section

/-!
# Calibrating the derivative phase

The regular solution fixes the phase modulo 2π at infinity. A one-sided
potential estimate suffices to determine the relevant branch. The strict
quarter shift follows without a count of zeros of neighboring Bessel orders.
-/
noncomputable section
namespace PlanarAnnulus.Phase
open Real Set Filter Topology Shoot Turn _root_.PlanarAnnulus.Action
set_option maxHeartbeats 1100000

/-- Data to be obtained from a regular Bessel solution. The last field
is only the cosine of a phase difference, with no branch assumed. -/
structure Ray (m : ℕ) where
  f : ℝ → ℝ
  ode : ∀ x, 0 < x → solves m f x
  before : ∀ x ∈ Ioc 0 (m:ℝ), -Real.pi < f x ∧ f x ≤ 0
  small : m = 0 → Tendsto (beta m f) (𝓝[>] 0) (𝓝 0)
  far : Tendsto (fun x => cos (beta m f x-time m x+Real.pi/4)) atTop (𝓝 1)

variable {a b x y : ℝ} {m : ℕ}

theorem time_unit (m : ℕ) : ∃ a : ℝ, (m:ℝ) < a ∧ time m a = 1 := by
  let b := 4*(m:ℝ)+4
  have hm : 0 ≤ (m:ℝ) := Nat.cast_nonneg _
  have hb : (m:ℝ) < b := by unfold b; linarith
  have hp := p_pos hb
  have h1 : b-(m:ℝ) ≤ P m b := by
    apply le_of_sq_le_sq _ hp.le
    nlinarith [p_sq hb,mul_le_mul_of_nonneg_left hb.le hm]
  have ht : 1 ≤ time m b := by
    rw [action_eq (x_pos hb).le,U]
    have h2 : arctan (P m b / m) ≤ 2 :=
      (arctan_lt_pi_div_two _).le.trans (by linarith [Real.pi_lt_four])
    have h3 := mul_le_mul_of_nonneg_left h2 hm
    have h4 : b = 4*(m:ℝ)+4 := rfl
    linarith only [hm,h1,h3,h4]
  have he : time m m = 0 := action_zero le_rfl
  have hu : (1:ℝ) ∈ Icc (time m m) (time m b) := ⟨by linarith,ht⟩
  obtain ⟨a,hA,h⟩ := intermediate_value_Icc hb.le
    ((action_cont m).mono (fun _ hs => hm.trans hs.1)) hu
  exact ⟨a,hA.1.lt_of_ne (fun hma => by rw [← hma] at h; linarith),h⟩

namespace Ray

variable (R : Ray m)

def lag (x : ℝ) := beta m R.f x - time m x

theorem dB (hx : (m:ℝ) < x) :
    HasDerivAt (beta m R.f) (flow m x (beta m R.f x)) x :=
  beta_der hx (R.ode x (x_pos hx))

theorem dLag (hx : (m:ℝ) < x) :
    HasDerivAt R.lag (-(P m x/x*V m x*sin (beta m R.f x)^2)) x := by
  convert! (R.dB hx).sub (time_der hx) using 1
  unfold flow
  ring

theorem dLag_nonpos (hx : (m:ℝ) < x) :
    -(P m x/x*V m x*sin (beta m R.f x)^2) ≤ 0 := by
  exact neg_nonpos.mpr (mul_nonneg
    (mul_pos (div_pos (p_pos hx) (x_pos hx)) (V_pos hx)).le (sq_nonneg _))

theorem lag_anti : AntitoneOn R.lag (Ioi (m:ℝ)) := by
  apply antitoneOn_of_deriv_nonpos (convex_Ioi _)
  · exact fun _ h => (R.dLag h).continuousAt.continuousWithinAt
  · rw [interior_Ioi]
    exact fun _ h => (R.dLag h).differentiableAt.differentiableWithinAt
  · rw [interior_Ioi]
    intro t ht
    rw [(R.dLag ht).deriv]
    exact dLag_nonpos R ht

theorem initial (ha : (m:ℝ) < a) :
    ∃ t ∈ Ioo (m:ℝ) a, -Real.pi < beta m R.f t := by
  rcases Nat.eq_zero_or_pos m with h|h
  · subst m
    norm_num at ha
    have hg := (R.small rfl).eventually (lt_mem_nhds (neg_neg_of_pos Real.pi_pos))
    obtain ⟨t,ht,hv⟩ := (hg.and (Ioo_mem_nhdsGT ha)).exists
    exact ⟨t,by simpa using hv,ht⟩
  have hm : (0:ℝ) < m := by exact_mod_cast h
  have hc : ContinuousAt R.f (m:ℝ) := (R.ode _ hm).continuousAt
  have hl := (R.before m ⟨hm,le_rfl⟩).1
  have hg : ∀ᶠ t in 𝓝[>] (m:ℝ), -Real.pi < R.f t :=
    hc.continuousWithinAt.tendsto.eventually (lt_mem_nhds hl)
  obtain ⟨t,ht,hv⟩ := (hg.and (Ioo_mem_nhdsGT ha)).exists
  exact ⟨t,hv,(tilt_first (p_pos hv.1) _ _).mpr ht⟩

theorem above_minus_pi (ha : (m:ℝ) < a) : -Real.pi ≤ beta m R.f a := by
  obtain ⟨t,ht,hg⟩ := R.initial ha
  refine flow_comparison (f := fun _ => -Real.pi) ht.1 ht.2.le continuousOn_const
    (fun x hx => (R.dB (ht.1.trans_le hx.1)).continuousAt.continuousWithinAt)
    ?_ (fun x hx => R.dB (ht.1.trans hx.1)) hg.le
  intro x hx
  have hp := ht.1.trans hx.1
  refine ⟨0,hasDerivAt_const _ _,?_⟩
  simp only [flow,sin_neg,sin_pi,neg_zero,zero_pow (by decide : 2 ≠ 0),mul_zero,
    sub_zero,mul_one]
  exact (div_pos (p_pos hp) (x_pos hp)).le

theorem lower (ha : (m:ℝ) < a) (hta : time m a = 1) (hab : a ≤ b) :
    -Real.pi-7/4 ≤ R.lag b := by
  let W := fun t => R.lag t - (3/4)/time m t
  have hd (t : ℝ) (h : (m:ℝ) < t) :
      HasDerivAt W ((P m t/t)*(3/(4*time m t^2)-V m t*sin (beta m R.f t)^2)) t := by
    have hp := action_pos h
    convert! (R.dLag h).sub ((hasDerivAt_const t ((3:ℝ)/4)).div (time_der h) hp.ne') using 1
    field_simp
    ring
  have hm : MonotoneOn W (Ioi (m:ℝ)) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ioi _)
    · exact fun t h => (hd t h).continuousAt.continuousWithinAt
    · rw [interior_Ioi]
      exact fun t h => (hd t h).differentiableAt.differentiableWithinAt
    · rw [interior_Ioi]
      intro t h
      rw [(hd t h).deriv]
      have hs : sin (beta m R.f t)^2 ≤ 1 := by
        linarith [sq_nonneg (cos (beta m R.f t)),sin_sq_add_cos_sq (beta m R.f t)]
      exact mul_nonneg (div_pos (p_pos h) (x_pos h)).le (sub_nonneg.mpr
        ((mul_le_of_le_one_right (V_pos h).le hs).trans (V_bound h (action_pos h) le_rfl)))
  have h := hm ha (ha.trans_le hab) hab
  have h1 : 0 ≤ (3/4)/time m b := div_nonneg (by norm_num) (action_pos (ha.trans_le hab)).le
  unfold W at h
  have h2 : -Real.pi-1 ≤ R.lag a := by
    unfold lag
    rw [hta]
    linarith only [R.above_minus_pi ha]
  rw [hta] at h
  linarith only [h,h1,h2]

/-- A phase error approaching a multiple of 2π can never have begun
below −π/4. Otherwise an entire tail would lie on a closed arc missing 1. -/
theorem quarter_le (hx : (m:ℝ) < x) : -Real.pi/4 ≤ R.lag x := by
  by_contra! h
  obtain ⟨a,ha,hta⟩ := time_unit m
  let lo := -Real.pi-7/4+Real.pi/4
  let hi := R.lag x+Real.pi/4
  have hhi : hi < 0 := by unfold hi; linarith
  have hlo : -(2*Real.pi) < lo := by unfold lo; linarith [Real.pi_gt_three]
  have hh (t : ℝ) (ht : max a x ≤ t) : R.lag t+Real.pi/4 ∈ Icc lo hi := by
    have ht1 := (max_le_iff.mp ht).1
    have ht2 := (max_le_iff.mp ht).2
    have h1 := R.lower ha hta ht1
    have h2 := R.lag_anti hx (hx.trans_le ht2) ht2
    exact ⟨by unfold lo;linarith,by unfold hi;linarith⟩
  have hn := hh (max a x) le_rfl
  obtain ⟨z,hz,hmax⟩ := isCompact_Icc.exists_isMaxOn
    (Set.nonempty_Icc.mpr (hn.1.trans hn.2)) Real.continuous_cos.continuousOn
  have he : 1 ≤ cos z := by
    apply le_of_tendsto R.far
    filter_upwards [eventually_ge_atTop (max a x)] with t ht
    exact hmax (hh t ht)
  have h0 : z = 0 := (Real.cos_eq_one_iff_of_lt_of_lt (hlo.trans_le hz.1)
    (hz.2.trans_lt (hhi.trans (by positivity)))).mp ((cos_le_one _).antisymm he)
  linarith [hz.2]

theorem quarter (hx : (m:ℝ) < x) : -Real.pi/4 < R.lag x := by
  refine (R.quarter_le hx).lt_of_ne ?_
  intro h
  have hc (y : ℝ) (hy : x < y) : R.lag y = -Real.pi/4 :=
    ((R.lag_anti hx (hx.trans hy) hy.le).trans_eq h.symm).antisymm (R.quarter_le (hx.trans hy))
  have hs (y : ℝ) (hy : x < y) : sin (beta m R.f y) = 0 := by
    have hm := hx.trans hy
    have hd : HasDerivAt R.lag 0 y := by
      apply (hasDerivAt_const y (-Real.pi/4)).congr_of_eventuallyEq
      filter_upwards [Ioi_mem_nhds hy] with t ht using hc t ht
    have he := (R.dLag hm).unique hd
    have hpos := mul_pos (div_pos (p_pos hm) (x_pos hm)) (V_pos hm)
    have ht : sin (beta m R.f y)^2 = 0 :=
      (mul_eq_zero.mp (neg_eq_zero.mp he)).resolve_left hpos.ne'
    exact sq_eq_zero_iff.mp ht
  let y := x+1
  have hy : x < y := by unfold y; linarith
  have hm := hx.trans hy
  have hd : HasDerivAt (fun s => sin (beta m R.f s)) 0 y := by
    apply (hasDerivAt_const y (0:ℝ)).congr_of_eventuallyEq
    filter_upwards [Ioi_mem_nhds hy] with t ht using hs t ht
  have he := (R.dB hm).sin.unique hd
  have hz := hs y hy
  have hn : cos (beta m R.f y) ≠ 0 := by
    intro he'
    have hsin := sin_sq_add_cos_sq (beta m R.f y)
    rw [hz,he'] at hsin
    norm_num at hsin
  have hp := div_pos (p_pos hm) (x_pos hm)
  simp only [flow,hz,zero_pow (by decide : 2 ≠ 0),mul_zero,sub_zero,mul_one] at he
  exact mul_ne_zero hn hp.ne' he

end Ray
end PlanarAnnulus.Phase
end
end

-- Bessel.lean
section


/-!
# The first positive derivative zero of the order-one Bessel function
Real entire series, derivative identities, and rational bounds.
-/
noncomputable section
open Set Filter Topology
open Finset (range sum_range_succ)
namespace PlanarAnnulus.Disk

def term (k n : ℕ) (y : ℝ) : ℝ :=
  (-y)^n / ((n.factorial : ℝ) * (n+k).factorial)

def T (k : ℕ) (y : ℝ) : ℝ := ∑' n : ℕ, term k n y

def J (x : ℝ) := x/2 * T 1 (x^2/4)
def J' (x : ℝ) := T 0 (x^2/4) - T 1 (x^2/4) / 2

variable {k n : ℕ} {x y R : ℝ}

theorem term_le (k n : ℕ) (h : |y| ≤ R) :
    ‖term k n y‖ ≤ R ^ n / (n.factorial : ℝ) := by
  have hf : (1:ℝ) ≤ (n+k).factorial := by exact_mod_cast (show 1 ≤ (n+k).factorial from Nat.factorial_pos (n+k))
  unfold term
  rw [Real.norm_eq_abs, abs_div, abs_pow, abs_neg, abs_of_pos
    (show 0 < (n.factorial : ℝ) * (n+k).factorial by positivity)]
  have hR := (abs_nonneg y).trans h
  refine div_le_div₀ (by positivity) (by gcongr) (by positivity) ?_
  exact le_mul_of_one_le_right (by positivity) hf

theorem term_summable (k : ℕ) (y : ℝ) : Summable (fun n => term k n y) :=
  .of_norm_bounded (Real.summable_pow_div_factorial |y|) (fun n => term_le k n le_rfl)

theorem shift (k : ℕ) (y : ℝ) :
    T k y = term k 0 y + ∑' n : ℕ, term k (n+1) y := by
  simpa [T] using ((term_summable k y).sum_add_tsum_nat_add 1).symm

theorem term_deriv (k n : ℕ) (y : ℝ) :
    HasDerivAt (term k (n+1)) (-term (k+1) n y) y := by
  have h := (((hasDerivAt_id' y).neg).pow (n+1)).div_const
    (((n+1).factorial:ℝ) * (n+1+k).factorial)
  convert! h using 1
  simp only [term, Pi.neg_apply, Nat.add_sub_cancel, Nat.factorial_succ,
    show n+1+k = n+(k+1) from by omega, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  field_simp


theorem T_deriv (k : ℕ) (y : ℝ) : HasDerivAt (T k) (-T (k+1) y) y := by
  let R := |y|+1
  have hy : y ∈ Ioo (-R) R := abs_lt.mp (by dsimp [R]; linarith)
  have hsum : Summable (fun n => term k (n+1) y) :=
    (summable_nat_add_iff 1).mpr (term_summable k y)
  have h := hasDerivAt_tsum_of_isPreconnected
    (g:=fun n => term k (n+1)) (g':=fun n z => -term (k+1) n z)
    (Real.summable_pow_div_factorial R) isOpen_Ioo isPreconnected_Ioo
    (fun n z _ => term_deriv k n z)
    (fun n z hz => by rw [norm_neg]; exact term_le _ _ (abs_lt.mpr hz).le)
    hy hsum hy
  have he : T k = fun z => term k 0 0 + ∑' n : ℕ, term k (n+1) z := by
    funext z
    rw [shift]
    simp [term]
  rw [he]
  simpa [T, tsum_neg] using h.const_add (term k 0 0)

theorem T_cont (k : ℕ) : Continuous (T k) :=
  continuous_iff_continuousAt.mpr fun x => (T_deriv k x).continuousAt

theorem contiguous (y : ℝ) : T 0 y = T 1 y - y * T 2 y := by
  have he : ∀ n : ℕ, term 0 (n+1) y - term 1 (n+1) y = (-y) * term 2 n y := by
    intro n
    unfold term
    rw [Nat.add_zero, show n+2 = n+1+1 by rfl, pow_succ]
    simp only [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    field_simp; ring

  have hs (k : ℕ) : Summable (fun n => term k (n+1) y) :=
    (summable_nat_add_iff 1).mpr (term_summable k y)
  have hsum : (∑' n, (term 0 (n+1) y - term 1 (n+1) y)) =
      ∑' n, (-y)*term 2 n y := tsum_congr he
  rw [(hs 0).tsum_sub (hs 1), tsum_mul_left] at hsum
  rw [shift 0, shift 1]
  have eq0 : term 0 0 y = term 1 0 y := by norm_num [term]
  change _ = _ - y * (∑' n, term 2 n y)
  linarith

theorem J_deriv (x : ℝ) : HasDerivAt J (J' x) x := by
  have hy := (hasDerivAt_pow 2 x).div_const 4
  have h := ((hasDerivAt_id' x).div_const 2).mul ((T_deriv 1 (x^2/4)).comp x hy)
  convert! h using 1
  unfold J'
  rw [contiguous]
  norm_num; ring


theorem J_second (hx : 0 < x) :
    HasDerivAt J' ((1/x^2 - 1)*J x - J' x / x) x := by
  have hy := (hasDerivAt_pow 2 x).div_const 4
  have h := ((T_deriv 0 (x^2/4)).comp x hy).sub
    (((T_deriv 1 (x^2/4)).comp x hy).div_const 2)
  convert! h using 1
  unfold J J'
  rw [contiguous]
  norm_num
  field_simp; ring


theorem J_cont : Continuous J := continuous_iff_continuousAt.mpr fun x => (J_deriv x).continuousAt
theorem J'_cont : Continuous J' := by
  unfold J'
  have h0 := T_cont 0
  have h1 := T_cont 1
  exact (h0.comp (by fun_prop : Continuous fun x : ℝ => x^2/4)).sub
    ((h1.comp (by fun_prop : Continuous fun x : ℝ => x^2/4)).div_const 2)

/-- Absolute coefficients on the relevant unit interval in the power variable. -/
def coef (k : ℕ) (y : ℝ) (n : ℕ) : ℝ :=
  y^n / ((n.factorial:ℝ) * (n+k).factorial)

theorem coef_anti (k : ℕ) (hy : y ∈ Icc 0 1) : Antitone (coef k y) := by
  have hy0 := hy.1
  apply antitone_nat_of_succ_le
  intro n
  unfold coef
  have hs : y^(n+1) ≤ y^n := by
    rw [pow_succ]
    exact mul_le_of_le_one_right (by positivity) hy.2
  refine div_le_div₀ (by positivity) hs (by positivity) ?_
  gcongr <;> omega

theorem coef_sum (k : ℕ) (y : ℝ) :
    Tendsto (fun n => ∑ i ∈ range n, (-1:ℝ)^i * coef k y i) atTop (𝓝 (T k y)) := by
  have he : (fun n => (-1:ℝ)^n * coef k y n) = fun n => term k n y := by
    funext n
    unfold term coef
    rw [show -y=(-1)*y by ring, mul_pow, mul_div_assoc]
  simp_rw [show ∀ n, (-1:ℝ)^n * coef k y n = term k n y from congrFun he]
  exact (term_summable k y).tendsto_sum_tsum_nat

theorem T1_pos (hy : y ∈ Icc 0 1) : 0 < T 1 y := by
  have h := (coef_anti 1 hy).alternating_series_le_tendsto (coef_sum 1 y) 1
  norm_num [coef, sum_range_succ, Nat.factorial] at h
  linarith [hy.2]

theorem T2_pos (hy : y ∈ Icc 0 1) : 0 < T 2 y := by
  have h := (coef_anti 2 hy).alternating_series_le_tendsto (coef_sum 2 y) 1
  norm_num [coef, sum_range_succ, Nat.factorial] at h
  linarith [hy.2]

theorem J_pos (hx : x ∈ Ioc 0 2) : 0 < J x := by
  have hy : x^2/4 ∈ Icc (0:ℝ) 1 := ⟨by positivity, by nlinarith [hx.1,hx.2]⟩
  exact mul_pos (half_pos hx.1) (T1_pos hy)

theorem xJ'_le (hx : x ∈ Ioc 0 2) : x * J' x ≤ J x := by
  have hy : x^2/4 ∈ Icc (0:ℝ) 1 := ⟨by positivity, by nlinarith [hx.1,hx.2]⟩
  unfold J J'
  rw [contiguous]
  have hh := mul_nonneg (pow_nonneg hx.1.le 3) (T2_pos hy).le
  nlinarith only [hh]

theorem J'_positive (hx : x^2 ≤ 27/8) : 0 < J' x := by
  let y := x^2/4
  have h0 : 0 ≤ y := by dsimp [y]; positivity
  have h1 : y ≤ 27/32 := by dsimp [y]; linarith
  have hy : y ∈ Icc (0:ℝ) 1 := ⟨h0, by linarith⟩
  have hlo := (coef_anti 0 hy).alternating_series_le_tendsto (coef_sum 0 y) 2
  have hhi := (coef_anti 1 hy).tendsto_le_alternating_series (coef_sum 1 y) 2
  norm_num [coef, sum_range_succ, Nat.factorial] at hlo hhi
  have hc : y^3 ≤ (27/32:ℝ)^3 := by gcongr
  have hd : y^4 ≤ (27/32:ℝ)^4 := by gcongr
  change 0 < T 0 y - T 1 y / 2
  linarith only [hlo,hhi,h1,hc,hd,sq_nonneg (y-27/32)]

theorem J'_negative_two : J' 2 < 0 := by
  have hy : (1:ℝ) ∈ Icc 0 1 := ⟨zero_le_one, le_rfl⟩
  have hhi := (coef_anti 0 hy).tendsto_le_alternating_series (coef_sum 0 1) 1
  have hlo := (coef_anti 1 hy).alternating_series_le_tendsto (coef_sum 1 1) 2
  norm_num [coef, sum_range_succ, Nat.factorial] at hlo hhi
  unfold J'
  norm_num
  linarith

def roots := {x : ℝ | 0 < x ∧ J' x = 0}
def alpha := sInf roots

theorem alpha_spec : IsLeast roots alpha ∧ alpha < 2 ∧ 27 / 8 < alpha ^ 2 := by
  have h0 := J'_positive (show (0:ℝ)^2 ≤ 27/8 by norm_num)
  have h2 := J'_negative_two
  obtain ⟨x,hx,hz⟩ := intermediate_value_Icc' (show (0:ℝ) ≤ 2 by norm_num)
    J'_cont.continuousOn (show (0:ℝ) ∈ Icc (J' 2) (J' 0) from ⟨h2.le,h0.le⟩)
  let A := Icc (0:ℝ) 2 ∩ {x : ℝ | J' x = 0}
  have hc : IsCompact A := isCompact_Icc.inter_right (isClosed_eq J'_cont continuous_const)
  obtain ⟨a, ⟨ha, he⟩, hl⟩ := hc.exists_isLeast (show A.Nonempty from ⟨x,hx,hz⟩)
  change J' a = 0 at he
  have ha0 : 0 < a := lt_of_le_of_ne ha.1 (by rintro rfl; linarith)
  have ha2 : a < 2 := lt_of_le_of_ne ha.2 (by rintro rfl; linarith)
  have hlea : IsLeast roots a := by
    refine ⟨⟨ha0,he⟩, ?_⟩
    rintro t ⟨ht,htz⟩
    rcases le_total t 2 with h | h
    · exact hl ⟨⟨ht.le,h⟩,htz⟩
    · exact ha2.le.trans h
  have hα : alpha = a := hlea.csInf_eq
  rw [hα]
  exact ⟨hlea, ha2, lt_of_not_ge fun h => (J'_positive h).ne' he⟩

theorem J'_initial (hx : x ∈ Ioc 0 alpha) : 0 ≤ J' x := by
  by_contra! hneg
  have h0 := J'_positive (show (0:ℝ)^2 ≤ 27/8 by norm_num)
  obtain ⟨t,ht,he⟩ := intermediate_value_Icc' hx.1.le J'_cont.continuousOn
    (show (0:ℝ) ∈ Icc (J' x) (J' 0) from ⟨hneg.le,h0.le⟩)
  have ht0 : 0 < t := lt_of_le_of_ne ht.1 (by rintro rfl; linarith)
  have htx : t < x := lt_of_le_of_ne ht.2 (by rintro rfl; linarith)
  exact (not_lt.mpr (alpha_spec.1.2 (show t ∈ roots from ⟨ht0, he⟩))) (htx.trans_le hx.2)

theorem first_zero_deriv :
    IsLeast {x : ℝ | 0 < x ∧ deriv J x = 0} alpha := by
  simp_rw [show ∀ x, deriv J x = J' x from fun x => (J_deriv x).deriv]
  exact alpha_spec.1

end PlanarAnnulus.Disk


namespace PlanarAnnulus.Disk

theorem J_complex (x : ℝ) : (J x : ℂ) = Complex.besselJ 1 (x:ℂ) := by
  unfold J T Complex.besselJ
  rw [Complex.cpow_one, Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_ofNat,
    Complex.ofReal_tsum, Complex.regularizedHGFun, FormalMultilinearSeries.sum]
  congr 1
  refine tsum_congr ?_
  intro n
  have hg : Complex.Gamma ((1:ℂ)+1+n) = ((n+1).factorial : ℂ) := by
    rw [show (1:ℂ)+1+n = ((↑(n+1) : ℂ)+1) by push_cast; ring]
    exact Complex.Gamma_nat_eq_factorial _
  rw [Complex.regularizedHGFunSeries,FormalMultilinearSeries.ofScalars_apply_eq,
    smul_eq_mul]
  have hc : Complex.regularizedHGFunCoeff 0 {(1:ℂ)+1} n =
      1 / ((n.factorial : ℂ) * ((n+1).factorial : ℂ)) := by
    simp only [Complex.regularizedHGFunCoeff,Multiset.map_zero,Multiset.prod_zero,
      Multiset.map_singleton,Multiset.prod_singleton,hg]
  rw [hc]
  unfold term
  push_cast
  rw [show -((x:ℂ)/2)^2 = -((x:ℂ)^2/4) by ring]
  ring

theorem T₂_le_T₁ {y : ℝ} (hy : y ∈ Icc 0 1) : T 2 y ≤ T 1 y := by
  have hl := (coef_anti 1 hy).alternating_series_le_tendsto (coef_sum 1 y) 1
  have hu := (coef_anti 2 hy).tendsto_le_alternating_series (coef_sum 2 y) 0
  norm_num [coef, sum_range_succ, Nat.factorial] at hl hu
  linarith [hy.2]

theorem xJ'_lower {x : ℝ} (hx : x ∈ Ioc 0 2) :
    (1-x^2/2) * J x ≤ x * J' x := by
  have hy : x^2/4 ∈ Icc (0:ℝ) 1 := ⟨by positivity, by nlinarith [hx.1,hx.2]⟩
  unfold J J'
  rw [contiguous]
  nlinarith only [mul_le_mul_of_nonneg_left (T₂_le_T₁ hy) (pow_nonneg hx.1.le 3)]

end PlanarAnnulus.Disk

end
end

-- IntegerBessel.lean
section


/-!
# Regular integer Bessel functions
Real series normalization, adjacency relations, differential equation and initial signs.
-/
noncomputable section
open Set Filter Topology
open Finset (sum_range_succ)
namespace PlanarAnnulus.Disk

def Jm (m : ℕ) (x : ℝ) := (x/2)^m * T m (x^2/4)
def Dm (m : ℕ) (x : ℝ) := (m:ℝ)/x*Jm m x - Jm (m+1) x

theorem T_adjacent (m : ℕ) (y : ℝ) :
    T m y = ((m:ℝ)+1)*T (m+1) y-y*T (m+2) y := by
  have he : ∀ n : ℕ, term m (n+1) y - ((m:ℝ)+1)*term (m+1) (n+1) y =
      (-y)*term (m+2) n y := by
    intro n
    unfold term
    rw [show n+1+m = n+m+1 by omega,show n+1+(m+1) = n+m+1+1 by omega,
      show n+(m+2) = n+m+1+1 by omega,pow_succ]
    simp only [Nat.factorial_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_one]
    field_simp; ring

  have hs (k : ℕ) : Summable (fun n => term k (n+1) y) :=
    (summable_nat_add_iff 1).mpr (term_summable k y)
  have htt : (∑' n, (term m (n+1) y - ((m:ℝ)+1)*term (m+1) (n+1) y)) =
      ∑' n, (-y)*term (m+2) n y := tsum_congr he
  rw [(hs m).tsum_sub ((hs (m+1)).mul_left _),tsum_mul_left,tsum_mul_left] at htt
  have h0 : term m 0 y = ((m:ℝ)+1)*term (m+1) 0 y := by
    simp only [term,pow_zero,Nat.zero_add,Nat.factorial_zero,Nat.cast_one,one_mul,
      Nat.factorial_succ,Nat.cast_mul,Nat.cast_add]
    field_simp
  rw [shift m,shift (m+1)]
  change _ = _ - y*(∑' n,term (m+2) n y)
  linarith only [htt,h0]

theorem Jm_cont (m : ℕ) : Continuous (Jm m) :=
  (show Continuous (fun x : ℝ => (x/2)^m) by fun_prop).mul
    ((T_cont m).comp (show Continuous (fun x : ℝ => x^2/4) by fun_prop))

theorem Jm_zero (x : ℝ) : Jm 0 x = T 0 (x^2/4) := by simp [Jm]
theorem Jm_one (x : ℝ) : Jm 1 x = J x := by simp [Jm,J]
theorem Dm_zero (x : ℝ) : Dm 0 x = -Jm 1 x := by simp [Dm]

theorem Jm_adjacent (m : ℕ) (x : ℝ) :
    x/2*(Jm m x+Jm (m+2) x) = ((m:ℝ)+1)*Jm (m+1) x := by
  unfold Jm
  rw [T_adjacent m, pow_succ _ (m+1),pow_succ _ m]
  ring

theorem Dm_succ (m : ℕ) {x : ℝ} (hx : 0 < x) :
    Dm (m+1) x = Jm m x - ((m:ℝ)+1)/x*Jm (m+1) x := by
  unfold Dm
  push_cast
  field_simp
  linarith only [Jm_adjacent m x]

theorem Jm_deriv (m : ℕ) {x : ℝ} (hx : 0 < x) : HasDerivAt (Jm m) (Dm m x) x := by
  have hd := ((hasDerivAt_id' x).div_const 2).pow m
  have ht := (T_deriv m (x^2/4)).comp x ((hasDerivAt_pow 2 x).div_const 4)
  convert! hd.mul ht using 1
  unfold Dm Jm
  cases m with
  | zero => norm_num; ring
  | succ m =>
    simp only [Nat.add_sub_cancel,Nat.cast_add,Nat.cast_one,
      pow_succ _ (m+1),pow_succ _ m]
    norm_num
    field_simp; ring


theorem Dm_deriv (m : ℕ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (Dm m) (((m:ℝ)^2/x^2-1)*Jm m x - Dm m x/x) x := by
  have hd := ((hasDerivAt_const x (m:ℝ)).div (hasDerivAt_id' x) hx.ne').mul (Jm_deriv m hx)
  have he := Jm_deriv (m+1) hx
  rw [Dm_succ m hx] at he
  convert! hd.sub he using 1
  simp only [Dm,Pi.div_apply]
  field_simp; ring


theorem Jm_ODE (m : ℕ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun t => t*Dm m t) (((m:ℝ)^2-x^2)/x*Jm m x) x := by
  convert! (hasDerivAt_id' x).mul (Dm_deriv m hx) using 1
  field_simp; ring


theorem T_basic (m : ℕ) {y : ℝ} (hy : y ∈ Icc 0 1) :
    (((m:ℝ)+1)-y)/((m+1).factorial:ℝ) ≤ T m y ∧ T m y ≤ 1/(m.factorial:ℝ) := by
  have hl := (coef_anti m hy).alternating_series_le_tendsto (coef_sum m y) 1
  have hu := (coef_anti m hy).tendsto_le_alternating_series (coef_sum m y) 0
  norm_num [coef,sum_range_succ,Nat.add_comm 1 m] at hl hu
  refine ⟨?_,by simpa [one_div] using hu⟩
  rw [Nat.factorial_succ] at hl ⊢
  push_cast at hl ⊢
  field_simp at hl ⊢
  linarith only [hl]

theorem T_init (m : ℕ) {x : ℝ} (hx : 0 < x) (hx' : x ≤ 1) :
    0 < T m (x^2/4) := by
  have hy : x^2/4 ∈ Icc (0:ℝ) 1 := ⟨by positivity, by nlinarith⟩
  refine lt_of_lt_of_le ?_ (T_basic m hy).1
  exact div_pos (by nlinarith [(Nat.cast_nonneg (α:=ℝ) m)]) (by positivity)

theorem Jm_init (m : ℕ) {x : ℝ} (hx : 0 < x) (hx' : x ≤ 1) :
    0 < Jm m x := mul_pos (pow_pos (half_pos hx) m) (T_init m hx hx')

theorem Dm_init (m : ℕ) (hm : 0 < m) {x : ℝ} (hx : 0 < x) (hx' : x ≤ 1) :
    0 < Dm m x := by
  have hy : x^2/4 ∈ Icc (0:ℝ) 1 := ⟨by positivity, by nlinarith⟩
  have hm1 : (1:ℝ) ≤ m := by exact_mod_cast hm
  have hL := (T_basic m hy).1
  have hU := (T_basic (m+1) hy).2
  have hT := T_init m hx hx'
  have hh : T (m+1) (x^2/4) ≤ T m (x^2/4) := by
    apply hU.trans
    apply le_trans _ hL
    exact div_le_div_of_nonneg_right (by nlinarith) (by positivity)
  have he : Dm m x = (x/2)^m / x * ((m:ℝ)*T m (x^2/4) - x^2/2*T (m+1) (x^2/4)) := by
    rw [Dm,Jm,Jm,pow_succ]
    field_simp; ring

  rw [he]
  apply mul_pos (by positivity)
  have h1 : x^2/2 < (m:ℝ) := by nlinarith
  exact sub_pos.mpr ((mul_le_mul_of_nonneg_left hh (by positivity)).trans_lt
    (mul_lt_mul_of_pos_right h1 hT))

theorem Jm_zero_value : Jm 0 0 = 1 := by
  rw [Jm_zero]
  norm_num
  rw [shift]
  simp [term]

theorem Jm_zero_deriv (x : ℝ) : HasDerivAt (Jm 0) (-Jm 1 x) x := by
  have h : Jm 0 = fun t => T 0 (t^2/4) := funext Jm_zero
  rw [h,Jm_one]
  convert! (T_deriv 0 (x^2/4)).comp x ((hasDerivAt_pow 2 x).div_const 4) using 1
  norm_num [J]; ring


end PlanarAnnulus.Disk
end
end

-- DiskRange.lean
section


/-!
# No common positive zero and initial signs through the turning point
The regular flux increases while the regular solution is positive and x ≤ m.
A finite-interval energy multiplier rules out simultaneous vanishing everywhere else.
-/
noncomputable section
open Real Set Filter Topology
namespace PlanarAnnulus.Disk

theorem T_zero (k : ℕ) : T k 0 = 1/(k.factorial:ℝ) := by
  rw [shift]
  simp [term]

def flux (m : ℕ) (x : ℝ) := x*Dm m x

theorem flux_pos_on (m : ℕ) (hm : 0 < m) {x : ℝ} (h1 : 1 ≤ x) (hx : x ≤ (m:ℝ))
    (hp : ∀ y ∈ Ioo 1 x, 0 < Jm m y) : 0 < flux m x := by
  have hh : MonotoneOn (flux m) (Icc 1 x) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
    · intro y hy
      exact (Jm_ODE m (zero_lt_one.trans_le hy.1)).continuousAt.continuousWithinAt
    · rw [interior_Icc]
      exact fun y h => (Jm_ODE m (zero_lt_one.trans h.1)).differentiableAt.differentiableWithinAt
    · rw [interior_Icc]
      intro y hy
      have h0 := zero_lt_one.trans hy.1
      change 0 ≤ deriv (fun t => t*Dm m t) y
      rw [(Jm_ODE m h0).deriv]
      exact mul_nonneg (div_nonneg (by nlinarith [hy.2]) h0.le) (hp y hy).le
  have hinit : 0 < flux m 1 := mul_pos zero_lt_one (Dm_init m hm zero_lt_one le_rfl)
  exact hinit.trans_le (hh ⟨le_rfl,h1⟩ ⟨h1,le_rfl⟩ h1)

theorem Jm_range (m : ℕ) {x : ℝ} (hx : x ∈ Ioc 0 (m:ℝ)) : 0 < Jm m x := by
  have hm' := hx.1.trans_le hx.2
  have hm : 0 < m := by exact_mod_cast hm'
  rcases le_or_gt x 1 with h | h
  · exact Jm_init m hx.1 h
  by_contra! hneg
  let S := Icc (1:ℝ) x ∩ {y | Jm m y ≤ 0}
  have hcomp : IsCompact S := isCompact_Icc.inter_right
    (isClosed_le (Jm_cont m) continuous_const)
  obtain ⟨t,⟨ht,he⟩,hle⟩ := hcomp.exists_isLeast (show S.Nonempty from ⟨x,⟨h.le,le_rfl⟩,hneg⟩)
  have hpos : ∀ y ∈ Ioo 1 t, 0 < Jm m y := by
    intro y hy
    exact lt_of_not_ge fun h' => hy.2.not_ge (hle ⟨⟨hy.1.le,hy.2.le.trans ht.2⟩,h'⟩)
  have hh : MonotoneOn (Jm m) (Icc 1 t) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _) (Jm_cont m).continuousOn
    · rw [interior_Icc]
      exact fun y h => (Jm_deriv m (zero_lt_one.trans h.1)).differentiableAt.differentiableWithinAt
    · rw [interior_Icc]
      intro y hy
      have h0 := zero_lt_one.trans hy.1
      have hh := flux_pos_on m hm hy.1.le ((hy.2.le.trans ht.2).trans hx.2)
        (fun _ hv => hpos _ ⟨hv.1,hv.2.trans hy.2⟩)
      rw [(Jm_deriv m h0).deriv]
      exact (pos_of_mul_pos_right hh h0.le).le
  exact (not_lt.mpr he) ((Jm_init m zero_lt_one le_rfl).trans_le
    (hh ⟨le_rfl,ht.1⟩ ⟨ht.1,le_rfl⟩ ht.1))

theorem Dm_range (m : ℕ) {x : ℝ} (hx : x ∈ Ioc 0 (m:ℝ)) : 0 < Dm m x := by
  have hm' := hx.1.trans_le hx.2
  have hm : 0 < m := by exact_mod_cast hm'
  rcases le_or_gt x 1 with h | h
  · exact Dm_init m hm hx.1 h
  have hh := flux_pos_on m hm h.le hx.2
    (fun y hy => Jm_range m ⟨zero_lt_one.trans hy.1,hy.2.le.trans hx.2⟩)
  exact pos_of_mul_pos_right hh hx.1.le

def pairEnergy (m : ℕ) (x : ℝ) := (Jm m x)^2 + (flux m x)^2

theorem pairEnergy_deriv (m : ℕ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (pairEnergy m)
      ((1+(m:ℝ)^2-x^2)/x * (2*Jm m x*flux m x)) x := by
  convert! ((Jm_deriv m hx).pow 2).add ((Jm_ODE m hx).pow 2) using 1
  norm_num [flux]
  field_simp; ring


theorem gronwall_lower {u v a b : ℝ} (_ha : 0 ≤ a) (hb : |b| ≤ a) :
    0 ≤ a*(u^2+v^2) + b*(2*u*v) := by
  obtain ⟨hl,hu⟩ := abs_le.mp hb
  linarith only [mul_nonneg (sub_nonneg.mpr hu) (sq_nonneg (u-v)),
    mul_nonneg (show 0 ≤ a+b by linarith) (sq_nonneg (u+v))]

theorem pairEnergy_bound (m : ℕ) {x : ℝ} (hx : 1 ≤ x) :
    0 < pairEnergy m x := by
  let C := 1+(m:ℝ)^2+x^2
  let F := fun y => Real.exp (C*y)*pairEnergy m y
  have hc : 0 ≤ C := by unfold C; positivity
  have hd : ∀ y, 0 < y → HasDerivAt F
      (Real.exp (C*y)*(C*pairEnergy m y+((1+(m:ℝ)^2-y^2)/y)*(2*Jm m y*flux m y))) y := by
    intro y hy
    convert! (((hasDerivAt_id' y).const_mul C).exp).mul (pairEnergy_deriv m hy) using 1
    ring
  have hh : MonotoneOn F (Icc 1 x) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
    · exact fun y h => (hd y (zero_lt_one.trans_le h.1)).continuousAt.continuousWithinAt
    · rw [interior_Icc]
      exact fun y h => (hd y (zero_lt_one.trans h.1)).differentiableAt.differentiableWithinAt
    · rw [interior_Icc]
      intro y hy
      have hp := zero_lt_one.trans hy.1
      rw [(hd y hp).deriv]
      apply mul_nonneg (Real.exp_pos _).le
      apply gronwall_lower hc
      have h1 := le_mul_of_one_le_right hc hy.1.le
      rw [abs_div,abs_of_pos hp,div_le_iff₀ hp]
      apply le_trans _ h1
      rw [abs_le]
      unfold C
      constructor <;> nlinarith [sq_nonneg (m:ℝ),hy.2]
  have h1 : 0 < F 1 := by
    unfold F pairEnergy
    exact mul_pos (Real.exp_pos _) (add_pos_of_pos_of_nonneg
      (sq_pos_of_pos (Jm_init m zero_lt_one le_rfl)) (sq_nonneg _))
  have hp := h1.trans_le (hh ⟨le_rfl,hx⟩ ⟨hx,le_rfl⟩ hx)
  exact pos_of_mul_pos_right hp (Real.exp_pos _).le

theorem Jm_nonzero (m : ℕ) {x : ℝ} (hx : 0 < x) :
    0 < (Jm m x)^2+(x*Dm m x)^2 := by
  rcases le_total 1 x with h | h
  · exact pairEnergy_bound m h
  · exact add_pos_of_pos_of_nonneg (sq_pos_of_pos (Jm_init m hx h)) (sq_nonneg _)

end PlanarAnnulus.Disk
end
end

-- DiskAngle.lean
section



/-! # The regular Bessel solution in the original angular coordinate

The primitive of the logarithmic angular derivative is single valued on
the positive real axis. Normalization and the initial branch are proved
using the equation for J_m and its derivative. -/
noncomputable section
namespace PlanarAnnulus.Phase.Regular
open Real Set Filter Topology Disk Shoot
set_option maxHeartbeats 1100000

def q (m : ℕ) (x : ℝ) := -(x*Dm m x)
def qd (m : ℕ) (x : ℝ) := (x-(m:ℝ)^2/x)*Jm m x
def L (m : ℕ) (x : ℝ) := Jm m x^2 + q m x^2
def R (m : ℕ) (x : ℝ) := Real.sqrt (L m x)
def freq (m : ℕ) (x : ℝ) :=
  (Jm m x*qd m x-q m x*Dm m x)/L m x
def ang (m : ℕ) (x : ℝ) :=
  arctan (q m 1/Jm m 1) + ∫ t in (1:ℝ)..x, freq m t

variable {x : ℝ} (m : ℕ)

theorem q_der (hx : 0 < x) : HasDerivAt (q m) (qd m x) x := by
  convert! (Jm_ODE m hx).neg using 1
  unfold qd
  field_simp
  ring

theorem L_pos (hx : 0 < x) : 0 < L m x := by simpa [L,q] using Jm_nonzero m hx
theorem R_pos (hx : 0 < x) : 0 < R m x := Real.sqrt_pos.mpr (L_pos m hx)
theorem R_sq (hx : 0 < x) : R m x^2 = L m x := Real.sq_sqrt (L_pos m hx).le

theorem R_der (hx : 0 < x) :
    HasDerivAt (R m) ((Jm m x*Dm m x+q m x*qd m x)/R m x) x := by
  have h := (((Jm_deriv m hx).pow 2).add ((q_der m hx).pow 2)).sqrt (L_pos m hx).ne'
  convert! h using 1
  unfold R L
  norm_num
  ring

theorem freq_cont : ContinuousOn (freq m) (Ioi 0) := by
  intro s hs
  have hj := (Jm_deriv m hs).continuousAt
  have hd := (Dm_deriv m hs).continuousAt
  have hq := (q_der m hs).continuousAt
  have h0 : ContinuousAt (qd m) s :=
    (continuousAt_id.sub (continuousAt_const.div continuousAt_id (show (0:ℝ)<s from hs).ne')).mul hj
  exact (((hj.mul h0).sub (hq.mul hd)).div ((hj.pow 2).add (hq.pow 2))
    (L_pos m hs).ne').continuousWithinAt

theorem freq_int (hx : 0 < x) : IntervalIntegrable (freq m) MeasureTheory.volume 1 x := by
  apply ContinuousOn.intervalIntegrable
  exact (freq_cont m).mono fun _ ht => (lt_min one_pos hx).trans_le ht.1

theorem ang_der (hx : 0 < x) : HasDerivAt (ang m) (freq m x) x := by
  apply HasDerivAt.const_add
  exact intervalIntegral.integral_hasDerivAt_right (freq_int m hx)
    ((freq_cont m).stronglyMeasurableAtFilter isOpen_Ioi x hx)
    ((freq_cont m).continuousAt (Ioi_mem_nhds hx))

theorem anchor : ang m 1 = arctan (q m 1/Jm m 1) := by simp [ang]

theorem branch (hx : 0 < x) (hb : x ≤ max 1 (m:ℝ)) :
    ang m x = arctan (q m x/Jm m x) := by
  have hd (t : ℝ) (ht : t ∈ uIcc (1:ℝ) x) :
      HasDerivAt (fun s => arctan (q m s/Jm m s)) (freq m t) t := by
    have hp := (lt_min one_pos hx).trans_le ht.1
    have hu : t ≤ max 1 (m:ℝ) := ht.2.trans (max_le (le_max_left _ _) hb)
    have hj : 0 < Jm m t := (le_max_iff.mp hu).elim
      (Jm_init m hp) (fun h => Jm_range m ⟨hp,h⟩)
    have hd := ((q_der m hp).div (Jm_deriv m hp) hj.ne').arctan
    convert! hd using 1
    have hn := L_pos m hp
    unfold freq L at *
    simp only [Pi.div_apply]
    field_simp
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt hd (freq_int m hx)
  unfold ang
  rw [he]
  ring

theorem before (hx : x ∈ Ioc (0:ℝ) m) :
    -Real.pi < ang m x ∧ ang m x ≤ 0 := by
  have hl := Jm_range m hx
  have hd := Dm_range m hx
  rw [branch m hx.1 (hx.2.trans (le_max_right _ _))]
  have hh : q m x/Jm m x < 0 := div_neg_of_neg_of_pos (neg_lt_zero.mpr (mul_pos hx.1 hd)) hl
  exact ⟨by linarith [Real.neg_pi_div_two_lt_arctan (q m x / Jm m x), Real.pi_pos],
    (Real.arctan_lt_zero.mpr hh).le⟩

def C (m : ℕ) (x : ℝ) := Jm m x / R m x
def S (m : ℕ) (x : ℝ) := q m x / R m x

theorem C_der (hx : 0 < x) : HasDerivAt (C m) (-freq m x*S m x) x := by
  convert! (Jm_deriv m hx).div (R_der m hx) (R_pos m hx).ne' using 1
  unfold freq S
  have hp := R_pos m hx
  rw [← R_sq m hx]
  field_simp
  have he := R_sq m hx
  unfold L at he
  linear_combination -(Dm m x) * he

theorem S_der (hx : 0 < x) : HasDerivAt (S m) (freq m x*C m x) x := by
  convert! (q_der m hx).div (R_der m hx) (R_pos m hx).ne' using 1
  unfold freq C
  have hp := R_pos m hx
  rw [← R_sq m hx]
  field_simp
  have he := R_sq m hx
  unfold L at he
  linear_combination -(qd m x) * he

theorem start : C m 1 = cos (ang m 1) ∧ S m 1 = sin (ang m 1) := by
  have h := Jm_init m (show (0:ℝ)<1 by norm_num) le_rfl
  have hz : 1+(q m 1/Jm m 1)^2 = L m 1 / Jm m 1 ^ 2 := by
    unfold L
    field_simp
  rw [anchor,Real.cos_arctan,Real.sin_arctan,hz,Real.sqrt_div' _ (sq_nonneg _),
    Real.sqrt_sq h.le]
  have hr := R_pos m (show (0:ℝ)<1 by norm_num)
  change Jm m 1/R m 1 = 1/(R m 1/Jm m 1) ∧ q m 1/R m 1 = (q m 1/Jm m 1)/(R m 1/Jm m 1)
  constructor <;> field_simp

theorem direction (hx : 0 < x) : cos (ang m x) = C m x ∧ sin (ang m x) = S m x := by
  let E := fun t => (C m t - cos (ang m t))^2 + (S m t - sin (ang m t))^2
  have hd (t : ℝ) (ht : t ∈ Ioi (0:ℝ)) : HasDerivAt E 0 t := by
    have h1 := ((C_der m ht).sub (ang_der m ht).cos).pow 2
    have h2 := ((S_der m ht).sub (ang_der m ht).sin).pow 2
    convert! h1.add h2 using 1
    norm_num
    ring
  have he := isOpen_Ioi.is_const_of_deriv_eq_zero (convex_Ioi _).isPreconnected
    (fun t h => (hd t h).differentiableAt.differentiableWithinAt)
    (fun t h => (hd t h).deriv) (show x ∈ Ioi (0:ℝ) from hx)
    (show (1:ℝ) ∈ Ioi 0 from (zero_lt_one : (0:ℝ) < 1))
  have h0 : E 1 = 0 := by simp [E,(start m).1,(start m).2]
  have h := he.trans h0
  unfold E at h
  obtain ⟨h1,h2⟩ := add_eq_zero_iff_of_nonneg (sq_nonneg _) (sq_nonneg _) |>.mp h
  exact ⟨(sub_eq_zero.mp (sq_eq_zero_iff.mp h1)).symm,
    (sub_eq_zero.mp (sq_eq_zero_iff.mp h2)).symm⟩

theorem solves_ang (hx : 0 < x) : solves m (ang m) x := by
  unfold solves
  convert! ang_der m hx using 1
  rw [speed_form,(direction m hx).1,(direction m hx).2]
  unfold C S freq
  rw [div_pow,div_pow,R_sq m hx]
  have hL := L_pos m hx
  unfold qd
  have hq : Dm m x = -q m x / x := by unfold q; field_simp
  rw [hq]
  field_simp
  ring

end PlanarAnnulus.Phase.Regular
end
end

-- Scaled.lean
section

/-! # Angle extraction and the regular order-zero endpoint -/

noncomputable section
namespace PlanarAnnulus.Phase.Regular
open Real Set Filter Topology Disk Shoot Turn
set_option maxHeartbeats 1200000

def Z (m : ℕ) (x : ℝ) := P m x * Jm m x - H m x * q m x
variable {x t θ u v : ℝ} {m : ℕ}

theorem rot_scale (θ u v : ℝ) (t : ℝ) :
    rot θ (t*u) (t*v) = (t:ℂ)*rot θ u v := by
  apply Complex.ext <;> simp [rot] <;> ring

theorem lift_scale (ht : 0 < t) (θ u v : ℝ) :
    lift θ (t*u) (t*v) = lift θ u v := by
  rw [lift,lift,rot_scale,Complex.arg_real_mul _ ht]

theorem rotated (hx : (m:ℝ) < x) (t : ℝ) :
    t*Z m x = (t*R m x)*xcoord (P m x) (H m x) (ang m x) ∧
      t*q m x = (t*R m x)*sin (ang m x) := by
  have hr := R_pos m (x_pos hx)
  rw [xcoord,(direction m (x_pos hx)).1,(direction m (x_pos hx)).2]
  unfold C S Z
  constructor <;> field_simp

theorem scaled (hx : (m:ℝ) < x) (ht : 0 < t) :
    beta m (ang m) x = lift (ang m x) (t*Z m x) (t*q m x) := by
  rw [(rotated hx t).1,(rotated hx t).2,lift_scale (mul_pos ht (R_pos m (x_pos hx)))]
  rfl

theorem phase_direction (hx : (m:ℝ) < x) (ht : 0 < t) (ψ : ℝ) :
    cos (beta m (ang m) x - ψ) =
      (t*Z m x*cos ψ+t*q m x*sin ψ)/Real.sqrt ((t*Z m x)^2+(t*q m x)^2) := by
  let a := ang m x
  let u := xcoord (P m x) (H m x) a
  let v := sin a
  let r := t*R m x
  have hr : 0 < r := mul_pos ht (R_pos m (x_pos hx))
  have hs := safe (p_pos hx) (H m x) a
  have he : Real.sqrt ((r*u)^2+(r*v)^2) = r*‖rot a u v‖ := by
    rw [mul_pow r u,mul_pow r v,← mul_add,← rot_sq a,Complex.normSq_eq_norm_sq,
      ← mul_pow, Real.sqrt_sq (mul_nonneg hr.le (norm_nonneg _))]
  rw [(rotated hx t).1,(rotated hx t).2]
  change cos (lift a u v-ψ) = (r*u*cos ψ+r*v*sin ψ)/Real.sqrt ((r*u)^2+(r*v)^2)
  rw [he,Real.cos_sub,cos_lift hs,sin_lift hs]
  have hne := norm_pos_iff.mpr (Complex.mem_slitPlane_iff_arg.mp hs).2
  change 0 < ‖rot a u v‖ at hne
  change u/‖rot a u v‖ * cos ψ + v/‖rot a u v‖ * sin ψ = _
  field_simp

def smallU (x : ℝ) := Jm 0 x - T 1 (x^2/4)/4
def smallV (x : ℝ) := Jm 1 x

theorem zero_scale (hx : 0 < x) :
    beta 0 (ang 0) x = lift (ang 0 x) (smallU x) (smallV x) := by
  rw [scaled (m := 0) (by simpa using hx) (one_div_pos.mpr hx)]
  have he : P 0 x = x := by simp [P,Real.sqrt_sq hx.le]
  have hq : q 0 x = x * Jm 1 x := by simp [q,Dm_zero]
  have h1 : 1/x*Z 0 x = smallU x := by
    rw [Z,H,he,hq,smallU]
    simp only [Jm,pow_one]
    field_simp
    ring
  rw [h1,hq,one_div,inv_mul_cancel_left₀ hx.ne']
  rfl

theorem ang_small : Tendsto (ang 0) (𝓝[>] 0) (𝓝 0) := by
  have h0 : Jm 0 0 = 1 := by simp [Jm,T_zero]
  have hc : ContinuousAt (fun x => x * Jm 1 x / Jm 0 x) 0 :=
    (continuousAt_id.mul (Jm_cont 1).continuousAt).div (Jm_cont 0).continuousAt
      (h0.trans_ne one_ne_zero)
  have ht : Tendsto (fun x => Real.arctan (x * Jm 1 x / Jm 0 x)) (𝓝[>] 0) (𝓝 0) := by
    simpa [Function.comp_def] using tendsto_nhdsWithin_of_tendsto_nhds
      (s := Set.Ioi 0) (Real.continuous_arctan.continuousAt.tendsto.comp hc.tendsto)
  apply ht.congr'
  filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ)<1 by norm_num)] with t ht
  rw [branch 0 ht.1 (ht.2.le.trans (le_max_left _ _))]
  simp [q,Dm_zero]

theorem small : Tendsto (beta 0 (ang 0)) (𝓝[>] 0) (𝓝 0) := by
  have hu : Continuous smallU :=
    (Jm_cont 0).sub (((T_cont 1).comp (by fun_prop)).div_const 4)
  have hv : Continuous smallV := Jm_cont 1
  have hU : smallU 0 = 3/4 := by norm_num [smallU,Jm,T_zero]
  have hV : smallV 0 = 0 := by simp [smallV,Jm]
  have h1 : Tendsto smallU (𝓝[>] 0) (𝓝 (3/4)) :=
    hU ▸ (hu.continuousAt (x := 0)).continuousWithinAt
  have h2 : Tendsto smallV (𝓝[>] 0) (𝓝 0) :=
    by simpa only [hV] using (hv.continuousWithinAt (x := 0) (s := Set.Ioi 0)).tendsto
  have hc : Continuous (fun p : ℝ × ℝ × ℝ => rot p.1 p.2.1 p.2.2) := by
    simp only [rot,Complex.mk_eq_add_mul_I]
    fun_prop
  have hs : rot 0 (3/4) 0 ∈ Complex.slitPlane := by
    norm_num [Complex.mem_slitPlane_iff,rot]
  have hz : (rot 0 (3/4) 0).arg = 0 := by norm_num [Complex.arg_eq_zero_iff,rot]
  have h3 : Tendsto (fun x => rot (ang 0 x) (smallU x) (smallV x)) (𝓝[>] 0)
      (𝓝 (rot 0 (3/4) 0)) := hc.continuousAt.tendsto.comp
        (ang_small.prodMk_nhds (h1.prodMk_nhds h2))
  have h4 := ang_small.add ((Complex.continuousAt_arg hs).tendsto.comp h3)
  rw [hz,zero_add] at h4
  apply h4.congr'
  filter_upwards [self_mem_nhdsWithin] with x hx using (zero_scale hx).symm

end PlanarAnnulus.Phase.Regular
end
end

-- Volterra.lean
section


/-!
# Volterra convolution on a finite interval
Differentiation uses a fixed integration interval and one explicit boundary primitive.
-/
noncomputable section
open Real Set Filter Topology MeasureTheory
namespace PlanarAnnulus.Disk
variable {f g f' g' : ℝ → ℝ} {x : ℝ}

def convol (f g : ℝ → ℝ) (x : ℝ) := ∫ t in (0:ℝ)..1, x*f (x*t)*g (x*(1-t))

theorem conv_zero (f g : ℝ → ℝ) : convol f g 0 = 0 := by simp [convol]

theorem conv_comm (f g : ℝ → ℝ) (x : ℝ) : convol f g x = convol g f x := by
  have h := intervalIntegral.integral_comp_sub_left
    (fun t => x*f (x*t)*g (x*(1-t))) (a:=0) (b:=1) 1
  simp only [sub_self,sub_zero,sub_sub_cancel] at h
  rw [convol,← h,convol]
  apply intervalIntegral.integral_congr
  intro t _
  ring

theorem conv_eq (f g : ℝ → ℝ) (_hx : 0 < x) :
    convol f g x = ∫ t in (0:ℝ)..x, f t*g (x-t) := by
  have h := intervalIntegral.smul_integral_comp_mul_left (fun t => f t*g (x-t)) (a:=0) (b:=1) x
  simp only [mul_zero,mul_one,smul_eq_mul] at h
  rw [convol,← h,← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro t _
  dsimp only
  rw [mul_sub,mul_one]
  ring

theorem integral_unit_deriv {F F' : ℝ → ℝ → ℝ}
    (hf : ∀ s, Continuous (F s)) (hd : Continuous (fun u : ℝ × ℝ => F' u.1 u.2))
    (he : ∀ s t, HasDerivAt (fun a => F a t) (F' s t) s) (x : ℝ) :
    HasDerivAt (fun s => ∫ t in (0:ℝ)..1, F s t) (∫ t in (0:ℝ)..1, F' x t) x := by
  obtain ⟨C,hC⟩ := (isCompact_Icc (a:=x-1) (b:=x+1) |>.prod
    (isCompact_Icc (a:=(0:ℝ)) (b:=1))).exists_bound_of_continuousOn hd.continuousOn
  have hs : Icc (x-1) (x+1) ∈ 𝓝 x := Icc_mem_nhds (by linarith) (by linarith)
  have hc : Continuous (F' x) := hd.comp (continuous_const.prodMk continuous_id')
  apply (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F:=F) (F':=F') (bound:=fun _ => C) (μ:=volume) (a:=0) (b:=1) hs
    (Eventually.of_forall fun y => (hf y).aestronglyMeasurable)
    ((hf x).intervalIntegrable _ _) hc.aestronglyMeasurable ?_ intervalIntegrable_const
    (Eventually.of_forall fun t _ y _ => he y t)).2
  apply Eventually.of_forall
  intro t ht y hy
  rw [uIoc_of_le zero_le_one] at ht
  exact hC (y,t) ⟨hy,ht.1.le,ht.2⟩

theorem conv_deriv (hf : Continuous f) (hg : Continuous g)
    (hf' : Continuous f') (hg' : Continuous g')
    (df : ∀ x, HasDerivAt f (f' x) x) (dg : ∀ x, HasDerivAt g (g' x) x) (x : ℝ) :
    HasDerivAt (convol f g) (f x*g 0+convol f g' x) x := by
  let F := fun s t => s*f (s*t)*g (s*(1-t))
  let H := fun s t =>
    (f (s*t)+s*t*f' (s*t))*g (s*(1-t))+s*f (s*t)*(1-t)*g' (s*(1-t))
  have hd : ∀ s t, HasDerivAt (fun a => F a t) (H s t) s := by
    intro s t
    have dh := (df (s*t)).comp s ((hasDerivAt_id' s).mul_const t)
    have dk := (dg (s*(1-t))).comp s ((hasDerivAt_id' s).mul_const (1-t))
    convert! ((hasDerivAt_id' s).mul dh).mul dk using 1
    unfold H
    simp only [Function.comp_apply, Pi.mul_apply]
    ring
  have hi := integral_unit_deriv (F:=F) (F':=H) (by intro s; unfold F; fun_prop)
    (by unfold H; fun_prop) hd x
  let P := fun t => t*f (x*t)*g (x*(1-t))
  let B := fun t => x*f (x*t)*g' (x*(1-t))
  have hp : ∀ t, HasDerivAt P (H x t-B t) t := by
    intro t
    have dh := (df (x*t)).comp t ((hasDerivAt_id' t).const_mul x)
    have dk := (dg (x*(1-t))).comp t (((hasDerivAt_id' t).const_sub 1).const_mul x)
    convert! ((hasDerivAt_id' t).mul dh).mul dk using 1
    unfold H B
    simp only [Function.comp_apply, Pi.mul_apply]
    ring
  have hc : Continuous (H x) := by unfold H; fun_prop
  have hb : Continuous B := by unfold B; fun_prop
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt (a:=0) (b:=1) (f:=P)
    (f':=fun t => H x t-B t) (fun t _ => hp t)
    ((hc.sub hb).intervalIntegrable _ _)
  rw [intervalIntegral.integral_sub (hc.intervalIntegrable _ _) (hb.intervalIntegrable _ _)] at he
  have h₀ : P 0 = 0 := by simp [P]
  have h₁ : P 1 = f x*g 0 := by simp [P]
  rw [h₀,h₁] at he
  convert! hi using 1
  change f x*g 0+(∫ t in (0:ℝ)..1, B t) = _
  linarith only [he]

end PlanarAnnulus.Disk
end
end

-- Convolution.lean
section


/-!
# An exact convolution identity for J₀
The Bessel equation and a reflection give the initial value problem of sine.
-/
noncomputable section
open Real Set Filter Topology MeasureTheory
namespace PlanarAnnulus.Disk

def y0 := Jm 0
def y1 (x : ℝ) := -Jm 1 x
def y2 (x : ℝ) := -J' x
def W := convol y0 y0
def W' (x : ℝ) := y0 x + convol y1 y0 x

theorem y0_cont : Continuous y0 := Jm_cont _
theorem y1_cont : Continuous y1 := (Jm_cont _).neg
theorem y2_cont : Continuous y2 := J'_cont.neg
theorem y0_zero : y0 0 = 1 := Jm_zero_value
theorem y1_zero : y1 0 = 0 := by simp [y1,Jm]

theorem dy0 (x : ℝ) : HasDerivAt y0 (y1 x) x := Jm_zero_deriv x
theorem dy1 (x : ℝ) : HasDerivAt y1 (y2 x) x := by
  have he : y1 = -J := by funext t; rw [y1,Jm_one,Pi.neg_apply]
  rw [he]
  exact (J_deriv x).neg

theorem y1_eq (x : ℝ) : x*y2 x = -y1 x-x*y0 x := by
  unfold y2 y1 y0
  rw [Jm_zero,Jm_one]
  unfold J J'
  ring

theorem y1_flux (x : ℝ) : HasDerivAt (fun t => t*y1 t) (-x*y0 x) x := by
  convert! (hasDerivAt_id' x).mul (dy1 x) using 1
  linarith only [y1_eq x]

theorem W_deriv (x : ℝ) : HasDerivAt W (W' x) x := by
  have hh := conv_deriv y0_cont y0_cont y1_cont y1_cont dy0 dy0 x
  rw [y0_zero,mul_one,conv_comm y0 y1] at hh
  exact hh

theorem W'_deriv (x : ℝ) : HasDerivAt W' (2*y1 x+convol y1 y1 x) x := by
  have hh := conv_deriv y1_cont y0_cont y2_cont y1_cont dy1 dy0 x
  rw [y0_zero,mul_one] at hh
  convert! (dy0 x).add hh using 1
  ring

theorem W_cont : Continuous W := continuous_iff_continuousAt.mpr fun x => (W_deriv x).continuousAt
theorem W'_cont : Continuous W' := continuous_iff_continuousAt.mpr fun x => (W'_deriv x).continuousAt

theorem conv_identity {x : ℝ} (hx : 0 < x) :
    convol y1 y1 x + convol y0 y0 x = -2*y1 x := by
  let F := fun t => y1 t*y1 (x-t)+y0 t*y0 (x-t)
  let H := fun t => (-t)*F t
  let P := fun t => t*y1 t*y0 (x-t)
  have hF : Continuous F := by
    have h0 := y0_cont
    have h1 := y1_cont
    unfold F
    fun_prop
  have hH : Continuous H := continuous_id'.neg.mul hF
  have dh : ∀ t, HasDerivAt P (H t) t := by
    intro t
    have hy := (dy0 (x-t)).comp t ((hasDerivAt_id' t).const_sub x)
    convert! (y1_flux t).mul hy using 1
    unfold H F
    simp only [Function.comp_apply]
    ring
  have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt (a:=0) (b:=x) (f:=P) (f':=H)
    (fun t _ => dh t) (hH.intervalIntegrable _ _)
  have hx0 : P 0 = 0 := by simp [P]
  have hxx : P x = x*y1 x := by simp [P,y0_zero]
  rw [hx0,hxx,sub_zero] at hi
  have hr := intervalIntegral.integral_comp_sub_left H (a:=0) (b:=x) x
  simp only [sub_self,sub_zero] at hr
  have hs : (∫ t in (0:ℝ)..x, H t+H (x-t)) = (-x)*(∫ t in (0:ℝ)..x, F t) := by
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro t _
    unfold H F
    dsimp only
    rw [sub_sub_cancel]
    ring
  have hHr : Continuous (fun t => H (x-t)) := hH.comp (continuous_const.sub continuous_id')
  rw [intervalIntegral.integral_add (hH.intervalIntegrable _ _)
      (hHr.intervalIntegrable _ _),
    hr,hi] at hs
  have hh : (∫ t in (0:ℝ)..x, F t) = convol y1 y1 x + convol y0 y0 x := by
    rw [conv_eq y1 y1 hx,conv_eq y0 y0 hx]
    exact intervalIntegral.integral_add
      ((y1_cont.mul (y1_cont.comp (continuous_const.sub continuous_id'))).intervalIntegrable _ _)
      ((y0_cont.mul (y0_cont.comp (continuous_const.sub continuous_id'))).intervalIntegrable _ _)
  rw [hh] at hs
  apply mul_left_cancel₀ hx.ne'
  linarith only [hs]

theorem W_second {x : ℝ} (hx : 0 < x) : HasDerivAt W' (-W x) x := by
  convert! W'_deriv x using 1
  unfold W
  linarith only [conv_identity hx]

theorem W_spec {x : ℝ} (hx : 0 < x) : W x = Real.sin x ∧ W' x = Real.cos x := by
  let H := fun t => (W t-Real.sin t)^2+(W' t-Real.cos t)^2
  have hc : Continuous H := by
    have h₀ := W_cont
    have h₁ := W'_cont
    unfold H
    fun_prop
  have hd : ∀ t ∈ Ioo (0:ℝ) x, HasDerivAt H 0 t := by
    intro t ht
    have h1 := ((W_deriv t).sub (Real.hasDerivAt_sin t)).pow 2
    have h2 := ((W_second ht.1).sub (Real.hasDerivAt_cos t)).pow 2
    convert! h1.add h2 using 1
    norm_num; ring

  have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (f':=fun _ => (0:ℝ)) hx.le
    hc.continuousOn hd intervalIntegrable_const
  have hh : H 0 = 0 := by simp [H,W,W',conv_zero,y0_zero]
  rw [intervalIntegral.integral_zero,hh,sub_zero] at hi
  unfold H at hi
  constructor <;> nlinarith only [hi,sq_nonneg (W x-Real.sin x),sq_nonneg (W' x-Real.cos x)]

theorem cosine_integral {x : ℝ} (hx : 0 < x) :
    convol y0 y1 x + convol y1 y0 x = 2*Real.cos x - 2*y0 x := by
  rw [conv_comm y0 y1]
  have he := (W_spec hx).2
  unfold W' at he
  linarith only [he]

theorem sine_integral {x : ℝ} (hx : 0 < x) :
    convol y0 y0 x - convol y1 y1 x = 2*Real.sin x + 2*y1 x := by
  have he := (W_spec hx).1
  unfold W at he
  linarith only [he,conv_identity hx]

end PlanarAnnulus.Disk
end
end

-- Oscillator.lean
section


/-!
# Large-radius sine and cosine coefficients
After multiplication by √x, the order-zero equation is a perturbed oscillator.
A decreasing energy and an integrable derivative bound yield convergence.
-/
noncomputable section
open Real Set Filter Topology MeasureTheory
namespace PlanarAnnulus.Disk

def oscW (x : ℝ) := Real.sqrt x*y0 x
def oscV (x : ℝ) := Real.sqrt x*y1 x + y0 x/(2*Real.sqrt x)
def oscPotential (x : ℝ) := 1+1/(4*x^2)
def oscEnergy (x : ℝ) := oscPotential x*(oscW x)^2+(oscV x)^2
def Acoef (x : ℝ) := oscW x*Real.cos x - oscV x*Real.sin x
def Bcoef (x : ℝ) := oscW x*Real.sin x + oscV x*Real.cos x
def Pcoef (x : ℝ) := Real.sqrt x*(y0 x*Real.cos x - y1 x*Real.sin x)
def Qcoef (x : ℝ) := Real.sqrt x*(y0 x*Real.sin x + y1 x*Real.cos x)

variable {x : ℝ}

theorem dw (hx : 0 < x) : HasDerivAt oscW (oscV x) x := by
  have hs := Real.sqrt_pos.mpr hx
  convert! ((hasDerivAt_id' x).sqrt hx.ne').mul (dy0 x) using 1
  unfold oscV
  field_simp; ring


theorem dv (hx : 0 < x) : HasDerivAt oscV (-oscPotential x*oscW x) x := by
  have hs := Real.sqrt_pos.mpr hx
  have hd := (hasDerivAt_id' x).sqrt hx.ne'
  have h := (hd.mul (dy1 x)).add ((dy0 x).div (hd.const_mul 2) (by positivity))
  convert! h using 1
  unfold oscPotential oscW
  have he : y2 x = (-y1 x-x*y0 x)/x := (eq_div_iff hx.ne').mpr
    (by linarith only [y1_eq x])
  rw [he]
  generalize hs' : Real.sqrt x = s at *
  have heq : x = s^2 := by rw [← hs',Real.sq_sqrt hx.le]
  have hne : s ≠ 0 := hs.ne'
  generalize y1 x = b
  generalize y0 x = a
  rw [heq]
  field_simp; ring


theorem dpotential (hx : 0 < x) : HasDerivAt oscPotential (-1/(2*x^3)) x := by
  convert! (((hasDerivAt_const x (1:ℝ)).div ((hasDerivAt_pow 2 x).const_mul 4)
    (by positivity)).const_add 1) using 1
  norm_num
  field_simp; ring


theorem dEnergy (hx : 0 < x) : HasDerivAt oscEnergy (-(oscW x)^2/(2*x^3)) x := by
  convert! ((dpotential hx).mul ((dw hx).pow 2)).add ((dv hx).pow 2) using 1
  norm_num; ring


theorem initial_values : 0.75 ≤ oscW 1 ∧ oscW 1 ≤ 0.77 ∧ -0.125 ≤ oscV 1 ∧ oscV 1 ≤ 0 := by
  have hy : (1/4:ℝ) ∈ Icc 0 1 := by norm_num
  have h0 := (coef_anti 0 hy).alternating_series_le_tendsto (coef_sum 0 (1/4)) 1
  have h1 := (coef_anti 0 hy).tendsto_le_alternating_series (coef_sum 0 (1/4)) 1
  have h2 := (coef_anti 1 hy).alternating_series_le_tendsto (coef_sum 1 (1/4)) 1
  have h3 := (coef_anti 1 hy).tendsto_le_alternating_series (coef_sum 1 (1/4)) 0
  norm_num [coef,Finset.sum_range_succ,Nat.factorial] at h0 h1 h2 h3
  norm_num [oscW,oscV,y0,y1,Jm]
  constructor
  · linarith
  constructor
  · linarith
  constructor <;> linarith

theorem energy_bound (hx : 1 ≤ x) : oscEnergy x ≤ 1 := by
  have hd : AntitoneOn oscEnergy (Ici 1) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ici _)
    · exact fun t h => (dEnergy (by linarith [show 1 ≤ t from h])).continuousAt.continuousWithinAt
    · rw [interior_Ici]
      exact fun t h => (dEnergy (by linarith [show 1 < t from h])).differentiableAt.differentiableWithinAt
    · rw [interior_Ici]
      intro t ht
      have h : 0 < t := by linarith [show 1 < t from ht]
      rw [(dEnergy h).deriv]
      exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity)
  apply (hd (Set.mem_Ici.mpr le_rfl) hx hx).trans
  obtain ⟨h0,h1,h2,h3⟩ := initial_values
  unfold oscEnergy oscPotential
  nlinarith

theorem oscillator_bound (hx : 1 ≤ x) : |oscW x| ≤ 1 ∧ |oscV x| ≤ 1 := by
  have he := energy_bound hx
  unfold oscEnergy oscPotential at he
  have hh : 0 ≤ 1/(4*x^2)*(oscW x)^2 := by positivity
  rw [abs_le,abs_le]
  constructor <;> constructor <;> nlinarith only [he,hh,sq_nonneg (oscV x),sq_nonneg (oscW x)]

theorem A_deriv (hx : 0 < x) :
    HasDerivAt Acoef (oscW x*Real.sin x/(4*x^2)) x := by
  convert! ((dw hx).mul (Real.hasDerivAt_cos x)).sub ((dv hx).mul (Real.hasDerivAt_sin x)) using 1
  unfold oscPotential
  ring

theorem B_deriv (hx : 0 < x) :
    HasDerivAt Bcoef (-(oscW x*Real.cos x)/(4*x^2)) x := by
  convert! ((dw hx).mul (Real.hasDerivAt_sin x)).add ((dv hx).mul (Real.hasDerivAt_cos x)) using 1
  unfold oscPotential
  ring

theorem convergence {f d : ℝ → ℝ} (hd : ∀ x, 0 < x → HasDerivAt f (d x/(4*x^2)) x)
    (hl : ∀ x, 1 ≤ x → -1 ≤ d x) (hu : ∀ x, 1 ≤ x → f x ≤ 2) :
    ∃ c : ℝ, f 1 - 1/4 ≤ c ∧ Tendsto f atTop (𝓝 c) := by
  let g := fun t => f t-1/(4*t)
  have hg : ∀ t, 0 < t → HasDerivAt g ((d t+1)/(4*t^2)) t := by
    intro t ht
    have h := (hasDerivAt_const t (1:ℝ)).div ((hasDerivAt_id' t).const_mul 4) (by positivity)
    convert! (hd _ ht).sub h using 1
    field_simp; ring

  have hm : MonotoneOn g (Ici 1) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici _)
    · exact fun t h => (hg t (by linarith [show 1 ≤ t from h])).continuousAt.continuousWithinAt
    · rw [interior_Ici]
      exact fun t h => (hg t (by linarith [show 1 < t from h])).differentiableAt.differentiableWithinAt
    · rw [interior_Ici]
      intro t ht
      have h : 1 < t := ht
      rw [(hg _ (by linarith)).deriv]
      exact div_nonneg (by linarith [hl t h.le]) (by positivity)
  let S := g '' Ici (1:ℝ)
  have hne : g 1 ∈ S := ⟨1,Set.mem_Ici.mpr le_rfl,rfl⟩
  have hb : BddAbove S := by
    refine ⟨2,?_⟩
    rintro _ ⟨t,ht,rfl⟩
    have hp : 0 < t := by linarith [show 1 ≤ t from ht]
    exact (sub_le_self _ (by positivity : 0 ≤ 1/(4*t))).trans (hu t ht)
  refine ⟨sSup S,by simpa [g] using le_csSup hb hne,?_⟩
  have ht : Tendsto g atTop (𝓝 (sSup S)) := by
    apply tendsto_order.mpr
    constructor
    · intro b h
      obtain ⟨_,⟨t,ht,rfl⟩,hlt⟩ := exists_lt_of_lt_csSup ⟨_,hne⟩ h
      filter_upwards [eventually_ge_atTop t] with x hx
      exact hlt.trans_le (hm ht ((show 1 ≤ t from ht).trans hx) hx)
    · intro b h
      filter_upwards [eventually_ge_atTop (1:ℝ)] with x hx
      exact (le_csSup hb (show g x ∈ S from ⟨x,hx,rfl⟩)).trans_lt h
  have he : Tendsto (fun x : ℝ => 1/(4*x)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_id.const_mul_atTop (by norm_num : (0:ℝ) < 4))
  simpa [g] using ht.add he

theorem mul_unit {x y : ℝ} (hx : |x| ≤ 1) (hy : |y| ≤ 1) : |x*y| ≤ 1 := by
  rw [abs_mul]
  exact (mul_le_mul hx hy (abs_nonneg _) zero_le_one).trans (by norm_num)

theorem A_limit : ∃ c : ℝ, 0 < c ∧ Tendsto Acoef atTop (𝓝 c) := by
  obtain ⟨c,hc,hl⟩ := convergence (f:=Acoef) (d:=fun x => oscW x*Real.sin x)
    (fun _ h => A_deriv h)
    (fun x h => (abs_le.mp (mul_unit (oscillator_bound h).1 (Real.abs_sin_le_one x))).1)
    (by
      intro x h
      unfold Acoef
      linarith only [(abs_le.mp (mul_unit (oscillator_bound h).1 (Real.abs_cos_le_one x))).2,
        (abs_le.mp (mul_unit (oscillator_bound h).2 (Real.abs_sin_le_one x))).1])
  obtain ⟨hw,_,_,hv⟩ := initial_values
  have hp : 0.5 ≤ Real.cos 1 := by linarith [Real.one_sub_sq_div_two_le_cos (x:=1)]
  have hs := Real.sin_nonneg_of_nonneg_of_le_pi (by norm_num : (0:ℝ) ≤ 1)
    (by linarith [Real.pi_gt_d2])
  unfold Acoef at hc
  exact ⟨c,by nlinarith [mul_nonpos_of_nonpos_of_nonneg hv hs],hl⟩

theorem B_limit : ∃ c : ℝ, Tendsto Bcoef atTop (𝓝 c) := by
  obtain ⟨c,_,hl⟩ := convergence (f:=Bcoef) (d:=fun x => -(oscW x*Real.cos x))
    (fun _ h => B_deriv h)
    (fun x h => by linarith only [(abs_le.mp (mul_unit (oscillator_bound h).1
      (Real.abs_cos_le_one x))).2])
    (by
      intro x h
      unfold Bcoef
      linarith only [(abs_le.mp (mul_unit (oscillator_bound h).1 (Real.abs_sin_le_one x))).2,
        (abs_le.mp (mul_unit (oscillator_bound h).2 (Real.abs_cos_le_one x))).2])
  exact ⟨c,hl⟩

theorem bounded_product {f g : ℝ → ℝ} (hf : Tendsto f atTop (𝓝 0))
    (hg : ∀ᶠ x in atTop, |g x| ≤ 1) :
    Tendsto (fun x => f x*g x) atTop (𝓝 0) := by
  apply (tendsto_zero_iff_abs_tendsto_zero _).mpr
  refine squeeze_zero' (Eventually.of_forall fun _ => abs_nonneg _)
    (g:=fun x => |f x|) ?_ ((tendsto_zero_iff_abs_tendsto_zero _).mp hf)
  filter_upwards [hg] with x hx
  rw [Function.comp_apply,abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) hx

theorem p_cont : Continuous Pcoef := by
  have h0 := y0_cont
  have h1 := y1_cont
  unfold Pcoef
  fun_prop

theorem q_cont : Continuous Qcoef := by
  have h0 := y0_cont
  have h1 := y1_cont
  unfold Qcoef
  fun_prop

theorem pq_limit : ∃ a b : ℝ, 0 < a ∧ Tendsto Pcoef atTop (𝓝 a) ∧ Tendsto Qcoef atTop (𝓝 b) := by
  obtain ⟨a,ha,hA⟩ := A_limit
  obtain ⟨b,hB⟩ := B_limit
  have h : Tendsto (fun x : ℝ => 1/(2*x)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_id.const_mul_atTop (by norm_num : (0:ℝ) < 2))
  have hw := bounded_product h (g:=oscW) (by
    filter_upwards [eventually_ge_atTop 1] with x hx
    exact (oscillator_bound hx).1)
  have hs := bounded_product hw (g:=Real.sin) (Eventually.of_forall Real.abs_sin_le_one)
  have hc := bounded_product hw (g:=Real.cos) (Eventually.of_forall Real.abs_cos_le_one)
  refine ⟨a,b,ha,?_,?_⟩
  · rw [← add_zero a]
    apply (hA.add hs).congr'
    filter_upwards [eventually_gt_atTop (0:ℝ)] with x hx
    have hr := Real.sqrt_pos.mpr hx
    have he : 1/(2*x)*oscW x = y0 x/(2*Real.sqrt x) := by
      unfold oscW
      field_simp
      rw [Real.sq_sqrt hx.le]

    rw [he]
    unfold Acoef Pcoef oscW oscV
    ring
  · rw [← sub_zero b]
    apply (hB.sub hc).congr'
    filter_upwards [eventually_gt_atTop (0:ℝ)] with x hx
    have hr := Real.sqrt_pos.mpr hx
    have he : 1/(2*x)*oscW x = y0 x/(2*Real.sqrt x) := by
      unfold oscW
      field_simp
      rw [Real.sq_sqrt hx.le]

    rw [he]
    unfold Bcoef Qcoef oscW oscV
    ring

end PlanarAnnulus.Disk
end
end

-- NormalizedConvolution.lean
section


/-!
# Normalized convolution and its limiting coefficient
The substitution s = x sin² θ absorbs both square-root factors, including at zero.
-/
noncomputable section
open Real Set Filter Topology MeasureTheory
namespace PlanarAnnulus.Disk
variable {x a b : ℝ} {f g : ℝ → ℝ}

def L (x t : ℝ) := x*(Real.sin t)^2
def R (x t : ℝ) := x*(Real.cos t)^2
def cp (f g : ℝ → ℝ) (x t : ℝ) := 2*f (L x t)*g (R x t)
def weighted (f g : ℝ → ℝ) (x t : ℝ) :=
  2*Real.sqrt (L x t)*Real.sqrt (R x t)*f (L x t)*g (R x t)
def normalized (f g : ℝ → ℝ) (x : ℝ) := ∫ t in (0:ℝ)..π/2, cp f g x t

theorem cp_cont (hf : Continuous f) (hg : Continuous g) (x : ℝ) :
    Continuous (cp f g x) := by unfold cp L R; fun_prop

theorem weighted_cont (hf : Continuous f) (hg : Continuous g) (x : ℝ) :
    Continuous (weighted f g x) := by unfold weighted L R; fun_prop

theorem positive_bound (hf : Continuous f) (ht : Tendsto f atTop (𝓝 a)) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ x, 0 ≤ x → |f x| ≤ M := by
  have he := ht.abs.eventually (gt_mem_nhds (show |a| < |a|+1 by linarith))
  obtain ⟨x,hx⟩ := eventually_atTop.1 he
  obtain ⟨C,hC⟩ := (isCompact_Icc (a:=(0:ℝ)) (b:=x)).exists_bound_of_continuousOn hf.continuousOn
  refine ⟨max C (|a|+1),le_max_of_le_right (by positivity),?_⟩
  intro y hy
  rcases le_total y x with h | h
  · have hh := hC y ⟨hy,h⟩
    rw [Real.norm_eq_abs] at hh
    exact le_max_of_le_left hh
  · exact le_max_of_le_right (le_of_lt (hx y h))

theorem normalized_limit (hf : Continuous f) (hg : Continuous g)
    (ha : Tendsto f atTop (𝓝 a)) (hb : Tendsto g atTop (𝓝 b)) :
    Tendsto (normalized f g) atTop (𝓝 (π*a*b)) := by
  obtain ⟨M,hM,hm⟩ := positive_bound hf ha
  obtain ⟨N,hN,hn⟩ := positive_bound hg hb
  have he : π*a*b = ∫ _ in (0:ℝ)..π/2, 2*a*b := by
    rw [intervalIntegral.integral_const,smul_eq_mul]
    ring
  rw [he]
  apply intervalIntegral.tendsto_integral_filter_of_dominated_convergence
    (F:=cp f g) (f:=fun _ => 2*a*b) (fun _ => 2*M*N)
  · exact Eventually.of_forall fun x => (cp_cont hf hg x).aestronglyMeasurable
  · filter_upwards [eventually_ge_atTop (0:ℝ)] with x hx
    apply Eventually.of_forall
    intro t _
    unfold cp
    rw [Real.norm_eq_abs,abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
    exact mul_le_mul (mul_le_mul_of_nonneg_left (hm _ (by unfold L; positivity))
      (by norm_num)) (hn _ (by unfold R; positivity)) (abs_nonneg _) (by positivity)
  · exact intervalIntegrable_const
  · filter_upwards [Measure.ae_ne volume (π/2)] with t ht hu
    rw [uIoc_of_le Real.pi_div_two_pos.le] at hu
    have hs := Real.sin_pos_of_pos_of_lt_pi hu.1 (by linarith [hu.2,Real.pi_pos])
    have hc := Real.cos_pos_of_mem_Ioo (show t ∈ Ioo (-(π/2)) (π/2) from
      ⟨by linarith [hu.1,Real.pi_pos],lt_of_le_of_ne hu.2 ht⟩)
    have hl : Tendsto (fun x => L x t) atTop atTop :=
      tendsto_id.atTop_mul_const (sq_pos_of_pos hs)
    have hr : Tendsto (fun x => R x t) atTop atTop :=
      tendsto_id.atTop_mul_const (sq_pos_of_pos hc)
    exact (tendsto_const_nhds.mul (ha.comp hl)).mul (hb.comp hr)

theorem LR (x t : ℝ) : L x t + R x t = x := by
  unfold L R
  rw [← mul_add,Real.sin_sq_add_cos_sq,mul_one]

theorem weighted_integral (hf : Continuous f) (hg : Continuous g) (hx : 0 < x) :
    (∫ t in (0:ℝ)..π/2, weighted f g x t) = convol f g x := by
  let D := fun t => 2*x*Real.sin t*Real.cos t
  have hd : ∀ t ∈ uIcc (0:ℝ) (π/2), HasDerivAt (L x) (D t) t := by
    intro t _
    convert! ((Real.hasDerivAt_sin t).pow 2).const_mul x using 1
    norm_num [D]; ring

  have hw := intervalIntegral.integral_comp_mul_deriv (f:=L x) (f':=D)
    (g:=fun s => f s*g (x-s)) hd (by unfold D; fun_prop) (by fun_prop)
  have h0 : L x 0 = 0 := by simp [L]
  have h1 : L x (π/2) = x := by simp [L]
  rw [h0,h1] at hw
  rw [conv_eq f g hx,← hw]
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le Real.pi_div_two_pos.le]
  intro t ht
  have hs := Real.sin_nonneg_of_nonneg_of_le_pi ht.1 (by linarith [ht.2,Real.pi_pos])
  have hc := Real.cos_nonneg_of_mem_Icc (show t ∈ Icc (-(π/2)) (π/2) from
    ⟨by linarith [ht.1,Real.pi_pos],ht.2⟩)
  have hL : Real.sqrt (L x t) = Real.sqrt x * Real.sin t := by
    rw [L,Real.sqrt_mul hx.le,Real.sqrt_sq hs]
  have hR : Real.sqrt (R x t) = Real.sqrt x * Real.cos t := by
    rw [R,Real.sqrt_mul hx.le,Real.sqrt_sq hc]
  dsimp only [Function.comp_apply]
  rw [weighted,show x-L x t = R x t by linarith only [LR x t],hL,hR]
  have hd' : 2*(Real.sqrt x*Real.sin t)*(Real.sqrt x*Real.cos t) = D t := by
    unfold D
    linarith only [congrArg (fun z : ℝ => 2*z*Real.sin t*Real.cos t) (Real.sq_sqrt hx.le)]
  rw [hd']
  ring

theorem rot_coeff (s t : ℝ) :
    Pcoef s * Pcoef t - Qcoef s * Qcoef t =
      Real.sqrt s * Real.sqrt t *
        ((y0 s*y0 t-y1 s*y1 t)*Real.cos (s+t)-(y0 s*y1 t+y1 s*y0 t)*Real.sin (s+t)) ∧
    Pcoef s * Qcoef t + Qcoef s * Pcoef t =
      Real.sqrt s * Real.sqrt t *
        ((y0 s*y0 t-y1 s*y1 t)*Real.sin (s+t)+(y0 s*y1 t+y1 s*y0 t)*Real.cos (s+t)) := by
  unfold Pcoef Qcoef
  rw [Real.sin_add,Real.cos_add]
  constructor <;> ring

theorem rotating_integrals (hx : 0 < x) :
    normalized Pcoef Pcoef x - normalized Qcoef Qcoef x =
      (2*Real.sin x+2*y1 x)*Real.cos x - (2*Real.cos x-2*y0 x)*Real.sin x ∧
    normalized Pcoef Qcoef x + normalized Qcoef Pcoef x =
      (2*Real.sin x+2*y1 x)*Real.sin x + (2*Real.cos x-2*y0 x)*Real.cos x := by
  have h00 := (weighted_cont y0_cont y0_cont x).intervalIntegrable (μ:=volume) 0 (π/2)
  have h11 := (weighted_cont y1_cont y1_cont x).intervalIntegrable (μ:=volume) 0 (π/2)
  have h01 := (weighted_cont y0_cont y1_cont x).intervalIntegrable (μ:=volume) 0 (π/2)
  have h10 := (weighted_cont y1_cont y0_cont x).intervalIntegrable (μ:=volume) 0 (π/2)
  have hpp := (cp_cont p_cont p_cont x).intervalIntegrable (μ:=volume) 0 (π/2)
  have hqq := (cp_cont q_cont q_cont x).intervalIntegrable (μ:=volume) 0 (π/2)
  have hpq := (cp_cont p_cont q_cont x).intervalIntegrable (μ:=volume) 0 (π/2)
  have hqp := (cp_cont q_cont p_cont x).intervalIntegrable (μ:=volume) 0 (π/2)
  rw [← sine_integral hx,← cosine_integral hx,
    ← weighted_integral y0_cont y0_cont hx, ← weighted_integral y1_cont y1_cont hx,
    ← weighted_integral y0_cont y1_cont hx, ← weighted_integral y1_cont y0_cont hx,
    ← intervalIntegral.integral_sub h00 h11, ← intervalIntegral.integral_add h01 h10]
  unfold normalized
  constructor
  · rw [← intervalIntegral.integral_sub hpp hqq,
      ← intervalIntegral.integral_mul_const,← intervalIntegral.integral_mul_const,
      ← intervalIntegral.integral_sub ((h00.sub h11).mul_const _) ((h01.add h10).mul_const _)]
    apply intervalIntegral.integral_congr
    intro t _
    have hh := (rot_coeff (L x t) (R x t)).1
    rw [LR] at hh
    unfold cp weighted
    linarith only [hh]
  · rw [← intervalIntegral.integral_add hpq hqp,
      ← intervalIntegral.integral_mul_const,← intervalIntegral.integral_mul_const,
      ← intervalIntegral.integral_add ((h00.sub h11).mul_const _) ((h01.add h10).mul_const _)]
    apply intervalIntegral.integral_congr
    intro t _
    have hh := (rot_coeff (L x t) (R x t)).2
    rw [LR] at hh
    unfold cp weighted
    linarith only [hh]

end PlanarAnnulus.Disk
end
end

-- BesselAsymptote.lean
section


/-!
# The regular integer Bessel asymptote
Projection limits are normalized by the exact convolution and then transferred
to higher integer orders through the adjacent-order identities.
-/
noncomputable section
open Real Set Filter Topology
namespace PlanarAnnulus.Disk

def amplitude (x : ℝ) := Real.sqrt (π*x/2)
def argument (m : ℕ) (x : ℝ) := x-(m:ℝ)*π/2-π/4

theorem projection_values :
    Tendsto Pcoef atTop (𝓝 (1/Real.sqrt π)) ∧ Tendsto Qcoef atTop (𝓝 (1/Real.sqrt π)) := by
  obtain ⟨a,b,ha,hp,hq⟩ := pq_limit
  have h₁ := (normalized_limit p_cont p_cont hp hp).sub (normalized_limit q_cont q_cont hq hq)
  have h₂ := (normalized_limit p_cont q_cont hp hq).add (normalized_limit q_cont p_cont hq hp)
  have hd : Tendsto (fun x => normalized Pcoef Pcoef x - normalized Qcoef Qcoef x) atTop
      (𝓝 0) := by
    apply ((hq.const_mul 2).div_atTop Real.tendsto_sqrt_atTop).congr'
    filter_upwards [eventually_gt_atTop (0:ℝ)] with x hx
    have hr := Real.sqrt_pos.mpr hx

    rw [(rotating_integrals hx).1,Qcoef]
    field_simp; ring

  have hs : Tendsto (fun x => normalized Pcoef Qcoef x + normalized Qcoef Pcoef x) atTop
      (𝓝 2) := by
    rw [← sub_zero (2:ℝ)]
    apply (tendsto_const_nhds.sub ((hp.const_mul 2).div_atTop Real.tendsto_sqrt_atTop)).congr'
    filter_upwards [eventually_gt_atTop (0:ℝ)] with x hx
    have hr := Real.sqrt_pos.mpr hx

    rw [(rotating_integrals hx).2,Pcoef]
    have he : 2 * (Real.sqrt x * (y0 x*Real.cos x-y1 x*Real.sin x)) / Real.sqrt x =
        2*(y0 x*Real.cos x-y1 x*Real.sin x) := by field_simp
    rw [he]
    linarith only [Real.sin_sq_add_cos_sq x]
  have he₁ := tendsto_nhds_unique h₁ hd
  have he₂ := tendsto_nhds_unique h₂ hs
  have hπ := Real.pi_pos
  have hb : 0 < b := by
    by_contra! h
    linarith only [he₂,mul_nonpos_of_nonneg_of_nonpos (mul_pos hπ ha).le h]
  have he : a = b := by
    have h : a^2 = b^2 := mul_left_cancel₀ hπ.ne' (by linarith only [he₁])
    nlinarith
  subst b
  have he : a = 1/Real.sqrt π := by
    have hr := Real.sqrt_pos.mpr hπ
    rw [eq_div_iff hr.ne']
    have heq : (a*Real.sqrt π)^2=1 := by
      rw [mul_pow,Real.sq_sqrt hπ.le]
      linarith only [he₂]
    nlinarith only [heq,mul_pos ha hr]
  rw [he] at hp hq
  exact ⟨hp,hq⟩

theorem scale_eq {x : ℝ} (hx : 0 < x) :
    amplitude x = (Real.sqrt π*Real.sqrt 2/2)*Real.sqrt x := by
  have hπ := Real.pi_pos
  have hs : (amplitude x)^2 = ((Real.sqrt π*Real.sqrt 2/2)*Real.sqrt x)^2 := by
    rw [amplitude,Real.sq_sqrt (by positivity),mul_pow, div_pow,mul_pow,Real.sq_sqrt hπ.le,
        Real.sq_sqrt (by norm_num),Real.sq_sqrt hx.le]
    ring
  have hp : 0 ≤ amplitude x := Real.sqrt_nonneg _
  nlinarith only [hs,hp,show (0:ℝ) ≤ Real.sqrt π*Real.sqrt 2/2*Real.sqrt x by positivity]

theorem rot_back (x : ℝ) :
    Pcoef x*Real.cos x + Qcoef x*Real.sin x = Real.sqrt x * y0 x ∧
    Qcoef x*Real.cos x - Pcoef x*Real.sin x = Real.sqrt x * y1 x := by
  unfold Pcoef Qcoef
  constructor
  · linarith only [congrArg (fun s : ℝ => Real.sqrt x*y0 x*s) (Real.sin_sq_add_cos_sq x)]
  · linarith only [congrArg (fun s : ℝ => Real.sqrt x*y1 x*s) (Real.sin_sq_add_cos_sq x)]

theorem order_zero_asymptote :
    Tendsto (fun x => amplitude x*Jm 0 x - Real.cos (argument 0 x)) atTop (𝓝 0) ∧
    Tendsto (fun x => amplitude x*Dm 0 x + Real.sin (argument 0 x)) atTop (𝓝 0) := by
  obtain ⟨hp,hq⟩ := projection_values
  let C := Real.sqrt π*Real.sqrt 2/2
  have hc : C*(1/Real.sqrt π) = Real.sqrt 2/2 := by
    have hp := Real.sqrt_pos.mpr Real.pi_pos
    unfold C
    field_simp
  have hP : Tendsto (fun x => C*Pcoef x-Real.sqrt 2/2) atTop (𝓝 0) := by
    simpa only [hc,sub_self] using (hp.const_mul C).sub_const (Real.sqrt 2/2)
  have hQ : Tendsto (fun x => C*Qcoef x-Real.sqrt 2/2) atTop (𝓝 0) := by
    simpa only [hc,sub_self] using (hq.const_mul C).sub_const (Real.sqrt 2/2)
  have hPc := bounded_product hP (g:=Real.cos) (Eventually.of_forall Real.abs_cos_le_one)
  have hPs := bounded_product hP (g:=Real.sin) (Eventually.of_forall Real.abs_sin_le_one)
  have hQc := bounded_product hQ (g:=Real.cos) (Eventually.of_forall Real.abs_cos_le_one)
  have hQs := bounded_product hQ (g:=Real.sin) (Eventually.of_forall Real.abs_sin_le_one)
  constructor
  · have hh := hPc.add hQs
    rw [add_zero] at hh
    apply hh.congr'
    filter_upwards [eventually_gt_atTop (0:ℝ)] with x hx
    change (C*Pcoef x-Real.sqrt 2/2)*Real.cos x+(C*Qcoef x-Real.sqrt 2/2)*Real.sin x =
      amplitude x*y0 x-Real.cos (argument 0 x)
    simp only [argument,Nat.cast_zero,zero_mul,zero_div,sub_zero,Real.cos_sub,
      Real.cos_pi_div_four,Real.sin_pi_div_four,scale_eq hx]
    unfold C
    linarith only [congrArg (fun s : ℝ => Real.sqrt π*Real.sqrt 2/2*s) (rot_back x).1]
  · have hh := hQc.sub hPs
    rw [sub_zero] at hh
    apply hh.congr'
    filter_upwards [eventually_gt_atTop (0:ℝ)] with x hx
    rw [Dm_zero]
    change (C*Qcoef x-Real.sqrt 2/2)*Real.cos x-(C*Pcoef x-Real.sqrt 2/2)*Real.sin x =
      amplitude x*y1 x+Real.sin (argument 0 x)
    simp only [argument,Nat.cast_zero,zero_mul,zero_div,sub_zero,Real.sin_sub,
      Real.cos_pi_div_four,Real.sin_pi_div_four,scale_eq hx]
    unfold C
    linarith only [congrArg (fun s : ℝ => Real.sqrt π*Real.sqrt 2/2*s) (rot_back x).2]

theorem vanishing_order {m : ℕ}
    (h : Tendsto (fun x => amplitude x*Jm m x-Real.cos (argument m x)) atTop (𝓝 0)) :
    Tendsto (fun x => (m:ℝ)/x * (amplitude x*Jm m x)) atTop (𝓝 0) := by
  have hs : Tendsto (fun x : ℝ => (m:ℝ)/x) atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_id
  have hc := bounded_product hs (g:=fun x => Real.cos (argument m x))
    (Eventually.of_forall fun _ => Real.abs_cos_le_one _)
  have hh := (hs.mul h).add hc
  rw [mul_zero,add_zero] at hh
  apply hh.congr'
  exact Eventually.of_forall fun x => by dsimp; ring

theorem higher_asymptote (m : ℕ) :
    Tendsto (fun x => amplitude x*Jm m x - Real.cos (argument m x)) atTop (𝓝 0) ∧
    Tendsto (fun x => amplitude x*Dm m x + Real.sin (argument m x)) atTop (𝓝 0) := by
  induction m with
  | zero => exact order_zero_asymptote
  | succ m ih =>
    have he (x : ℝ) : argument (m+1) x = argument m x - π/2 := by
      unfold argument; push_cast; ring
    have hh : Tendsto (fun x => amplitude x*Jm (m+1) x-Real.cos (argument (m+1) x))
        atTop (𝓝 0) := by
      have hl := (vanishing_order ih.1).sub ih.2
      rw [sub_zero] at hl
      apply hl.congr'
      apply Eventually.of_forall
      intro x
      try dsimp
      rw [he, Real.cos_sub_pi_div_two, Dm]
      ring
    refine ⟨hh,?_⟩
    have hl := ih.1.sub (vanishing_order hh)
    rw [sub_zero] at hl
    apply hl.congr'
    filter_upwards [eventually_gt_atTop (0:ℝ)] with x hx

    rw [he,Real.sin_sub_pi_div_two,Dm_succ _ hx]
    push_cast
    ring

theorem Jm_asymptote (m : ℕ) :
    Tendsto (fun x => Real.sqrt (π*x/2)*Jm m x - Real.cos (x-(m:ℝ)*π/2-π/4)) atTop (𝓝 0) :=
  (higher_asymptote m).1

theorem Dm_asymptote (m : ℕ) :
    Tendsto (fun x => Real.sqrt (π*x/2)*Dm m x + Real.sin (x-(m:ℝ)*π/2-π/4)) atTop (𝓝 0) :=
  (higher_asymptote m).2

end PlanarAnnulus.Disk
end
end

-- Sharp.lean
section


/-!
# From the width and finite count estimates to the sharp assertions
Theorems in this file use an arbitrary ordered spectrum. The analytic inputs are
listed explicitly, separately from the conclusions about all indices and energies.
-/
noncomputable section
open Set Filter Topology

namespace PlanarAnnulus
abbrev Sequence := ℕ → ℝ
def D (ρ : ℝ) := 1 - ρ ^ 2
def q (m : ℕ) : ℝ :=
  2 * (m : ℝ) * (m + 1) * (m + 3) * (3 * m + 4) / ((m + 2) * (5 * m + 6))

structure Ordered (ν : Sequence) : Prop where
  zero : ν 0 = 0
  mono : Monotone ν
  unbounded : ∀ E : ℝ, ∃ k, E ≤ ν k

open Classical in
def count (ν : Sequence) (E : ℝ) : ℕ := if h : ∃ k, E ≤ ν k then Nat.find h else 0

variable {ν : Sequence} {ρ E : ℝ} {k : ℕ}

theorem count_le_level (hν : Ordered ν) (E : ℝ) : E ≤ ν (count ν E) := by
  classical
  unfold count
  rw [dite_eq_left (hν.unbounded E)]
  exact Nat.find_spec (hν.unbounded E)

theorem lt_count_iff (hν : Ordered ν) : k < count ν E ↔ ν k < E := by
  classical
  constructor
  · intro h
    unfold count at h
    rw [dite_eq_left (hν.unbounded E)] at h
    exact lt_of_not_ge (Nat.find_min (hν.unbounded E) h)
  · intro h
    exact lt_of_not_ge fun hle => (not_le.mpr h) ((count_le_level hν E).trans (hν.mono hle))

theorem count_eq_card (hν : Ordered ν) (E : ℝ) : count ν E = {k | ν k < E}.ncard := by
  have he : {k | ν k < E} = (↑(Finset.range (count ν E)) : Set ℕ) := by
    ext k
    simp [lt_count_iff hν]
  rw [he, Set.ncard_coe_finset, Finset.card_range]

theorem D_pos (hρ : ρ ∈ Ioo 0 1) : 0 < D ρ := by
  unfold D
  nlinarith [hρ.1, hρ.2]

theorem D_le_one (ρ : ℝ) : D ρ ≤ 1 := by
  unfold D
  linarith [sq_nonneg ρ]

/-- The exact rational thresholds in the finite computation. -/
def C (k : ℕ) : ℝ :=
  if k = 7 then 49/2 else if 9 ≤ k ∧ k ≤ 40 then 4*((k:ℝ)-1)
  else 4*(k:ℝ) - (5/128)*⌈16 * Real.sqrt k⌉₊

def target (k : ℕ) : ℝ := 4*(k:ℝ) - (5/8)*Real.sqrt k

theorem C_bounds (hk : 2 ≤ k) (hk' : k ≤ 1029) :
    0 < C k ∧ C k ≤ target k ∧ (k:ℝ) - C k / 4 < 128 / 25 := by
  have h2 : (2:ℝ) ≤ k := by exact_mod_cast hk
  have h1029 : (k:ℝ) ≤ 1029 := by exact_mod_cast hk'
  have hs := Real.sq_sqrt (show (0:ℝ) ≤ k by positivity)
  have hs0 := Real.sqrt_nonneg (k:ℝ)
  unfold C target
  split_ifs with hx hy
  · have h7 : (k:ℝ) = 7 := by exact_mod_cast hx
    have hr : Real.sqrt k ≤ 3 := by nlinarith
    constructor
    · norm_num
    constructor <;> linarith
  · have h40 : (k:ℝ) ≤ 40 := by exact_mod_cast hy.2
    have hr : Real.sqrt k ≤ 32 / 5 := by nlinarith
    constructor
    · linarith
    constructor <;> linarith
  · have hlo := Nat.le_ceil (16 * Real.sqrt k)
    have hhi := Nat.ceil_lt_add_one (show 0 ≤ 16 * Real.sqrt k by positivity)
    have hr : Real.sqrt k ≤ 65 / 2 := by nlinarith
    have hk1 : Real.sqrt k ≤ (k:ℝ) := by nlinarith
    constructor
    · linarith
    constructor <;> linarith

theorem target_bounds (hk : 1030 ≤ k) :
    (4096:ℝ) < target k ∧ (125/64 * Real.sqrt k)^2 < target k := by
  have h : (1030:ℝ) ≤ k := by exact_mod_cast hk
  have hs := Real.sq_sqrt (show (0:ℝ) ≤ k by positivity)
  have hlin : Real.sqrt k ≤ (k:ℝ) / 64 + 16 := by
    nlinarith [sq_nonneg (Real.sqrt k - 32)]
  unfold target
  constructor <;> nlinarith

def TailCount (ρ : ℝ) (ν : Sequence) : Prop :=
  ∀ K : ℝ, 64 ≤ K → D ρ * K^2 / 4 + 2*K/25 < (count ν (K^2) : ℝ)

def FiniteCount (ρ : ℝ) (ν : Sequence) : Prop :=
  ∀ k : ℕ, 2 ≤ k → k ≤ 1029 → ∀ K : ℝ, 0 < K → K ≤ 64 →
    D ρ * K^2 = C k → k < count ν (K^2)

theorem exists_frequency (hρ : ρ ∈ Ioo 0 1) {x : ℝ} (hx : 0 < x) :
    ∃ K : ℝ, 0 < K ∧ D ρ * K^2 = x ∧ x ≤ K^2 := by
  have hd := D_pos hρ
  let K := Real.sqrt (x / D ρ)
  have hk : 0 < K := Real.sqrt_pos.mpr (div_pos hx hd)
  have he : D ρ * K^2 = x := by
    dsimp [K]
    rw [Real.sq_sqrt (by positivity), mul_div_cancel₀ _ hd.ne']
  refine ⟨K, hk, he, ?_⟩
  calc
    x = D ρ * K^2 := he.symm
    _ ≤ 1 * K^2 := mul_le_mul_of_nonneg_right (D_le_one _) (sq_nonneg _)
    _ = K^2 := one_mul _

theorem subcritical (hρ : ρ ∈ Ioo 0 1) (hν : Ordered ν)
    (ht : TailCount ρ ν) (hf : FiniteCount ρ ν)
    (hk : 2 ≤ k) (hk' : k ≤ 1029) : D ρ * ν k < C k := by
  obtain ⟨hpos, _, hdef⟩ := C_bounds hk hk'
  obtain ⟨K, hK, he, _⟩ := exists_frequency hρ hpos
  have hcount : k < count ν (K^2) := by
    rcases le_total K 64 with h | h
    · exact hf k hk hk' K hK h he
    · have hb := ht K h
      rw [he] at hb
      have hc : (k:ℝ) < count ν (K^2) := by linarith
      exact_mod_cast hc
  exact (mul_lt_mul_of_pos_left ((lt_count_iff hν).mp hcount) (D_pos hρ)).trans_eq he

theorem all_higher (hρ : ρ ∈ Ioo 0 1) (hν : Ordered ν)
    (ht : TailCount ρ ν) (hf : FiniteCount ρ ν)
    (hk : 2 ≤ k) : D ρ * ν k < target k := by
  by_cases hk' : k ≤ 1029
  · exact (subcritical hρ hν ht hf hk hk').trans_le (C_bounds hk hk').2.1
  obtain ⟨hb, hsq⟩ := target_bounds (show 1030 ≤ k by omega)
  obtain ⟨K, hK, he, hle⟩ := exists_frequency hρ (show 0 < target k by linarith)
  have h64 : 64 ≤ K := by nlinarith
  have hscale : 125/64 * Real.sqrt k < K := by nlinarith
  have hcount : k < count ν (K^2) := by
    have hh := ht K h64
    rw [he] at hh
    unfold target at hh
    have hc : (k:ℝ) < count ν (K^2) := by linarith
    exact_mod_cast hc
  exact (mul_lt_mul_of_pos_left ((lt_count_iff hν).mp hcount) (D_pos hρ)).trans_eq he


/-- Ground tests through angular order four and small-hole lower bounds. -/
structure LowModes (ρ : ℝ) (ν : Sequence) : Prop where
  first : 1 ≤ ν 1
  inner : ρ ≤ 1/3 → 2 ≤ ν 1
  trial : ∀ m : ℕ, 1 ≤ m → m ≤ 4 → ν (2*m) ≤ q m

theorem trial_gap (hρ : ρ ∈ Ioo 0 1) (hν : Ordered ν)
    (hl : LowModes ρ ν) {m : ℕ} (hm : 1 ≤ m) (hm' : m ≤ 4) (hkm : k ≤ 2*m)
    (hx : q m - 2 < 4*((k:ℝ)-1)) (hy : (8/9)*(q m - 1) < 4*((k:ℝ)-1)) :
    D ρ * (ν k - ν 1) < 4*((k:ℝ)-1) := by
  have hq := (hν.mono hkm).trans (hl.trial m hm hm')
  have hd := D_pos hρ
  rcases le_total ρ (1/3) with h | h
  · have h2 := hl.inner h
    have hq2 : 0 ≤ q m - 2 := by
      have hm2 := hν.mono (show 1 ≤ 2 * m by omega)
      linarith [hl.trial m hm hm']
    calc
      _ ≤ D ρ * (q m - 2) := mul_le_mul_of_nonneg_left (by linarith) hd.le
      _ ≤ 1 * (q m - 2) := mul_le_mul_of_nonneg_right (D_le_one _) hq2
      _ < _ := by linarith
  · have h1 := hl.first
    have hq1 : 0 ≤ q m - 1 := by
      have hm2 := hν.mono (show 1 ≤ 2 * m by omega)
      linarith [hl.trial m hm hm']
    have hd' : D ρ ≤ 8/9 := by unfold D; nlinarith
    calc
      _ ≤ D ρ * (q m - 1) := mul_le_mul_of_nonneg_left (by linarith) hd.le
      _ ≤ (8/9) * (q m - 1) := mul_le_mul_of_nonneg_right hd' hq1
      _ < _ := hy

theorem index_gap (hρ : ρ ∈ Ioo 0 1) (hν : Ordered ν)
    (ht : TailCount ρ ν) (hf : FiniteCount ρ ν) (hl : LowModes ρ ν)
    (hk : 2 ≤ k) : D ρ * (ν k - ν 1) < 4*((k:ℝ)-1) := by
  have hd := D_pos hρ
  have hp : 0 < D ρ * ν 1 := mul_pos hd (lt_of_lt_of_le zero_lt_one hl.first)
  by_cases hk41 : 41 ≤ k
  · have hk' : (41:ℝ) ≤ k := by exact_mod_cast hk41
    have hs := Real.sq_sqrt (show (0:ℝ) ≤ k by positivity)
    have hs' : 32/5 < Real.sqrt k := by nlinarith [Real.sqrt_nonneg (k:ℝ)]
    have he := all_higher hρ hν ht hf hk
    unfold target at he
    rw [mul_sub]
    linarith
  have hc := subcritical hρ hν ht hf hk (by omega)
  by_cases hk9 : 9 ≤ k
  · have hx : C k = 4*((k:ℝ)-1) := by
      unfold C
      rw [ite_eq_right (by omega), ite_eq_left (by omega)]
    rw [hx] at hc
    rw [mul_sub]
    linarith
  by_cases hk7 : k = 7
  · subst k
    norm_num [C] at hc ⊢
    rw [mul_sub]
    rcases le_total (1/2) (D ρ) with h | h
    · have hm := mul_le_mul_of_nonneg_left hl.first hd.le
      linarith
    · have hq := (hν.mono (show 7 ≤ 2*4 by decide)).trans
        (hl.trial 4 (by decide) (by decide))
      have hm := mul_le_mul_of_nonneg_left hq hd.le
      norm_num [q] at hm
      linarith
  have hcases : k=2 ∨ k=3 ∨ k=4 ∨ k=5 ∨ k=6 ∨ k=8 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl
  · apply trial_gap hρ hν hl (m:=1) <;> norm_num [q]
  · apply trial_gap hρ hν hl (m:=2) <;> norm_num [q]
  · apply trial_gap hρ hν hl (m:=2) <;> norm_num [q]
  · apply trial_gap hρ hν hl (m:=3) <;> norm_num [q]
  · apply trial_gap hρ hν hl (m:=3) <;> norm_num [q]
  · apply trial_gap hρ hν hl (m:=4) <;> norm_num [q]

def surplus (ρ : ℝ) (ν : Sequence) (E : ℝ) : ℝ := count ν E - D ρ * E / 4

theorem surplus_first (hν : Ordered ν) (h1 : 0 < ν 1) (ρ : ℝ) :
    surplus ρ ν (ν 1) = 1 - D ρ * ν 1 / 4 := by
  have hc : count ν (ν 1) = 1 := by
    have lo : 0 < count ν (ν 1) := (lt_count_iff hν).mpr (by simpa [hν.zero] using h1)
    have hi : ¬ 1 < count ν (ν 1) := by rw [lt_count_iff hν]; exact lt_irrefl _
    omega
  simp [surplus, hc]

theorem surplus_unique (hρ : ρ ∈ Ioo 0 1) (hν : Ordered ν)
    (ht : TailCount ρ ν) (hf : FiniteCount ρ ν) (hl : LowModes ρ ν)
    (hE : 0 < E) (hne : E ≠ ν 1) : surplus ρ ν (ν 1) < surplus ρ ν E := by
  rw [surplus_first hν (lt_of_lt_of_le zero_lt_one hl.first)]
  unfold surplus
  have h0 : 0 < count ν E := (lt_count_iff hν).mpr (by simpa [hν.zero] using hE)
  have hle := count_le_level hν E
  by_cases he : count ν E = 1
  · rw [he] at hle ⊢
    have hp := mul_lt_mul_of_pos_left (lt_of_le_of_ne hle hne) (D_pos hρ)
    push_cast
    linarith
  · have hi := index_gap hρ hν ht hf hl (show 2 ≤ count ν E by omega)
    rw [mul_sub] at hi
    have hp := mul_le_mul_of_nonneg_left hle (D_pos hρ).le
    linarith


def correction (ρ : ℝ) (ν : Sequence) (k : ℕ) := (4*(k:ℝ)-D ρ*ν k) / Real.sqrt k

theorem correction_one (ρ : ℝ) (ν : Sequence) :
    correction ρ ν 1 = 4 - D ρ * ν 1 := by simp [correction]

theorem correction_high (hρ : ρ ∈ Ioo 0 1) (hν : Ordered ν)
    (ht : TailCount ρ ν) (hf : FiniteCount ρ ν) (hk : 2 ≤ k) :
    5/8 < correction ρ ν k := by
  have hk0 : 0 < k := by omega
  have hp : 0 < Real.sqrt k := by positivity
  rw [correction, lt_div_iff₀ hp]
  have hh := all_higher hρ hν ht hf hk
  unfold target at hh
  linarith

variable {s : ℝ → Sequence} {Λ : ℝ}

/-- Independent analytic inputs for an entire family of radii. -/
structure FamilyInputs (s : ℝ → Sequence) (Λ : ℝ) : Prop where
  ordered : ∀ ρ ∈ Ioo (0:ℝ) 1, Ordered (s ρ)
  tail : ∀ ρ ∈ Ioo (0:ℝ) 1, TailCount ρ (s ρ)
  finite : ∀ ρ ∈ Ioo (0:ℝ) 1, FiniteCount ρ (s ρ)
  low : ∀ ρ ∈ Ioo (0:ℝ) 1, LowModes ρ (s ρ)
  first_anti : AntitoneOn (fun ρ => s ρ 1) (Ioo 0 1)
  disk_limit : Tendsto (fun ρ => s ρ 1) (𝓝[>] (0:ℝ)) (𝓝 Λ)
  disk_lb : 27/8 < Λ

theorem first_le_disk (h : FamilyInputs s Λ) (hρ : ρ ∈ Ioo 0 1) : s ρ 1 ≤ Λ := by
  apply ge_of_tendsto h.disk_limit
  filter_upwards [Ioo_mem_nhdsGT hρ.1] with x hx
  exact h.first_anti ⟨hx.1, hx.2.trans hρ.2⟩ hρ hx.2.le

/-- The separation is quantitative at every radius and at every index. -/
theorem correction_separation (h : FamilyInputs s Λ) (hρ : ρ ∈ Ioo 0 1) (hk : 1 ≤ k) :
    4 - Λ + (if k = 1 then ρ^2 * Λ else Λ - 27 / 8) ≤ correction ρ (s ρ) k := by
  by_cases hk1 : k = 1
  · subst k
    rw [ite_eq_left rfl, correction_one]
    have hx := mul_le_mul_of_nonneg_left (first_le_disk h hρ) (D_pos hρ).le
    unfold D at hx ⊢
    nlinarith
  · rw [ite_eq_right hk1]
    have hx := correction_high hρ (h.ordered _ hρ) (h.tail _ hρ) (h.finite _ hρ)
      (show 2 ≤ k by omega)
    linarith

theorem sharp_strict (h : FamilyInputs s Λ) (hρ : ρ ∈ Ioo 0 1) (hk : 1 ≤ k) :
    4 - Λ < correction ρ (s ρ) k := by
  have hh := correction_separation h hρ hk
  have hl : 0 < Λ := by linarith [h.disk_lb]
  split_ifs at hh
  · have hr := hρ.1
    have hp : 0 < ρ^2 * Λ := by positivity
    linarith
  · linarith [h.disk_lb]

theorem to_disk (h : FamilyInputs s Λ) :
    Tendsto (fun ρ => D ρ * s ρ 1) (𝓝[>] (0:ℝ)) (𝓝 Λ) := by
  have hc : Continuous D := by unfold D; fun_prop
  have hd : Tendsto D (𝓝[>] (0:ℝ)) (𝓝 1) := by
    simpa [D] using (hc.continuousWithinAt (x:=(0:ℝ)) (s:=Ioi 0)).tendsto
  simpa using hd.mul h.disk_limit

theorem sharp_glb (h : FamilyInputs s Λ) :
    IsGLB {x | ∃ ρ ∈ Ioo (0:ℝ) 1, ∃ k : ℕ, 1 ≤ k ∧ x = correction ρ (s ρ) k}
      (4 - Λ) := by
  constructor
  · rintro _ ⟨ρ, hρ, k, hk, rfl⟩
    exact (sharp_strict h hρ hk).le
  · intro x hx
    refine ge_of_tendsto (f:=fun ρ => 4 - D ρ * s ρ 1)
      (tendsto_const_nhds.sub (to_disk h)) ?_
    filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ) < 1 by norm_num)] with ρ hρ
    exact hx ⟨ρ, hρ, 1, le_rfl, (correction_one ρ (s ρ)).symm⟩

theorem first_surplus_strictMono (h : FamilyInputs s Λ) :
    StrictMonoOn (fun ρ => surplus ρ (s ρ) (s ρ 1)) (Ioo 0 1) := by
  intro r hr t ht hrt
  have hp : 0 < s t 1 := lt_of_lt_of_le zero_lt_one (h.low t ht).first
  have ha : 0 < s r 1 := lt_of_lt_of_le zero_lt_one (h.low r hr).first
  have hd : D t < D r := by
    unfold D
    nlinarith [hr.1]
  have hprod : D t * s t 1 < D r * s r 1 := calc
    _ < D r * s t 1 := mul_lt_mul_of_pos_right hd hp
    _ ≤ _ := mul_le_mul_of_nonneg_left (h.first_anti hr ht hrt.le) (D_pos hr).le
  dsimp only
  rw [surplus_first (h.ordered _ hr) ha, surplus_first (h.ordered _ ht) hp]
  linarith

theorem min_surplus_disk_limit (h : FamilyInputs s Λ) :
    Tendsto (fun ρ => surplus ρ (s ρ) (s ρ 1)) (𝓝[>] (0:ℝ)) (𝓝 (1-Λ/4)) := by
  refine (tendsto_const_nhds.sub ((to_disk h).div_const 4)).congr' ?_
  filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ) < 1 by norm_num)] with ρ hρ
  exact (surplus_first (h.ordered _ hρ)
    (lt_of_lt_of_le zero_lt_one (h.low _ hρ).first) ρ).symm

theorem min_surplus_thin_limit (h : FamilyInputs s Λ) :
    Tendsto (fun ρ => surplus ρ (s ρ) (s ρ 1)) (𝓝[<] (1:ℝ)) (𝓝 1) := by
  have hc : Continuous (fun ρ => D ρ * Λ) := by unfold D; fun_prop
  have hu : Tendsto (fun ρ => D ρ * Λ) (𝓝[<] (1:ℝ)) (𝓝 0) := by
    simpa [D] using (hc.continuousWithinAt (x:=(1:ℝ)) (s:=Iio 1)).tendsto
  have hp : Tendsto (fun ρ => D ρ * s ρ 1) (𝓝[<] (1:ℝ)) (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu
    · filter_upwards [Ioo_mem_nhdsLT (show (0:ℝ) < 1 by norm_num)] with ρ hρ
      exact mul_nonneg (D_pos hρ).le (zero_le_one.trans (h.low _ hρ).first)
    · filter_upwards [Ioo_mem_nhdsLT (show (0:ℝ) < 1 by norm_num)] with ρ hρ
      exact mul_le_mul_of_nonneg_left (first_le_disk h hρ) (D_pos hρ).le
  have hx : Tendsto (fun ρ => 1 - D ρ * s ρ 1 / 4) (𝓝[<] (1:ℝ)) (𝓝 (1-0/4)) :=
    tendsto_const_nhds.sub (hp.div_const 4)
  simp only [zero_div, sub_zero] at hx
  refine hx.congr' ?_
  filter_upwards [Ioo_mem_nhdsLT (show (0:ℝ) < 1 by norm_num)] with ρ hρ
  exact (surplus_first (h.ordered _ hρ)
    (lt_of_lt_of_le zero_lt_one (h.low _ hρ).first) ρ).symm

end PlanarAnnulus


namespace PlanarAnnulus

theorem minimizing_sequence {s : ℝ → Sequence} {Λ : ℝ} (h : FamilyInputs s Λ)
    {r : ℕ → ℝ} {k : ℕ → ℕ} (hr : ∀ n, r n ∈ Ioo 0 1) (hk : ∀ n, 1 ≤ k n)
    (hlim : Tendsto (fun n => correction (r n) (s (r n)) (k n)) atTop (𝓝 (4 - Λ))) :
    (∀ᶠ n in atTop, k n = 1) ∧ Tendsto r atTop (𝓝 0) := by
  have hp : 0 < Λ := by linarith [h.disk_lb]
  have h1 : ∀ᶠ n in atTop, k n = 1 := by
    have ht := hlim.eventually (gt_mem_nhds (show 4-Λ < 5/8 by linarith [h.disk_lb]))
    filter_upwards [ht] with n hn
    by_contra hne
    have hhi := correction_high (hr n) (h.ordered _ (hr n)) (h.tail _ (hr n))
      (h.finite _ (hr n)) (show 2 ≤ k n by have := hk n; omega)
    exact (not_lt.mpr hhi.le) hn
  refine ⟨h1, ?_⟩
  have hu : Tendsto (fun n => (correction (r n) (s (r n)) (k n) - (4-Λ))/Λ) atTop (𝓝 0) := by
    simpa using ((hlim.sub (tendsto_const_nhds (x:=4-Λ))).div_const Λ)
  have hs : Tendsto (fun n => r n ^ 2) atTop (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu
    · exact Eventually.of_forall (fun n => sq_nonneg _)
    · filter_upwards [h1] with n hn
      have hl := correction_separation h (hr n) (hk n)
      rw [ite_eq_left hn] at hl
      rw [le_div_iff₀ hp]
      linarith
  have ht := hs.sqrt
  simp only [Real.sqrt_zero] at ht
  exact ht.congr' (Eventually.of_forall fun n => Real.sqrt_sq (hr n).1.le)

end PlanarAnnulus

end
end

-- Radial.lean
section


/-!
# Radial variational comparison for the planar annulus
All radius comparisons here are proved for the infimum of the quadratic form
on real continuously differentiable tests. Angular frequency is a natural number.
-/
noncomputable section
open Set MeasureTheory
namespace PlanarAnnulus.Radial

abbrev Fn := ℝ → ℝ

structure Test (a b : ℝ) (f g : Fn) : Prop where
  value : ContinuousOn f (Icc a b)
  slope : ContinuousOn g (Icc a b)
  deriv : ∀ x ∈ Ioo a b, HasDerivAt f (g x) x

def dens (f : Fn) (s : ℝ) := s * f s ^ 2
def form (m : ℕ) (f g : Fn) (s : ℝ) := s * g s ^ 2 + (m:ℝ)^2 / s * f s ^ 2
def defect (m : ℕ) (E₀ : ℝ) (f g : Fn) (s : ℝ) :=
  form m f g s - E₀ * dens f s

def mass (a b : ℝ) (f : Fn) := ∫ s in a..b, dens f s
def energy (a b : ℝ) (m : ℕ) (f g : Fn) := ∫ s in a..b, form m f g s
def residual (a b : ℝ) (m : ℕ) (E₀ : ℝ) (f g : Fn) :=
  ∫ s in a..b, defect m E₀ f g s

def quotients (a : ℝ) (m : ℕ) :=
  {x : ℝ | ∃ f g : Fn, Test a 1 f g ∧ 0 < mass a 1 f ∧ x = energy a 1 m f g / mass a 1 f}

def ground (a : ℝ) (m : ℕ) : ℝ := sInf (quotients a m)

variable {a b c x E₀ : ℝ} {m : ℕ} {f g : Fn}

theorem Test.restrict (hf : Test a b f g) {u v : ℝ} (hu : a ≤ u) (hv : v ≤ b) :
    Test u v f g where
  value := hf.value.mono (Icc_subset_Icc hu hv)
  slope := hf.slope.mono (Icc_subset_Icc hu hv)
  deriv x hx := hf.deriv x ⟨hu.trans_lt hx.1, hx.2.trans_le hv⟩

theorem Test.dens (hf : Test a b f g) : ContinuousOn (dens f) (Icc a b) :=
  continuousOn_id.mul (hf.value.pow 2)

theorem Test.form (hf : Test a b f g) (ha : 0 < a) (m : ℕ) :
    ContinuousOn (form m f g) (Icc a b) := by
  have hne : ∀ x ∈ Icc a b, id x ≠ (0:ℝ) := fun _ hx => (ha.trans_le hx.1).ne'
  exact (continuousOn_id.mul (hf.slope.pow 2)).add
    ((continuousOn_const.div continuousOn_id hne).mul (hf.value.pow 2))

theorem Test.defect (hf : Test a b f g) (ha : 0 < a) (m : ℕ) (E₀ : ℝ) :
    ContinuousOn (defect m E₀ f g) (Icc a b) :=
  (hf.form ha m).sub (continuousOn_const.mul hf.dens)

theorem residual_eq (ha : 0 < a) (hab : a ≤ b) (hf : Test a b f g) :
    residual a b m E₀ f g = energy a b m f g - E₀ * mass a b f := by
  unfold residual defect mass energy
  rw [intervalIntegral.integral_sub ((hf.form ha m).intervalIntegrable_of_Icc hab)
    ((hf.dens.intervalIntegrable_of_Icc hab).const_mul E₀), intervalIntegral.integral_const_mul]

theorem mass_nonneg (ha : 0 < a) (hab : a ≤ b) (f : Fn) : 0 ≤ mass a b f := by
  apply intervalIntegral.integral_nonneg hab
  intro s hs
  exact mul_nonneg (ha.le.trans hs.1) (sq_nonneg _)

theorem mass_pos (ha : 0 < a) (hab : a < b) (hf : Test a b f g)
    (hn : ∀ x ∈ Ioo a b, f x ≠ 0) : 0 < mass a b f := by
  exact intervalIntegral.intervalIntegral_pos_of_pos_on
    (hf.dens.intervalIntegrable_of_Icc hab.le)
    (fun s hs => mul_pos (ha.trans hs.1) (sq_pos_of_ne_zero (hn s hs))) hab

theorem energy_nonneg (ha : 0 < a) (hab : a ≤ b) (m : ℕ) (f g : Fn) :
    0 ≤ energy a b m f g := by
  apply intervalIntegral.integral_nonneg hab
  intro s hs
  have hx := ha.trans_le hs.1
  unfold form
  positivity

theorem test_const (a b : ℝ) : Test a b (fun _ => 1) (fun _ => 0) :=
  ⟨continuousOn_const, continuousOn_const, fun s _ => hasDerivAt_const s 1⟩

theorem quot_nonempty (ha : a ∈ Ioo 0 1) (m : ℕ) : (quotients a m).Nonempty := by
  exact ⟨_, _, _, test_const a 1, mass_pos ha.1 ha.2 (test_const a 1)
    (fun _ _ => one_ne_zero), rfl⟩

theorem quot_bdd (ha : a ∈ Ioo 0 1) (m : ℕ) : BddBelow (quotients a m) := by
  use 0
  rintro _ ⟨f, g, _, hp, rfl⟩
  exact div_nonneg (energy_nonneg ha.1 ha.2.le m f g) hp.le

theorem ground_le (ha : a ∈ Ioo 0 1) (hf : Test a 1 f g) (hp : 0 < mass a 1 f) :
    ground a m ≤ energy a 1 m f g / mass a 1 f :=
  csInf_le (quot_bdd ha m) ⟨f, g, hf, hp, rfl⟩

theorem ground_le_of_residual (ha : a ∈ Ioo 0 1) (hf : Test a 1 f g)
    (hp : 0 < mass a 1 f) (hr : residual a 1 m E₀ f g ≤ 0) : ground a m ≤ E₀ := by
  rw [residual_eq ha.1 ha.2.le hf] at hr
  exact (ground_le ha hf hp).trans ((div_le_iff₀ hp).mpr (sub_nonpos.mp hr))

theorem le_ground (ha : a ∈ Ioo 0 1)
    (h : ∀ f g, Test a 1 f g → 0 < mass a 1 f → 0 ≤ residual a 1 m E₀ f g) :
    E₀ ≤ ground a m := by
  apply le_csInf (quot_nonempty ha m)
  rintro _ ⟨f, g, hf, hp, rfl⟩
  have hr := h f g hf hp
  rw [residual_eq ha.1 ha.2.le hf] at hr
  exact (le_div_iff₀ hp).mpr (sub_nonneg.mp hr)

theorem residual_ground (ha : a ∈ Ioo 0 1) (hf : Test a 1 f g) :
    0 ≤ residual a 1 m (ground a m) f g := by
  rw [residual_eq ha.1 ha.2.le hf]
  rcases (mass_nonneg ha.1 ha.2.le f).eq_or_lt with h | h
  · rw [← h, mul_zero, sub_zero]
    exact energy_nonneg ha.1 ha.2.le m f g
  · exact sub_nonneg.mpr ((le_div_iff₀ h).mp (ground_le ha hf h))

/-- Pointwise comparison with the angular potential at a larger radius. -/
theorem potential (hx : 0 < x) (hxb : x ≤ b) (hE : E₀ ≤ (m:ℝ)^2 / b^2) (f g : Fn) :
    0 ≤ defect m E₀ f g x := by
  have hpot : E₀ * x ≤ (m:ℝ)^2 / x := by
    have hb := hx.trans_le hxb
    have hsq : x^2 ≤ b^2 := by nlinarith
    have hle : E₀ ≤ (m:ℝ)^2 / x^2 :=
      hE.trans (div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) hsq)
    rw [le_div_iff₀ (by positivity), pow_two, ← mul_assoc] at hle
    exact (le_div_iff₀ hx).mpr hle
  have hmul := mul_le_mul_of_nonneg_right hpot (sq_nonneg (f x))
  have hn := mul_nonneg hx.le (sq_nonneg (g x))
  unfold defect form dens
  linarith

theorem square_le_ground (ha : a ∈ Ioo 0 1) (m : ℕ) : (m:ℝ)^2 ≤ ground a m := by
  refine le_ground ha fun f g _ _ => intervalIntegral.integral_nonneg ha.2.le ?_
  intro s hs
  exact potential (ha.1.trans_le hs.1) hs.2 (by simp) f g

/-- The secant to 1/s supplies the constant trial bound without a logarithm. -/
theorem const_upper (ha : a ∈ Ioo 0 1) (m : ℕ) : ground a m ≤ (m:ℝ)^2 / a := by
  have hf := test_const a 1
  refine ground_le_of_residual ha hf (mass_pos ha.1 ha.2 hf (fun _ _ => one_ne_zero)) ?_
  let line : Fn := fun s => (m:ℝ)^2 / a * (1+a-2*s)
  have hcont : Continuous line := by unfold line; fun_prop
  have hline : (∫ s in a..(1:ℝ), line s) = 0 := by
    let F : Fn := fun s => (m:ℝ)^2 / a * ((1+a)*s-s^2)
    have hd : ∀ s ∈ Ioo a 1, HasDerivAt F (line s) s := by
      intro s _
      unfold F line
      convert! (((hasDerivAt_id' s).const_mul (1+a)).sub (hasDerivAt_pow 2 s)).const_mul
        ((m:ℝ)^2 / a) using 1
      norm_num
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ha.2.le
      (show ContinuousOn F (Icc a 1) by unfold F; fun_prop) hd
      (hcont.intervalIntegrable _ _)]
    unfold F
    ring
  refine le_trans (b:=(∫ s in a..(1:ℝ), line s)) ?_ hline.le
  apply intervalIntegral.integral_mono_on ha.2.le
    ((hf.defect ha.1 m ((m:ℝ)^2/a)).intervalIntegrable_of_Icc ha.2.le)
    (hcont.intervalIntegrable _ _)
  intro s hs
  have hs0 := ha.1.trans_le hs.1
  have ha0 := ha.1
  have hprod := mul_nonneg (sq_nonneg (m:ℝ))
    (mul_nonneg (sub_nonneg.mpr hs.1) (sub_nonneg.mpr hs.2))
  unfold line defect form dens
  field_simp
  nlinarith only [hprod]

theorem ground_antitone (m : ℕ) : AntitoneOn (fun a => ground a m) (Ioo 0 1) := by
  intro a ha b hb hab
  have hu : ground b m ≤ (m:ℝ)^2 / b^2 :=
    (const_upper hb m).trans (div_le_div_of_nonneg_left (sq_nonneg _) (by
      have := hb.1; positivity) (by nlinarith [hb.1, hb.2]))
  apply le_ground ha
  intro f g hf _
  have hf₁ := hf.restrict le_rfl hb.2.le
  have hf₂ := hf.restrict hab le_rfl
  have h₁ : 0 ≤ residual a b m (ground b m) f g := by
    apply intervalIntegral.integral_nonneg hab
    intro s hs
    exact potential (ha.1.trans_le hs.1) hs.2 hu f g
  have h₂ := residual_ground (m:=m) hb hf₂
  unfold residual
  rw [← intervalIntegral.integral_add_adjacent_intervals
    ((hf₁.defect ha.1 m (ground b m)).intervalIntegrable_of_Icc hab)
    ((hf₂.defect hb.1 m (ground b m)).intervalIntegrable_of_Icc hb.2.le)]
  exact add_nonneg h₁ h₂


/-- The exact square-completion identity, including its boundary term. -/
def fluxD (Y Y' f g : Fn) (s : ℝ) :=
  Y' s * f s ^ 2 + Y s * (2 * f s * g s)

theorem square_identity (hx : 0 < x) (Y Y' f g : Fn) (m : ℕ) (E₀ : ℝ) :
    defect m E₀ f g x - fluxD Y Y' f g x =
      x * (g x - Y x * f x / x)^2 +
      ((m:ℝ)^2 - E₀*x^2 - Y x ^ 2 - x*Y' x) * f x ^ 2 / x := by
  unfold defect form dens fluxD
  field_simp; ring


theorem flux_integral {Y Y' : Fn} (hab : a ≤ b)
    (hf : Test a b f g) (hy : Test a b Y Y') :
    (∫ s in a..b, fluxD Y Y' f g s) = Y b * f b ^ 2 - Y a * f a ^ 2 := by
  have hc : ContinuousOn (fluxD Y Y' f g) (Icc a b) :=
    (hy.slope.mul (hf.value.pow 2)).add
      (hy.value.mul ((continuousOn_const.mul hf.value).mul hf.slope))
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (f:=fun s => Y s * f s ^ 2)
    hab (hy.value.mul (hf.value.pow 2)) _ (hc.intervalIntegrable_of_Icc hab)
  intro s hs
  simpa [fluxD, Pi.pow_apply] using! (hy.deriv s hs).mul ((hf.deriv s hs).pow 2)

theorem lower_flux {Y Y' : Fn} (ha : 0 < a) (hab : a ≤ b)
    (hf : Test a b f g) (hy : Test a b Y Y')
    (hc : ∀ s ∈ Icc a b, 0 ≤ (m:ℝ)^2 - E₀*s^2 - Y s ^ 2 - s*Y' s) :
    Y b * f b ^ 2 - Y a * f a ^ 2 ≤ residual a b m E₀ f g := by
  rw [← flux_integral hab hf hy]
  have hcont : ContinuousOn (fluxD Y Y' f g) (Icc a b) :=
    (hy.slope.mul (hf.value.pow 2)).add
      (hy.value.mul ((continuousOn_const.mul hf.value).mul hf.slope))
  apply intervalIntegral.integral_mono_on hab (hcont.intervalIntegrable_of_Icc hab)
    ((hf.defect ha m E₀).intervalIntegrable_of_Icc hab)
  intro s hs
  have hs0 := ha.trans_le hs.1
  rw [← sub_nonneg, square_identity hs0]
  exact add_nonneg (mul_nonneg hs0.le (sq_nonneg _))
    (div_nonneg (mul_nonneg (hc s hs) (sq_nonneg _)) hs0.le)

def Ythird (s : ℝ) := 3*(s-1/3)*(1-s)/2
def Ythird' (s : ℝ) := 2 - 3*s

theorem third_barrier : (2:ℝ) ≤ ground (1/3) 1 := by
  have ha : (1/3:ℝ) ∈ Ioo 0 1 := by norm_num
  have hy : Test (1/3) 1 Ythird Ythird' := by
    constructor
    · unfold Ythird; fun_prop
    · unfold Ythird'; fun_prop
    · intro s _
      have hi := hasDerivAt_id' s
      unfold Ythird Ythird'
      convert! (((hi.sub_const (1/3)).const_mul 3).mul
        (hi.const_sub 1)).div_const 2 using 1; ring
  refine le_ground ha fun f g hf _ => ?_
  have hc : ∀ s ∈ Icc (1/3:ℝ) 1, 0 ≤ ((1:ℕ):ℝ)^2 - 2*s^2 - Ythird s ^ 2 - s*Ythird' s := by
    intro s hs
    have hh : 0 ≤ 1 - 9/4*(s-1/3)^2 := by nlinarith [hs.1, hs.2]
    unfold Ythird Ythird'
    push_cast
    nlinarith only [mul_nonneg (sq_nonneg (1-s)) hh]
  have hh := lower_flux ha.1 ha.2.le hf hy hc
  norm_num [Ythird] at hh
  exact hh

theorem inner_lower (ha : a ∈ Ioo 0 1) (h : a ≤ 1/3) : 2 ≤ ground a 1 :=
  third_barrier.trans (ground_antitone 1 ha (show (1/3:ℝ) ∈ Ioo 0 1 by norm_num) h)

/-- Restrict the polynomial trial directly to the annulus. -/
def trial (m : ℕ) (s : ℝ) := s^m * (1 - (m:ℝ)/(m+2)*s^2)
def trial' (m : ℕ) (s : ℝ) := (m:ℝ)*s^m/s * (1-s^2)

theorem hasDerivAt_monomial (hm : 1 ≤ m) (hx : 0 < x) :
    HasDerivAt (fun s => s^m) ((m:ℝ)*x^m/x) x := by
  have he : (m:ℝ)*x^m/x = (m:ℝ)*x^(m-1) := by
    rw [div_eq_iff hx.ne', mul_assoc, ← pow_succ, Nat.sub_add_cancel hm]
  rw [he]
  exact hasDerivAt_pow m x

theorem trial_test (ha : a ∈ Ioo 0 1) (hm : 1 ≤ m) : Test a 1 (trial m) (trial' m) := by
  constructor
  · unfold trial; fun_prop
  · have hn : ∀ x ∈ Icc a 1, x ≠ (0:ℝ) := fun x hx => (ha.1.trans_le hx.1).ne'
    unfold trial'
    fun_prop (disch := first | exact hn | exact hn _ ‹_›)
  · intro s hs
    have hx := ha.1.trans hs.1
    have hm2 : (m:ℝ)+2 ≠ 0 := by positivity
    unfold trial trial'
    convert! (hasDerivAt_monomial hm hx).mul
      (((hasDerivAt_pow 2 s).const_mul ((m:ℝ)/(m+2))).const_sub 1) using 1
    norm_num
    field_simp; ring


theorem trial_pos (hm : 1 ≤ m) (hx : x ∈ Ioo 0 1) : 0 < trial m x := by
  have hp := hx.1
  have hz : (m:ℝ)/(m+2) < 1 := by
    rw [div_lt_iff₀ (by positivity)]
    linarith
  have hh : (m:ℝ)/(m+2)*x^2 < 1 :=
    lt_of_le_of_lt (mul_le_of_le_one_right (by positivity) (by nlinarith [hx.2])) hz
  unfold trial
  exact mul_pos (pow_pos hp _) (sub_pos.mpr hh)

/-- An explicit primitive of the trial defect for angular order m. -/
def P (m : ℕ) (s : ℝ) :=
  let M := (m:ℝ)
  let u := 1-s^2
  let A := 3*M^4 + 7*M^3 + 4*M^2
  let B := 2*M^4 + 27*M^3 + 60*M^2 + 36*M
  let C₀ := 2*M^3 + 32*M^2 + 76*M + 48
  M / ((M+2)^3*(5*M+6)) * (s^m)^2 * (A*u^3+B*u^2+C₀*u)

theorem P_pos (hm : 1 ≤ m) (hx : x ∈ Ioo 0 1) : 0 < P m x := by
  have h1 : 0 < m := by omega
  have h2 := hx.1
  have h3 : 0 < 1-x^2 := by nlinarith [hx.2]
  unfold P
  dsimp only
  positivity

set_option maxHeartbeats 1000000 in
theorem P_deriv (hm : 1 ≤ m) (hx : 0 < x) :
    HasDerivAt (P m) (defect m (q m) (trial m) (trial' m) x) x := by
  let M := (m:ℝ)
  let A := 3*M^4 + 7*M^3 + 4*M^2
  let B := 2*M^4 + 27*M^3 + 60*M^2 + 36*M
  let C₀ := 2*M^3 + 32*M^2 + 76*M + 48
  have hu := (hasDerivAt_pow 2 x).const_sub 1
  have hr := (((hu.pow 3).const_mul A).add ((hu.pow 2).const_mul B)).add (hu.const_mul C₀)
  have hd := (((hasDerivAt_monomial hm hx).pow 2).const_mul
    (M / ((M+2)^3*(5*M+6)))).mul hr
  convert! hd using 1
  dsimp [M, A, B, C₀, defect, form, dens, q, trial, trial', Pi.pow_apply]
  norm_num
  field_simp; ring


theorem trial_upper (ha : a ∈ Ioo 0 1) (hm : 1 ≤ m) : ground a m < q m := by
  have hf := trial_test ha hm
  have hp := mass_pos ha.1 ha.2 hf (fun x hx => (trial_pos hm
    (show x ∈ Ioo 0 1 from ⟨ha.1.trans hx.1, hx.2⟩)).ne')
  refine lt_of_le_of_lt (ground_le (m:=m) ha hf hp) ?_
  rw [div_lt_iff₀ hp, ← sub_neg, ← residual_eq ha.1 ha.2.le hf]
  have hcont : ContinuousOn (P m) (Icc a 1) := by unfold P; fun_prop
  unfold residual
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ha.2.le hcont
    (fun x hx => P_deriv hm (ha.1.trans hx.1))
    ((hf.defect ha.1 m (q m)).intervalIntegrable_of_Icc ha.2.le)]
  have he : P m 1 = 0 := by simp [P]
  rw [he, zero_sub]
  exact neg_neg_of_pos (P_pos hm ha)

end PlanarAnnulus.Radial

end
end

-- DiskLimit.lean
section



/-!
# A shrinking-hole estimate from a weighted square completion
No Neumann-domain inclusion or convergence of Bessel functions of the second kind
is needed. Writing a for the hole radius and α for the first positive zero of J₁′,
the estimate is α² − 40a/(1−a) ≤ λ₁,₀(a) ≤ α².
-/
noncomputable section
open Set Filter Topology
namespace PlanarAnnulus.Disk
open PlanarAnnulus.Radial
variable {a s : ℝ}

def F (s : ℝ) := J (alpha*s)
def G (s : ℝ) := alpha * J' (alpha*s)
def Y (s : ℝ) := s * G s / F s
def Y' (s : ℝ) := (1 - alpha^2*s^2 - Y s ^ 2)/s

theorem alpha_pos : 0 < alpha := alpha_spec.1.1.1
theorem alpha_zero : J' alpha = 0 := alpha_spec.1.1.2

theorem scale (hs : s ∈ Ioc 0 1) : alpha*s ∈ Ioc 0 2 :=
  ⟨mul_pos alpha_pos hs.1, (mul_le_of_le_one_right alpha_pos.le hs.2).trans alpha_spec.2.1.le⟩

theorem F_pos (hs : s ∈ Ioc 0 1) : 0 < F s := J_pos (scale hs)

theorem F_deriv (s : ℝ) : HasDerivAt F (G s) s := by
  unfold F G
  simpa [Function.comp_def, mul_comm] using!
    (J_deriv (alpha*s)).comp s ((hasDerivAt_id' s).const_mul alpha)

theorem G_deriv (hs : 0 < s) : HasDerivAt G ((1/s^2-alpha^2)*F s - G s/s) s := by
  have hp := alpha_pos
  have h := ((J_second (mul_pos hp hs)).comp s ((hasDerivAt_id' s).const_mul alpha)).const_mul alpha
  convert! h using 1
  unfold F G
  field_simp


theorem F_cont : Continuous F := continuous_iff_continuousAt.mpr fun s => (F_deriv s).continuousAt
theorem G_cont : Continuous G := by
  exact continuous_const.mul (J'_cont.comp (continuous_const.mul continuous_id'))

theorem F_test (a : ℝ) : Test a 1 F G :=
  ⟨F_cont.continuousOn, G_cont.continuousOn, fun s _ => F_deriv s⟩

theorem Y_range (hs : s ∈ Ioc 0 1) : 1 - 2*s^2 ≤ Y s ∧ Y s ≤ 1 ∧ 0 ≤ Y s := by
  have hf := F_pos hs
  have hh := scale hs
  have ha := alpha_pos
  have hg := J'_initial
    (show alpha*s ∈ Ioc 0 alpha from ⟨hh.1, mul_le_of_le_one_right ha.le hs.2⟩)
  constructor
  · rw [Y, le_div_iff₀ hf]
    have hx : 1-2*s^2 ≤ 1-(alpha*s)^2/2 := by
      have hq : alpha^2 ≤ 4 := by nlinarith [alpha_spec.2.1]
      nlinarith only [mul_le_mul_of_nonneg_right hq (sq_nonneg s)]
    refine le_trans (mul_le_mul_of_nonneg_right hx hf.le) ?_
    unfold F G
    linarith only [xJ'_lower hh]
  · constructor
    · rw [Y, div_le_iff₀ hf, one_mul]
      unfold F G
      linarith only [xJ'_le hh]
    · exact div_nonneg (mul_nonneg hs.1.le (mul_nonneg ha.le hg)) hf.le

theorem Y_one : Y 1 = 0 := by simp [Y, G, alpha_zero]

theorem Y_deriv (hs : s ∈ Ioc 0 1) : HasDerivAt Y (Y' s) s := by
  have hs0 := hs.1
  have hf := F_pos hs
  have h := ((hasDerivAt_id' s).mul (G_deriv hs0)).div (F_deriv s) hf.ne'
  convert! h using 1
  unfold Y' Y
  simp only [Pi.mul_apply]
  field_simp; ring


theorem Y_test (ha : a ∈ Ioo 0 1) : Test a 1 Y Y' := by
  have hf : ∀ s ∈ Icc a 1, F s ≠ 0 :=
    fun _ h => (F_pos ⟨ha.1.trans_le h.1,h.2⟩).ne'
  have hs : ∀ s ∈ Icc a 1, id s ≠ 0 := fun _ h => (ha.1.trans_le h.1).ne'
  have hc : ContinuousOn Y (Icc a 1) :=
    (continuousOn_id.mul G_cont.continuousOn).div F_cont.continuousOn hf
  exact ⟨hc, ((continuousOn_const.sub (continuousOn_const.mul
    (continuousOn_id.pow 2))).sub (hc.pow 2)).div continuousOn_id hs,
    fun _ h => Y_deriv ⟨ha.1.trans h.1,h.2.le⟩⟩

theorem riccati (hs : 0 < s) : 1 - alpha^2*s^2 - Y s ^ 2 - s*Y' s = 0 := by
  unfold Y'
  field_simp; ring


theorem disk_upper (ha : a ∈ Ioo 0 1) : ground a 1 ≤ alpha^2 := by
  have hf := F_test a
  refine ground_le_of_residual ha hf (mass_pos ha.1 ha.2 hf
    (fun s hs => (F_pos ⟨ha.1.trans hs.1,hs.2.le⟩).ne')) ?_
  have hres : residual a 1 1 (alpha^2) F G =
      ∫ s in a..(1:ℝ), fluxD Y Y' F G s := by
    apply intervalIntegral.integral_congr
    intro s hs
    rw [uIcc_of_le ha.2.le] at hs
    have hs0 := ha.1.trans_le hs.1
    have hpos := F_pos (show s ∈ Ioc 0 1 from ⟨hs0,hs.2⟩)
    have he : G s - Y s * F s / s = 0 := by
      unfold Y
      field_simp; ring

    rw [← sub_eq_zero, square_identity hs0]
    simp [he, riccati hs0]
  rw [hres, flux_integral ha.2.le hf (Y_test ha), Y_one, zero_mul, zero_sub]
  exact neg_nonpos.mpr (mul_nonneg (Y_range ⟨ha.1,ha.2.le⟩).2.2 (sq_nonneg _))

def cost (a : ℝ) := a/(1-a)
def w (a s : ℝ) := 2 * cost a * (1-s) / (s+a)
def w' (a s : ℝ) := -(w a s + 2*cost a)/(s+a)
def adjusted (a s : ℝ) := Y s - w a s
def adjusted' (a s : ℝ) := Y' s - w' a s

theorem cost_pos (ha : a ∈ Ioo 0 1) : 0 < cost a := div_pos ha.1 (sub_pos.mpr ha.2)

theorem w_test (ha : a ∈ Ioo 0 1) : Test a 1 (w a) (w' a) := by
  have ha0 := ha.1
  have hd : ∀ s ∈ Icc a 1, s + a ≠ 0 :=
    fun s hs => (add_pos (ha0.trans_le hs.1) ha0).ne'
  have hc : ContinuousOn (w a) (Icc a 1) :=
    (continuousOn_const.mul (continuousOn_const.sub continuousOn_id)).div
      (continuousOn_id.add continuousOn_const) hd
  refine ⟨hc, (hc.add continuousOn_const).neg.div (continuousOn_id.add continuousOn_const) hd, ?_⟩
  intro s hs
  have hi := hasDerivAt_id' s
  have hn := hd s ⟨hs.1.le, hs.2.le⟩
  have h := ((hi.const_sub 1).const_mul (2*cost a)).div (hi.add_const a) hn
  convert! h using 1
  unfold w' w
  field_simp; ring


theorem adjusted_test (ha : a ∈ Ioo 0 1) : Test a 1 (adjusted a) (adjusted' a) :=
  ⟨(Y_test ha).value.sub (w_test ha).value, (Y_test ha).slope.sub (w_test ha).slope,
    fun s hs => ((Y_test ha).deriv s hs).sub ((w_test ha).deriv s hs)⟩

theorem adjusted_endpoints (ha : a ∈ Ioo 0 1) :
    adjusted a a ≤ 0 ∧ adjusted a 1 = 0 := by
  have hp := ha.1
  have hq : 0 < 1-a := sub_pos.mpr ha.2
  have hwa : w a a = 1 := by unfold w cost; field_simp; ring
  rw [adjusted, hwa, sub_nonpos]
  exact ⟨(Y_range ⟨hp,ha.2.le⟩).2.1, by simp [adjusted, Y_one, w]⟩

theorem w_shape (ha : a ∈ Ioo 0 1) (hs : s ∈ Icc a 1) :
    0 ≤ w a s ∧ s/(s+a)+w a s ≤ 3/2 := by
  have ha0 := ha.1
  have hs0 := ha.1.trans_le hs.1
  have hd := add_pos hs0 ha0
  have hc := cost_pos ha
  have hsa : s - a ≥ 0 := sub_nonneg.mpr hs.1
  have hpb : 1-s ≥ 0 := sub_nonneg.mpr hs.2
  constructor
  · unfold w; positivity
  · have hw : w a s ≤ 2*a/(s+a) := by
      unfold w
      refine div_le_div_of_nonneg_right ?_ hd.le
      have hh : cost a * (1-a) = a := div_mul_cancel₀ a (sub_pos.mpr ha.2).ne'
      linarith [mul_nonneg hc.le hsa]
    have hh : s/(s+a)+2*a/(s+a) ≤ 3/2 := by
      rw [← add_div, div_le_iff₀ hd]
      linarith
    linarith

theorem w_polynomial (ha : a ∈ Ioo 0 1) (hs : s ∈ Icc a 1) :
    0 ≤ (1/2 - 4*s^2)*w a s - 2*cost a + 40*cost a*s^2 := by
  have ha0 := ha.1
  have hs0 := ha.1.trans_le hs.1
  have hd := add_pos hs0 ha0
  have hsa := sub_nonneg.mpr hs.1
  have hc := cost_pos ha
  apply nonneg_of_mul_nonneg_left _ hd
  have hid :
      ((1/2 - 4*s^2)*w a s - 2*cost a + 40*cost a*s^2)*(s+a) =
      cost a * ((1+3*s)*(1-4*s)^2 + 2*(s-a) + 40*a*s^2) := by
    unfold w
    field_simp; ring

  rw [hid]
  positivity

theorem adjusted_inequality (ha : a ∈ Ioo 0 1) (hs : s ∈ Icc a 1) :
    0 ≤ ((1:ℕ):ℝ)^2 - (alpha^2 - 40*cost a)*s^2 - adjusted a s ^ 2 - s * adjusted' a s := by
  have hp := ha.1.trans_le hs.1
  have hd := add_pos hp ha.1
  have hc := cost_pos ha
  obtain ⟨hw, hsw⟩ := w_shape ha hs
  have hy := (Y_range (show s ∈ Ioc 0 1 from ⟨hp,hs.2⟩)).1
  have ht : s/(s+a) ≤ 1 := (div_le_one hd).mpr (by linarith [ha.1])
  have hu : (1/2-4*s^2)*w a s ≤ (2*Y s - w a s - s/(s+a))*w a s :=
    mul_le_mul_of_nonneg_right (by linarith) hw
  have hcost := mul_le_mul_of_nonneg_left ht hc.le
  have hder : s * w' a s = -(s/(s+a)) * (w a s + 2*cost a) := by
    unfold w'
    ring
  unfold adjusted adjusted'
  push_cast
  linarith only [riccati hp, w_polynomial ha hs, hu, hcost, hder]

theorem disk_lower (ha : a ∈ Ioo 0 1) : alpha^2 - 40*cost a ≤ ground a 1 := by
  refine le_ground ha fun f g hf _ => ?_
  have hh := lower_flux ha.1 ha.2.le hf (adjusted_test ha)
    (fun _ hs => adjusted_inequality ha hs)
  obtain ⟨hl, hr⟩ := adjusted_endpoints ha
  rw [hr, zero_mul, zero_sub] at hh
  exact le_trans (neg_nonneg.mpr (mul_nonpos_of_nonpos_of_nonneg hl (sq_nonneg _))) hh

theorem disk_limit :
    Tendsto (fun a => ground a 1) (𝓝[>] (0:ℝ)) (𝓝 (alpha^2)) := by
  have hc : ContinuousAt (fun a => alpha^2 - 40*cost a) 0 := by
    unfold cost
    fun_prop (disch := norm_num)
  have hl : Tendsto (fun a => alpha^2 - 40*cost a) (𝓝[>] (0:ℝ)) (𝓝 (alpha^2)) := by
    simpa [cost] using (hc.continuousWithinAt (s:=Ioi (0:ℝ))).tendsto
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hl tendsto_const_nhds
  · filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ) < 1 by norm_num)] with a ha
    exact disk_lower ha
  · filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ) < 1 by norm_num)] with a ha
    exact disk_upper ha

end PlanarAnnulus.Disk

end
end

-- Spectrum.lean
section


/-!
# Separated Neumann spectrum and rank counting
The radial levels use the max–min characterization with j linear constraints.
Signed angular modes encode precisely the simple zero order and the double
positive orders. All conclusions use the sorted list with multiplicity.
-/
noncomputable section
open Set Filter Topology
namespace PlanarAnnulus
open Radial Disk

def lowerTests (a : ℝ) (m j : ℕ) : Set ℝ :=
  {E₀ | ∃ L : Fin j → (Fn →ₗ[ℝ] ℝ), ∀ f g, Test a 1 f g →
    (∀ i, L i f = 0) → 0 ≤ residual a 1 m E₀ f g}

/-- A sorted enumeration of the variational Neumann spectrum in polar coordinates. -/
structure Polar (a : ℝ) where
  row : ℕ → Sequence
  minmax : ∀ m j, IsLUB (lowerTests a m j) (row m j)
  label : ℕ ≃ ℤ × ℕ
  sorted : Monotone (fun k => row (label k).1.natAbs (label k).2)

namespace Polar
variable {a : ℝ} (p : Polar a)
def spec (k : ℕ) := p.row (p.label k).1.natAbs (p.label k).2
theorem at_label (z : ℤ) (j : ℕ) :
    p.spec (p.label.symm (z,j)) = p.row z.natAbs j := by simp [spec]

theorem lower_ground (ha : a ∈ Ioo 0 1) (m j : ℕ) :
    ground a m ≤ p.row m j :=
  (p.minmax m j).1 ⟨0, fun _f _g hf _ => residual_ground ha hf⟩

theorem bottom (ha : a ∈ Ioo 0 1) (m : ℕ) : p.row m 0 = ground a m := by
  apply le_antisymm _ (p.lower_ground ha m 0)
  apply (p.minmax m 0).2
  rintro _ ⟨L,hL⟩
  exact le_ground ha fun f g hf _ => hL f g hf fun i => Fin.elim0 i

theorem row_angular_mono (ha : a ∈ Ioo 0 1) (j : ℕ) : Monotone (fun m => p.row m j) := by
  intro m n hmn
  apply (p.minmax m j).2
  rintro E₀ ⟨L,hL⟩
  apply (p.minmax n j).1
  refine ⟨L, ?_⟩
  intro f g hf hz
  refine le_trans (hL f g hf hz) (intervalIntegral.integral_mono_on ha.2.le
    ((hf.defect ha.1 m E₀).intervalIntegrable_of_Icc ha.2.le)
    ((hf.defect ha.1 n E₀).intervalIntegrable_of_Icc ha.2.le) ?_)
  intro s hs
  have hp := ha.1.trans_le hs.1
  unfold defect form
  gcongr

theorem row_radial_mono (m : ℕ) : Monotone (p.row m) := by
  intro j k hjk
  apply (p.minmax m j).2
  rintro E₀ ⟨L,hL⟩
  apply (p.minmax m k).1
  let L' : Fin k → (Fn →ₗ[ℝ] ℝ) := fun i => if h : i.val < j then L ⟨i,h⟩ else 0
  refine ⟨L', ?_⟩
  intro f g hf hz
  apply hL f g hf
  intro i
  simpa [L', i.isLt] using hz (Fin.castLE hjk i)

theorem ground_zero (ha : a ∈ Ioo 0 1) : ground a 0 = 0 := by
  have hlo := square_le_ground ha 0
  have hhi := const_upper ha 0
  norm_num at hlo hhi
  exact le_antisymm hhi hlo

theorem ordered (ha : a ∈ Ioo 0 1) : Ordered p.spec := by
  refine ⟨?_, p.sorted, ?_⟩
  · have hub : p.spec 0 ≤ p.spec (p.label.symm (0,0)) := p.sorted (Nat.zero_le _)
    rw [p.at_label, Int.natAbs_zero, p.bottom ha, ground_zero ha] at hub
    exact le_antisymm hub ((sq_nonneg _).trans ((square_le_ground ha _).trans
      (p.lower_ground ha _ _)))
  · intro E
    obtain ⟨n,hn⟩ := exists_nat_gt E
    refine ⟨p.label.symm ((n:ℤ),0), ?_⟩
    rw [p.at_label, Int.natAbs_natCast, p.bottom ha]
    refine le_trans hn.le (le_trans ?_ (square_le_ground ha n))
    rcases Nat.eq_zero_or_pos n with h | h
    · simp [h]
    have hn1 : (1:ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n from h)
    nlinarith

/-- A point-evaluation constraint at the outer endpoint gives a 7/2 lower
bound on all excited radial modes of angular order zero. -/
def B (s : ℝ) := -14*s^2/(8-7*s^2)
def B' (s : ℝ) := -224*s/(8-7*s^2)^2

theorem Bbarrier (ha : a ∈ Ioo 0 1) {f g : Fn} (hf : Test a 1 f g) (hz : f 1 = 0) :
    0 ≤ residual a 1 0 (7/2) f g := by
  have hd : ∀ s ∈ Icc a 1, 0 < 8-7*s^2 := by
    intro s hs
    nlinarith [ha.1,hs.1,hs.2]
  have hb : Test a 1 B B' := by
    constructor
    · unfold B
      exact (continuousOn_const.mul (continuousOn_id.pow 2)).div
        (continuousOn_const.sub (continuousOn_const.mul (continuousOn_id.pow 2)))
        (fun x hx => (hd x hx).ne')
    · unfold B'
      exact (continuousOn_const.mul continuousOn_id).div
        ((continuousOn_const.sub (continuousOn_const.mul (continuousOn_id.pow 2))).pow 2)
        (fun x hx => pow_ne_zero _ (hd x hx).ne')
    · intro s hs
      have hpos := hd s ⟨hs.1.le, hs.2.le⟩
      have u := hasDerivAt_pow 2 s
      have h := (u.const_mul (-14)).div ((u.const_mul 7).const_sub 8) hpos.ne'
      convert! h using 1
      unfold B'
      norm_num
      field_simp; ring

  have hsign : ∀ s ∈ Icc a 1, 0 ≤ ((0:ℕ):ℝ)^2 - 7/2*s^2 - B s ^ 2 - s * B' s := by
    intro s hs
    have hpos := hd s hs
    have he : ((0:ℕ):ℝ)^2 - 7/2*s^2 - B s ^ 2 - s * B' s = 49*s^4/(2*(8-7*s^2)) := by
      unfold B B'
      push_cast
      field_simp; ring

    rw [he]
    positivity
  have h := lower_flux ha.1 ha.2.le hf hb hsign
  have hb0 : B a ≤ 0 := div_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonpos_of_nonneg (by norm_num) (sq_nonneg _))
    (hd _ ⟨le_rfl,ha.2.le⟩).le
  simp only [hz, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, zero_sub] at h
  exact le_trans (neg_nonneg.mpr (mul_nonpos_of_nonpos_of_nonneg hb0 (sq_nonneg _))) h

theorem excited_zero (ha : a ∈ Ioo 0 1) {j : ℕ} (hj : 1 ≤ j) :
    7/2 ≤ p.row 0 j := by
  apply (p.minmax 0 j).1
  refine ⟨fun _ => LinearMap.proj (1:ℝ), ?_⟩
  intro f g hf hz
  exact Bbarrier ha hf (hz ⟨0,hj⟩)

theorem nonzero_mode (ha : a ∈ Ioo 0 1) {z : ℤ} {j : ℕ} (h : (z,j) ≠ (0,0)) :
    ground a 1 ≤ p.row z.natAbs j := by
  by_cases hz : z = 0
  · subst z
    have hj : 1 ≤ j := by by_contra! hx; exact h (by simp [show j=0 by omega])
    have hu := trial_upper ha (show 1 ≤ 1 from le_rfl)
    exact le_trans (hu.le.trans (by norm_num [q] : q 1 ≤ 7/2)) (p.excited_zero ha hj)
  · have hm : 1 ≤ z.natAbs := by omega
    rw [← p.bottom ha]
    exact (p.row_angular_mono ha 0 hm).trans (p.row_radial_mono _ (Nat.zero_le _))

theorem first (ha : a ∈ Ioo 0 1) : p.spec 1 = ground a 1 := by
  have hg : 1 ≤ ground a 1 := by simpa using square_le_ground ha 1
  have hlab : p.label 0 = (0,0) := by
    by_contra h
    have hneq : ((p.label 0).1,(p.label 0).2) ≠ (0,0) := h
    have hle : ground a 1 ≤ p.spec 0 := p.nonzero_mode ha hneq
    rw [(p.ordered ha).zero] at hle
    linarith
  have hneq : ((p.label 1).1,(p.label 1).2) ≠ (0,0) := by
    intro he
    exact one_ne_zero (p.label.injective (show p.label 1 = p.label 0 by simpa [hlab] using he))
  apply le_antisymm _ (p.nonzero_mode ha hneq)
  have hg1 : 1 ≤ p.label.symm (1,0) := by
    by_contra! hh
    have he := congrArg p.label (show p.label.symm (1,0) = 0 by omega)
    simp [hlab] at he
  have hle : p.spec 1 ≤ p.spec (p.label.symm (1,0)) := p.sorted hg1
  simpa [p.at_label, p.bottom ha] using! hle

theorem ground_rank (ha : a ∈ Ioo 0 1) (m : ℕ) : p.spec (2*m) ≤ ground a m := by
  by_contra! h
  let block := Finset.Icc (-(m:ℤ)) (m:ℤ)
  let idx : ℤ → ℕ := fun z => p.label.symm (z,0)
  have maps : Set.MapsTo idx (block:Set ℤ) (↑(Finset.range (2*m)) : Set ℕ) := by
    intro z hz
    have hz' : -(m:ℤ) ≤ z ∧ z ≤ (m:ℤ) := Finset.mem_Icc.mp hz
    have hz'' : z.natAbs ≤ m := by omega
    have hle : p.spec (idx z) ≤ ground a m := by
      unfold idx
      rw [p.at_label, ← p.bottom ha]
      exact p.row_angular_mono ha 0 hz''
    exact Finset.mem_range.mpr (lt_of_not_ge fun he => (not_le.mpr (hle.trans_lt h)) (p.sorted he))
  have hinj : Set.InjOn idx (block:Set ℤ) := by
    intro x _ y _ he
    exact congrArg Prod.fst (p.label.symm.injective he)
  have hc := Finset.card_le_card_of_injOn idx maps hinj
  rw [Finset.card_range] at hc
  unfold block at hc
  rw [Int.card_Icc] at hc
  omega

theorem low (ha : a ∈ Ioo 0 1) : LowModes a p.spec := by
  constructor
  · rw [p.first ha]; simpa using square_le_ground ha 1
  · rw [p.first ha]; exact inner_lower ha
  · intro m hm _
    exact (p.ground_rank ha m).trans (trial_upper ha hm).le

def cells (r : ℕ → ℕ) (j : ℕ) : Finset (ℤ × ℕ) :=
  (Finset.Icc (-((r j):ℤ)) ((r j):ℤ)) ×ˢ ({j} : Finset ℕ)

theorem cells_disjoint (r : ℕ → ℕ) {i j : ℕ} (h : i ≠ j) :
    Disjoint (cells r i) (cells r j) := by
  rw [Finset.disjoint_left]
  intro x hx hy
  have hi : x.2 = i := Finset.mem_singleton.mp (Finset.mem_product.mp hx).2
  have hj : x.2 = j := Finset.mem_singleton.mp (Finset.mem_product.mp hy).2
  exact h (hi.symm.trans hj)

theorem cell_count (r : ℕ → ℕ) (j : ℕ) : (cells r j).card = 2*r j+1 := by
  rw [cells, Finset.card_product, Finset.card_singleton, mul_one, Int.card_Icc]
  omega

theorem count_rows (ha : a ∈ Ioo 0 1) {r : ℕ → ℕ} {n : ℕ} {E : ℝ}
    (h : ∀ j < n, p.row (r j) j < E) :
    (∑ j ∈ Finset.range n, (2*r j+1)) ≤ count p.spec E := by
  let I := (Finset.range n).biUnion (cells r)
  have hm : Set.MapsTo p.label.symm (I:Set (ℤ × ℕ))
      (↑(Finset.range (count p.spec E)) : Set ℕ) := by
    rintro ⟨z,i⟩ hi
    obtain ⟨j,hj,hcell⟩ := Finset.mem_biUnion.mp hi
    have he : i = j := Finset.mem_singleton.mp (Finset.mem_product.mp hcell).2
    subst i
    have hz : -((r j):ℤ) ≤ z ∧ z ≤ (r j:ℤ) :=
      Finset.mem_Icc.mp (Finset.mem_product.mp hcell).1
    have hzn : z.natAbs ≤ r j := by omega
    apply Finset.mem_range.mpr
    rw [lt_count_iff (p.ordered ha), p.at_label]
    exact (p.row_angular_mono ha j hzn).trans_lt (h j (Finset.mem_range.mp hj))
  have hb := Finset.card_le_card_of_injOn _ hm p.label.symm.injective.injOn
  unfold I at hb
  rw [Finset.card_biUnion (fun _ _ _ _ hij => cells_disjoint r hij), Finset.card_range] at hb
  simpa only [cell_count] using hb

end Polar

def PolarFamily (s : ℝ → Sequence) : Prop :=
  ∀ a ∈ Ioo (0:ℝ) 1, ∃ p : Polar a, p.spec = s a

theorem family_of_polar {s : ℝ → Sequence} (h : PolarFamily s)
    (ht : ∀ a ∈ Ioo (0:ℝ) 1, TailCount a (s a))
    (hf : ∀ a ∈ Ioo (0:ℝ) 1, FiniteCount a (s a)) :
    FamilyInputs s (alpha^2) := by
  have he : ∀ a ∈ Ioo (0:ℝ) 1, s a 1 = ground a 1 := by
    intro a ha
    obtain ⟨p,hp⟩ := h a ha
    rw [← hp]
    exact p.first ha
  refine ⟨?_, ht, hf, ?_, ?_, ?_, alpha_spec.2.2⟩
  · intro a ha
    obtain ⟨p,hp⟩ := h a ha
    rw [← hp]
    exact p.ordered ha
  · intro a ha
    obtain ⟨p,hp⟩ := h a ha
    rw [← hp]
    exact p.low ha
  · intro a ha b hb hab
    dsimp only
    rw [he a ha, he b hb]
    exact ground_antitone 1 ha hb hab
  · refine disk_limit.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ) < 1 by norm_num)] with a ha
    exact (he a ha).symm

end PlanarAnnulus

end
end

-- Eigen.lean
section



/-! # From continuous angle crossings to variational eigenvalue upper bounds
No completeness assertion for a differential operator is invoked. The
span of j+1 orthogonal modes suffices for the max–min upper bound. -/
noncomputable section
namespace PlanarAnnulus.Shoot
open Set Real MeasureTheory Radial
set_option maxHeartbeats 900000

variable {a E F s L : ℝ} {m j : ℕ}

namespace Angle

variable (θ : Angle a m E)

def growth (s : ℝ) := coeff m E s * sin (θ.val s) * cos (θ.val s)
def amp (s : ℝ) := Real.exp (∫ u in a..s, θ.growth u)
def wave (s : ℝ) := θ.amp s * cos (θ.val s)
def flux (s : ℝ) := θ.amp s * sin (θ.val s)

theorem growth_cont (ha : a ∈ Ioo 0 1) : ContinuousOn θ.growth (Icc a 1) := by
  have hz : ∀ s ∈ Icc a 1, id s ≠ (0:ℝ) := fun s hs => (ha.1.trans_le hs.1).ne'
  have hc : ContinuousOn (coeff m E) (Icc a 1) :=
    (continuousOn_const.mul continuousOn_id).sub (continuousOn_const.div continuousOn_id hz)
  exact (hc.mul (Real.continuous_sin.comp_continuousOn θ.cont)).mul (Real.continuous_cos.comp_continuousOn θ.cont)

theorem amp_der (ha : a ∈ Ioo 0 1) (hs : s ∈ Icc a 1) :
    HasDerivWithinAt θ.amp (θ.amp s * θ.growth s) (Icc a 1) s := by
  have : Fact (s ∈ Icc a 1) := ⟨hs⟩
  have h := θ.growth_cont ha
  have hd : HasDerivWithinAt (fun x => ∫ u in a..x, θ.growth u)
      (θ.growth s) (Icc a 1) s := by
    apply intervalIntegral.integral_hasDerivWithinAt_right _
      (h.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc s) (h s hs)
    exact (h.mono (uIcc_subset_Icc (show a ∈ Icc a 1 from ⟨le_rfl,ha.2.le⟩) hs)).intervalIntegrable
  exact hd.exp

theorem amp_cont (ha : a ∈ Ioo 0 1) : ContinuousOn θ.amp (Icc a 1) :=
  fun _ hs => (θ.amp_der ha hs).continuousWithinAt

theorem wave_der (ha : a ∈ Ioo 0 1) (hs : s ∈ Ioo a 1) :
    HasDerivAt θ.wave (-θ.flux s / s) s := by
  have h := (θ.amp_der ha (Ioo_subset_Icc_self hs)).hasDerivAt (Icc_mem_nhds hs.1 hs.2)
  convert! h.mul (θ.inner s hs).cos using 1
  unfold flux growth speed
  ring

theorem flux_der (ha : a ∈ Ioo 0 1) (hs : s ∈ Ioo a 1) :
    HasDerivAt θ.flux ((E*s-(m:ℝ)^2/s)*θ.wave s) s := by
  have h := (θ.amp_der ha (Ioo_subset_Icc_self hs)).hasDerivAt (Icc_mem_nhds hs.1 hs.2)
  convert! h.mul (θ.inner s hs).sin using 1
  unfold wave growth speed coeff
  linear_combination -(E*s-((m:ℝ)^2+1)/s)*θ.amp s*cos (θ.val s) *
    (sin_sq_add_cos_sq (θ.val s))

theorem wave_initial : θ.wave a = 1 := by simp [wave,amp,θ.initial]
theorem flux_initial : θ.flux a = 0 := by simp [flux,θ.initial]

end Angle

structure Mode (a : ℝ) (m : ℕ) where
  energy : ℝ
  u : Fn
  z : Fn
  cu : ContinuousOn u (Icc a 1)
  cz : ContinuousOn z (Icc a 1)
  start : u a = 1
  left : z a = 0
  right : z 1 = 0
  du : ∀ s ∈ Ioo a 1, HasDerivAt u (-z s/s) s
  dz : ∀ s ∈ Ioo a 1, HasDerivAt z ((energy*s-(m:ℝ)^2/s)*u s) s

def mode (ha : a ∈ Ioo 0 1) (θ : Angle a m E) (h : θ.val 1 = j*Real.pi) :
    Mode a m where
  energy := E
  u := θ.wave
  z := θ.flux
  cu := (θ.amp_cont ha).mul (Real.continuous_cos.comp_continuousOn θ.cont)
  cz := (θ.amp_cont ha).mul (Real.continuous_sin.comp_continuousOn θ.cont)
  start := θ.wave_initial
  left := θ.flux_initial
  right := by rw [Angle.flux,h,Real.sin_nat_mul_pi,mul_zero]
  du := fun _ hs => θ.wave_der ha hs
  dz := fun _ hs => θ.flux_der ha hs

namespace Mode

def slope (v : Mode a m) (s : ℝ) := -v.z s / s

theorem test (v : Mode a m) (ha : a ∈ Ioo 0 1) : Test a 1 v.u v.slope :=
  ⟨v.cu,v.cz.neg.div continuousOn_id (fun _ hs => (ha.1.trans_le hs.1).ne'),v.du⟩

def pair (v w : Mode a m) (s : ℝ) := s*v.u s*w.u s
def density (L : ℝ) (v w : Mode a m) (s : ℝ) :=
  s*v.slope s*w.slope s + ((m:ℝ)^2/s-L*s)*v.u s*w.u s

theorem pair_cont (v w : Mode a m) : ContinuousOn (pair v w) (Icc a 1) :=
  (continuousOn_id.mul v.cu).mul w.cu

theorem density_cont (ha : a ∈ Ioo 0 1) (L : ℝ) (v w : Mode a m) :
    ContinuousOn (density L v w) (Icc a 1) := by
  have hz : ∀ s ∈ Icc a 1, id s ≠ (0:ℝ) := fun s hs => (ha.1.trans_le hs.1).ne'
  exact ((continuousOn_id.mul (v.test ha).slope).mul (w.test ha).slope).add
    ((((continuousOn_const.div continuousOn_id hz).sub
      (continuousOn_const.mul continuousOn_id)).mul v.cu).mul w.cu)

theorem green (ha : a ∈ Ioo 0 1) (L : ℝ) (v w : Mode a m) :
    (∫ s in a..1, density L v w s) =
    (v.energy-L)*(∫ s in a..1, pair v w s) := by
  let D := fun s => (v.energy-L)*pair v w s - density L v w s
  have hc : ContinuousOn D (Icc a 1) :=
    (continuousOn_const.mul (v.pair_cont w)).sub (density_cont ha L v w)
  have hd (s : ℝ) (hs : s ∈ Ioo a 1) :
      HasDerivAt (fun x => v.z x * w.u x) (D s) s := by
    have hp := ha.1.trans hs.1
    convert! (v.dz s hs).mul (w.du s hs) using 1
    unfold D density pair slope
    field_simp
    ring
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ha.2.le
    (v.cz.mul w.cu) hd (hc.intervalIntegrable_of_Icc ha.2.le)
  unfold D at h
  rw [intervalIntegral.integral_sub
      (((v.pair_cont w).intervalIntegrable_of_Icc ha.2.le).const_mul _)
      ((density_cont ha L v w).intervalIntegrable_of_Icc ha.2.le),
      intervalIntegral.integral_const_mul,Pi.mul_apply,Pi.mul_apply,v.right,v.left,zero_mul,zero_mul] at h
  linarith

theorem orthogonal (ha : a ∈ Ioo 0 1) (L : ℝ) {v w : Mode a m}
    (hne : v.energy ≠ w.energy) :
    (∫ s in a..1, density L v w s) = 0 := by
  have he : density L w v = density L v w := by funext s; unfold density; ring
  have he' : pair w v = pair v w := by funext s; unfold pair; ring
  have h := green ha L w v
  rw [he,he',green ha L v w] at h
  have h0 : (v.energy-w.energy)*(∫ s in a..1, pair v w s) = 0 := by linarith
  have he0 := (mul_eq_zero.mp h0).resolve_left (sub_ne_zero.mpr hne)
  rw [green ha L v w,he0,mul_zero]

theorem positive (ha : a ∈ Ioo 0 1) (v : Mode a m) :
    0 < ∫ s in a..1, pair v v s := by
  have hz : ∀ s ∈ Ioc a 1, (0:ℝ) ≤ pair v v s := by
    intro s hs
    rw [pair,mul_assoc,← pow_two]
    exact mul_nonneg (ha.1.trans hs.1).le (sq_nonneg _)
  have H := intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
    ha.2 (show ContinuousOn (fun _ : ℝ => (0:ℝ)) (Icc a 1) from continuousOn_const)
    (v.pair_cont v) hz ⟨a,⟨le_rfl,ha.2.le⟩,by simpa only [pair,v.start,mul_one] using ha.1⟩
  simpa using H

end Mode
end PlanarAnnulus.Shoot
end
end

-- ShootingBound.lean
section


/-! # A strict angular row bound from continuous phase advance -/
noncomputable section
namespace PlanarAnnulus.Shoot
open Real Set Radial Mode
variable {a E : ℝ} {m j : ℕ}

section
variable {ι : Type*} [Fintype ι]

def mix (u : ι → Fn) : (ι → ℝ) →ₗ[ℝ] Fn where
  toFun c s := ∑ i, c i * u i s
  map_add' := by
    intro c d
    funext s
    simp [add_mul, Finset.sum_add_distrib]
  map_smul' := by
    intro t c
    funext s
    simp [Finset.mul_sum,mul_assoc]

theorem mix_apply (u : ι → Fn) (c : ι → ℝ) (s : ℝ) :
    mix u c s = ∑ i, c i * u i s := rfl

variable (v : ι → Mode a m) (c : ι → ℝ)

def U (v : ι → Mode a m) := mix (fun i => (v i).u)
def V (v : ι → Mode a m) := mix (fun i => (v i).slope)

theorem combined_test (ha : a ∈ Ioo 0 1) :
    Test a 1 (U v c) (V v c) := by
  refine ⟨?_,?_,?_⟩
  · simp only [U,show ∀ u : ι → Fn, mix u c = fun s => ∑ i, c i * u i s from fun _ => rfl]
    exact continuousOn_finsetSum _ fun i _ => continuousOn_const.mul (v i).cu
  · simp only [V,show ∀ u : ι → Fn, mix u c = fun s => ∑ i, c i * u i s from fun _ => rfl]
    exact continuousOn_finsetSum _ fun i _ => continuousOn_const.mul ((v i).test ha).slope
  · intro s hs
    change HasDerivAt (fun x => ∑ i, c i * (v i).u x) (∑ i, c i * (v i).slope s) s
    exact HasDerivAt.fun_sum fun i _ => (((v i).test ha).deriv s hs).const_mul _

theorem defect_sum (L s : ℝ) :
    defect m L (U v c) (V v c) s =
      ∑ i, ∑ k, (c i*c k) * density L (v i) (v k) s := by
  have aux (u b : ι → ℝ) (z : ℝ) :
      z * (∑ i, c i*u i) * (∑ k, c k*b k) =
      ∑ i, ∑ k, c i*c k * (z * u i * b k) := by
    rw [Finset.mul_sum (a := z),Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => by ring
  have h0 : defect m L (U v c) (V v c) s =
      s*(V v c s)*(V v c s) + ((m:ℝ)^2/s-L*s)*(U v c s)*(U v c s) := by
    unfold defect form dens
    ring
  rw [h0]
  unfold U V
  simp only [mix_apply]
  rw [aux (fun i => (v i).slope s) (fun i => (v i).slope s) s,
      aux (fun i => (v i).u s) (fun i => (v i).u s) ((m:ℝ)^2/s-L*s)]
  simp only [density,mul_add,Finset.sum_add_distrib]

theorem residual_sum (ha : a ∈ Ioo 0 1) (L : ℝ)
    (hinj : Function.Injective (fun i => (v i).energy)) :
    residual a 1 m L (U v c) (V v c) =
      ∑ i, c i^2*((v i).energy-L)*(∫ s in a..1, pair (v i) (v i) s) := by
  classical
  have hh (i k : ι) : ContinuousOn (fun s => (c i*c k)*density L (v i) (v k) s) (Icc a 1) :=
    continuousOn_const.mul (density_cont ha L (v i) (v k))
  unfold Radial.residual
  rw [show defect m L (U v c) (V v c) =
      fun s => ∑ i, ∑ k, (c i*c k) * density L (v i) (v k) s from funext (defect_sum v c L)]
  rw [intervalIntegral.integral_finsetSum (fun i _ =>
    (continuousOn_finsetSum _ fun k _ => hh i k).intervalIntegrable_of_Icc ha.2.le)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [intervalIntegral.integral_finsetSum
    (fun k _ => (hh i k).intervalIntegrable_of_Icc ha.2.le)]
  rw [Finset.sum_eq_single i]
  · rw [intervalIntegral.integral_const_mul,green ha]
    ring
  · intro k _ hki
    rw [intervalIntegral.integral_const_mul,orthogonal ha L (hinj.ne hki.symm),mul_zero]
  · intro h
    exact (h (Finset.mem_univ _)).elim

theorem residual_negative (ha : a ∈ Ioo 0 1) {L : ℝ}
    (hinj : Function.Injective (fun i => (v i).energy))
    (hL : ∀ i, (v i).energy < L) (hc : c ≠ 0) :
    residual a 1 m L (U v c) (V v c) < 0 := by
  rw [residual_sum v c ha L hinj]
  refine Finset.sum_neg' (fun i _ => mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) (sub_nonpos.mpr (hL i).le))
      (positive ha _).le) ?_
  obtain ⟨i,hi⟩ : ∃ i, c i ≠ 0 := by
    by_contra! h
    exact hc (funext h)
  exact ⟨i,Finset.mem_univ _,mul_neg_of_neg_of_pos
    (mul_neg_of_pos_of_neg (sq_pos_of_ne_zero hi) (sub_neg.mpr (hL i))) (positive ha _)⟩

end

theorem family_upper (ha : a ∈ Ioo 0 1)
    (v : Fin (j+1) → Mode a m) (hinj : Function.Injective (fun i => (v i).energy))
    (hE : ∀ i, (v i).energy < E) : ∃ L < E, L ∈ upperBounds (lowerTests a m j) := by
  obtain ⟨k,_,hk⟩ := Finset.exists_max_image Finset.univ (fun i => (v i).energy)
    (Finset.univ_nonempty)
  refine ⟨(v k).energy,hE k,?_⟩
  rintro L ⟨t,ht⟩
  by_contra! h
  let M : (Fin (j+1) → ℝ) →ₗ[ℝ] (Fin j → ℝ) :=
    LinearMap.pi (fun i => (t i).comp (U v))
  have hn : LinearMap.ker M ≠ ⊥ := M.ker_ne_bot_of_finrank_lt (by simp)
  obtain ⟨c,hc,hnc⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hn
  have hz : M c = 0 := LinearMap.mem_ker.mp hc
  have hz' : ∀ i, t i (U v c) = 0 := fun i => congrFun hz i
  exact (not_le.mpr (residual_negative v c ha hinj
    (fun i => (hk i (Finset.mem_univ _)).trans_lt h) hnc))
      (ht _ _ (combined_test v c ha) hz')

theorem crossing_upper (ha : a ∈ Ioo 0 1) (hE : 0 < E)
    (h : (j:ℝ)*Real.pi < (angle ha m E).val 1) :
    ∃ L < E, L ∈ upperBounds (lowerTests a m j) := by
  have hcross (i : Fin (j+1)) :
      ∃ L < E, (angle ha m L).val 1 = (i.val:ℝ)*Real.pi :=
    level ha hE (lt_of_le_of_lt (mul_le_mul_of_nonneg_right (by exact_mod_cast
      (show i.val ≤ j by omega)) Real.pi_pos.le) h)
  choose L hL hc using hcross
  let v (i : Fin (j+1)) := mode ha (angle ha m (L i)) (hc i)
  have hinj : Function.Injective L := by
    intro i k e
    have eq := (hc i).symm.trans ((congrArg (fun x => (angle ha m x).val 1) e).trans (hc k))
    have hv : (i.val:ℝ) = k.val := mul_right_cancel₀ Real.pi_ne_zero eq
    exact Fin.ext (by exact_mod_cast hv)
  exact family_upper ha v hinj hL

theorem crossing_bound (ha : a ∈ Ioo 0 1) (p : Polar a) (hE : 0 < E)
    (h : (j:ℝ)*Real.pi < (angle ha m E).val 1) : p.row m j < E := by
  obtain ⟨L,hL,hb⟩ := crossing_upper ha hE h
  exact lt_of_le_of_lt ((p.minmax m j).2 hb) hL




end PlanarAnnulus.Shoot
end
end

-- RadialAction.lean
section


/-! # Comparison from the regular solution to an annulus

If the inner endpoint precedes the turning point, the original angle
is compared directly. Beyond the turning point the time-shifted
order-zero disk is a subsolution in the transformed angle. -/
noncomputable section
namespace PlanarAnnulus.Phase
open Real Set Filter Topology Shoot Turn _root_.PlanarAnnulus.Action
set_option maxHeartbeats 1000000

variable {a K x y : ℝ} {m j : ℕ} {f : ℝ → ℝ}

def flight (m : ℕ) (a x : ℝ) := time m x - time m a

theorem flight_nonneg (ha : 0 ≤ a) (h : a ≤ x) (m : ℕ) : 0 ≤ flight m a x :=
  sub_nonneg.mpr (mul_le_mul_of_nonneg_left (G_mono (Nat.cast_nonneg m) ha h) Real.pi_pos.le)

theorem flight_pos (ha : (m:ℝ) < a) (h : a < x) : 0 < flight m a x :=
  sub_pos.mpr (time_strict m ha (ha.trans h) h)

theorem flight_le (ha : (m:ℝ) < a) (x : ℝ) : flight m a x ≤ time m x :=
  sub_le_self _ (action_pos ha).le

theorem flight_der (a : ℝ) (h : (m:ℝ) < x) :
    HasDerivAt (flight m a) (P m x/x) x := (time_der h).sub_const _

namespace Ray
variable (D : Ray 0)

def closedB (y : ℝ) := if y = 0 then 0 else beta 0 D.f y

theorem closedB_cont : ContinuousOn D.closedB (Ici 0) := by
  intro y hy
  rcases (show 0 ≤ y from hy).eq_or_lt with h|h
  · subst y
    apply continuousWithinAt_Ioi_iff_Ici.mp
    rw [ContinuousWithinAt,show D.closedB 0 = 0 by simp [closedB]]
    apply (D.small rfl).congr'
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact (ite_eq_right (show (0:ℝ)<t from ht).ne').symm
  · have hd := D.dB (show ((0:ℕ):ℝ)<y by simpa using h)
    apply ContinuousAt.continuousWithinAt
    apply hd.continuousAt.congr_of_eventuallyEq
    filter_upwards [Ioi_mem_nhds h] with t ht
    exact ite_eq_right (show (0:ℝ) < t from ht).ne'

theorem closedB_der (hy : 0 < y) :
    HasDerivAt D.closedB (1-3/(4*y^2)*sin (D.closedB y)^2) y := by
  have hd := D.dB (show ((0:ℕ):ℝ)<y by simpa using hy)
  have he : P 0 y = y := by simp [P,Real.sqrt_sq hy.le]
  rw [flow,V_zero hy,he,div_self hy.ne',one_mul] at hd
  rw [show D.closedB y = beta 0 D.f y by exact ite_eq_right hy.ne']
  apply hd.congr_of_eventuallyEq
  filter_upwards [Ioi_mem_nhds hy] with t ht
  exact ite_eq_right (show (0:ℝ)<t from ht).ne'

theorem closedB_lower (hy : 0 < y) :
    y-Real.pi/4 < D.closedB y := by
  have he := D.quarter (show ((0:ℕ):ℝ)<y by simpa using hy)
  rw [lag,action_zero_order hy.le] at he
  rw [closedB,ite_eq_right hy.ne']
  linarith

include D in
theorem shifted (ha : (m:ℝ) < a) (haK : a < K)
    (hf : ContinuousOn f (Icc a K)) (hf' : ∀ t ∈ Ioo a K, solves m f t)
    (hz : f a = 0) : flight m a K - Real.pi/4 < beta m f K := by
  let u := flight m a
  have hu : ContinuousOn u (Icc a K) :=
    fun _ ht => (flight_der a (ha.trans_le ht.1)).continuousAt.continuousWithinAt
  have hpos (x : ℝ) (hx : x ∈ Icc a K) : 0 ≤ u x :=
    flight_nonneg (x_pos ha).le hx.1 m
  apply lt_of_lt_of_le (D.closedB_lower (flight_pos ha haK))
  refine flow_comparison (f := fun x => D.closedB (u x)) ha haK.le
    (D.closedB_cont.comp hu hpos) (beta_cont hf fun _ ht => ha.trans_le ht.1)
    ?_ (fun t ht => beta_der (ha.trans ht.1) (hf' t ht)) ?_
  · intro t ht
    have h := ha.trans ht.1
    have h1 : 0 < u t := flight_pos ha ht.1
    have h2 := (D.closedB_der h1).comp t (flight_der a h)
    refine ⟨_,h2,?_⟩
    rw [flow,mul_comm]
    apply mul_le_mul_of_nonneg_left _ (div_pos (p_pos h) (x_pos h)).le
    have v := mul_le_mul_of_nonneg_right (V_bound h h1 (flight_le ha t))
      (sq_nonneg (sin (D.closedB (u t))))
    linarith only [v]
  · rw [beta,hz,tilt_zero (p_pos ha)]
    simp [closedB,u,flight]

end Ray

theorem outer_crossing (R : Ray m) (D : Ray 0) (ha : 0 < a) (haK : a < K)
    (hf : ContinuousOn f (Icc a K)) (hf' : ∀ x ∈ Ioo a K, solves m f x)
    (hz : f a = 0) (hw : sample j ≤ A K a m) :
    j*Real.pi < f K := by
  have hv := mul_le_mul_of_nonneg_left hw Real.pi_pos.le
  have hh : (j:ℝ)*Real.pi ≤ flight m a K - Real.pi/4 := by
    unfold flight time
    unfold sample A at hv
    linarith only [hv]
  have hK : (m:ℝ) < K := by
    by_contra! h
    rw [flight,action_zero h,action_zero (haK.le.trans h)] at hh
    linarith [Real.pi_pos,mul_nonneg (Nat.cast_nonneg (α := ℝ) j) Real.pi_pos.le]
  rcases le_or_gt a (m:ℝ) with h|h
  · have hd := R.quarter hK
    unfold Ray.lag at hd
    rw [flight,action_zero h] at hh
    have hB : (j:ℝ)*Real.pi < beta m R.f K := by linarith only [hd,hh]
    have hθ := (tilt_lt_iff (p_pos hK) (H m K) (R.f K) j).mp hB
    refine hθ.trans_le (speed_comparison ha haK.le m ?_ hf ?_ hf' ?_)
    · exact fun t ht => (R.ode _ (ha.trans_le ht.1)).continuousAt.continuousWithinAt
    · exact fun t ht => R.ode _ (ha.trans ht.1)
    · rw [hz]; exact (R.before a ⟨ha,h⟩).2
  · exact (tilt_lt_iff (p_pos hK) (H m K) (f K) j).mp
      (hh.trans_lt (D.shifted h haK hf hf' hz))

theorem rescaled_crossing (R : Ray m) (D : Ray 0) (ha : a ∈ Ioo 0 1) (hK : 0 < K)
    (hw : sample j ≤ A K (a*K) m) :
    (j:ℝ)*Real.pi < (angle ha m (K^2)).val 1 := by
  let θ := angle ha m (K^2)
  let f := fun x => θ.val (x/K)
  have hr : a*K < K := (mul_lt_of_lt_one_left hK ha.2)
  have hv : ∀ x ∈ Icc (a*K) K, x/K ∈ Icc a 1 := by
    intro x hx
    exact ⟨(le_div_iff₀ hK).mpr hx.1,(div_le_one hK).mpr hx.2⟩
  have hf : ContinuousOn f (Icc (a*K) K) := θ.cont.comp (by fun_prop) hv
  have hz : f (a*K) = 0 := by rw [show f (a*K) = θ.val (a*K/K) from rfl,
    mul_div_cancel_right₀ _ hK.ne',θ.initial]
  have hd (x : ℝ) (hx : x ∈ Ioo (a*K) K) : solves m f x := by
    have hs : x/K ∈ Ioo a 1 := ⟨(lt_div_iff₀ hK).mpr hx.1,(div_lt_one hK).mpr hx.2⟩
    have hp := (mul_pos ha.1 hK).trans hx.1
    have he := (θ.inner _ hs).comp x ((hasDerivAt_id' x).div_const K)
    unfold solves
    convert! he using 1
    unfold f speed coeff
    field_simp
  have h := outer_crossing R D (mul_pos ha.1 hK) hr hf hd hz hw
  simpa only [f, div_self hK.ne'] using h

theorem action_upper_of_rays (R : ∀ m, Ray m) :
    ∀ a ∈ Ioo (0:ℝ) 1, ∀ K : ℝ, 0 < K → ∀ j m : ℕ,
      sample j ≤ A K (a*K) (m:ℝ) →
        ∃ L : ℝ, L < K^2 ∧ L ∈ upperBounds (lowerTests a m j) := by
  intro a ha K hK j m hw
  exact crossing_upper ha (pow_pos hK 2) (rescaled_crossing (R m) (R 0) ha hK hw)


end PlanarAnnulus.Phase
end
end

-- Far.lean
section



/-! # Calibration at infinity and the unconditional radial estimate

Only the cosine of the difference is taken at infinity. No asymptotic
numbering or offset for the zeros of any Bessel function enters. -/
noncomputable section
namespace PlanarAnnulus.Phase.Regular
open Real Set Filter Topology Disk Shoot _root_.PlanarAnnulus.Action
set_option maxHeartbeats 1100000

variable (m : ℕ)

theorem p_gap : Tendsto (fun x => P m x-x) atTop (𝓝 0) := by
  have ht : Tendsto (fun x => P m x+x) atTop atTop :=
    tendsto_atTop_mono (fun x => le_add_of_nonneg_left (Real.sqrt_nonneg _)) tendsto_id
  have hv : Tendsto (fun x => -((m:ℝ)^2)/(P m x+x)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop ht
  apply hv.congr'
  filter_upwards [eventually_gt_atTop (m:ℝ)] with x hx
  rw [div_eq_iff (add_pos (p_pos hx) (x_pos hx)).ne']
  nlinarith only [p_sq hx]

theorem p_growth : Tendsto (P m) atTop atTop := by
  have h := (p_gap m).add_atTop (tendsto_id (α := ℝ) (x := atTop))
  simpa using h

theorem p_ratio : Tendsto (fun x => P m x/x) atTop (𝓝 1) := by
  have ht := ((p_gap m).div_atTop tendsto_id).add_const 1
  rw [zero_add] at ht
  apply ht.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with x hx
  dsimp
  field_simp
  ring

theorem h_zero : Tendsto (H m) atTop (𝓝 0) := by
  have hi : Tendsto (fun x : ℝ => 1/x) atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_id
  have ht := hi.div (((p_ratio m).pow 3).const_mul 2) (by norm_num)
  rw [zero_div] at ht
  apply ht.congr'
  filter_upwards [eventually_gt_atTop (m:ℝ)] with x hx
  have hp := p_pos hx
  have h0 := x_pos hx
  dsimp [H]
  field_simp

theorem time_gap : Tendsto (fun x => time m x-(x-(m:ℝ)*π/2)) atTop (𝓝 0) := by
  rcases Nat.eq_zero_or_pos m with hm|hm
  · subst m
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_gt_atTop (0:ℝ)] with x hx
    simp [action_zero_order hx.le]
  · have hp : (0:ℝ) < m := by exact_mod_cast hm
    have ht := (tendsto_nhds_of_tendsto_nhdsWithin Real.tendsto_arctan_atTop).comp
      ((p_growth m).atTop_div_const hp)
    have hl := (p_gap m).sub ((ht.sub_const (π/2)).const_mul (m:ℝ))
    rw [sub_self,mul_zero,sub_zero] at hl
    apply hl.congr'
    filter_upwards [eventually_gt_atTop (0:ℝ)] with x hx
    dsimp
    rw [action_eq hx.le,PlanarAnnulus.Action.U]
    ring

def X (x : ℝ) := amplitude x/x * Z m x
def Y (x : ℝ) := amplitude x/x * q m x

theorem vcos : ∀ᶠ x in atTop, |cos (argument m x)| ≤ 1 :=
  Eventually.of_forall fun _ => Real.abs_cos_le_one _
theorem vsin : ∀ᶠ x in atTop, |sin (argument m x)| ≤ 1 :=
  Eventually.of_forall fun _ => Real.abs_sin_le_one _

theorem y_gap :
    Tendsto (fun x => Y m x-sin (argument m x)) atTop (𝓝 0) := by
  have ht := (higher_asymptote m).2.neg
  rw [neg_zero] at ht
  apply ht.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with x hx
  dsimp [Y,q]
  field_simp
  ring

theorem x_gap :
    Tendsto (fun x => X m x-cos (argument m x)) atTop (𝓝 0) := by
  have hr := (p_ratio m).sub_const 1
  rw [sub_self] at hr
  have ha := ((p_ratio m).mul (higher_asymptote m).1).add (bounded_product hr (vcos m))
  have hb := ((h_zero m).mul (higher_asymptote m).2).sub (bounded_product (h_zero m) (vsin m))
  have ht := ha.add hb
  norm_num at ht
  apply ht.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with x hx
  dsimp [X,Z,q]
  field_simp
  ring

def along (x : ℝ) := X m x*cos (argument m x) + Y m x*sin (argument m x)
def across (x : ℝ) := Y m x*cos (argument m x) - X m x*sin (argument m x)

theorem along_one : Tendsto (along m) atTop (𝓝 1) := by
  have ht := ((bounded_product (x_gap m) (vcos m)).add
    (bounded_product (y_gap m) (vsin m))).add_const 1
  norm_num at ht
  apply ht.congr'
  exact Eventually.of_forall fun x => by
    dsimp [along]
    linarith only [Real.sin_sq_add_cos_sq (argument m x)]

theorem across_zero : Tendsto (across m) atTop (𝓝 0) := by
  have ht := (bounded_product (y_gap m) (vcos m)).sub (bounded_product (x_gap m) (vsin m))
  rw [sub_zero] at ht
  apply ht.congr'
  exact Eventually.of_forall fun x => by dsimp [across];ring

theorem along_norm (x : ℝ) : along m x^2+across m x^2 = X m x^2+Y m x^2 := by
  unfold along across
  linear_combination (X m x^2+Y m x^2)*Real.sin_sq_add_cos_sq (argument m x)

theorem asymptotic_direction :
    Tendsto (fun x => cos (beta m (ang m) x - argument m x)) atTop (𝓝 1) := by
  have ht := (along_one m).div
    ((((along_one m).pow 2).add ((across_zero m).pow 2)).sqrt) (by norm_num)
  norm_num at ht
  apply ht.congr'
  filter_upwards [eventually_gt_atTop (m:ℝ)] with x hx
  have h0 := x_pos hx
  have hp : 0 < amplitude x/x := by unfold amplitude; positivity
  dsimp
  rw [along_norm,phase_direction hx hp]
  rfl

theorem far :
    Tendsto (fun x => cos (beta m (ang m) x-time m x+π/4)) atTop (𝓝 1) := by
  let a := fun x => beta m (ang m) x-time m x+π/4
  let b := fun x => beta m (ang m) x-argument m x
  have h0 : Tendsto (fun x => cos (a x)-cos (b x)) atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    simp only [Real.norm_eq_abs]
    have hz := (time_gap m).abs
    rw [abs_zero] at hz
    apply squeeze_zero (fun _ => abs_nonneg _) _ hz
    intro x
    refine (Real.abs_cos_sub_cos_le (a x) (b x)).trans ?_
    have he : a x-b x = -(time m x-(x-(m:ℝ)*π/2)) := by unfold a b argument; ring
    rw [he,abs_neg]
  have h := h0.add (asymptotic_direction m)
  simpa only [a,b,sub_add_cancel,zero_add] using h

def ray : Ray m where
  f := ang m
  ode _ := solves_ang m
  before _ := before m
  small := by intro h;subst m;exact small
  far := far m

end PlanarAnnulus.Phase.Regular

namespace PlanarAnnulus.Shoot
open Real Set _root_.PlanarAnnulus.Action
theorem action_upper :
    ∀ a ∈ Ioo (0:ℝ) 1, ∀ K : ℝ, 0 < K → ∀ j m : ℕ,
      sample j ≤ A K (a*K) (m:ℝ) →
        ∃ L : ℝ, L < K^2 ∧ L ∈ upperBounds (lowerTests a m j) :=
  Phase.action_upper_of_rays Phase.Regular.ray


end PlanarAnnulus.Shoot
end
end

-- AnnulusPade.lean
section


/-! Two rational convergents bracketing atan on the entire nonnegative half-line.
The derivative signs are proved by clearing strictly positive denominators. -/

noncomputable section
namespace PlanarAnnulus.Pade
open Real Set

set_option maxHeartbeats 1000000

def hiN (x : ℝ) := 135135*x^1 + 173250*x^3 + 53487*x^5 + 2304*x^7

theorem d_hiN (x : ℝ) : HasDerivAt hiN (135135*x^0 + 519750*x^2 + 267435*x^4 + 16128*x^6) x := by
  convert! (((((hasDerivAt_pow 1 x).const_mul (135135:ℝ)).add ((hasDerivAt_pow 3 x).const_mul (173250:ℝ))).add ((hasDerivAt_pow 5 x).const_mul (53487:ℝ))).add ((hasDerivAt_pow 7 x).const_mul (2304:ℝ))) using 1; norm_num [hiN]; ring

def hiD (x : ℝ) := 135135*x^0 + 218295*x^2 + 99225*x^4 + 11025*x^6

theorem d_hiD (x : ℝ) : HasDerivAt hiD (0 + 436590*x^1 + 396900*x^3 + 66150*x^5) x := by
  convert! (((((hasDerivAt_pow 0 x).const_mul (135135:ℝ)).add ((hasDerivAt_pow 2 x).const_mul (218295:ℝ))).add ((hasDerivAt_pow 4 x).const_mul (99225:ℝ))).add ((hasDerivAt_pow 6 x).const_mul (11025:ℝ))) using 1; norm_num [hiD]; ring

theorem hiDpos (x : ℝ) : 0 < hiD x := by unfold hiD; positivity

def hi (x : ℝ) : ℝ := hiN x/hiD x

def hiErr (x : ℝ) := hi x - arctan x
def hiSlope (x : ℝ) := 25401600*x^14/((1+x^2)*hiD x^2)

theorem d_hiErr (x : ℝ) : HasDerivAt hiErr (hiSlope x) x := by
  have hD := hiDpos x
  have h := (d_hiN x).div (d_hiD x) hD.ne'
  have ha : 0 < 1+x^2 := by positivity
  convert! h.sub (hasDerivAt_arctan x) using 1
  all_goals
    unfold hiSlope
    field_simp
    unfold hiN hiD
    ring

theorem hi_bound {x : ℝ} (hx : 0 ≤ x) : arctan x ≤ hi x := by
  have h : Monotone hiErr :=
    monotone_of_hasDerivAt_nonneg d_hiErr (fun z => by
      have hd := hiDpos z
      unfold hiSlope
      positivity)
  have hz : hiErr 0 = 0 := by simp [hiErr,hi,hiN]
  exact sub_nonneg.mp (hz.symm.trans_le (h hx))

def loN (x : ℝ) := 2027025*x^1 + 3108105*x^3 + 1327095*x^5 + 136431*x^7

theorem d_loN (x : ℝ) : HasDerivAt loN (2027025*x^0 + 9324315*x^2 + 6635475*x^4 + 955017*x^6) x := by
  convert! (((((hasDerivAt_pow 1 x).const_mul (2027025:ℝ)).add ((hasDerivAt_pow 3 x).const_mul (3108105:ℝ))).add ((hasDerivAt_pow 5 x).const_mul (1327095:ℝ))).add ((hasDerivAt_pow 7 x).const_mul (136431:ℝ))) using 1; norm_num [loN]; ring

def loD (x : ℝ) := 2027025*x^0 + 3783780*x^2 + 2182950*x^4 + 396900*x^6 + 11025*x^8

theorem d_loD (x : ℝ) : HasDerivAt loD (0 + 7567560*x^1 + 8731800*x^3 + 2381400*x^5 + 88200*x^7) x := by
  convert! ((((((hasDerivAt_pow 0 x).const_mul (2027025:ℝ)).add ((hasDerivAt_pow 2 x).const_mul (3783780:ℝ))).add ((hasDerivAt_pow 4 x).const_mul (2182950:ℝ))).add ((hasDerivAt_pow 6 x).const_mul (396900:ℝ))).add ((hasDerivAt_pow 8 x).const_mul (11025:ℝ))) using 1; norm_num [loD]; ring

theorem loDpos (x : ℝ) : 0 < loD x := by unfold loD; positivity

def lo (x : ℝ) : ℝ := loN x/loD x

def loErr (x : ℝ) := arctan x - lo x
def loSlope (x : ℝ) := 1625702400*x^16/((1+x^2)*loD x^2)

theorem d_loErr (x : ℝ) : HasDerivAt loErr (loSlope x) x := by
  have hD := loDpos x
  have h := (d_loN x).div (d_loD x) hD.ne'
  have ha : 0 < 1+x^2 := by positivity
  convert! (hasDerivAt_arctan x).sub h using 1
  all_goals
    unfold loSlope
    field_simp
    unfold loN loD
    ring

theorem lo_bound {x : ℝ} (hx : 0 ≤ x) : lo x ≤ arctan x := by
  have h : Monotone loErr :=
    monotone_of_hasDerivAt_nonneg d_loErr (fun z => by
      have hd := loDpos z
      unfold loSlope
      positivity)
  have hz : loErr 0 = 0 := by simp [loErr,lo,loN]
  exact sub_nonneg.mp (hz.symm.trans_le (h hx))



end PlanarAnnulus.Pade
end
end

-- AnnulusRat.lean
section




/-! # Soundness of the two endpoint checks for phase rows -/
noncomputable section
namespace PlanarAnnulus.Box
open Pade _root_.PlanarAnnulus.Action Real

set_option maxHeartbeats 2500000
def RatB.val (t : RatB) : ℝ := ((t.pos:ℝ) - t.neg)/t.den

theorem S_pos : 0 < (S:ℝ) := by norm_num [S]
theorem SS_sq : (SS:ℝ) = (S:ℝ)^2 := by simp [SS,sq]
theorem pi_lo : (PL:ℝ) ≤ π * S := by
  norm_num [PL,S]
  linarith only [Real.pi_gt_d20]
theorem pi_hi : π * S ≤ (PU:ℝ) := by
  norm_num [PU,S]
  linarith only [Real.pi_lt_d20]

theorem td (a b : ℕ) (hb : 0 < b) : 0 < topD a b := by unfold topD; dsimp; positivity
theorem bd (a b : ℕ) (hb : 0 < b) : 0 < botD a b := by unfold botD; dsimp; positivity

theorem top_ratio (a b : ℕ) (hb : 0 < b) :
    hi ((a:ℝ)/b) = (a:ℝ)*topN a b/((b:ℝ)*topD a b) := by
  have hb' : 0 < (b:ℝ) := by exact_mod_cast hb
  have hd : 0 < (topD a b:ℝ) := by exact_mod_cast td a b hb
  have he := hiDpos ((a:ℝ)/b)
  unfold hi
  rw [div_eq_div_iff he.ne' (mul_pos hb' hd).ne']
  unfold hiN hiD topN topD
  dsimp
  push_cast
  field_simp
  ring

theorem bot_ratio (a b : ℕ) (hb : 0 < b) :
    lo ((a:ℝ)/b) = (a:ℝ)*botN a b/((b:ℝ)*botD a b) := by
  have hb' : 0 < (b:ℝ) := by exact_mod_cast hb
  have hd : 0 < (botD a b:ℝ) := by exact_mod_cast bd a b hb
  have he := loDpos ((a:ℝ)/b)
  unfold lo
  rw [div_eq_div_iff he.ne' (mul_pos hb' hd).ne']
  unfold loN loD botN botD
  dsimp
  push_cast
  field_simp
  ring

theorem inv_U {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    U b a = a-π*b/2+b*arctan (b/a) := by
  have he := Real.arctan_inv_of_pos (div_pos ha hb)
  rw [inv_div] at he
  unfold U; rw [he]; ring

theorem lower_spec (a m : ℕ) :
    0 < (lower a m).den ∧ (lower a m).val ≤ U ((m*S:ℕ):ℝ) a := by
  generalize hb : m*S = b
  unfold lower
  simp only [hb]
  by_cases hb0 : b = 0
  · simp [hb0, RatB.val,U]
  have hbn : 0 < b := Nat.pos_of_ne_zero hb0
  have hb' : 0 < (b:ℝ) := by exact_mod_cast hbn
  simp only [hb0, ↓reduceIte]
  split_ifs with hab
  · refine ⟨td a b hbn,?_⟩
    have hd : 0 < (topD a b:ℝ) := by exact_mod_cast td a b hbn
    calc
      _ = (a:ℝ)-b*hi ((a:ℝ)/b) := by
        rw [top_ratio a b hbn]
        simp only [RatB.val, Nat.cast_mul]
        field_simp
      _ ≤ _ := sub_le_sub_left (mul_le_mul_of_nonneg_left (hi_bound (by positivity)) hb'.le) _
  · have han : 0 < a := hbn.trans (lt_of_not_ge hab)
    have ha' : 0 < (a:ℝ) := by exact_mod_cast han
    have hd := bd b a han
    have hd' : 0 < (botD b a:ℝ) := by exact_mod_cast hd
    refine ⟨Nat.mul_pos (Nat.mul_pos (by decide) han) hd,?_⟩
    have hp : π*(b:ℝ) ≤ (PU:ℝ)*m := by
      rw [← hb,Nat.cast_mul]
      linarith only [mul_le_mul_of_nonneg_right pi_hi (Nat.cast_nonneg (α := ℝ) m)]
    calc
      _ = (a:ℝ)-PU*m/2+b*lo ((b:ℝ)/a) := by
        rw [bot_ratio b a han]
        simp only [RatB.val,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]
        field_simp
        ring
      _ ≤ _ := by
        rw [inv_U ha' hb']
        linarith only [hp,mul_le_mul_of_nonneg_left
          (lo_bound (div_pos hb' ha').le) hb'.le]

theorem upper_spec (a m : ℕ) :
    0 < (upper a m).den ∧ U ((m*S:ℕ):ℝ) a ≤ (upper a m).val := by
  generalize hb : m*S = b
  unfold upper
  simp only [hb]
  by_cases hb0 : b = 0
  · simp [hb0, RatB.val,U]
  have hbn : 0 < b := Nat.pos_of_ne_zero hb0
  have hb' : 0 < (b:ℝ) := by exact_mod_cast hbn
  simp only [hb0, ↓reduceIte]
  split_ifs with hab
  · refine ⟨bd a b hbn,?_⟩
    have hd : 0 < (botD a b:ℝ) := by exact_mod_cast bd a b hbn
    calc
      _ ≤ (a:ℝ)-b*lo ((a:ℝ)/b) :=
        sub_le_sub_left (mul_le_mul_of_nonneg_left (lo_bound (by positivity)) hb'.le) _
      _ = _ := by
        rw [bot_ratio a b hbn]
        simp only [RatB.val,Nat.cast_mul]
        field_simp
  · have han : 0 < a := hbn.trans (lt_of_not_ge hab)
    have ha' : 0 < (a:ℝ) := by exact_mod_cast han
    have hd := td b a han
    have hd' : 0 < (topD b a:ℝ) := by exact_mod_cast hd
    refine ⟨Nat.mul_pos (Nat.mul_pos (by decide) han) hd,?_⟩
    have hp : (PL:ℝ)*m ≤ π*(b:ℝ) := by
      rw [← hb,Nat.cast_mul]
      linarith only [mul_le_mul_of_nonneg_right pi_lo (Nat.cast_nonneg (α := ℝ) m)]
    calc
      _ ≤ (a:ℝ)-PL*m/2+b*hi ((b:ℝ)/a) := by
        rw [inv_U ha' hb']
        linarith only [hp,mul_le_mul_of_nonneg_left
          (hi_bound (div_pos hb' ha').le) hb'.le]
      _ = _ := by
        rw [top_ratio b a han]
        simp only [RatB.val,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]
        field_simp
        ring

theorem gap_spec {j : ℕ} {l u : RatB} (hl : 0 < l.den) (hu : 0 < u.den)
    (h : gap j l u = true) : sample j*(π*S) ≤ l.val-u.val := by
  simp only [gap,decide_eq_true_eq,ge_iff_le] at h
  have he : (4*(j:ℝ)+1)*PU*l.den*u.den + 4*(l.neg*(u.den:ℝ)+u.pos*(l.den:ℝ)) ≤
      4*(l.pos*(u.den:ℝ)+u.neg*(l.den:ℝ)) := by exact_mod_cast h
  have hl' : 0 < (l.den:ℝ) := by exact_mod_cast hl
  have hu' : 0 < (u.den:ℝ) := by exact_mod_cast hu
  have hj : 0 ≤ sample j := by unfold sample; positivity
  apply le_trans (mul_le_mul_of_nonneg_left pi_hi hj)
  unfold sample RatB.val
  field_simp
  linarith only [he]

theorem scaled_G {K : ℝ} (hK : 0 ≤ K) (m : ℕ) :
    G K m * (π*S) = U ((m*S:ℕ):ℝ) (Real.sqrt (((S:ℝ)*K)^2-((m*S:ℕ):ℝ)^2)) := by
  rw [G_atan hK (by positivity),Nat.cast_mul]
  have he : ((S:ℝ)*K)^2-((m:ℝ)*S)^2=S^2*(K^2-(m:ℝ)^2) := by ring
  have hp := S_pos
  have hh := Real.pi_pos
  rw [he, Real.sqrt_mul (sq_nonneg (S:ℝ)), Real.sqrt_sq hp.le]
  have ht (t : ℝ) : (S:ℝ)*t/((m:ℝ)*S)=t/m := by
    rw [mul_comm (m:ℝ),mul_div_mul_left _ _ hp.ne']
  unfold U
  rw [ht]
  field_simp

theorem endpoint_spec {C i j m a b : ℕ} {K y : ℝ}
    (h : endpoint C i j m a b = true) (hK : 0 ≤ K) (hy : 0 ≤ y)
    (hE : ((S:ℝ)*K)^2 = (i:ℝ)^2+C) (hi : (S:ℝ)*y = i) :
    sample j ≤ A K y m := by
  simp only [endpoint,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨ho,hb⟩,hg⟩ := h
  obtain ⟨hlp,hl⟩ := lower_spec a m
  obtain ⟨hup,hu⟩ := upper_spec b m
  have hgap := gap_spec hlp hup hg
  have ha' : (a:ℝ)^2 + (m:ℝ)^2*SS ≤ (i:ℝ)^2+C := by exact_mod_cast ho
  have hb' : (i:ℝ)^2 ≤ (b:ℝ)^2+(m:ℝ)^2*SS := by exact_mod_cast hb
  rw [SS_sq] at ha' hb'
  have hnon : 0 ≤ ((m*S:ℕ):ℝ) := by positivity
  have hl' : (a:ℝ) ≤ Real.sqrt (((S:ℝ)*K)^2-((m*S:ℕ):ℝ)^2) := by
    rw [hE,Nat.cast_mul]; apply Real.le_sqrt_of_sq_le; linarith
  have hu' : Real.sqrt (((S:ℝ)*y)^2-((m*S:ℕ):ℝ)^2) ≤ (b:ℝ) := by
    rw [hi,Nat.cast_mul]; apply (Real.sqrt_le_left (by positivity)).mpr; linarith
  have low := hl.trans (U_mono hnon (Set.mem_Ici.mpr (Nat.cast_nonneg (α:=ℝ) a)) (Real.sqrt_nonneg _) hl')
  have high := (U_mono hnon (Real.sqrt_nonneg _) (Set.mem_Ici.mpr (Nat.cast_nonneg (α:=ℝ) b)) hu').trans hu
  apply le_of_mul_le_mul_right _ (mul_pos Real.pi_pos S_pos)
  unfold A
  rw [sub_mul,scaled_G hK,scaled_G hy]
  linarith only [hgap,low,high]

end PlanarAnnulus.Box
end
end

-- AnnulusFrame.lean
section


/-! # From integer interval checks to real parameters -/
noncomputable section
namespace PlanarAnnulus.Box
open Real Set _root_.PlanarAnnulus.Action

set_option maxHeartbeats 1400000

/-- All constants in a leaf are scaled by S. K is the actual frequency
and a is the ratio of the inner radius to the outer one. -/
structure Frame (a K : ℝ) (C u v h z : ℕ) : Prop where
  ha : a ∈ Ioo 0 1
  hK : 0 < K
  area : ((S:ℝ)*K)^2 = ((S:ℝ)*(a*K))^2+C
  energy : 0 < C
  left : (u:ℝ) ≤ (S:ℝ)*(a*K)
  right : (S:ℝ)*(a*K) ≤ (v:ℝ)
  high : u^2+C ≤ h^2
  wp : 0 < z
  width : z^2+2*v*z ≤ C

variable {a K : ℝ} {C u v h z : ℕ}
namespace Frame
variable (f : Frame a K C u v h z)
include f

theorem sq_left : (u:ℝ)^2 + C ≤ ((S:ℝ)*K)^2 := by
  rw [f.area]
  exact add_le_add_left (pow_le_pow_left₀ (by positivity) f.left 2) _

theorem wp_real : 0 < (z:ℝ) := by exact_mod_cast f.wp
theorem energy_real : 0 < (C:ℝ) := by exact_mod_cast f.energy

theorem width_real : (z:ℝ) ≤ S*K*(1-a) := by
  have hs := S_pos
  have hw : (z:ℝ)^2 + 2*(v:ℝ)*z ≤ C := by exact_mod_cast f.width
  have h : (z:ℝ)+S*(a*K) ≤ S*K := by
    apply le_of_sq_le_sq _ (mul_pos hs f.hK).le
    linarith only [hw,f.area,mul_le_mul_of_nonneg_right f.right f.wp_real.le]
  linarith

theorem height : (u:ℝ)^2+C ≤ (h:ℝ)^2 := by exact_mod_cast f.high

theorem uh : u < h := by
  have e := f.high
  have h0 := f.energy
  nlinarith

theorem ah : (u:ℝ) ≤ a*h := by
  have ht := mul_pos S_pos (mul_pos f.ha.1 f.hK)
  have hu := pow_le_pow_left₀ (Nat.cast_nonneg (α := ℝ) u) f.left 2
  have e : (u:ℝ)^2*((S:ℝ)*K)^2 ≤ ((S:ℝ)*(a*K))^2*(h:ℝ)^2 := by
    rw [f.area]
    linarith only [mul_le_mul_of_nonneg_left f.height (sq_nonneg ((S:ℝ)*(a*K))),
      mul_le_mul_of_nonneg_right hu f.energy_real.le]
  apply le_of_mul_le_mul_right _ (mul_pos S_pos f.hK)
  apply le_of_sq_le_sq _ (mul_nonneg (mul_nonneg f.ha.1.le (by positivity))
    (mul_pos S_pos f.hK).le)
  linarith only [e]

theorem phase {j m l r p q : ℕ}
    (hu : endpoint C u j m l r = true) (hv : endpoint C v j m p q = true) :
    sample j ≤ A K (a*K) m := by
  let c := (C:ℝ)/(S:ℝ)^2
  have hs := S_pos
  have hc : 0 ≤ c := by unfold c; positivity
  have hd (i : ℕ) : ((S:ℝ)*Real.sqrt (((i:ℝ)/S)^2+c))^2 = (i:ℝ)^2+C := by
    rw [mul_pow,Real.sq_sqrt (by positivity)]
    unfold c
    field_simp
  have hleft := endpoint_spec hu (Real.sqrt_nonneg _) (show 0 ≤ (u:ℝ)/S by positivity)
    (hd u) (mul_div_cancel₀ _ hs.ne')
  have hright := endpoint_spec hv (Real.sqrt_nonneg _) (show 0 ≤ (v:ℝ)/S by positivity)
    (hd v) (mul_div_cancel₀ _ hs.ne')
  apply (le_min hleft hright).trans
  apply fixed_min hc (by positivity) _ _ f.hK.le _ (by positivity)
  · rw [div_le_iff₀ hs]; linarith only [f.left]
  · rw [le_div_iff₀ hs]; linarith only [f.right]
  · unfold c
    field_simp
    linarith only [f.area]

end Frame
end PlanarAnnulus.Box
end
end

-- Excited.lean
section


/-!
# Two explicit excited-mode tests
The affine coordinate on [a,1] is t = (2s−1−a)/(1−a). The tests are the
constant and the polynomials t−t³/3, t²−t⁴/2. All integrations are exact.
-/
noncomputable section
open Set
namespace PlanarAnnulus.Excited
open Radial

variable {a s d p u v : ℝ}
def ratio (a : ℝ) := (1-a)/(1+a)
def coord (a s : ℝ) := (2*s-(1+a))/(1-a)
def oddT (t : ℝ) := t - t^3/3
def evenT (t : ℝ) := t^2 - t^4/2
def P (p u v t : ℝ) := p + u * oddT t + v * evenT t
def R (u v t : ℝ) := u * (1-t^2) + v*(2*t-2*t^3)
def f (a p u v s : ℝ) := P p u v (coord a s)
def g (a u v s : ℝ) := R u v (coord a s) * (2/(1-a))
def avg (h : Fn) := (∫ t in (-1:ℝ)..1, h t) / 2
def avgMass (d p u v : ℝ) :=
  (p+4*d*u/15+7*v/30)^2 + (68/315-16*d^2/225)*u^2 +
    352/4725*d*u*v + 16/525*v^2
def avgGrad (d u v : ℝ) := 32/15*u^2 + 128/105*d*u*v + 128/105*v^2
def Q (d : ℝ) := 840 / (85 - 28*d^2)

theorem trial_test (_ha : a ∈ Ioo 0 1) (p u v : ℝ) : Test a 1 (f a p u v) (g a u v) := by
  constructor
  · unfold f P oddT evenT coord; fun_prop
  · unfold g R coord; fun_prop
  intro s _
  have ht : HasDerivAt (coord a) (2/(1-a)) s := by
    simpa [coord] using! ((((hasDerivAt_id' s).const_mul 2).sub_const (1+a)).div_const (1-a))
  have ho := ht.sub ((ht.pow 3).div_const 3)
  have he := (ht.pow 2).sub ((ht.pow 4).div_const 2)
  have h := ((ho.const_mul u).const_add p).add (he.const_mul v)
  convert! h using 1
  unfold g R
  norm_num; ring


theorem transform (ha : a ∈ Ioo 0 1) (H : Fn) :
    (∫ s in a..1, s*H (coord a s)) =
    (1+a)/2 * (1-a) * avg (fun t => (1+ratio a*t)*H t) := by
  let U : Fn := fun s => s*H (coord a s)
  let h := (1-a)/2
  let c := (1+a)/2
  have hh : 0 < 1-a := sub_pos.mpr ha.2
  have hc : 0 < 1+a := by linarith [ha.1]
  have h1 : h*(-1)+c = a := by dsimp [c,h]; ring
  have h2 : h*1+c = 1 := by dsimp [c,h]; ring
  have hu : (fun t => U (h*t+c)) =
      fun t => c * ((1+ratio a*t)*H t) := by
    funext t
    have ht : coord a (h*t+c) = t := by
      dsimp [coord, h, c]
      field_simp; ring

    dsimp [U]
    rw [ht]
    dsimp [ratio, h, c]
    field_simp; ring

  have hi := intervalIntegral.smul_integral_comp_mul_add (a:=(-1:ℝ)) (b:=1) U h c
  rw [h1, h2, hu, smul_eq_mul, intervalIntegral.integral_const_mul] at hi
  unfold avg
  change (∫ s in a..1, U s) = _
  rw [← hi]
  dsimp [h,c]
  ring

def poly (c₀ c₁ c₂ c₃ c₄ c₅ c₆ c₇ c₈ c₉ t : ℝ) : ℝ :=
  c₀+c₁*t+c₂*t^2+c₃*t^3+c₄*t^4+c₅*t^5+c₆*t^6+c₇*t^7+c₈*t^8+c₉*t^9

theorem avg_poly (c₀ c₁ c₂ c₃ c₄ c₅ c₆ c₇ c₈ c₉ : ℝ) :
    avg (poly c₀ c₁ c₂ c₃ c₄ c₅ c₆ c₇ c₈ c₉) = c₀+c₂/3+c₄/5+c₆/7+c₈/9 := by
  let H := fun t : ℝ => c₀*t+c₁*t^2/2+c₂*t^3/3+c₃*t^4/4+c₄*t^5/5+
    c₅*t^6/6+c₆*t^7/7+c₇*t^8/8+c₈*t^9/9+c₉*t^10/10
  let A := poly c₀ c₁ c₂ c₃ c₄ c₅ c₆ c₇ c₈ c₉
  have hd : ∀ t ∈ Ioo (-1:ℝ) 1, HasDerivAt H (A t) t := by
    intro t _
    have hi := (hasDerivAt_id' t).const_mul c₀
    have h1 := hi.add (((hasDerivAt_pow 2 t).const_mul c₁).div_const 2)
    have h2 := h1.add (((hasDerivAt_pow 3 t).const_mul c₂).div_const 3)
    have h3 := h2.add (((hasDerivAt_pow 4 t).const_mul c₃).div_const 4)
    have h4 := h3.add (((hasDerivAt_pow 5 t).const_mul c₄).div_const 5)
    have h5 := h4.add (((hasDerivAt_pow 6 t).const_mul c₅).div_const 6)
    have h6 := h5.add (((hasDerivAt_pow 7 t).const_mul c₆).div_const 7)
    have h7 := h6.add (((hasDerivAt_pow 8 t).const_mul c₇).div_const 8)
    have h8 := h7.add (((hasDerivAt_pow 9 t).const_mul c₈).div_const 9)
    have h9 := h8.add (((hasDerivAt_pow 10 t).const_mul c₉).div_const 10)
    convert! h9 using 1
    dsimp [A, poly]
    norm_num; ring

  have hc : Continuous A := by unfold A poly; fun_prop
  change (∫ s in (-1:ℝ)..1, A s) / 2 = _
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (by norm_num)
    (show ContinuousOn H (Icc (-1) 1) by unfold H; fun_prop) hd (hc.intervalIntegrable _ _)]
  dsimp [H]
  ring

set_option maxHeartbeats 800000 in
theorem mass_average (d p u v : ℝ) :
    avg (fun t => (1+d*t)*P p u v t ^ 2) = avgMass d p u v := by
  have h := avg_poly (p^2) (d*p^2+2*p*u) (2*d*p*u+2*p*v+u^2)
    (2*d*p*v+d*u^2-2*p*u/3+2*u*v) (-2*d*p*u/3+2*d*u*v-p*v-2*u^2/3+v^2)
    (-d*p*v-2*d*u^2/3+d*v^2-5*u*v/3) (-5*d*u*v/3+u^2/9-v^2)
    (d*u^2/9-d*v^2+u*v/3) (d*u*v/3+v^2/4) (d*v^2/4)
  convert! h using 1
  · congr 1
    funext t
    unfold P oddT evenT poly
    ring
  · unfold avgMass
    ring

theorem grad_average (d u v : ℝ) :
    avg (fun t => (1+d*t)*(4*R u v t ^ 2)) = avgGrad d u v := by
  have h := avg_poly (4*u^2) (4*d*u^2+16*u*v) (16*d*u*v-8*u^2+16*v^2)
    (-8*d*u^2+16*d*v^2-32*u*v) (-32*d*u*v+4*u^2-32*v^2)
    (4*d*u^2-32*d*v^2+16*u*v) (16*d*u*v+16*v^2) (16*d*v^2) 0 0
  convert! h using 1
  · congr 1
    funext t
    unfold R poly
    ring
  · unfold avgGrad
    ring

theorem mass_eval (ha : a ∈ Ioo 0 1) (p u v : ℝ) :
    mass a 1 (f a p u v) = (1+a)/2 * (1-a) * avgMass (ratio a) p u v := by
  have h := transform ha (fun t => P p u v t ^ 2)
  rw [mass_average] at h
  exact h

theorem grad_eval (ha : a ∈ Ioo 0 1) (u v : ℝ) :
    (1-a)^2 * (∫ s in a..1, s*g a u v s ^ 2) =
      (1+a)/2 * (1-a) * avgGrad (ratio a) u v := by
  have h := transform ha (fun t => 4*R u v t ^ 2)
  rw [grad_average] at h
  rw [← h, ← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro s _
  have hpos := sub_pos.mpr ha.2
  unfold g
  field_simp; ring


theorem ratio_mem (ha : a ∈ Ioo 0 1) : ratio a ∈ Ioo 0 1 := by
  have hp : 0 < 1+a := by linarith [ha.1]
  exact ⟨div_pos (sub_pos.mpr ha.2) hp, (div_lt_one hp).mpr (by linarith [ha.1])⟩

theorem Qpos (hd : d ∈ Ioo 0 1) : 0 < Q d := by
  exact div_pos (by norm_num) (by nlinarith [hd.1,hd.2])

theorem first_form (hd : d ∈ Ioo 0 1) (hn : p ≠ 0 ∨ u ≠ 0) :
    0 < avgMass d p u 0 ∧ avgGrad d u 0 ≤ Q d * avgMass d p u 0 := by
  have hh : 0 < 68/315 - 16*d^2/225 := by nlinarith [hd.1,hd.2]
  have hp : 0 < 85-28*d^2 := by nlinarith [hd.1,hd.2]
  constructor
  · by_cases h : u = 0
    · have h₀ := hn.resolve_right (not_not.mpr h)
      simpa [avgMass, h] using sq_pos_of_ne_zero h₀
    have hmul := mul_pos hh (sq_pos_of_ne_zero h)
    unfold avgMass
    linarith [sq_nonneg (p+4*d*u/15)]
  · have hx : Q d * avgMass d p u 0 - avgGrad d u 0 =
        Q d * (p+4*d*u/15)^2 := by
      unfold Q avgMass avgGrad
      field_simp; ring

    apply sub_nonneg.mp
    rw [hx]
    exact mul_nonneg (Qpos hd).le (sq_nonneg _)

theorem second_form (hd : d ∈ Ioo 0 1) (hhalf : d ≤ 1/2)
    (hn : p ≠ 0 ∨ u ≠ 0 ∨ v ≠ 0) :
    0 < avgMass d p u v ∧ avgGrad d u v ≤ 45 * avgMass d p u v := by
  have hg : 0 ≤ avgGrad d u v := by
    have he : avgGrad d u v =
        128/105*(v+d*u/2)^2 + (32/15-32*d^2/105)*u^2 := by unfold avgGrad; ring
    rw [he]
    have hh : 0 < 32/15-32*d^2/105 := by nlinarith [hd.1]
    positivity
  have hx : 45 * avgMass d p u v - avgGrad d u v =
      45*(p+4*d*u/15+7*v/30)^2 + 16/105*(v+7*d*u)^2 + ((796-1120*d^2)/105)*u^2 := by
    unfold avgGrad avgMass
    ring
  have hq : 0 < (796-1120*d^2)/105 := by nlinarith [hd.1]
  have hh : 0 < 45 * avgMass d p u v - avgGrad d u v := by
    rw [hx]
    by_cases hu : u = 0
    · by_cases hv : v = 0
      · have hp : p ≠ 0 := by tauto
        simp only [hu, hv, mul_zero, zero_div, add_zero]
        positivity
      · have hy : 0 < (v+7*d*u)^2 := by simpa [hu] using sq_pos_of_ne_zero hv
        positivity
    · positivity
  exact ⟨by linarith, by linarith⟩


theorem linear_eval (L : Fn →ₗ[ℝ] ℝ) (a p u v : ℝ) :
    L (f a p u v) =
      p * L (fun _ => 1) + u * L (fun s => oddT (coord a s)) + v * L (fun s => evenT (coord a s)) := by
  have he : f a p u v = p • (fun _ : ℝ => (1:ℝ)) +
      u • (fun s => oddT (coord a s)) + v • (fun s => evenT (coord a s)) := by
    funext s
    simp [f,P]
  rw [he]
  simp only [map_add, map_smul, smul_eq_mul]

theorem solve_one (A B : ℝ) : ∃ p u : ℝ, (p ≠ 0 ∨ u ≠ 0) ∧ p*A+u*B = 0 := by
  by_cases h : A = 0
  · exact ⟨1,0,Or.inl one_ne_zero,by simp [h]⟩
  · exact ⟨-B,A,Or.inr h,by ring⟩

theorem solve_two (A B C₀ U V W : ℝ) :
    ∃ p u v : ℝ, (p ≠ 0 ∨ u ≠ 0 ∨ v ≠ 0) ∧
      p*A+u*B+v*C₀ = 0 ∧ p*U+u*V+v*W = 0 := by
  by_cases h : A*V-B*U = 0
  · by_cases hab : A = 0 ∧ B = 0
    · obtain ⟨p,u,hn,he⟩ := solve_one U V
      exact ⟨p,u,0,by tauto,by simp [hab.1,hab.2],by simpa using he⟩
    · exact ⟨-B,A,0,by simp; tauto,by ring,by linarith⟩
  · exact ⟨B*W-C₀*V,C₀*U-A*W,A*V-B*U,Or.inr (Or.inr h),by ring,by ring⟩

theorem first_choice (a : ℝ) (L : Fin 1 → (Fn →ₗ[ℝ] ℝ)) :
    ∃ p u, (p ≠ 0 ∨ u ≠ 0) ∧ ∀ i, L i (f a p u 0) = 0 := by
  obtain ⟨p,u,hn,he⟩ := solve_one (L 0 (fun _ => 1)) (L 0 (fun s => oddT (coord a s)))
  refine ⟨p,u,hn,?_⟩
  intro i
  fin_cases i
  rw [linear_eval]
  simpa using he

theorem second_choice (a : ℝ) (L : Fin 2 → (Fn →ₗ[ℝ] ℝ)) :
    ∃ p u v, (p ≠ 0 ∨ u ≠ 0 ∨ v ≠ 0) ∧ ∀ i, L i (f a p u v) = 0 := by
  obtain ⟨p,u,v,hn,he,hf⟩ := solve_two (L 0 (fun _ => 1)) (L 0 (fun s => oddT (coord a s)))
    (L 0 (fun s => evenT (coord a s))) (L 1 (fun _ => 1))
    (L 1 (fun s => oddT (coord a s))) (L 1 (fun s => evenT (coord a s)))
  refine ⟨p,u,v,hn,?_⟩
  intro i
  rw [linear_eval]
  fin_cases i
  · exact he
  · exact hf

theorem energy_est (ha : a ∈ Ioo 0 1) (m : ℕ) {P₀ G₀ : Fn} (hf : Test a 1 P₀ G₀) :
    energy a 1 m P₀ G₀ ≤
      (∫ s in a..1, s*G₀ s^2) + (m:ℝ)^2/a^2 * mass a 1 P₀ := by
  have h₁ : ContinuousOn (fun s => s*G₀ s^2) (Icc a 1) := continuousOn_id.mul (hf.slope.pow 2)
  have h₂ : ContinuousOn (fun s => (m:ℝ)^2/a^2 * dens P₀ s) (Icc a 1) :=
    continuousOn_const.mul hf.dens
  unfold mass
  rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_add
    (h₁.intervalIntegrable_of_Icc ha.2.le) (h₂.intervalIntegrable_of_Icc ha.2.le)]
  apply intervalIntegral.integral_mono_on ha.2.le
    ((hf.form ha.1 m).intervalIntegrable_of_Icc ha.2.le)
    ((h₁.add h₂).intervalIntegrable_of_Icc ha.2.le)
  intro s hs
  have hp := ha.1
  have hs0 := hp.trans_le hs.1
  have hq : (m:ℝ)^2/s ≤ (m:ℝ)^2/a^2*s := by
    field_simp
    nlinarith only [mul_le_mul_of_nonneg_left
      (show a^2 ≤ s^2 by nlinarith [hs.1]) (sq_nonneg (m:ℝ))]
  unfold form dens
  simp only [Pi.add_apply]
  linarith only [mul_le_mul_of_nonneg_right hq (sq_nonneg (P₀ s))]

theorem trial_bound (ha : a ∈ Ioo 0 1) {m : ℕ} {E₀ U : ℝ}
    (hres : 0 ≤ residual a 1 m E₀ (f a p u v) (g a u v))
    (hform : 0 < avgMass (ratio a) p u v ∧
        avgGrad (ratio a) u v ≤ U * avgMass (ratio a) p u v) :
    E₀ ≤ U / (1-a)^2 + (m:ℝ)^2/a^2 := by
  have hf := trial_test ha p u v
  have hp := ha.1
  have hh := sub_pos.mpr ha.2
  have hm : 0 < mass a 1 (f a p u v) := by
    rw [mass_eval ha]
    have := hform.1
    positivity
  have hg : (∫ s in a..1, s*g a u v s ^ 2) ≤ U / (1-a)^2 * mass a 1 (f a p u v) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity), mul_comm _ ((1-a)^2),
      grad_eval ha, mass_eval ha]
    have h := mul_le_mul_of_nonneg_left hform.2
      (show 0 ≤ (1+a)/2 * (1-a) by positivity)
    linarith
  rw [residual_eq ha.1 ha.2.le hf] at hres
  rw [← mul_le_mul_iff_left₀ hm]
  linarith only [energy_est ha m hf, hg, hres]

theorem first_upper (p : Polar a) (ha : a ∈ Ioo 0 1) (m : ℕ) :
    p.row m 1 ≤ Q (ratio a) / (1-a)^2 + (m:ℝ)^2/a^2 := by
  apply (p.minmax m 1).2
  rintro E₀ ⟨L,hL⟩
  obtain ⟨x,u,hn,hz⟩ := first_choice a L
  exact trial_bound ha (hL _ _ (trial_test ha x u 0) hz) (first_form (ratio_mem ha) hn)

theorem second_upper (p : Polar a) (ha : a ∈ Ioo 0 1) (ha3 : 1/3 ≤ a) (m : ℕ) :
    p.row m 2 ≤ 45 / (1-a)^2 + (m:ℝ)^2/a^2 := by
  apply (p.minmax m 2).2
  rintro E₀ ⟨L,hL⟩
  obtain ⟨x,u,v,hn,hz⟩ := second_choice a L
  have hhalf : ratio a ≤ 1/2 := (div_le_iff₀ (by linarith : 0 < 1+a)).mpr (by linarith)
  exact trial_bound ha (hL _ _ (trial_test ha x u v) hz) (second_form (ratio_mem ha) hhalf hn)

end PlanarAnnulus.Excited

end
end

-- AnnulusTrials.lean
section



/-! # Integer checks for the variational trial rows -/
noncomputable section
namespace PlanarAnnulus.Box
open Set Radial Excited

set_option maxHeartbeats 1700000

def num (u h : ℕ) := (h+u)^2
def den (u h : ℕ) := 85*(h+u)^2-28*(h-u)^2

variable {a K : ℝ} {C u v h z : ℕ}
namespace Frame
variable (f : Frame a K C u v h z)
include f

theorem floor_strict (p : Polar a) {m : ℕ} (ht : floorRule C u m = true) :
    p.row m 0 < K^2 := by
  rw [p.bottom f.ha]
  rcases Nat.eq_zero_or_pos m with hm|hm
  · rw [hm,Polar.ground_zero f.ha]; exact pow_pos f.hK _
  simp only [floorRule,Bool.or_eq_true,decide_eq_true_eq] at ht
  rcases ht with ht|ht
  · apply (const_upper f.ha m).trans_lt
    apply (div_lt_iff₀ f.ha.1).mpr
    have i : (m:ℝ)^4*(SS:ℝ)^2 < (u:ℝ)^2*((u:ℝ)^2+C) := by exact_mod_cast ht
    rw [SS_sq] at i
    have e := i.trans_le (mul_le_mul (pow_le_pow_left₀ (Nat.cast_nonneg _) f.left 2)
      f.sq_left (by positivity) (sq_nonneg _))
    have hm' : ((m:ℝ)^2*(S:ℝ)^2)^2 < (K^2*a*(S:ℝ)^2)^2 := by linarith only [e]
    apply lt_of_mul_lt_mul_right _ (sq_nonneg (S:ℝ))
    exact lt_of_pow_lt_pow_left₀ 2
      (mul_nonneg (mul_nonneg (sq_nonneg K) f.ha.1.le) (sq_nonneg (S:ℝ))) hm'
  · apply (trial_upper f.ha hm).trans_le
    have i : 2*(m:ℝ)*(m+1)*(m+3)*(3*m+4)*SS <
        ((m:ℝ)+2)*(5*m+6)*((u:ℝ)^2+C) := by exact_mod_cast ht
    rw [SS_sq] at i
    have e := i.trans_le (mul_le_mul_of_nonneg_left f.sq_left
      (show 0 ≤ ((m:ℝ)+2)*(5*m+6) by positivity))
    unfold q
    apply (div_le_iff₀ (by positivity)).mpr
    apply le_of_mul_le_mul_right _ (pow_pos S_pos 2)
    linarith only [e]

theorem b_pos_real :
    0 < 85*((h:ℝ)+u)^2 - 28*((h:ℝ)-u)^2 := by
  have hh : 0 < (h:ℝ) := by exact_mod_cast (Nat.zero_le u).trans_lt f.uh
  have hu := Nat.cast_nonneg (α := ℝ) u
  nlinarith [sq_pos_of_pos hh,mul_nonneg hh.le hu]

theorem b_as_real :
    (den u h : ℝ) = 85*((h:ℝ)+u)^2 - 28*((h:ℝ)-u)^2 := by
  have he : 28*(h-u)^2 ≤ 85*(h+u)^2 := by
    have ha := Nat.sub_le h u
    have hle : (h-u)^2 ≤ (h+u)^2 :=
      Nat.pow_le_pow_left (ha.trans (Nat.le_add_right _ _)) _
    omega
  unfold den; rw [Nat.cast_sub he]
  push_cast [Nat.cast_sub f.uh.le]
  rfl

theorem den_pos : 0 < (den u h:ℝ) := by rw [f.b_as_real]; exact f.b_pos_real

theorem Q_compare :
    0 < Q (ratio a) ∧ Q (ratio a) ≤ 840*(num u h:ℝ)/(den u h : ℝ) := by
  have ha := f.ha.1
  have hb := f.ha.2
  have hge : 0 ≤ ratio a := div_nonneg (by linarith) (by positivity)
  have hle : ratio a ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
  have hde : 0 < 85-28*ratio a^2 := by nlinarith
  have hp := f.den_pos
  have hw : 0 ≤ (h:ℝ)-u := sub_nonneg.mpr (by exact_mod_cast f.uh.le)
  have ht : ratio a*((h:ℝ)+u) ≤ (h:ℝ)-u := by
    unfold ratio
    rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
    linarith only [f.ah]
  have hz := pow_le_pow_left₀ (mul_nonneg hge (by positivity)) ht 2
  unfold Q
  refine ⟨by positivity,(div_le_div_iff₀ hde hp).mpr ?_⟩
  rw [f.b_as_real]
  unfold num
  push_cast
  linarith only [hz]

theorem test_scaled {Q₀ M : ℝ} (hQ : 0 ≤ Q₀) (hM : 0 ≤ M)
    (hu : 0 < (u:ℝ)) (hi : Q₀*(S:ℝ)^2/(z:ℝ)^2 + M*(S:ℝ)^2/(u:ℝ)^2 < 1) :
    Q₀/(1-a)^2 + M/a^2 < K^2 := by
  have hK := f.hK
  have ha := f.ha.1
  have hd := sub_pos.mpr f.ha.2
  have hz := f.wp_real
  have hs := S_pos
  have hw : Q₀/(1-a)^2 ≤ (Q₀*(S:ℝ)^2/(z:ℝ)^2)*K^2 := by
    rw [div_mul_eq_mul_div]
    apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    linarith only [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hz.le f.width_real 2) hQ]
  have hm : M/a^2 ≤ (M*(S:ℝ)^2/(u:ℝ)^2)*K^2 := by
    rw [div_mul_eq_mul_div]
    apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    linarith only [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hu.le f.left 2) hM]
  linarith only [hw,hm,mul_lt_mul_of_pos_right hi (pow_pos hK 2)]

theorem first_strict (p : Polar a) {m : ℕ} (ht : firstRule u h z m = true) :
    p.row m 1 < K^2 := by
  apply (first_upper p f.ha m).trans_lt
  obtain ⟨hq,hb⟩ := f.Q_compare
  have hz := f.wp_real
  have hd := f.den_pos
  have hs := S_pos
  have hK := f.hK
  have ha := f.ha.1
  have ht' := sub_pos.mpr f.ha.2
  have hh : 0 < (h:ℝ) := by exact_mod_cast (Nat.zero_le u).trans_lt f.uh
  unfold firstRule at ht
  dsimp at ht
  split_ifs at ht with hm
  · subst m
    have he : 840*(SS:ℝ)*num u h < (z:ℝ)^2*den u h := by
      exact_mod_cast (of_decide_eq_true ht : 840*SS*num u h < z^2*den u h)
    rw [SS_sq] at he
    have hs' : 840*(num u h : ℝ)/(den u h:ℝ)*(S:ℝ)^2 < (z:ℝ)^2 := by
      rw [div_mul_eq_mul_div,div_lt_iff₀ hd]
      linarith only [he]
    simp only [Nat.cast_zero,zero_pow (by decide : 2 ≠ 0),zero_div,add_zero]
    apply (div_lt_iff₀ (pow_pos ht' 2)).mpr
    apply lt_of_mul_lt_mul_right _ (sq_nonneg (S:ℝ))
    linarith only [hs',pow_le_pow_left₀ hz.le f.width_real 2,
      mul_le_mul_of_nonneg_right hb (sq_nonneg (S:ℝ))]
  · have he : (m:ℝ)^2*SS*(z:ℝ)^2*den u h + 840*(u:ℝ)^2*SS*num u h <
        (u:ℝ)^2*(z:ℝ)^2*den u h := by
      exact_mod_cast (of_decide_eq_true ht :
        m^2*SS*z^2*den u h + 840*u^2*SS*num u h < u^2*z^2*den u h)
    have hu : 0 < (u:ℝ) := by
      by_contra! hu
      have h0 : (u:ℝ) = 0 := le_antisymm hu (by positivity)
      rw [h0] at he
      have hpos : 0 ≤ (m:ℝ)^2*SS*(z:ℝ)^2*den u h := by positivity
      linarith only [he,hpos]
    rw [SS_sq] at he
    apply f.test_scaled hq.le (sq_nonneg _) hu
    apply lt_of_le_of_lt (add_le_add_left (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right hb (sq_nonneg (S:ℝ))) (sq_nonneg (z:ℝ))) _)
    field_simp
    linarith only [he]

theorem second_strict (p : Polar a) {m : ℕ} (ht : secondRule u h z m = true) :
    p.row m 2 < K^2 := by
  simp only [secondRule,Bool.and_eq_true,decide_eq_true_eq] at ht
  have hh : 0 < (h:ℝ) := by exact_mod_cast (Nat.zero_le u).trans_lt f.uh
  have hs : (h:ℝ) ≤ 3*(u:ℝ) := by exact_mod_cast ht.1
  have hu : 0 < (u:ℝ) := by linarith
  have ha : 1/3 ≤ a := by
    apply le_of_mul_le_mul_right _ hh
    linarith only [hs,f.ah]
  have hz := f.wp_real
  have he : (m:ℝ)^2*SS*(z:ℝ)^2 + 45*(u:ℝ)^2*SS < (u:ℝ)^2*(z:ℝ)^2 := by
    exact_mod_cast ht.2
  rw [SS_sq] at he
  apply (second_upper p f.ha ha m).trans_lt
  apply f.test_scaled (by norm_num) (sq_nonneg _) hu
  field_simp
  linarith only [he]

end Frame
end PlanarAnnulus.Box
end
end

-- ImprovedTarget.lean
section


/-! # A stronger higher-index coefficient for the Neumann annulus

We round the square-root term upwards on a sixteenth grid. The two smaller
anchors retain the additive information needed at the first few indices.
-/
noncomputable section
open Set
namespace PlanarAnnulus.Improved
variable {k : ℕ} {a K : ℝ} {s : Sequence}

def ceiling (k : ℕ) : ℝ :=
  if k = 7 then 49/2 else if 9 ≤ k ∧ k ≤ 22 then 4*((k:ℝ)-1)
  else 4*(k:ℝ) - (17/320)*⌈16 * Real.sqrt k⌉₊

def Premium (a : ℝ) (s : Sequence) : Prop :=
  ∀ K : ℝ, 64 ≤ K → D a*K^2/4 + 0.1075*Real.sqrt (D a*K^2) < (count s (K^2):ℝ)

def Grid (a : ℝ) (s : Sequence) : Prop :=
  ∀ k : ℕ, 2 ≤ k → k ≤ 1030 → ∀ K : ℝ, 0 < K → K ≤ 64 →
    D a*K^2 = ceiling k → k < count s (K^2)

theorem ceiling_bounds (hk : 2 ≤ k) :
    0 < ceiling k ∧ ceiling k ≤ 4*(k:ℝ) - (17/20)*Real.sqrt k ∧ ceiling k ≤ C k := by
  have h2 : (2:ℝ) ≤ k := by exact_mod_cast hk
  have hs := Real.sq_sqrt (show (0:ℝ) ≤ k by positivity)
  have hn := Real.sqrt_nonneg (k:ℝ)
  have hlo := Nat.le_ceil (16 * Real.sqrt k)
  have hhi := Nat.ceil_lt_add_one (show 0 ≤ 16 * Real.sqrt k by positivity)
  have hr : Real.sqrt k ≤ (k:ℝ) := by nlinarith only [h2,hs,hn]
  by_cases h7 : k = 7
  · subst k
    have hx : Real.sqrt 7 ≤ 3 := by
      nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 7 by norm_num)]
    norm_num [ceiling,C]
    all_goals linarith
  rw [ceiling,ite_eq_right h7,C,ite_eq_right h7]
  by_cases h22 : 9 ≤ k ∧ k ≤ 22
  · have hn' : (k:ℝ) ≤ 22 := by exact_mod_cast h22.2
    have ht : Real.sqrt k ≤ 47/10 := by nlinarith only [hs,hn,hn']
    rw [ite_eq_left h22,ite_eq_left (show 9 ≤ k ∧ k ≤ 40 by omega)]
    exact ⟨by linarith,by linarith,le_rfl⟩
  rw [ite_eq_right h22]
  refine ⟨by linarith,by linarith,?_⟩
  split
  next h =>
    have hu : (23:ℝ) ≤ k := by exact_mod_cast (show 23 ≤ k by omega)
    have hh : 19/4 ≤ Real.sqrt k := by nlinarith only [hs,hn,hu]
    linarith only [hh,hlo]
  next => linarith only [hlo,hn]

theorem ceiling_large (hk : 520 ≤ k) :
    4*(k:ℝ) - (17/20)*(Real.sqrt k + 1/16) < ceiling k := by
  have hhi := Nat.ceil_lt_add_one (show 0 ≤ 16 * Real.sqrt k by positivity)
  rw [ceiling,ite_eq_right (by omega),ite_eq_right (by omega)]
  linarith only [hhi]

theorem no_grid_needed (hk : 1031 ≤ k) : 4096 < ceiling k := by
  have hn : (1031:ℝ) ≤ k := by exact_mod_cast hk
  have hs := Real.sq_sqrt (show (0:ℝ) ≤ k by positivity)
  have hr : Real.sqrt k ≤ (k:ℝ)/64 + 16 := by
    nlinarith only [sq_nonneg (Real.sqrt k-32),hs]
  linarith only [hn,hr,ceiling_large (show 520 ≤ k by omega)]

theorem high_margin (hk : 520 ≤ k) :
    (k:ℝ) < ceiling k/4 + 0.1075*Real.sqrt (ceiling k) := by
  have hn : (520:ℝ) ≤ k := by exact_mod_cast hk
  have hs := Real.sq_sqrt (show (0:ℝ) ≤ k by positivity)
  have hr : Real.sqrt k ≤ (k:ℝ)/46 + 23/2 := by
    nlinarith only [sq_nonneg (Real.sqrt k-23),hs]
  have hlo : 22 ≤ Real.sqrt k := by nlinarith only [hs,hn,Real.sqrt_nonneg (k:ℝ)]
  have h := ceiling_large hk
  have hu : (1.99*Real.sqrt k)^2 ≤ ceiling k := by
    rw [mul_pow, hs]
    linarith only [hn,h,hr]
  have hv := Real.le_sqrt_of_sq_le hu
  linarith only [h,hlo,hv]

theorem small_margin (hk : 2 ≤ k) (hk' : k < 520) :
    (k:ℝ) < ceiling k/4 + 2*64/25 := by
  have h2 : (2:ℝ) ≤ k := by exact_mod_cast hk
  have hn : (k:ℝ) < 520 := by exact_mod_cast hk'
  have hs := Real.sq_sqrt (show (0:ℝ) ≤ k by positivity)
  have hr : Real.sqrt k ≤ 23 := by nlinarith only [hs,hn,Real.sqrt_nonneg (k:ℝ)]
  have hhi := Nat.ceil_lt_add_one (show 0 ≤ 16 * Real.sqrt k by positivity)
  unfold ceiling
  split_ifs with h
  · have h7 : (k:ℝ) = 7 := by exact_mod_cast h
    linarith
  · linarith
  · linarith only [hhi,hr]

theorem at_rank (ha : a ∈ Ioo 0 1) (hs : Ordered s)
    (ht : TailCount a s) (hp : Premium a s) (hg : Grid a s) (hk : 2 ≤ k) :
    D a * s k < ceiling k := by
  obtain ⟨K,hK,he,hle⟩ := exists_frequency ha (ceiling_bounds hk).1
  have hc : k < count s (K^2) := by
    rcases le_total K 64 with h64 | h64
    · have hb : k ≤ 1030 := by
        by_contra! hn
        have hi := no_grid_needed hn
        nlinarith only [hi,hle,h64,hK]
      exact hg k hk hb K hK h64 he
    have hx : (k:ℝ) < count s (K^2) := by
      rcases lt_or_ge k 520 with hlo|hhi
      · have h := ht K h64
        rw [he] at h
        linarith only [h,h64,small_margin hk hlo]
      · have h := hp K h64
        rw [he] at h
        exact (high_margin hhi).trans h
    exact_mod_cast hx
  exact (mul_lt_mul_of_pos_left ((lt_count_iff hs).mp hc) (D_pos ha)).trans_eq he

theorem strengthened (ha : a ∈ Ioo 0 1) (hs : Ordered s)
    (ht : TailCount a s) (hp : Premium a s) (hg : Grid a s) (hk : 2 ≤ k) :
    D a*s k < 4*(k:ℝ) - (17/20)*Real.sqrt k :=
  (at_rank ha hs ht hp hg hk).trans_le (ceiling_bounds hk).2.1

theorem original (ha : a ∈ Ioo 0 1) (hs : Ordered s)
    (ht : TailCount a s) (hp : Premium a s) (hg : Grid a s) :
    FiniteCount a s := by
  intro k hk _ K _ _ he
  have hx := (at_rank ha hs ht hp hg hk).trans_le (ceiling_bounds hk).2.2
  rw [← he] at hx
  exact (lt_count_iff hs).mpr (lt_of_mul_lt_mul_left hx (D_pos ha).le)

end PlanarAnnulus.Improved
end
end

-- AnnulusCover.lean
section



/-! # Interval cover and spectral count

The explicit remaining analytic premise here is a lower bound for one
angular mode from the radial action. All combinatorial counts use signed
angular multiplicity. The checks at a shared point are inclusive.
-/
noncomputable section
namespace PlanarAnnulus.Box
open Real _root_.PlanarAnnulus.Action Set
set_option maxHeartbeats 1100000

def PhaseRows {a : ℝ} (p : Polar a) : Prop :=
  ∀ K : ℝ, 0 < K → ∀ m j : ℕ, sample j ≤ A K (a*K) m → p.row m j < K^2

variable {a K : ℝ} {c u v h z j k : ℕ}

def orderAt : List Row → ℕ → ℕ
  | [], _ => 0
  | r :: _, 0 => r.order
  | _ :: rs, i+1 => orderAt rs i

theorem mass_sum (rs : List Row) :
    mass rs = ∑ j ∈ Finset.range rs.length, (2*orderAt rs j+1) := by
  induction rs with
  | nil => simp [mass]
  | cons r rs ih =>
    rw [mass, ih, List.length_cons, Finset.sum_range_succ']
    simp only [orderAt]
    omega

theorem one_row (p : Polar a) (hf : PhaseRows p) (f : Frame a K c u v h z)
    (r : Row) (ok : Row.check c u v h z j r = true) : p.row r.order j < K^2 := by
  cases r with
  | trial m =>
    change p.row m j < K^2
    match j with
    | 0 => exact f.floor_strict p ok
    | 1 => exact f.first_strict p ok
    | 2 => exact f.second_strict p ok
    | _+3 => simp [Row.check] at ok
  | phase m l b l' b' =>
    simp only [Row.check, Bool.and_eq_true] at ok
    exact hf K f.hK m j (f.phase ok.1 ok.2)

theorem row_list (p : Polar a) (hf : PhaseRows p) (f : Frame a K c u v h z)
    {rs : List Row} (ok : rowsOK c u v h z j rs = true) :
    ∀ i < rs.length, p.row (orderAt rs i) (j+i) < K^2 := by
  induction rs generalizing j with
  | nil => simp
  | cons r rs ih =>
    simp only [rowsOK,Bool.and_eq_true] at ok
    rintro (_|i) hi
    · simpa only [orderAt,Nat.add_zero] using one_row p hf f r ok.1
    · rw [orderAt, show j+i.succ = j+1+i by omega]
      exact ih ok.2 i (Nat.lt_of_succ_lt_succ hi)

theorem leaf_good (p : Polar a) (hf : PhaseRows p) (ha : a ∈ Ioo 0 1)
    (hK : 0 < K) (hc : 0 < c) (hE : ((S:ℝ)*K)^2 = ((S:ℝ)*(a*K))^2+c)
    (hl : (u:ℝ) ≤ S*(a*K)) {t : Leaf} (hr : (S:ℝ)*(a*K) ≤ t.stop)
    (ht : t.check k c u = true) : k < count p.spec (K^2) := by
  simp only [Leaf.check, Bool.and_eq_true, decide_eq_true_eq] at ht
  obtain ⟨⟨⟨⟨⟨_,hh⟩,hz⟩,hw⟩,hn⟩,hrw⟩ := ht
  have f : Frame a K c u t.stop t.high t.width := ⟨ha,hK,hE,hc,hl,hr,hh,hz,hw⟩
  have hs := row_list p hf f hrw
  simp only [zero_add] at hs
  rw [mass_sum] at hn
  exact hn.trans_le (p.count_rows ha (r := orderAt t.rows) (n := t.rows.length) hs)

theorem cover_good (p : Polar a) (hf : PhaseRows p) (ha : a ∈ Ioo 0 1)
    (hK : 0 < K) (h64 : K ≤ 64) (hc : 0 < c)
    (hE : ((S:ℝ)*K)^2 = ((S:ℝ)*(a*K))^2+c)
    (hl : (u:ℝ) ≤ S*(a*K)) {ts : List Leaf} (ht : cover k c u ts = true) :
    k < count p.spec (K^2) := by
  induction ts generalizing u with
  | nil =>
    simp only [cover,decide_eq_true_eq] at ht
    have hw : 4096*(SS:ℝ) < (u:ℝ)^2+c := by exact_mod_cast ht
    have he := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hK.le h64 2) (sq_nonneg (S:ℝ))
    have hu := pow_le_pow_left₀ (Nat.cast_nonneg _) hl 2
    rw [SS_sq] at hw
    exfalso
    linarith only [hw,he,hu,hE]
  | cons t ts ih =>
    simp only [cover,Bool.and_eq_true] at ht
    rcases le_total ((S:ℝ)*(a*K)) (t.stop:ℝ) with h|h
    · exact leaf_good p hf ha hK hc hE hl h ht.1
    · exact ih h ht.2

theorem target_correct {d : ℕ} (ht : targetOK k c d = true) :
    (c:ℝ) = (S:ℝ)^2*Improved.ceiling k := by
  unfold targetOK at ht
  unfold Improved.ceiling
  split_ifs at ht ⊢ with h7 h9
  · have he : 2*(c:ℝ) = 49*SS := by exact_mod_cast (of_decide_eq_true ht : 2*c = 49*SS)
    rw [SS_sq] at he
    linarith
  · have he : (c:ℝ)+4*SS = 4*(k:ℝ)*SS := by
      exact_mod_cast (of_decide_eq_true ht : c+4*SS = 4*k*SS)
    rw [SS_sq] at he
    linarith
  · simp only [Bool.and_eq_true,decide_eq_true_eq] at ht
    obtain ⟨⟨⟨hpos,hlo⟩,hhi⟩,hct⟩ := ht
    have hs : (16*Real.sqrt k)^2 = 256*(k:ℝ) := by
      rw [mul_pow,Real.sq_sqrt (Nat.cast_nonneg k)]
      ring
    have hlo' : ((↑(d-1):ℝ)^2) < 256*(k:ℝ) := by exact_mod_cast hlo
    have hhi' : 256*(k:ℝ) ≤ (d:ℝ)^2 := by exact_mod_cast hhi
    have hd : ⌈16*Real.sqrt k⌉₊ = d := by
      apply (Nat.ceil_eq_iff hpos.ne').mpr
      rw [← hs] at hlo' hhi'
      exact ⟨lt_of_pow_lt_pow_left₀ 2 (by positivity) hlo',le_of_sq_le_sq hhi' (by positivity)⟩
    have hc' : 320*(c:ℝ)+17*(d:ℝ)*SS = 1280*(k:ℝ)*SS := by exact_mod_cast hct
    rw [SS_sq] at hc'
    rw [hd]
    linarith only [hc']

/-- From the finite replay and the row comparison to the uniform result for
the entire continuum of radius ratios in the finite index range. -/
theorem grid_of_data (p : Polar a) (ha : a ∈ Ioo 0 1) (hf : PhaseRows p)
    (data : Filled 2 1031) : Improved.Grid a p.spec := by
  intro k hk hk' K hK h64 hE
  obtain ⟨w,hw⟩ := data k hk (by omega)
  simp only [Item.check, Bool.and_eq_true] at hw
  have he := target_correct hw.1
  have hp : 0 < w.energy := by
    have hpos : (0:ℝ) < w.energy := by
      rw [he]
      exact mul_pos (pow_pos S_pos 2) (Improved.ceiling_bounds hk).1
    exact_mod_cast hpos
  have hE' : ((S:ℝ)*K)^2 = ((S:ℝ)*(a*K))^2+w.energy := by
    rw [he,← hE]
    unfold D
    ring
  have hl : (↑(0:ℕ):ℝ) ≤ S*(a*K) := by
    have hx := ha.1
    simp only [Nat.cast_zero]; positivity
  exact cover_good p hf ha hK h64 hp hE' hl hw.2


end PlanarAnnulus.Box
end
end

-- Inverse.lean
section


/-!
# The inverse of the annular radial action
Existence, uniqueness, monotonicity and continuity on the closed active domain.
-/
noncomputable section
open Set Real Filter Topology
namespace PlanarAnnulus.Action
variable {K μ z t q r : ℝ}

def profile (x : ℝ) := Real.sqrt (1-x^2) - x * Real.arccos x
def xInv (K t q : ℝ) : ℝ :=
  sSup {z ∈ Icc (0:ℝ) K | t ≤ A K (Real.sqrt q) z}

theorem G_profile (hK : 0 < K) (z : ℝ) :
    G K z = K * profile (z/K) / π := by
  have he : Real.sqrt (1-(z/K)^2) = Real.sqrt (K^2-z^2)/K := by
    rw [show 1-(z/K)^2 = (K^2-z^2)/K^2 by field_simp,
      Real.sqrt_div' _ (sq_nonneg K), Real.sqrt_sq hK.le]
  unfold G profile
  rw [he]
  split_ifs with h
  · field_simp
  · have hz : 1 ≤ z/K := (one_le_div hK).mpr (le_of_not_gt h)
    rw [Real.arccos_of_one_le hz, Real.sqrt_eq_zero_of_nonpos (by nlinarith)]
    ring

theorem G_cont_z (hK : 0 ≤ K) : ContinuousOn (G K) (Ici 0) := by
  rcases hK.eq_or_lt with h | h
  · subst K
    exact (continuousOn_const (c:=(0:ℝ))).congr
      (fun z hz => show G 0 z = 0 by simp [G, not_lt.mpr (show 0 ≤ z from hz)])
  · have he : G K = fun z => K * profile (z/K) / π := funext (G_profile h)
    rw [he]
    unfold profile
    fun_prop

theorem prof_deriv (hz : 0 ≤ z) (hz' : z < 1) :
    HasDerivAt profile (-Real.arccos z) z := by
  have hh : 0 < 1-z^2 := by nlinarith
  have hu := Real.sqrt_pos.mpr hh
  have hd := ((hasDerivAt_pow 2 z).const_sub 1).sqrt hh.ne'
  have hc := Real.hasDerivAt_arccos (show z ≠ -1 by linarith) hz'.ne
  convert! hd.sub ((hasDerivAt_id' z).mul hc) using 1
  norm_num
  field_simp; ring


theorem G_deriv_z (hz : 0 ≤ z) (hzK : z < K) :
    HasDerivAt (G K) (-Real.arccos (z/K) / π) z := by
  have hp := hz.trans_lt hzK
  have he : G K = fun t => K * profile (t/K) / π := funext (G_profile hp)
  rw [he]
  have hd := prof_deriv (div_nonneg hz hp.le) ((div_lt_one hp).mpr hzK)
  convert! ((hd.comp z ((hasDerivAt_id' z).div_const K)).const_mul K).div_const π using 1
  field_simp

theorem G_zero {K : ℝ} (hK : 0 ≤ K) : G K 0 = K/π := by
  rw [G_atan hK le_rfl]
  simp [U, Real.sqrt_sq hK]

theorem G_terminal {K z : ℝ} (h : K ≤ z) : G K z = 0 := by simp [G,not_lt.mpr h]

theorem G_strict_z (hK : 0 < K) : StrictAntiOn (G K) (Icc 0 K) := by
  apply strictAntiOn_of_deriv_neg (convex_Icc _ _)
    ((G_cont_z hK.le).mono (fun _ h => h.1))
  rw [interior_Icc]
  intro x hx
  rw [(G_deriv_z hx.1.le hx.2).deriv]
  exact div_neg_of_neg_of_pos (neg_neg_of_pos
    (Real.arccos_pos.mpr ((div_lt_one hK).mpr hx.2))) Real.pi_pos

theorem A_cont_z (hμ : 0 ≤ μ) (hK : μ < K) : ContinuousOn (A K μ) (Icc 0 K) :=
  ((G_cont_z (hμ.trans hK.le)).sub (G_cont_z hμ)).mono (fun _ h => h.1)

theorem A_strict_z (hμ : 0 ≤ μ) (hK : μ < K) : StrictAntiOn (A K μ) (Icc 0 K) := by
  have hp := hμ.trans_lt hK
  have hL : StrictAntiOn (A K μ) (Icc 0 μ) := by
    apply strictAntiOn_of_deriv_neg (convex_Icc _ _)
      ((A_cont_z hμ hK).mono (Icc_subset_Icc le_rfl hK.le))
    rw [interior_Icc]
    intro x hx
    have hm := hx.1.trans hx.2
    have hxK := hx.2.trans hK
    have hD : HasDerivAt (A K μ) (-Real.arccos (x/K)/π - -Real.arccos (x/μ)/π) x :=
      (G_deriv_z hx.1.le hxK).sub (G_deriv_z hx.1.le hx.2)
    have h1 : x/K ∈ Icc (-1:ℝ) 1 :=
      ⟨(by norm_num : (-1:ℝ) ≤ 0).trans (div_nonneg hx.1.le hp.le),
        ((div_lt_one hp).mpr hxK).le⟩
    have h2 : x/μ ∈ Icc (-1:ℝ) 1 :=
      ⟨(by norm_num : (-1:ℝ) ≤ 0).trans (div_nonneg hx.1.le hm.le),
        ((div_lt_one hm).mpr hx.2).le⟩
    have hl := Real.strictAntiOn_arccos h1 h2 (div_lt_div_of_pos_left hx.1 hm hK)
    rw [hD.deriv, ← sub_div]
    exact div_neg_of_neg_of_pos (by linarith) Real.pi_pos
  have hR : StrictAntiOn (A K μ) (Icc μ K) := by
    intro x hx y hy hxy
    rw [A,A,G_terminal hx.1,G_terminal hy.1,sub_zero,sub_zero]
    exact G_strict_z hp ⟨hμ.trans hx.1,hx.2⟩ ⟨hμ.trans hy.1,hy.2⟩ hxy
  have hh := hL.union hR (isGreatest_Icc hμ) (isLeast_Icc hK.le)
  rw [Icc_union_Icc_eq_Icc hμ hK.le] at hh
  exact hh

theorem A_zero (hμ : 0 ≤ μ) (hK : μ ≤ K) : A K μ 0 = (K-μ)/π := by
  rw [A,G_zero (hμ.trans hK),G_zero hμ,sub_div]

theorem A_at_end (hK : μ ≤ K) : A K μ K = 0 := by
  rw [A,G_terminal le_rfl,G_terminal hK,sub_zero]

theorem A_cont_q (K : ℝ) (hz : 0 ≤ z) :
    Continuous (fun q => A K (Real.sqrt q) z) := by
  have h : Continuous (fun q => G (Real.sqrt q) z) :=
    (G_cont hz).comp_continuous Real.continuous_sqrt (fun q => Real.sqrt_nonneg _)
  exact continuous_const.sub h

def Active (K t q : ℝ) : Prop := 0 < t ∧ 0 ≤ q ∧ Real.sqrt q ≤ K - π*t

theorem Active.sqrt_lt (h : Active K t q) : Real.sqrt q < K := by
  linarith [h.2.2,mul_pos Real.pi_pos h.1]

theorem Active.width (h : Active K t q) : t ≤ A K (Real.sqrt q) 0 := by
  rw [A_zero (Real.sqrt_nonneg _) h.sqrt_lt.le,le_div_iff₀ Real.pi_pos]
  linarith [h.2.2]

theorem Active.down (h : Active K t q) (hr : 0 ≤ r) (hrq : r ≤ q) : Active K t r :=
  ⟨h.1,hr,(Real.sqrt_le_sqrt hrq).trans h.2.2⟩

theorem xInv_spec (h : Active K t q) :
    xInv K t q ∈ Icc 0 K ∧ A K (Real.sqrt q) (xInv K t q) = t := by
  have hK := (Real.sqrt_nonneg q).trans h.sqrt_lt.le
  obtain ⟨x,hx,he⟩ := intermediate_value_Icc' hK (A_cont_z (Real.sqrt_nonneg _) h.sqrt_lt)
    (show t ∈ Icc (A K (Real.sqrt q) K) (A K (Real.sqrt q) 0) from
      ⟨by rw [A_at_end h.sqrt_lt.le]; exact h.1.le, h.width⟩)
  have hg : IsGreatest {z ∈ Icc (0:ℝ) K | t ≤ A K (Real.sqrt q) z} x := by
    refine ⟨⟨hx,he.ge⟩,?_⟩
    rintro z ⟨hz,hle⟩
    exact ((A_strict_z (Real.sqrt_nonneg _) h.sqrt_lt).le_iff_ge hx hz).mp (he.le.trans hle)
  have hx' : xInv K t q = x := hg.csSup_eq
  exact hx'.symm ▸ (show x ∈ Icc 0 K ∧ A K (Real.sqrt q) x = t from ⟨hx,he⟩)

theorem xInv_le_iff (h : Active K t q) (hz : z ∈ Icc 0 K) :
    z ≤ xInv K t q ↔ t ≤ A K (Real.sqrt q) z := by
  obtain ⟨hx,he⟩ := xInv_spec h
  rw [← (A_strict_z (Real.sqrt_nonneg _) h.sqrt_lt).le_iff_ge hx hz,he]

theorem xInv_lt_iff (h : Active K t q) (hz : z ∈ Icc 0 K) :
    z < xInv K t q ↔ t < A K (Real.sqrt q) z := by
  obtain ⟨hx,he⟩ := xInv_spec h
  rw [← (A_strict_z (Real.sqrt_nonneg _) h.sqrt_lt).lt_iff_gt hx hz,he]

theorem xInv_gt_iff (h : Active K t q) (hz : z ∈ Icc 0 K) :
    xInv K t q < z ↔ A K (Real.sqrt q) z < t := by
  rw [← not_le, xInv_le_iff h hz,not_le]

theorem xInv_zero (h : Active K t q) (he : Real.sqrt q = K-π*t) : xInv K t q = 0 := by
  have hk := (Real.sqrt_nonneg q).trans h.sqrt_lt.le
  apply le_antisymm _ (xInv_spec h).1.1
  apply le_of_not_gt
  rw [xInv_lt_iff h ⟨le_rfl,hk⟩, A_zero (Real.sqrt_nonneg _) h.sqrt_lt.le,
    lt_div_iff₀ Real.pi_pos]
  linarith

theorem xInv_anti (S : Set ℝ) (ha : ∀ q ∈ S, Active K t q) :
    AntitoneOn (xInv K t) S := by
  intro q hq r hr hqr
  obtain ⟨hz,he⟩ := xInv_spec (ha r hr)
  apply (xInv_le_iff (ha q hq) hz).mpr
  apply he.ge.trans
  exact sub_le_sub le_rfl (G_mono hz.1 (Real.sqrt_nonneg _) (Real.sqrt_le_sqrt hqr))

theorem xInv_cont (S : Set ℝ) (ha : ∀ q ∈ S, Active K t q) :
    ContinuousOn (xInv K t) S := by
  intro q hq
  apply tendsto_order.mpr
  obtain ⟨hx,_⟩ := xInv_spec (ha q hq)
  constructor
  · intro z hz
    rcases lt_or_ge z 0 with hneg | hpos
    · filter_upwards [self_mem_nhdsWithin] with r hr
      exact hneg.trans_le (xInv_spec (ha r hr)).1.1
    have hz' : z ∈ Icc 0 K := ⟨hpos,hz.le.trans hx.2⟩
    have hh := (xInv_lt_iff (ha q hq) hz').mp hz
    have hc := (A_cont_q K hpos).continuousWithinAt (x:=q) (s:=S)
    filter_upwards [self_mem_nhdsWithin, hc.eventually (lt_mem_nhds hh)] with r hr ht
    exact (xInv_lt_iff (ha r hr) hz').mpr ht
  · intro z hz
    rcases lt_or_ge K z with hlt | hle
    · filter_upwards [self_mem_nhdsWithin] with r hr
      exact ((xInv_spec (ha r hr)).1.2).trans_lt hlt
    have hz' : z ∈ Icc 0 K := ⟨hx.1.trans hz.le,hle⟩
    have hh := (xInv_gt_iff (ha q hq) hz').mp hz
    have hc := (A_cont_q K hz'.1).continuousWithinAt (x:=q) (s:=S)
    filter_upwards [self_mem_nhdsWithin, hc.eventually (gt_mem_nhds hh)] with r hr ht
    exact (xInv_gt_iff (ha r hr) hz').mpr ht

end PlanarAnnulus.Action

end
end

-- Trapezoids.lean
section


/-!
# Sampling on the shifted integer grid
A local supporting-line argument retains the sharp 1/8 factor without
differentiating a slope across the endpoint of its support.
-/
noncomputable section
open Set Real
namespace PlanarAnnulus.Sampling
open _root_.PlanarAnnulus.Action

def trap (F : ℝ → ℝ) (x : ℝ) :=
  (F x + F (x+1))/2 - ∫ t in x..x+1, F t

def err (F : ℝ → ℝ) (n : ℕ) :=
  (∑ j ∈ Finset.range n, F (sample j)) + F (sample n)/2 - ∫ t in (0:ℝ)..sample n, F t

def Supports (F : ℝ → ℝ) (p a b x : ℝ) :=
  ∀ y ∈ Icc a b, F x + p*(y-x) ≤ F y

variable {H F R : ℝ → ℝ} {a b c M p q x y u v : ℝ} {i n : ℕ}

theorem affine_integral (u v p a b : ℝ) :
    (∫ t in a..b, u+p*(t-v)) = (b-a)*u+p*((b^2-a^2)/2-(b-a)*v) := by
  rw [intervalIntegral.integral_add (intervalIntegrable_const)
    ((show Continuous (fun t : ℝ => p*(t-v)) by fun_prop).intervalIntegrable a b)]
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_sub (continuous_id'.intervalIntegrable _ _) intervalIntegrable_const,
    integral_id, intervalIntegral.integral_const, intervalIntegral.integral_const,
    smul_eq_mul,smul_eq_mul]

theorem chord_integral (F : ℝ → ℝ) (a : ℝ) :
    (∫ t in a..a+1, F a+(F (a+1)-F a)*(t-a)) = (F a + F (a+1))/2 := by
  rw [affine_integral]
  ring

theorem trap_concave (hc : ContinuousOn F (Icc a (a+1))) (hh : ConcaveOn ℝ (Icc a (a+1)) F) :
    trap F a ≤ 0 := by
  have h1 : a ≤ a+1 := by linarith
  unfold trap
  rw [sub_nonpos, ← chord_integral]
  have hcont : Continuous (fun t : ℝ => F a+(F (a+1)-F a)*(t-a)) := by fun_prop
  apply intervalIntegral.integral_mono_on h1 (hcont.intervalIntegrable _ _)
    (hc.intervalIntegrable_of_Icc h1)
  intro t ht
  have h := hh.2 ⟨le_rfl,h1⟩ ⟨h1,le_rfl⟩
    (sub_nonneg.mpr ht.2) (sub_nonneg.mpr ht.1) (by ring)
  simp only [smul_eq_mul] at h
  rw [show (a+1-t)*a+(t-a)*(a+1) = t by ring] at h
  linarith only [h]

theorem trap_neg (F : ℝ → ℝ) (a : ℝ) : trap (-F) a = -trap F a := by
  unfold trap
  simp only [Pi.neg_apply, intervalIntegral.integral_neg]
  ring

theorem trap_convex (hc : ContinuousOn F (Icc a (a+1))) (hh : ConvexOn ℝ (Icc a (a+1)) F) :
    0 ≤ trap F a := by
  have h := trap_concave hc.neg hh.neg
  rw [trap_neg] at h
  linarith

theorem support_convex (hc : ConvexOn ℝ (Icc a b) H) (hd : AntitoneOn H (Icc a b))
    (hm : 0 ≤ M) (hl : ∀ x ∈ Icc a b, ∀ y ∈ Icc a b,
      x < y → -M*(y-x) ≤ H y-H x) :
    ∃ V : ℝ → ℝ, ∀ x ∈ Icc a b, -M ≤ V x ∧ V x ≤ 0 ∧ Supports H (V x) a b x := by
  let S := fun x => insert (-M)
    {z : ℝ | ∃ t ∈ Icc a b, t < x ∧ z = (H x-H t)/(x-t)}
  refine ⟨fun x => sSup (S x), ?_⟩
  intro x hx
  have hn : -M ∈ S x := Or.inl rfl
  have hu : ∀ z ∈ S x, z ≤ 0 := by
    rintro z (rfl|⟨t,ht,htx,rfl⟩)
    · exact neg_nonpos.mpr hm
    · exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (hd ht hx htx.le))
        (sub_nonneg.mpr htx.le)
  have hb : BddAbove (S x) := ⟨0,hu⟩
  refine ⟨le_csSup hb hn, csSup_le ⟨_,hn⟩ hu, ?_⟩
  intro y hy
  rcases lt_trichotomy y x with h | h | h
  · have hz : (H x-H y)/(x-y) ∈ S x := Or.inr ⟨y,hy,h,rfl⟩
    have hh := (div_le_iff₀ (sub_pos.mpr h)).mp (le_csSup hb hz)
    linarith only [hh]
  · subst y; simp
  · have hh : sSup (S x) ≤ (H y-H x)/(y-x) := by
      apply csSup_le ⟨_,hn⟩
      rintro z (rfl|⟨t,ht,htx,rfl⟩)
      · exact (le_div_iff₀ (sub_pos.mpr h)).mpr (hl _ hx _ hy h)
      · exact hc.slope_mono_adjacent ht hy htx h
    linarith only [(le_div_iff₀ (sub_pos.mpr h)).mp hh]

theorem trap_support (hF : ContinuousOn F (Icc x (x+1)))
    (hl : Supports F p a b x) (hr : Supports F q a b (x+1))
    (ha : a ≤ x) (hb : x+1 ≤ b) : trap F x ≤ (q-p)/8 := by
  have hlc : Continuous (fun t => F x + p*(t-x)) := by fun_prop
  have hrc : Continuous (fun t => F (x+1) + q*(t-(x+1))) := by fun_prop
  have hm1 : x ≤ x+1/2 := by linarith
  have hm2 : x+1/2 ≤ x+1 := by linarith
  have hi1 := (hF.mono (Icc_subset_Icc le_rfl hm2)).intervalIntegrable_of_Icc hm1
    (μ:=MeasureTheory.volume)
  have hi2 := (hF.mono (Icc_subset_Icc hm1 le_rfl)).intervalIntegrable_of_Icc hm2
    (μ:=MeasureTheory.volume)
  have h1 := intervalIntegral.integral_mono_on hm1 (hlc.intervalIntegrable _ _) hi1
    (fun t ht => hl t ⟨ha.trans ht.1,ht.2.trans (hm2.trans hb)⟩)
  have h2 := intervalIntegral.integral_mono_on hm2 (hrc.intervalIntegrable _ _) hi2
    (fun t ht => hr t ⟨(ha.trans hm1).trans ht.1,ht.2.trans hb⟩)
  rw [affine_integral] at h1 h2
  unfold trap
  rw [← intervalIntegral.integral_add_adjacent_intervals hi1 hi2]
  linarith only [h1,h2]

theorem sample_add (n : ℕ) : sample (n+1) = sample n + 1 := by
  unfold sample; push_cast; ring

theorem sample_nonneg (n : ℕ) : 0 ≤ sample n := by unfold sample; positivity

theorem sample_le (h : i ≤ n) : sample i ≤ sample n := by
  unfold sample; gcongr

theorem err_zero (F : ℝ → ℝ) :
    err F 0 = F (1/4)/2 - ∫ t in (0:ℝ)..1/4, F t := by simp [err,sample]

theorem err_step (hF : ContinuousOn F (Icc 0 (sample (n+1)))) :
    err F (n+1) = err F n + trap F (sample n) := by
  have hs := sample_nonneg n
  have hl := sample_le (Nat.le_succ n)
  have hi₁ := (hF.mono (Icc_subset_Icc le_rfl hl)).intervalIntegrable_of_Icc hs
    (μ:=MeasureTheory.volume)
  have hi₂ := (hF.mono (Icc_subset_Icc hs le_rfl)).intervalIntegrable_of_Icc hl
    (μ:=MeasureTheory.volume)
  unfold err trap
  rw [Finset.sum_range_succ, ← intervalIntegral.integral_add_adjacent_intervals hi₁ hi₂,
    sample_add]
  ring

theorem err_sub (hF : ContinuousOn F (Icc 0 (sample n))) (hH : ContinuousOn H (Icc 0 (sample n))) :
    err (F-H) n = err F n - err H n := by
  simp only [err,Pi.sub_apply,Finset.sum_sub_distrib]
  rw [intervalIntegral.integral_sub (hF.intervalIntegrable_of_Icc (sample_nonneg _))
    (hH.intervalIntegrable_of_Icc (sample_nonneg _))]
  ring

theorem err_add (hF : ContinuousOn F (Icc 0 (sample n))) (hH : ContinuousOn H (Icc 0 (sample n))) :
    err (F+H) n = err F n + err H n := by
  simp only [err,Pi.add_apply,Finset.sum_add_distrib]
  rw [intervalIntegral.integral_add (hF.intervalIntegrable_of_Icc (sample_nonneg _))
    (hH.intervalIntegrable_of_Icc (sample_nonneg _))]
  ring

theorem sum_traps (hF : ContinuousOn F (Icc 0 (sample n))) :
    err F n = err F 0 + ∑ j ∈ Finset.range n, trap F (sample j) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [err_step hF, ih (hF.mono (Icc_subset_Icc le_rfl (sample_le (Nat.le_succ n)))),
      Finset.sum_range_succ, add_assoc]

theorem err_lower (hF : ContinuousOn F (Icc 0 (sample n)))
    (hc : ConvexOn ℝ (Icc (sample 0) (sample n)) F) :
    err F 0 ≤ err F n := by
  rw [sum_traps hF]
  apply le_add_of_nonneg_right
  apply Finset.sum_nonneg
  intro j hj
  have h := sample_le (Nat.succ_le_of_lt (Finset.mem_range.mp hj))
  rw [sample_add] at h
  exact trap_convex (hF.mono (Icc_subset_Icc (sample_nonneg j) h))
    (hc.subset (Icc_subset_Icc (sample_le (Nat.zero_le _)) h) (convex_Icc _ _))

theorem err_upper (hF : ContinuousOn F (Icc 0 (sample n)))
    (hc : ConcaveOn ℝ (Icc (sample 0) (sample n)) F) :
    err F n ≤ err F 0 := by
  rw [sum_traps hF]
  apply add_le_of_nonpos_right
  apply Finset.sum_nonpos
  intro j hj
  have h := sample_le (Nat.succ_le_of_lt (Finset.mem_range.mp hj))
  rw [sample_add] at h
  exact trap_concave (hF.mono (Icc_subset_Icc (sample_nonneg j) h))
    (hc.subset (Icc_subset_Icc (sample_le (Nat.zero_le _)) h) (convex_Icc _ _))

theorem err_slope (hH : ContinuousOn H (Icc 0 (sample n))) (V : ℝ → ℝ)
    (hv : ∀ j ≤ n, Supports H (V (sample j)) (sample 0) (sample n) (sample j)) :
    err H n ≤ err H 0 + (V (sample n)-V (sample 0))/8 := by
  rw [sum_traps hH]
  apply add_le_add_right
  have hs : (∑ j ∈ Finset.range n, (V (sample (j+1))-V (sample j))/8) =
      (V (sample n)-V (sample 0))/8 := by
    rw [← Finset.sum_div,Finset.sum_range_sub (fun j => V (sample j))]
  rw [← hs]
  apply Finset.sum_le_sum
  intro j hj
  have hle := Nat.succ_le_of_lt (Finset.mem_range.mp hj)
  have h := sample_le hle
  have hr := hv (j+1) hle
  rw [sample_add] at h hr ⊢
  exact trap_support (hH.mono (Icc_subset_Icc (sample_nonneg j) h)) (hv _ (by omega)) hr
    (sample_le (Nat.zero_le _)) h

theorem err_initial (hF : ContinuousOn F (Icc 0 (sample n)))
    (hd : AntitoneOn F (Icc 0 (sample n))) : err F 0 ≤ F 0/4 := by
  have hs : (1/4:ℝ) ≤ sample n := by unfold sample; exact le_add_of_nonneg_left (Nat.cast_nonneg n)
  have hp : (0:ℝ) ≤ 1/4 := by norm_num
  have hi := (hF.mono (Icc_subset_Icc le_rfl hs)).intervalIntegrable_of_Icc hp
    (μ:=MeasureTheory.volume)
  have hl := intervalIntegral.integral_mono_on hp
    (intervalIntegrable_const (c:=F (1/4))) hi
    (fun x hx => hd ⟨hx.1,hx.2.trans hs⟩ ⟨hp,hs⟩ hx.2)
  rw [intervalIntegral.integral_const,smul_eq_mul] at hl
  have hu := hd ⟨le_rfl,hp.trans hs⟩ ⟨hp,hs⟩ hp
  rw [err_zero]
  linarith

theorem split_bound (hF : ContinuousOn F (Icc 0 (sample n)))
    (hH : ContinuousOn H (Icc 0 (sample n)))
    (hd : AntitoneOn F (Icc 0 (sample n))) (hm : 0 ≤ M)
    (hv : ConvexOn ℝ (Icc (sample 0) (sample n)) H)
    (hh : AntitoneOn H (Icc (sample 0) (sample n)))
    (hl : ∀ x ∈ Icc (sample 0) (sample n), ∀ y ∈ Icc (sample 0) (sample n),
      x < y → -M*(y-x) ≤ H y-H x)
    (hc : ConcaveOn ℝ (Icc (sample 0) (sample n)) (F-H)) :
    err F n ≤ F 0/4 + M/8 := by
  obtain ⟨V,hV⟩ := support_convex hv hh hm hl
  have h0 := sample_le (Nat.zero_le n)
  have hm₁ := (hV _ ⟨le_rfl,h0⟩).1
  have hm₂ := (hV _ ⟨h0,le_rfl⟩).2.1
  have hs := err_slope hH V (fun j hj => (hV _ ⟨sample_le (Nat.zero_le _),sample_le hj⟩).2.2)
  have hr := err_upper (hF.sub hH) hc
  rw [err_sub hF hH, err_sub (hF.mono (Icc_subset_Icc le_rfl h0))
    (hH.mono (Icc_subset_Icc le_rfl h0))] at hr
  linarith only [err_initial hF hd, hr,hs,hm₁,hm₂]

end PlanarAnnulus.Sampling

end
end

-- Area.lean
section



/-!
# Area under the inverse radial action
At each end of the active interval the inverse is extended by its endpoint value.
The two pieces of the angular primitive have matching values at the turning point.
-/
noncomputable section
open Set Real Filter Topology
namespace PlanarAnnulus.Action
open Sampling

def width (K μ : ℝ) := (K-μ)/π
def X (K μ t : ℝ) := xInv K (max 0 (min t (width K μ))) (μ^2)

variable {K μ t z r a b : ℝ}

theorem width_pos (h : μ < K) : 0 < width K μ := div_pos (sub_pos.mpr h) Real.pi_pos

theorem A_range (hμ : 0 ≤ μ) (hK : μ < K) (hz : z ∈ Icc 0 K) :
    A K μ z ∈ Icc 0 (width K μ) := by
  have hp := hμ.trans hK.le
  have hh := (A_strict_z hμ hK).antitoneOn
  exact ⟨(A_at_end hK.le).symm.le.trans (hh hz ⟨hp,le_rfl⟩ hz.2),
    (hh ⟨le_rfl,hp⟩ hz hz.1).trans (A_zero hμ hK.le).le⟩

theorem X_apply (_hμ : 0 ≤ μ) (_hK : μ < K) (ht : t ∈ Icc 0 (width K μ)) :
    X K μ t = xInv K t (μ^2) := by rw [X, min_eq_left ht.2, max_eq_right ht.1]

theorem X_all (hμ : 0 ≤ μ) (hK : μ < K) (t : ℝ) :
    X K μ t ∈ Icc 0 K ∧ A K μ (X K μ t) = max 0 (min t (width K μ)) := by
  let s := max 0 (min t (width K μ))
  have hs : 0 ≤ s := le_max_left _ _
  have hw : s ≤ width K μ := max_le (width_pos hK).le (min_le_right _ _)
  have hp := hμ.trans hK.le
  rcases hs.eq_or_lt with h | h
  · have hg : IsGreatest {z ∈ Icc (0:ℝ) K | s ≤ A K (Real.sqrt (μ^2)) z} K :=
      ⟨⟨⟨hp,le_rfl⟩, by rw [Real.sqrt_sq hμ, A_at_end hK.le, ← h]⟩,fun z hz => hz.1.2⟩
    have hx : X K μ t = K := hg.csSup_eq
    rw [hx,A_at_end hK.le]
    exact ⟨⟨hp,le_rfl⟩,h⟩
  · have ha : Active K s (μ^2) := by
      refine ⟨h,sq_nonneg _,?_⟩
      rw [Real.sqrt_sq hμ]
      linarith [(le_div_iff₀ Real.pi_pos).mp hw]
    have he := xInv_spec ha
    rw [Real.sqrt_sq hμ] at he
    exact he

theorem X_mem (hμ : 0 ≤ μ) (hK : μ < K) (t : ℝ) : X K μ t ∈ Icc 0 K :=
  (X_all hμ hK t).1

theorem A_X (hμ : 0 ≤ μ) (hK : μ < K) (ht : t ∈ Icc 0 (width K μ)) :
    A K μ (X K μ t) = t := by
  rw [(X_all hμ hK t).2,min_eq_left ht.2,max_eq_right ht.1]

theorem X_A (hμ : 0 ≤ μ) (hK : μ < K) (hz : z ∈ Icc 0 K) :
    X K μ (A K μ z) = z :=
  (A_strict_z hμ hK).injOn (X_mem hμ hK _) hz (A_X hμ hK (A_range hμ hK hz))

theorem X_first (hμ : 0 ≤ μ) (hK : μ < K) : X K μ 0 = K := by
  simpa only [A_at_end hK.le] using X_A hμ hK (show K ∈ Icc 0 K from ⟨hμ.trans hK.le, le_rfl⟩)

theorem X_end (hμ : 0 ≤ μ) (hK : μ < K) (ht : width K μ ≤ t) : X K μ t = 0 := by
  apply (A_strict_z hμ hK).injOn (X_mem hμ hK _) ⟨le_rfl,hμ.trans hK.le⟩
  rw [(X_all hμ hK _).2,min_eq_right ht,max_eq_right (width_pos hK).le,A_zero hμ hK.le]
  rfl

theorem X_lower (hμ : 0 ≤ μ) (hK : μ < K) (ht : t ∈ Icc 0 (width K μ)) (hz : z ∈ Icc 0 K) :
    z ≤ X K μ t ↔ t ≤ A K μ z := by
  rw [← (A_strict_z hμ hK).le_iff_ge (X_mem hμ hK _) hz, A_X hμ hK ht]

theorem X_anti (hμ : 0 ≤ μ) (hK : μ < K) : Antitone (X K μ) := by
  intro t r h
  rw [← (A_strict_z hμ hK).le_iff_ge (X_mem hμ hK _) (X_mem hμ hK _),
    (X_all hμ hK t).2,(X_all hμ hK r).2]
  gcongr

theorem X_cont (hμ : 0 ≤ μ) (hK : μ < K) : Continuous (X K μ) := by
  apply continuous_iff_continuousAt.mpr
  intro t
  have hcont : Continuous (fun r => A K μ (X K μ r)) := by
    simp_rw [(X_all hμ hK _).2]
    fun_prop
  apply tendsto_order.mpr
  constructor
  · intro z hz
    rcases lt_or_ge z 0 with h | h
    · exact Eventually.of_forall (fun r => h.trans_le (X_mem hμ hK r).1)
    have hZ : z ∈ Icc 0 K := ⟨h,hz.le.trans (X_mem hμ hK _).2⟩
    have hx := A_strict_z hμ hK hZ (X_mem hμ hK _) hz
    filter_upwards [hcont.continuousAt.eventually (gt_mem_nhds hx)] with r hr
    exact ((A_strict_z hμ hK).lt_iff_gt (X_mem hμ hK _) hZ).mp hr
  · intro z hz
    rcases lt_or_ge K z with h | h
    · exact Eventually.of_forall (fun r => (X_mem hμ hK r).2.trans_lt h)
    have hZ : z ∈ Icc 0 K := ⟨(X_mem hμ hK _).1.trans hz.le,h⟩
    have hx := A_strict_z hμ hK (X_mem hμ hK _) hZ hz
    filter_upwards [hcont.continuousAt.eventually (lt_mem_nhds hx)] with r hr
    exact ((A_strict_z hμ hK).lt_iff_gt hZ (X_mem hμ hK _)).mp hr

def areaPrim (K z : ℝ) :=
  if K = 0 then 0 else ((2*z^2-K^2)*Real.arccos (z/K)-z*Real.sqrt (K^2-z^2))/(4*π)

theorem areaPrim_cont (K : ℝ) : Continuous (areaPrim K) := by
  unfold areaPrim
  by_cases h : K = 0 <;> simp only [h,ite_true,ite_false] <;> fun_prop

theorem areaPrim_zero (K : ℝ) : areaPrim K 0 = -K^2/8 := by
  have hp := Real.pi_pos
  by_cases h : K = 0
  · simp [h,areaPrim]
  · rw [areaPrim,ite_eq_right h,zero_div,Real.arccos_zero]
    field_simp; ring


theorem areaPrim_terminal (hK : 0 ≤ K) (hz : K ≤ z) : areaPrim K z = 0 := by
  unfold areaPrim
  rcases hK.eq_or_lt with h | h
  · simp [← h]
  · rw [ite_eq_right h.ne',Real.sqrt_eq_zero_of_nonpos (by nlinarith),Real.arccos_of_one_le ((one_le_div h).mpr hz)]
    ring

theorem areaPrim_deriv (hz : 0 < z) (hK : z < K) :
    HasDerivAt (areaPrim K) (z*Real.arccos (z/K)/π) z := by
  have hk := hz.trans hK
  have hQ : 0 < K^2-z^2 := by nlinarith
  have hR := Real.sqrt_pos.mpr hQ
  have h1 := (div_lt_one hk).mpr hK
  have h0 : 0 < z/K := by positivity
  have he : Real.sqrt (1-(z/K)^2) = Real.sqrt (K^2-z^2)/K := by
    rw [show 1-(z/K)^2 = (K^2-z^2)/K^2 by field_simp,
      Real.sqrt_div' _ (sq_nonneg K), Real.sqrt_sq hk.le]
  have hd := (Real.hasDerivAt_arccos (show z/K ≠ -1 by linarith) h1.ne).comp z
    ((hasDerivAt_id' z).div_const K)
  have hs := ((hasDerivAt_pow 2 z).const_sub (K^2)).sqrt hQ.ne'
  have hc := (((hasDerivAt_pow 2 z).const_mul 2).sub_const (K^2)).mul hd
  unfold areaPrim
  simp only [ite_eq_right hk.ne']
  convert! (hc.sub ((hasDerivAt_id' z).mul hs)).div_const (4*π) using 1
  norm_num [Function.comp_apply,Pi.mul_apply]
  rw [he]
  have hp := Real.pi_pos
  field_simp
  try rw [Real.sq_sqrt hQ.le]
  ring

def areaSum (K μ z : ℝ) :=
  (∫ t in (0:ℝ)..A K μ z, X K μ t) + areaPrim K z - areaPrim μ z

theorem areaSum_cont (hμ : 0 ≤ μ) (hK : μ < K) : ContinuousOn (areaSum K μ) (Icc 0 K) := by
  have hi := (intervalIntegral.differentiable_integral_of_continuous (a:=0)
    (X_cont hμ hK)).continuous
  exact ((hi.comp_continuousOn (A_cont_z hμ hK)).add (areaPrim_cont _).continuousOn).sub
    (areaPrim_cont _).continuousOn

theorem areaSum_deriv (hμ : 0 ≤ μ) (hK : μ < K) (hz : z ∈ Ioo 0 K) (hne : z ≠ μ) :
    HasDerivAt (areaSum K μ) 0 z := by
  have hc := X_cont hμ hK
  have hi := intervalIntegral.integral_hasDerivAt_right (a:=0) (b:=A K μ z)
    (hc.intervalIntegrable _ _) hc.aestronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt
  rw [X_A hμ hK ⟨hz.1.le,hz.2.le⟩] at hi
  have hd := G_deriv_z hz.1.le hz.2
  have hp := areaPrim_deriv hz.1 hz.2
  rcases lt_or_gt_of_ne hne with h | h
  · have hm := G_deriv_z hz.1.le h
    have hs := areaPrim_deriv hz.1 h
    have ha : HasDerivAt (A K μ) (-Real.arccos (z/K)/π - -Real.arccos (z/μ)/π) z := hd.sub hm
    convert! ((hi.comp z ha).add hp).sub hs using 1
    ring
  · have hm : HasDerivAt (G μ) 0 z := by
      apply (hasDerivAt_const z (0:ℝ)).congr_of_eventuallyEq
      filter_upwards [Ioi_mem_nhds h] with y hy
      exact G_terminal (le_of_lt hy)
    have hs : HasDerivAt (areaPrim μ) 0 z := by
      apply (hasDerivAt_const z (0:ℝ)).congr_of_eventuallyEq
      filter_upwards [Ioi_mem_nhds h] with y hy
      exact areaPrim_terminal hμ (le_of_lt hy)
    have ha : HasDerivAt (A K μ) (-Real.arccos (z/K)/π - 0) z := hd.sub hm
    convert! ((hi.comp z ha).add hp).sub hs using 1
    ring

theorem area_eq (hμ : 0 ≤ μ) (hK : μ < K) :
    (∫ t in (0:ℝ)..width K μ, X K μ t) = (K^2-μ^2)/8 := by
  have hc := areaSum_cont hμ hK
  have hl := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le
    (f':=fun _ => (0:ℝ)) hμ (hc.mono (Icc_subset_Icc le_rfl hK.le))
    (fun z hz => areaSum_deriv hμ hK ⟨hz.1,hz.2.trans hK⟩ hz.2.ne) intervalIntegrable_const
  have hr := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le
    (f':=fun _ => (0:ℝ)) hK.le (hc.mono (Icc_subset_Icc hμ le_rfl))
    (fun z hz => areaSum_deriv hμ hK ⟨hμ.trans_lt hz.1,hz.2⟩ hz.1.ne') intervalIntegrable_const
  have he : areaSum K μ 0 = areaSum K μ K := by
    simp only [intervalIntegral.integral_zero] at hl hr
    linarith
  unfold areaSum at he
  rw [A_zero hμ hK.le, A_at_end hK.le, areaPrim_zero, areaPrim_zero,
    areaPrim_terminal (hμ.trans hK.le) le_rfl, areaPrim_terminal hμ hK.le,
    intervalIntegral.integral_same] at he
  unfold width
  linarith

theorem area_extend {F : ℝ → ℝ} (hc : Continuous F) (_ha : 0 ≤ a) (hab : a ≤ b)
    (hz : ∀ t, a ≤ t → F t = 0) :
    (∫ t in (0:ℝ)..b, F t) = ∫ t in (0:ℝ)..a, F t := by
  rw [← intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable 0 a)
    (hc.intervalIntegrable a b)]
  have he : (∫ t in a..b, F t) = ∫ _ in a..b, (0:ℝ) := by
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le hab]
    exact fun t ht => hz t ht.1
  rw [he,intervalIntegral.integral_zero,add_zero]

theorem area_err {n : ℕ} (hμ : 0 ≤ μ) (hK : μ < K) (hw : width K μ ≤ sample n) :
    err (X K μ) n = (∑ j ∈ Finset.range n, X K μ (sample j)) - (K^2-μ^2)/8 := by
  rw [err,X_end hμ hK hw,area_extend (X_cont hμ hK) (width_pos hK).le hw
    (fun _ h => X_end hμ hK h),area_eq hμ hK]
  ring

theorem err_stable {F : ℝ → ℝ} {n N : ℕ} (hc : Continuous F) (hn : n ≤ N)
    (hz : ∀ t, sample n ≤ t → F t = 0) : err F N = err F n := by
  induction N, hn using Nat.le_induction with
  | base => rfl
  | succ N hn ih =>
    have hl := sample_le hn
    have hu : sample n ≤ sample N+1 := by linarith
    rw [err_step hc.continuousOn, ih, trap, hz _ hl, hz _ hu]
    have he : (∫ t in sample N..sample N+1, F t) = ∫ _ in sample N..sample N+1, (0:ℝ) := by
      apply intervalIntegral.integral_congr
      rw [uIcc_of_le (by linarith)]
      exact fun t ht => hz t (hl.trans ht.1)
    rw [he, intervalIntegral.integral_zero]
    ring

end PlanarAnnulus.Action
end
end

-- DiskArea.lean
section


/-!
# A disk quadrature lower bound
The first cell is bounded by the secant of the convex inverse.
All later full cells have nonnegative trapezoid error.
-/
noncomputable section
open Set Real
namespace PlanarAnnulus.Action
open Sampling

variable {K μ t z : ℝ} {n : ℕ}

theorem A_disk (K : ℝ) (hz : 0 ≤ z) : A K 0 z = G K z := by
  rw [A, G_terminal hz,sub_zero]

theorem G_convex (hk : 0 < K) : ConvexOn ℝ (Icc 0 K) (G K) := by
  apply MonotoneOn.convexOn_of_deriv (convex_Icc _ _)
    ((G_cont_z hk.le).mono (fun _ h => h.1))
  · rw [interior_Icc]
    exact fun z hz => (G_deriv_z hz.1.le hz.2).differentiableAt.differentiableWithinAt
  · rw [interior_Icc]
    intro x hx y hy hxy
    rw [(G_deriv_z hx.1.le hx.2).deriv,(G_deriv_z hy.1.le hy.2).deriv]
    exact div_le_div_of_nonneg_right
      (neg_le_neg (Real.arccos_le_arccos (div_le_div_of_nonneg_right hxy hk.le))) Real.pi_pos.le

theorem A_X_le (hμ : 0 ≤ μ) (hK : μ < K) (ht : 0 ≤ t) : A K μ (X K μ t) ≤ t := by
  rw [(X_all hμ hK _).2]
  exact max_le ht (min_le_left _ _)

theorem X_upper (hμ : 0 ≤ μ) (hK : μ < K) (hz : z ∈ Icc 0 K)
    (hle : A K μ z ≤ t) : X K μ t ≤ z := by
  rw [← (A_strict_z hμ hK).le_iff_ge hz (X_mem hμ hK t), (X_all hμ hK t).2]
  exact le_max_of_le_right (le_min hle (A_range hμ hK hz).2)

theorem X_disk_convex (hk : 0 < K) : ConvexOn ℝ (Ici 0) (X K 0) := by
  refine ⟨convex_Ici _,?_⟩
  intro t ht r hr a b ha hb hab
  have xt := X_mem le_rfl hk t
  have xr := X_mem le_rfl hk r
  have hz := (convex_Icc (𝕜:=ℝ) 0 K) xt xr ha hb hab
  apply X_upper le_rfl hk hz
  rw [A_disk K hz.1]
  apply ((G_convex hk).2 xt xr ha hb hab).trans
  rw [← A_disk K xt.1,← A_disk K xr.1]
  simp only [smul_eq_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left (A_X_le le_rfl hk ht) ha)
    (mul_le_mul_of_nonneg_left (A_X_le le_rfl hk hr) hb)

theorem X_disk_upper (hμ : 0 ≤ μ) (hK : μ < K) (ht : 0 ≤ t) : X K μ t ≤ X K 0 t := by
  have hk := hμ.trans_lt hK
  have hz := X_mem le_rfl hk t
  apply X_upper hμ hK hz
  rw [A]
  exact (sub_le_self _ (G_nonneg hμ hz.1)).trans
    ((A_disk K hz.1).symm.le.trans (A_X_le le_rfl hk ht))

theorem X_disk_eq (hμ : 0 ≤ μ) (hK : μ < K) (ht : 0 ≤ t) (hc : t ≤ G K μ) :
    X K μ t = X K 0 t := by
  have hk := hμ.trans_lt hK
  have hz : μ ∈ Icc 0 K := ⟨hμ,hK.le⟩
  have he : A K μ μ = G K μ := by rw [A,G_terminal le_rfl,sub_zero]
  have hua : t ∈ Icc 0 (width K μ) :=
    ⟨ht,hc.trans (he.symm.le.trans (A_range hμ hK hz).2)⟩
  have hud : t ∈ Icc 0 (width K 0) :=
    ⟨ht,hc.trans ((A_disk K hμ).symm.le.trans (A_range le_rfl hk hz).2)⟩
  have hle := (X_lower hμ hK hua hz).mpr (hc.trans he.symm.le)
  apply (A_strict_z le_rfl hk).injOn (X_mem hμ hK _) (X_mem le_rfl hk _)
  rw [A_X le_rfl hk hud, A_disk K (hμ.trans hle)]
  have hh := A_X hμ hK hua
  rw [A,G_terminal hle,sub_zero] at hh
  exact hh

theorem profile_disk : π/256 < profile 0.9446 := by
  have hs : 0.32822 ≤ Real.sqrt (1-0.9446^2) := by
    nlinarith [Real.sq_sqrt (show 0 ≤ (1-0.9446^2:ℝ) by norm_num),
      Real.sqrt_nonneg (1-0.9446^2)]
  have hsin := Real.sin_ge_sub_cube (show (0:ℝ) ≤ 0.16722 by norm_num)
  have hc : Real.cos 0.33444 ≤ 0.9446 := by
    rw [show (0.33444:ℝ) = 2*0.16722 by norm_num,Real.cos_two_mul]
    nlinarith only [hsin, Real.sin_sq_add_cos_sq 0.16722]
  have ha := Real.arccos_le_arccos hc
  rw [Real.arccos_cos (by norm_num) (by linarith [Real.pi_gt_d2])] at ha
  unfold profile
  linarith [Real.pi_lt_d4]

theorem disk_first (hK : 64 ≤ K) : 0.9446*K ≤ X K 0 (1/4) := by
  have hk : 0 < K := by linarith
  have h0 : 0 ≤ 0.9446*K := by positivity
  have hp := Real.pi_pos
  have ht : 1/4 ≤ width K 0 := (le_div_iff₀ hp).mpr (by linarith [Real.pi_lt_d4])
  rw [X_lower le_rfl hk ⟨by norm_num, ht⟩ ⟨h0,by linarith⟩, A_disk K h0,
    G_profile hk, mul_div_cancel_right₀ _ hk.ne', le_div_iff₀ hp]
  nlinarith only [hK,profile_disk,hp,mul_le_mul_of_nonneg_right hK hp.le]

theorem disk_err (hK : 64 ≤ K) (n : ℕ) :
    0.229*K ≤ err (X K 0) n := by
  have hk : 0 < K := by linarith
  have hc := X_cont le_rfl hk
  have hv := X_disk_convex hk
  refine le_trans ?_ (err_lower hc.continuousOn
    (hv.subset (fun _ h => (sample_nonneg _).trans h.1) (convex_Icc _ _)))
  rw [err_zero]
  let p := 4 * (X K 0 (1/4)-K)
  have hh : Continuous (fun t => K + p*(t-0)) := by fun_prop
  have hi := intervalIntegral.integral_mono_on (μ:=MeasureTheory.volume) (show (0:ℝ) ≤ 1/4 by norm_num)
    (hc.intervalIntegrable _ _) (hh.intervalIntegrable _ _) (by
      intro t ht
      have h := hv.2 (Set.mem_Ici.mpr (le_rfl : (0:ℝ) ≤ 0))
        (Set.mem_Ici.mpr (show (0:ℝ) ≤ 1/4 by norm_num))
        (show 0 ≤ 1-4*t by linarith [ht.2]) (show 0 ≤ 4*t by linarith [ht.1]) (by ring)
      simp only [smul_eq_mul, X_first le_rfl hk] at h
      rw [show (1-4*t)*0+4*t*(1/4) = t by ring] at h
      dsimp [p]
      linarith only [h])
  rw [affine_integral] at hi
  unfold p at hi
  linarith only [hi,disk_first hK,hK]

end PlanarAnnulus.Action
end
end

-- Waves.lean
section


/-!
# Direct lower bounds on the radial action
The radial velocity has a decreasing derivative, hence lies above every chord.
-/
noncomputable section
open Real Set
namespace PlanarAnnulus.Action
open Sampling
variable {s z w μ K b c u v : ℝ}

def wave (z s : ℝ) := Real.sqrt (s^2-z^2)/s

theorem wave_nonneg (hs : 0 < s) (z : ℝ) : 0 ≤ wave z s :=
  div_nonneg (Real.sqrt_nonneg _) hs.le

theorem wave_eq (hz : 0 ≤ z) (hs : z ≤ s) : (wave z s * s)^2 = s^2-z^2 := by
  have h : 0 ≤ s^2-z^2 := by nlinarith
  by_cases h0 : s = 0
  · have he : z = 0 := by linarith
    simp [he,h0]
  · rw [wave,div_mul_cancel₀ _ h0,Real.sq_sqrt h]

theorem wave_lower (hs : 0 < s) (h : (w*s)^2 ≤ s^2-z^2) : w ≤ wave z s := by
  rw [wave,le_div_iff₀ hs]
  nlinarith only [h,Real.sq_sqrt (show 0 ≤ s^2-z^2 by nlinarith),Real.sqrt_nonneg (s^2-z^2)]

theorem wave_mono (hz : 0 ≤ z) (hu : z ≤ u) (hu' : 0 < u) (hv : u ≤ v) :
    wave z u ≤ wave z v := by
  have hh := wave_eq hz hu
  have hs := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hu'.le hv 2) (sq_nonneg z)
  apply wave_lower (hu'.trans_le hv)
  have he : (wave z u*v)^2 * u^2 ≤ (v^2-z^2) * u^2 := by
    linarith only [hs,congrArg (fun t : ℝ => t*v^2) hh]
  exact le_of_mul_le_mul_right he (by positivity)

theorem wave_deriv (hz : 0 ≤ z) (hs : z < s) :
    HasDerivAt (wave z) (z^2 / (s^2 * Real.sqrt (s^2-z^2))) s := by
  have hp := hz.trans_lt hs
  have hq : 0 < s^2-z^2 := by nlinarith
  have hr := Real.sqrt_pos.mpr hq
  have hd := ((hasDerivAt_pow 2 s).sub_const (z^2)).sqrt hq.ne'
  convert! hd.div (hasDerivAt_id' s) hp.ne' using 1
  norm_num
  field_simp
  try rw [Real.sq_sqrt hq.le]
  ring

theorem wave_cont (hu : 0 < u) (v z : ℝ) : ContinuousOn (wave z) (Icc u v) := by
  unfold wave
  apply ContinuousOn.div (by fun_prop) continuousOn_id
  exact fun _ hx => (hu.trans_le hx.1).ne'

theorem wave_concave (hz : 0 ≤ z) (hu : z ≤ u) (hu' : 0 < u) :
    ConcaveOn ℝ (Icc u v) (wave z) := by
  apply AntitoneOn.concaveOn_of_deriv (convex_Icc _ _) (wave_cont hu' v z)
  · rw [interior_Icc]
    exact fun t ht => (wave_deriv hz (hu.trans_lt ht.1)).differentiableAt.differentiableWithinAt
  · rw [interior_Icc]
    intro x hx y hy hxy
    have hp := hu'.trans hx.1
    have hq : 0 < x^2-z^2 := by nlinarith [hx.1]
    rw [(wave_deriv hz (hu.trans_lt hx.1)).deriv,(wave_deriv hz (hu.trans_lt hy.1)).deriv]
    apply div_le_div_of_nonneg_left (sq_nonneg z) (by positivity)
    gcongr

theorem wave_integral (hz : 0 ≤ z) (hu : z ≤ u) (hu' : 0 < u) (hv : u ≤ v) :
    (∫ s in u..v, wave z s) = π*A v u z := by
  have hc : ContinuousOn (fun s => π*G s z) (Icc u v) :=
    continuousOn_const.mul ((G_cont hz).mono (fun _ hx => hu'.le.trans hx.1))
  have hd : ∀ s ∈ Ioo u v, HasDerivAt (fun s => π*G s z) (wave z s) s := by
    intro s hs
    have hp := hu'.trans hs.1
    have hπ := Real.pi_pos
    convert! (G_deriv hz (hu.trans_lt hs.1)).const_mul π using 1
    unfold wave
    field_simp
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hv hc hd
    ((wave_cont hu' v z).intervalIntegrable_of_Icc hv)]
  unfold A
  ring

theorem wave_secant (hz : 0 ≤ z) (hu : z ≤ u) (hu' : 0 < u) (hv : u < v) :
    (v-u)*(wave z u + wave z v)/2 ≤ π*A v u z := by
  let p := (wave z v-wave z u)/(v-u)
  have hc : Continuous (fun s => wave z u+p*(s-u)) := by fun_prop
  have hd := wave_concave (v:=v) hz hu hu'
  have hi := intervalIntegral.integral_mono_on (μ:=MeasureTheory.volume) hv.le (hc.intervalIntegrable _ _)
    ((wave_cont hu' v z).intervalIntegrable_of_Icc hv.le) (by
      intro s hs
      have hp := sub_pos.mpr hv
      have hab : (v-s)/(v-u)+(s-u)/(v-u)=1 := by field_simp; ring
      have h := hd.2 (left_mem_Icc.mpr hv.le) (right_mem_Icc.mpr hv.le)
        (div_nonneg (sub_nonneg.mpr hs.2) hp.le) (div_nonneg (sub_nonneg.mpr hs.1) hp.le) hab
      simp only [smul_eq_mul] at h
      rw [show (v-s)/(v-u)*u+(s-u)/(v-u)*v=s by field_simp; ring] at h
      change wave z u+p*(s-u) ≤ wave z s
      convert! h using 1
      unfold p
      field_simp
      ring)
  rw [wave_integral hz hu hu' hv.le, affine_integral] at hi
  convert! hi using 1
  unfold p
  have hp := sub_pos.mpr hv
  field_simp; ring


theorem wave_two (hz : 0 ≤ z) (hu : z ≤ u) (hu' : 0 < u) (hv : u < v) :
    (v-u)*(wave z u+2*wave z ((u+v)/2)+wave z v)/4 ≤ π*A v u z := by
  have hl := wave_secant hz hu hu' (show u < (u+v)/2 by linarith)
  have hr := wave_secant hz (show z ≤ (u+v)/2 by linarith)
    (show 0 < (u+v)/2 by linarith) (show (u+v)/2 < v by linarith)
  unfold A at *
  linarith only [hl,hr]

theorem wave_left (hz : 0 ≤ z) (hu : z ≤ u) (hu' : 0 < u) (hv : u < v) :
    (v-u)*wave z u ≤ π*A v u z := by
  have hm := mul_le_mul_of_nonneg_left (wave_mono hz hu hu' hv.le) (sub_nonneg.mpr hv.le)
  linarith only [hm,wave_secant hz hu hu' hv]

theorem linear_first_profile {y : ℝ} (hy : 0.9446 ≤ y) (h1 : y < 1) :
    π/256 - 0.33444*(y-0.9446) ≤ profile y := by
  have hsin := Real.sin_ge_sub_cube (show (0:ℝ) ≤ 0.16722 by norm_num)
  have hc : Real.cos 0.33444 ≤ 0.9446 := by
    rw [show (0.33444:ℝ) = 2*0.16722 by norm_num,Real.cos_two_mul]
    nlinarith only [hsin, Real.sin_sq_add_cos_sq 0.16722]
  have ha := Real.arccos_le_arccos hc
  rw [Real.arccos_cos (by norm_num) (by linarith [Real.pi_gt_d2])] at ha
  let f := fun x => profile x + 0.33444*x
  have hd : ∀ x ∈ Ioo 0.9446 y, HasDerivAt f (-Real.arccos x + 0.33444) x := by
    intro x hx
    convert! (prof_deriv (by linarith [hx.1]) (hx.2.trans h1)).add
      ((hasDerivAt_id' x).const_mul 0.33444) using 1
    ring
  have hm : MonotoneOn f (Icc 0.9446 y) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
    · unfold f profile; fun_prop
    · rw [interior_Icc]
      exact fun _ h => (hd _ h).differentiableAt.differentiableWithinAt
    · rw [interior_Icc]
      intro x hx
      rw [(hd _ hx).deriv]
      linarith only [ha, Real.arccos_le_arccos hx.1.le]
  have hh := hm ⟨le_rfl,hy⟩ ⟨hy,le_rfl⟩ hy
  unfold f at hh
  linarith only [hh,profile_disk]

theorem linear_first (hK : 64 ≤ K) : 1/4 ≤ G K (0.98*K-2.27) := by
  have hk : 0 < K := by linarith
  have hz : 0 < 0.98*K-2.27 := by linarith
  have hz1 : 0.98*K-2.27 < K := by linarith
  have hp := Real.pi_pos
  rcases le_total (0.98*K-2.27) (0.9446*K) with h | h
  · have ht : 1/4 ≤ width K 0 := (le_div_iff₀ hp).mpr (by linarith [Real.pi_lt_d4])
    rw [← A_disk K hz.le, ← X_lower le_rfl hk ⟨by norm_num,ht⟩ ⟨hz.le,hz1.le⟩]
    exact h.trans (disk_first hK)
  · rw [G_profile hk,le_div_iff₀ hp]
    have he := mul_le_mul_of_nonneg_left (linear_first_profile
      ((le_div_iff₀ hk).mpr h) ((div_lt_one hk).mpr hz1)) hk.le
    rw [mul_sub,mul_left_comm K 0.33444,mul_sub,mul_div_cancel₀ _ hk.ne'] at he
    have hh := mul_nonneg (sub_nonneg.mpr hK) (sub_nonneg.mpr
      (show (3.14:ℝ) ≤ π by linarith [Real.pi_gt_d2]))
    linarith only [hh,he,hK]

end PlanarAnnulus.Action
end
end

-- Chord.lean
section


/-!
# Concavity of the inverse samples in μ²
Instead of differentiating an inverse at the moving junction z = μ, restrict
the action to a decreasing straight chord. On the inner branch the derivative
has the sign of 2cμ(acos(z/K)−acos(z/μ)) − √(1−(z/μ)²), for chord slope −c.
This expression decreases along the chord. On the other branch the action
is increasing. Thus a minimum of the action on that chord is at an endpoint.
-/
noncomputable section
open Set Real Filter Topology
namespace PlanarAnnulus.Action

variable {K x y a b c q μ ν z w t r s : ℝ}

def angleWeight (K μ z : ℝ) := μ*(Real.arccos (z/K)-Real.arccos (z/μ))
def rootFactor (μ z : ℝ) := Real.sqrt (1-(z/μ)^2)
def score (K c q z : ℝ) :=
  2*c*angleWeight K (Real.sqrt q) z - rootFactor (Real.sqrt q) z

theorem rootFactor_pos (hz : 0 ≤ z) (hzμ : z < μ) : 0 < rootFactor μ z := by
  have hp := hz.trans_lt hzμ
  have hle := (div_lt_one hp).mpr hzμ
  have hlo := div_nonneg hz hp.le
  exact Real.sqrt_pos.mpr (by nlinarith)

theorem arccos_scaled_deriv (hz : 0 ≤ z) (h : z < μ) :
    HasDerivAt (fun x => Real.arccos (x/μ)) (-(1/Real.sqrt (μ^2-z^2))) z := by
  have hp := hz.trans_lt h
  have h1 := div_nonneg hz hp.le
  have h2 := (div_lt_one hp).mpr h
  have hd := (Real.hasDerivAt_arccos (by linarith : z/μ ≠ -1) h2.ne).comp z
    ((hasDerivAt_id' z).div_const μ)
  have he : Real.sqrt (1-(z/μ)^2) = Real.sqrt (μ^2-z^2) / μ := by
    rw [show 1-(z/μ)^2 = (μ^2-z^2)/μ^2 by field_simp,
      Real.sqrt_div' _ (sq_nonneg μ), Real.sqrt_sq hp.le]
  have hs := Real.sqrt_pos.mpr (show (0:ℝ) < μ^2-z^2 by nlinarith)
  convert! hd using 1
  rw [he]
  field_simp

theorem weight_increasing (hp : 0 < μ) (hk : μ < K) :
    MonotoneOn (angleWeight K μ) (Icc 0 μ) := by
  have hK := hp.trans hk
  apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
  · unfold angleWeight; fun_prop
  · rw [interior_Icc]
    intro z hz
    have hd := ((arccos_scaled_deriv hz.1.le (hz.2.trans hk)).sub
      (arccos_scaled_deriv hz.1.le hz.2)).const_mul μ
    exact hd.differentiableAt.differentiableWithinAt
  · rw [interior_Icc]
    intro z hz
    have hd := ((arccos_scaled_deriv hz.1.le (hz.2.trans hk)).sub
      (arccos_scaled_deriv hz.1.le hz.2)).const_mul μ
    have hl : 0 < Real.sqrt (μ^2-z^2) := Real.sqrt_pos.mpr (by nlinarith [hz.1,hz.2])
    have hr : Real.sqrt (μ^2-z^2) ≤ Real.sqrt (K^2-z^2) := by gcongr
    unfold angleWeight
    simp only [Pi.sub_apply] at hd
    rw [hd.deriv]
    exact mul_nonneg hp.le (by linarith [one_div_le_one_div_of_le hl hr])

theorem weight_deriv (hz : 0 ≤ z) (hm : z < μ) :
    HasDerivAt (fun u => angleWeight K u z)
      (Real.arccos (z/K)-Real.arccos (z/μ)-(z/μ)/rootFactor μ z) μ := by
  have hp := hz.trans_lt hm
  have h1 := div_nonneg hz hp.le
  have h2 := (div_lt_one hp).mpr hm
  have hd := (Real.hasDerivAt_arccos (by linarith : z/μ ≠ -1) h2.ne).comp μ
    ((hasDerivAt_const μ z).div (hasDerivAt_id' μ) hp.ne')
  have hs := rootFactor_pos hz hm
  unfold rootFactor at hs ⊢
  convert! (hasDerivAt_id' μ).mul (hd.const_sub (Real.arccos (z/K))) using 1
  norm_num
  field_simp; ring


theorem weight_decreasing (hK : 0 < K) (hz : 0 ≤ z) (hzμ : z < μ) (hmn : μ ≤ ν) :
    angleWeight K ν z ≤ angleWeight K μ z := by
  have hp := hz.trans_lt hzμ
  have hd : AntitoneOn (fun u => angleWeight K u z) (Icc μ ν) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc _ _)
    · have hn : ∀ u ∈ Icc μ ν, u ≠ 0 := fun _ h => (hp.trans_le h.1).ne'
      unfold angleWeight
      have hs : ContinuousOn (fun u => z/u) (Icc μ ν) :=
        continuousOn_const.div continuousOn_id hn
      exact continuousOn_id.mul (continuousOn_const.sub
        (Real.continuous_arccos.comp_continuousOn hs))
    · rw [interior_Icc]
      exact fun u hu => (weight_deriv (K:=K) hz (hzμ.trans hu.1)).differentiableAt.differentiableWithinAt
    · rw [interior_Icc]
      intro u hu
      have hzu := hzμ.trans hu.1
      have hpu := hp.trans hu.1
      rw [(weight_deriv (K:=K) hz hzu).deriv]
      have h0 := div_nonneg hz hpu.le
      have hin : z/u ∈ Ioo (-(1:ℝ)) 1 := ⟨by linarith, (div_lt_one hpu).mpr hzu⟩
      have hl := Real.arccos_le_pi_div_two.mpr (div_nonneg hz hK.le)
      have hr := Real.arcsin_eq_arctan hin
      rw [Real.arcsin_eq_pi_div_two_sub_arccos] at hr
      have ht := Real.arctan_le_self (div_nonneg h0 (Real.sqrt_nonneg (1-(z/u)^2)))
      unfold rootFactor
      linarith
  exact hd ⟨le_rfl,hmn⟩ ⟨hmn,le_rfl⟩ hmn

theorem score_anti (hc : 0 ≤ c) (hqr : q ≤ r) (hw : 0 ≤ w) (hwz : w ≤ z)
    (hz : z < Real.sqrt q) (hk : Real.sqrt r < K) :
    score K c r w ≤ score K c q z := by
  have hm := Real.sqrt_le_sqrt hqr
  have hz0 := hw.trans hwz
  have hp := hz0.trans_lt hz
  have hK := (hp.trans_le hm).trans hk
  have he := (weight_decreasing hK hw (hwz.trans_lt hz) hm).trans
    (weight_increasing hp (hm.trans_lt hk) ⟨hw,hwz.trans hz.le⟩ ⟨hz0,hz.le⟩ hwz)
  have hx : w/Real.sqrt r ≤ z/Real.sqrt q := div_le_div₀ hz0 hwz hp hm
  have hy : rootFactor (Real.sqrt q) z ≤ rootFactor (Real.sqrt r) w := by
    unfold rootFactor
    have hp' := div_nonneg hw (Real.sqrt_nonneg r)
    gcongr
  exact sub_le_sub (mul_le_mul_of_nonneg_left he (by positivity)) hy

theorem G_path {b z : ℝ → ℝ} {db dz : ℝ} (hb : HasDerivAt b db q)
    (hz : HasDerivAt z dz q) (hn : 0 ≤ z q) (hlt : z q < b q) :
    HasDerivAt (fun u => G (b u) (z u))
      ((db*rootFactor (b q) (z q) - dz*Real.arccos (z q/b q))/π) q := by
  have hp := hn.trans_lt hlt
  have hp' := prof_deriv (div_nonneg hn hp.le) ((div_lt_one hp).mpr hlt)
  have hd := (hb.mul (hp'.comp q (hz.div hb hp.ne'))).div_const π
  have he : HasDerivAt (fun u => b u * profile (z u/b u) / π)
      ((db*rootFactor (b q) (z q) - dz*Real.arccos (z q/b q))/π) q := by
    convert! hd using 1
    simp only [Function.comp_apply,Pi.div_apply,profile,rootFactor]
    field_simp; ring

  apply he.congr_of_eventuallyEq
  filter_upwards [hb.continuousAt.eventually (lt_mem_nhds hp)] with u hu
  exact G_profile hu _

def along (K : ℝ) (f : ℝ → ℝ) (q : ℝ) := A K (Real.sqrt q) (f q)
variable {f : ℝ → ℝ}

theorem along_deriv (hf : HasDerivAt f (-c) q)
    (h0 : 0 ≤ f q) (h1 : f q < Real.sqrt q) (h2 : Real.sqrt q < K) :
    HasDerivAt (along K f) (score K c q (f q)/(2*Real.sqrt q*π)) q := by
  have hμ := h0.trans_lt h1
  have hq := Real.sqrt_pos.mp hμ
  have hπ := Real.pi_pos
  have hK := G_path (hasDerivAt_const q K) hf h0 (h1.trans h2)
  have hi := G_path ((hasDerivAt_id' q).sqrt hq.ne') hf h0 h1
  convert! hK.sub hi using 1
  unfold score angleWeight
  field_simp; ring


theorem along_cont (hK : 0 < K) (hf : Continuous f)
    (hq : 0 < q) : ContinuousAt (along K f) q := by
  have hμ := Real.sqrt_pos.mpr hq
  let H := fun u => (K*profile (f u/K) - Real.sqrt u*profile (f u/Real.sqrt u))/π
  have hh : ContinuousAt H q := by
    unfold H profile
    fun_prop (disch := first | exact hμ.ne' | exact hK.ne')
  apply hh.congr
  filter_upwards [Ioi_mem_nhds hq] with u hu
  unfold H along A
  rw [G_profile hK, G_profile (Real.sqrt_pos.mpr hu), sub_div]

theorem along_outer (hf : AntitoneOn f (Icc a b)) (hq : q ∈ Icc a b)
    (houter : Real.sqrt q ≤ f q) (hfa : f a ∈ Icc 0 K) (h0 : 0 < K) :
    along K f a ≤ along K f q := by
  have ha : a ∈ Icc a b := ⟨le_rfl,hq.1.trans hq.2⟩
  have hz := hf ha hq hq.1
  have hq0 := (Real.sqrt_nonneg _).trans houter
  have hle := (G_strict_z h0).antitoneOn ⟨hq0,hz.trans hfa.2⟩ hfa hz
  unfold along A
  rw [G_terminal houter,sub_zero]
  exact (sub_le_self _ (G_nonneg (Real.sqrt_nonneg _) hfa.1)).trans hle

theorem along_rising (hK : Real.sqrt q < K) (hc : 0 ≤ c) (hf : Continuous f)
    (hd : ∀ u, HasDerivAt f (-c) u) (hm : Antitone f) (ha : 0 < a)
    (hqa : a ≤ q) (h0 : 0 ≤ f q) (ha' : f a ≤ Real.sqrt a)
    (_hz : f q < Real.sqrt q) (hs : 0 ≤ score K c q (f q)) :
    along K f a ≤ along K f q := by
  have hp := (Real.sqrt_nonneg q).trans_lt hK
  have hi (u : ℝ) (hu : u ∈ Ioo a q) :
      f u < Real.sqrt u ∧ Real.sqrt u < K ∧ 0 ≤ f u :=
    ⟨((hm hu.1.le).trans ha').trans_lt
      (Real.sqrt_lt_sqrt ha.le hu.1), (Real.sqrt_le_sqrt hu.2.le).trans_lt hK,
      h0.trans (hm hu.2.le)⟩
  have hmon : MonotoneOn (along K f) (Icc a q) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
    · exact fun u hu => (along_cont hp hf (ha.trans_le hu.1)).continuousWithinAt
    · rw [interior_Icc]
      intro u hu
      obtain ⟨h1,h2,h3⟩ := hi u hu
      exact (along_deriv (hd u) h3 h1 h2).differentiableAt.differentiableWithinAt
    · rw [interior_Icc]
      intro u hu
      obtain ⟨h1,h2,h3⟩ := hi u hu
      rw [(along_deriv (hd u) h3 h1 h2).deriv]
      have hh := hs.trans (score_anti hc hu.2.le h0 (hm hu.2.le) h1 hK)
      exact div_nonneg hh (by positivity)
  exact hmon ⟨le_rfl,hqa⟩ ⟨hqa,le_rfl⟩ hqa

theorem along_falling (hK : Real.sqrt b < K) (hc : 0 ≤ c) (hf : Continuous f)
    (hd : ∀ u, HasDerivAt f (-c) u) (hm : Antitone f)
    (hqb : q ≤ b) (h0 : 0 ≤ f b) (hz : f q < Real.sqrt q)
    (hs : score K c q (f q) ≤ 0) : along K f b ≤ along K f q := by
  have hp := (Real.sqrt_nonneg b).trans_lt hK
  have hq := Real.sqrt_pos.mp ((h0.trans (hm hqb)).trans_lt hz)
  have hi (u : ℝ) (hu : u ∈ Ioo q b) :
      f u < Real.sqrt u ∧ Real.sqrt u < K ∧ 0 ≤ f u :=
    ⟨((hm hu.1.le).trans_lt hz).trans_le (Real.sqrt_le_sqrt hu.1.le),
      (Real.sqrt_le_sqrt hu.2.le).trans_lt hK, h0.trans (hm hu.2.le)⟩
  have hmon : AntitoneOn (along K f) (Icc q b) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc _ _)
    · exact fun u hu => (along_cont hp hf (hq.trans_le hu.1)).continuousWithinAt
    · rw [interior_Icc]
      intro u hu
      obtain ⟨h1,h2,h3⟩ := hi u hu
      exact (along_deriv (hd u) h3 h1 h2).differentiableAt.differentiableWithinAt
    · rw [interior_Icc]
      intro u hu
      obtain ⟨h1,h2,h3⟩ := hi u hu
      rw [(along_deriv (hd u) h3 h1 h2).deriv]
      have hh := (score_anti hc hu.1.le h3 (hm hu.1.le) hz h2).trans hs
      exact div_nonpos_of_nonpos_of_nonneg hh (by positivity)
  exact hmon ⟨le_rfl,hqb⟩ ⟨hqb,le_rfl⟩ hqb


theorem along_min (hK : Real.sqrt b < K) (hc : 0 ≤ c) (hf : Continuous f)
    (hd : ∀ u, HasDerivAt f (-c) u) (hm : Antitone f)
    (ha : 0 ≤ a) (hq : q ∈ Icc a b) (hfb : 0 ≤ f b) (hfa : f a ∈ Ioc 0 K) :
    min (along K f a) (along K f b) ≤ along K f q := by
  have hp := (Real.sqrt_nonneg b).trans_lt hK
  have hq0 := hfb.trans (hm hq.2)
  have hqK := (Real.sqrt_le_sqrt hq.2).trans_lt hK
  rcases le_or_gt (Real.sqrt q) (f q) with houter | hz
  · exact (min_le_left _ _).trans
      (along_outer (hm.antitoneOn (Icc a b)) hq houter ⟨hfa.1.le,hfa.2⟩ hp)
  rcases le_total (score K c q (f q)) 0 with hs | hs
  · exact (min_le_right _ _).trans (along_falling hK hc hf hd hm hq.2 hfb hz hs)
  apply (min_le_left _ _).trans
  rcases le_or_gt (f a) (Real.sqrt a) with he | he
  · exact along_rising hqK hc hf hd hm (Real.sqrt_pos.mp (hfa.1.trans_le he)) hq.1 hq0 he hz hs
  obtain ⟨u,hu,heq⟩ := intermediate_value_Icc' hq.1
    (hf.sub Real.continuous_sqrt).continuousOn
    (show (0:ℝ) ∈ Icc (f q-Real.sqrt q) (f a-Real.sqrt a) from
      ⟨sub_nonpos.mpr hz.le, sub_nonneg.mpr he.le⟩)
  have hu0 : 0 < u := by
    apply lt_of_le_of_ne (ha.trans hu.1)
    intro h
    have he' : u = a := le_antisymm (by linarith) hu.1
    rw [he'] at heq
    change f a - Real.sqrt a = 0 at heq
    linarith
  have hh : f u = Real.sqrt u := sub_eq_zero.mp heq
  have hfirst := along_outer (hm.antitoneOn (Icc a b)) (show u ∈ Icc a b from ⟨hu.1,hu.2.trans hq.2⟩)
    hh.ge ⟨hfa.1.le,hfa.2⟩ hp
  exact hfirst.trans (along_rising hqK hc hf hd hm hu0 hu.2 hq0 hh.le hz hs)

theorem xInv_combo (ha : Active K t a) (hb : Active K t b)
    (hab : a ≤ b) (hr : 0 ≤ r) (hs : 0 ≤ s) (hrs : r+s = 1) :
    r*xInv K t a+s*xInv K t b ≤ xInv K t (r*a+s*b) := by
  rcases hab.eq_or_lt with h | h
  · subst b
    rw [← add_mul,← add_mul,hrs,one_mul,one_mul]
  let x := xInv K t a
  let y := xInv K t b
  let c := (x-y)/(b-a)
  let f := fun q => x-c*(q-a)
  have hba := sub_pos.mpr h
  have hyx : y ≤ x :=
    (xInv_le_iff ha (xInv_spec hb).1).mpr (by
      have he := (xInv_spec hb).2
      have hm := G_mono (xInv_spec hb).1.1 (Real.sqrt_nonneg a) (Real.sqrt_le_sqrt hab)
      unfold A at he ⊢
      linarith)
  have hc : 0 ≤ c := div_nonneg (sub_nonneg.mpr hyx) hba.le
  have hm : Antitone f := by
    intro u v huv
    unfold f
    linarith only [mul_le_mul_of_nonneg_left huv hc]
  have hf : Continuous f := by unfold f; fun_prop
  have hd : ∀ u, HasDerivAt f (-c) u := by
    intro u
    simpa [f] using ((((hasDerivAt_id' u).sub_const a).const_mul c).const_sub x)
  have h0 : f a = x := by simp [f]
  have h1 : f b = y := by dsimp [f,c]; field_simp; ring
  have h2 : f (r*a+s*b) = r*x+s*y := by
    have hr' : r = 1-s := by linarith
    rw [hr']
    dsimp [f,c]
    field_simp; ring

  have hqa : a ≤ r*a+s*b := by
    linarith only [mul_le_mul_of_nonneg_left hab hs,congrArg (fun z => z*a) hrs]
  have hqb : r*a+s*b ≤ b := by
    linarith only [mul_le_mul_of_nonneg_left hab hr,congrArg (fun z => z*b) hrs]
  have hq := hb.down (ha.2.1.trans hqa) hqb
  have hp : 0 < x := by
    apply (xInv_lt_iff ha ⟨le_rfl, (Real.sqrt_nonneg a).trans ha.sqrt_lt.le⟩).mpr
    rw [A_zero (Real.sqrt_nonneg _) ha.sqrt_lt.le, lt_div_iff₀ Real.pi_pos]
    linarith [Real.sqrt_lt_sqrt ha.2.1 h,hb.2.2]
  have hxa : f a ∈ Ioc 0 K := by rw [h0]; exact ⟨hp,(xInv_spec ha).1.2⟩
  have hyb : 0 ≤ f b := by rw [h1]; exact (xInv_spec hb).1.1
  have hh := along_min hb.sqrt_lt hc hf hd hm ha.2.1 ⟨hqa,hqb⟩ hyb hxa
  have hin : f (r*a+s*b) ∈ Icc 0 K :=
    ⟨hyb.trans (hm hqb), (hm hqa).trans hxa.2⟩
  change r*x+s*y ≤ xInv K t (r*a+s*b)
  rw [← h2]
  apply (xInv_le_iff hq hin).mpr
  unfold along at hh
  rw [h0,h1,show A K (Real.sqrt a) x = t from (xInv_spec ha).2,
    show A K (Real.sqrt b) y = t from (xInv_spec hb).2,min_self] at hh
  exact hh

theorem xInv_concave (ha : 0 ≤ a) (hb : Active K t b) :
    ConcaveOn ℝ (Icc a b) (xInv K t) := by
  refine ⟨convex_Icc _ _, ?_⟩
  intro x hx y hy r s hr hs hrs
  have h1 := hb.down (ha.trans hx.1) hx.2
  have h2 := hb.down (ha.trans hy.1) hy.2
  simp only [smul_eq_mul]
  rcases le_total x y with h | h
  · exact xInv_combo h1 h2 h hr hs hrs
  · rw [add_comm, add_comm (r*x)]
    exact xInv_combo h2 h1 h hs hr (by linarith)

end PlanarAnnulus.Action

end
end

-- Widths.lean
section



/-!
# Width endpoints, concavity and insertion of a new radial row
The squared inner frequency is q. Its direction is opposite to the width.
-/
noncomputable section
open Set Real
namespace PlanarAnnulus.Widths
open _root_.PlanarAnnulus.Action
variable {K a b c q H : ℝ} {n : ℕ} {X : ℕ → ℝ → ℝ}

def sigma (K : ℝ) (X : ℕ → ℝ → ℝ) (n : ℕ) (q : ℝ) :=
  2 * (∑ j ∈ Finset.range n, X j q) - (n:ℝ) - (K^2-q)/4

theorem sigma_succ (K : ℝ) (X : ℕ → ℝ → ℝ) (n : ℕ) (q : ℝ) :
    sigma K X (n+1) q = sigma K X n q + 2*X n q - 1 := by
  unfold sigma
  rw [Finset.sum_range_succ]
  push_cast
  ring

theorem sigma_concave (h : ∀ j < n, ConcaveOn ℝ (Icc a b) (X j)) (K : ℝ) :
    ConcaveOn ℝ (Icc a b) (sigma K X n) := by
  refine ⟨convex_Icc _ _, ?_⟩
  intro x hx y hy r t hr ht hrt
  have hs : r*(∑ j ∈ Finset.range n, X j x) + t*(∑ j ∈ Finset.range n, X j y) ≤
      ∑ j ∈ Finset.range n, X j (r*x+t*y) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro j hj
    simpa only [smul_eq_mul] using (h j (Finset.mem_range.mp hj)).2 hx hy hr ht hrt
  simp only [sigma, smul_eq_mul]
  linarith only [hs, congrArg (fun z : ℝ => z*(n:ℝ)) hrt, congrArg (fun z : ℝ => z*K^2) hrt]

theorem segment_gt {f : ℝ → ℝ} (hf : ConcaveOn ℝ (Icc a b) f)
    {x y : ℝ} (hx : x ∈ Icc a b) (hy : y ∈ Icc a b) (hq : q ∈ Icc x y)
    (hl : H < f x) (hr : H < f y) : H < f q := by
  refine (lt_min hl hr).trans_le (hf.ge_on_segment hx hy ?_)
  rw [segment_eq_Icc (hq.1.trans hq.2)]
  exact hq

theorem drop_bound (ha : 0 ≤ a) (hc : c ∈ Icc a b)
    (hc1 : 1 ≤ Real.sqrt c) (h : Real.sqrt b - Real.sqrt c ≤ 1/Real.sqrt c) :
    b-c ≤ 3 := by
  have hc0 := ha.trans hc.1
  have hb0 := hc0.trans hc.2
  have hd : 0 ≤ Real.sqrt b - Real.sqrt c := sub_nonneg.mpr (Real.sqrt_le_sqrt hc.2)
  have hle : Real.sqrt b - Real.sqrt c ≤ 1 := h.trans (one_div_le_one_div_of_le
    (by norm_num : (0:ℝ) < 1) hc1 |>.trans (by norm_num))
  have hmul := (le_div_iff₀ (by linarith : 0 < Real.sqrt c)).mp h
  have hsq : (Real.sqrt b - Real.sqrt c)^2 ≤ 1 := by nlinarith
  linarith only [hmul, hsq, Real.sq_sqrt hc0, Real.sq_sqrt hb0]

def comparison (x : ℝ) := Real.pi * G x 1 - x - 1/x

theorem comparison_mono : MonotoneOn comparison (Ici 1) := by
  have hc : ContinuousOn comparison (Ici 1) := by
    have hg : ContinuousOn (fun x => G x 1) (Ici 1) :=
      (G_cont zero_le_one).mono (Ici_subset_Ici.mpr zero_le_one)
    exact ((continuousOn_const.mul hg).sub continuousOn_id).sub
      (continuousOn_const.div continuousOn_id (fun x hx => (zero_lt_one.trans_le hx).ne'))
  have hd : ∀ x : ℝ, 1 < x → HasDerivAt comparison
      (Real.sqrt (x^2-1)/x - 1 + 1/x^2) x := by
    intro x hx
    have hp : 0 < x := by linarith
    have hπ := Real.pi_pos
    have h := (((G_deriv zero_le_one hx).const_mul Real.pi).sub (hasDerivAt_id' x)).sub
      ((hasDerivAt_const x (1:ℝ)).div (hasDerivAt_id' x) hp.ne')
    convert! h using 1
    norm_num
    field_simp; ring

  apply monotoneOn_of_deriv_nonneg (convex_Ici _) hc
  · rw [interior_Ici]
    exact fun x hx => (hd x hx).differentiableAt.differentiableWithinAt
  · rw [interior_Ici]
    intro x hx
    rw [(hd x hx).deriv]
    have hx' : 1 < x := hx
    have hp : 0 < x := by linarith
    have hu : 0 < x^2-1 := by nlinarith
    have hlo : Real.sqrt (x^2-1) ≤ x := by
      nlinarith [Real.sq_sqrt hu.le]
    have he := mul_le_mul_of_nonneg_right hlo (Real.sqrt_nonneg (x^2-1))
    field_simp
    nlinarith only [he, Real.sq_sqrt hu.le]

theorem crossing_loss (ha : 0 ≤ a) (hc : c ∈ Icc a b) (hb : Real.sqrt b = K-π*sample n)
    (hk : Real.sqrt c ≤ K) (he : A K (Real.sqrt c) 1 = sample n)
    (hlt : sample n < A K (Real.sqrt a) 1) : b-c ≤ 3 := by
  have hinner : 1 < Real.sqrt c := by
    by_contra! hle
    have hz : G (Real.sqrt c) 1 = 0 := ite_eq_right (not_lt.mpr hle)
    unfold A at he hlt
    linarith [G_nonneg (Real.sqrt_nonneg a) (by norm_num : (0:ℝ) ≤ 1)]
  apply drop_bound ha hc hinner.le
  have h := comparison_mono hinner.le (hinner.le.trans hk) hk
  have hpos := Real.sqrt_nonneg c |>.trans hk
  unfold comparison at h
  unfold A at he
  linarith only [h, hb, congrArg (fun z => π*z) he, one_div_nonneg.mpr hpos]

/-- The maximum of two concave bounds need not be concave. We use the
intersection of the two graphs, and concavity on each side separately. -/
theorem strip (hq : q ∈ Icc a b)
    (hc : ∀ j < n+1, ConcaveOn ℝ (Icc a b) (X j))
    (hd : ∀ j < n, AntitoneOn (X j) (Icc a b))
    (hcont : ContinuousOn (X n) (Icc a b)) (hz : X n b = 0)
    (loss : 1 < X n a → ∀ c ∈ Icc a b, X n c = 1 → b-c ≤ 3)
    (hl : H < sigma K X (n+1) a) (hr : H < sigma K X n b) :
    H < max (sigma K X (n+1) q) (sigma K X n q+1) := by
  have hab := hq.1.trans hq.2
  have ha : a ∈ Icc a b := ⟨le_rfl,hab⟩
  have hb : b ∈ Icc a b := ⟨hab,le_rfl⟩
  have hnew := sigma_concave hc K
  have hold := sigma_concave (n:=n) (fun j hj => hc j (by omega)) K
  by_cases hx : 1 < X n a
  · obtain ⟨c,hc',he⟩ := intermediate_value_Icc' hab hcont
      (show (1:ℝ) ∈ Icc (X n b) (X n a) from ⟨by linarith,hx.le⟩)
    have hsum : (∑ j ∈ Finset.range n, X j b) ≤ ∑ j ∈ Finset.range n, X j c := by
      exact Finset.sum_le_sum fun j hj => hd j (Finset.mem_range.mp hj) hc' hb hc'.2
    have hcross : H-1 < sigma K X n c := by
      unfold sigma at hr ⊢
      linarith only [hr, hsum,loss hx c hc' he]
    rcases le_total q c with hqc | hqc
    · apply lt_of_lt_of_le _ (le_max_left _ _)
      apply segment_gt hnew ha hc' ⟨hq.1,hqc⟩ hl
      rw [sigma_succ, he]
      linarith
    · apply lt_of_lt_of_le _ (le_max_right _ _)
      have h := segment_gt hold hc' hb (show q ∈ Icc c b from ⟨hqc,hq.2⟩)
        hcross (by linarith)
      linarith
  · apply lt_of_lt_of_le _ (le_max_right _ _)
    rw [sigma_succ] at hl
    have h := segment_gt hold ha hb hq (H:=H-1) (by linarith) (by linarith)
    linarith

theorem floor_weight (x : ℝ) :
    2*x-1 ≤ (((2*⌊x⌋₊+1:ℕ):ℝ)) := by
  push_cast
  linarith [Nat.lt_floor_add_one x]

theorem row_cost {a : ℝ} (p : Polar a) (ha : a ∈ Ioo 0 1) (X : ℕ → ℝ → ℝ)
    (q K : ℝ) {n : ℕ} (h : ∀ j < n+1, p.row ⌊X j q⌋₊ j < K^2) :
    max (sigma K X (n+1) q) (sigma K X n q + 1) ≤
      (count p.spec (K^2):ℝ) - (K^2-q)/4 := by
  let c := fun j => 2*⌊X j q⌋₊+1
  have hc : ((∑ j ∈ Finset.range (n+1), (c j:ℝ))) ≤ (count p.spec (K^2):ℝ) := by
    exact_mod_cast (p.count_rows ha (r:=fun j => ⌊X j q⌋₊) h)
  have hsum (m : ℕ) : 2*(∑ j ∈ Finset.range m, X j q) - (m:ℝ) ≤
      ∑ j ∈ Finset.range m, (c j:ℝ) := by
    have hw : (∑ j ∈ Finset.range m, (2*X j q-1)) ≤ ∑ j ∈ Finset.range m, (c j:ℝ) :=
      Finset.sum_le_sum fun j _ => floor_weight _
    simpa only [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const,
      Finset.card_range, nsmul_eq_mul, mul_one] using hw
  apply max_le
  · unfold sigma
    exact sub_le_sub ((hsum (n+1)).trans hc) le_rfl
  · rw [Finset.sum_range_succ] at hc
    have h1 : 1 ≤ (c n:ℝ) := by exact_mod_cast (show 1 ≤ c n by unfold c; omega)
    unfold sigma
    linarith only [hsum n,h1,hc]

end PlanarAnnulus.Widths

end
end

-- Narrow.lean
section


/-! # Uniform narrow-width count, using the polynomial tests -/
noncomputable section
open Set Real
namespace PlanarAnnulus.Narrow
open Radial Excited
variable {a K : ℝ}

def last (x : ℝ) := ⌈x⌉₊ - 1

theorem last_bounds {x : ℝ} (hx : 0 < x) : (last x:ℝ) < x ∧ x ≤ (last x:ℝ) + 1 := by
  have hc : 1 ≤ ⌈x⌉₊ := Nat.one_le_ceil_iff.mpr hx
  have h : (last x:ℝ) + 1 = ⌈x⌉₊ := by
    exact_mod_cast (show last x + 1 = ⌈x⌉₊ from Nat.sub_add_cancel hc)
  constructor
  · linarith [Nat.ceil_lt_add_one hx.le]
  · rw [h]; exact Nat.le_ceil x

theorem lower_ratio (hK : 64 ≤ K) (h : K*(1-a) ≤ 3*π/2) : 37/40 < a := by
  by_contra! hx
  have hy := mul_le_mul_of_nonneg_left (show 3/40 ≤ 1-a by linarith) (by linarith : 0 ≤ K)
  linarith [Real.pi_lt_d4]

theorem ground_fit (p : Polar a) (ha : a ∈ Ioo 0 1) (hK : 64 ≤ K)
    (h : K*(1-a) ≤ 3*π/2) :
    p.row (last (24/25*K)) 0 < K^2 := by
  have hs := lower_ratio hK h
  have hp := ha.1
  have hK0 : 0 < K := by linarith
  have hm := (last_bounds (by positivity : 0 < 24/25*K)).1
  rw [p.bottom ha]
  refine lt_of_le_of_lt (const_upper ha _) ((div_lt_iff₀ hp).mpr ?_)
  have hsq : (last (24/25*K):ℝ)^2 < (24/25*K)^2 := by gcongr
  nlinarith only [hsq, mul_lt_mul_of_pos_left hs (sq_pos_of_ne_zero hK0.ne'),
    sq_pos_of_ne_zero hK0.ne']

theorem excited_fit (p : Polar a) (ha : a ∈ Ioo 0 1) (hK : 64 ≤ K)
    (h : K*(1-a) ≤ 3*π/2) (h' : 11*π/10 ≤ K*(1-a)) :
    p.row (last (9/25*K)) 1 < K^2 := by
  have hs := lower_ratio hK h
  have hp := ha.1
  have hw := sub_pos.mpr ha.2
  have hK0 : 0 < K := by linarith
  have hm := (last_bounds (by positivity : 0 < 9/25*K)).1
  have hd : ratio a ≤ 1/20 :=
    (div_le_iff₀ (by positivity : 0 < 1+a)).mpr (by linarith)
  have hd0 := (ratio_mem ha).1
  have hQ : Q (ratio a) ≤ 10 := by
    rw [Q, div_le_iff₀ (by nlinarith : 0 < 85-28*ratio a ^ 2)]
    nlinarith
  have hw' : 3.454 ≤ K*(1-a) := by linarith [Real.pi_gt_d2]
  have hsq : (3.454:ℝ)^2 ≤ (K*(1-a))^2 := by gcongr
  have he : Q (ratio a)/(1-a)^2 ≤ 84/100*K^2 := by
    rw [div_le_iff₀ (by positivity)]
    linarith only [hsq,hQ]
  have hm' : (last (9/25*K):ℝ)^2/a^2 ≤ 31/200*K^2 := by
    rw [div_le_iff₀ (by positivity)]
    have hs' : (37/40:ℝ)^2 ≤ a^2 := by gcongr
    have hsq' : (last (9/25*K):ℝ)^2 ≤ (9/25*K)^2 := by gcongr
    linarith only [hsq', mul_le_mul_of_nonneg_left hs' (sq_nonneg K), sq_nonneg K]
  apply lt_of_le_of_lt (first_upper p ha _)
  linarith [sq_pos_of_ne_zero hK0.ne']

theorem narrow_count (p : Polar a) (ha : a ∈ Ioo 0 1) (hK : 64 ≤ K)
    (h : K*(1-a) ≤ 3*π/2) :
    D a * K^2/4 + 2*K/25 < (count p.spec (K^2):ℝ) := by
  have hK0 : 0 < K := by linarith
  have hg := ground_fit p ha hK h
  have hm := (last_bounds (by positivity : 0 < 24/25*K)).2
  have hW : D a * K^2/4 ≤ (K*(1-a))*K/2 := by
    unfold D
    nlinarith only [sq_nonneg (K*(1-a))]
  rcases le_total (K*(1-a)) (11*π/10) with hn | hn
  · have hb : 2*last (24/25*K) + 1 ≤ count p.spec (K^2) := by
      simpa using (p.count_rows ha (r:=fun _ => last (24/25*K)) (n:=1)
        (E:=K^2) (fun j hj => by interval_cases j; exact hg))
    have hw := mul_le_mul_of_nonneg_right
      (show K*(1-a) ≤ 11*3.142/10 by linarith [Real.pi_lt_d4]) hK0.le
    have hb' : 2*(last (24/25*K):ℝ) + 1 ≤ (count p.spec (K^2):ℝ) := by exact_mod_cast hb
    linarith
  · have he := excited_fit p ha hK h hn
    have hr := (last_bounds (by positivity : 0 < 9/25*K)).2
    have hb : 2*last (24/25*K) + 1 + (2*last (9/25*K) + 1) ≤ count p.spec (K^2) := by
      let r : ℕ → ℕ := fun j => if j=0 then last (24/25*K) else last (9/25*K)
      have hh : ∀ j < 2, p.row (r j) j < K^2 := by
        intro j hj
        interval_cases j
        · exact hg
        · exact he
      simpa [Finset.sum_range_succ,r] using p.count_rows ha hh
    have hw := mul_le_mul_of_nonneg_right
      (show K*(1-a) ≤ 3*3.142/2 by linarith [Real.pi_lt_d4]) hK0.le
    have hb' : 2*(last (24/25*K):ℝ) + 1 + (2*(last (9/25*K):ℝ) + 1)
        ≤ (count p.spec (K^2):ℝ) := by exact_mod_cast hb
    linarith

end PlanarAnnulus.Narrow

end
end

-- WideReduce.lean
section




/-!
# From the inverse samples to finitely described families of width endpoints
The hypotheses separate the analytic phase estimate, the two-row anchors,
and the quadrature estimates at the disk and all longer endpoints.
-/
noncomputable section
open Set Real
namespace PlanarAnnulus
open _root_.PlanarAnnulus.Action Widths

def PhaseRows {a : ℝ} (p : Polar a) : Prop :=
  ∀ K : ℝ, 0 < K → ∀ j m : ℕ, sample j ≤ A K (a*K) (m:ℝ) → p.row m j < K^2

namespace Widths

def samples (K : ℝ) (j : ℕ) (q : ℝ) := xInv K (sample j) q
def edge (K T : ℝ) := (K-π*T)^2

structure Boundary (K : ℝ) : Prop where
  short : 2*K/25 < sigma K (samples K) 2 (edge K (3/2))
  rows : ∀ n : ℕ, 2 ≤ n → π*sample n ≤ K →
    2*K/25 < sigma K (samples K) n (edge K (sample n))
  disk : ∀ n : ℕ, 2 ≤ n → π*sample n ≤ K → K < π*sample (n+1) →
    2*K/25 < sigma K (samples K) (n+1) 0

variable {a K T q b r : ℝ} {j n : ℕ}

theorem sample_pos (j : ℕ) : 0 < sample j := by unfold sample; positivity

theorem sample_mono : Monotone sample := by
  intro i j hij
  unfold sample
  gcongr

theorem edge_sqrt (h : π*T ≤ K) : Real.sqrt (edge K T) = K-π*T :=
  Real.sqrt_sq (sub_nonneg.mpr h)

theorem active_edge (ht : sample j ≤ T) (h : π*T ≤ K) :
    Active K (sample j) (edge K T) := by
  refine ⟨sample_pos _,sq_nonneg _,?_⟩
  rw [edge_sqrt h]
  linarith only [mul_le_mul_of_nonneg_left ht Real.pi_pos.le]

theorem active_earlier (h : Active K (sample n) q) (hj : j ≤ n) :
    Active K (sample j) q := by
  refine ⟨sample_pos _,h.2.1,?_⟩
  linarith only [h.2.2,mul_le_mul_of_nonneg_left (sample_mono hj) Real.pi_pos.le]

theorem width_cost (p : Polar a) (ha : a ∈ Ioo 0 1) (hK : 0 < K) (hp : PhaseRows p)
    (hq : q = (a*K)^2) (h : Active K (sample n) q) :
    max (sigma K (samples K) (n+1) q) (sigma K (samples K) n q + 1) ≤
      (count p.spec (K^2):ℝ) - D a*K^2/4 := by
  rw [show D a*K^2/4 = (K^2-q)/4 by rw [hq]; unfold D; ring]
  apply row_cost p ha
  intro j hj
  have hj' := active_earlier h (show j ≤ n by omega)
  have hx := (xInv_spec hj').1
  have hfl := Nat.floor_le hx.1
  have hu := (xInv_le_iff hj' ⟨by positivity, hfl.trans hx.2⟩).mp hfl
  rw [hq, Real.sqrt_sq (mul_pos ha.1 hK).le] at hu
  apply hp K hK j _
  simpa [samples,hq] using hu

/-- The strip argument transports any common lower bound for its two endpoints. -/
theorem strip_above (v : ℝ)
    (rows : ∀ j : ℕ, n ≤ j → π*sample j ≤ K →
      v < sigma K (samples K) j (edge K (sample j)))
    (disk : π*sample n ≤ K → K < π*sample (n+1) →
      v < sigma K (samples K) (n+1) 0)
    (hA : Active K (sample n) q) (hB : K-Real.sqrt q ≤ π*sample (n+1)) :
    v < max (sigma K (samples K) (n+1) q) (sigma K (samples K) n q+1) := by
  let b := edge K (sample n)
  have hnK : π*sample n ≤ K := by linarith [Real.sqrt_nonneg q,hA.2.2]
  have hb : Active K (sample n) b := active_edge le_rfl hnK
  have hb0 : Real.sqrt b = K-π*sample n := edge_sqrt hnK
  have hqb : q ≤ b := by
    have hh : Real.sqrt q ≤ Real.sqrt b := by rw [hb0]; exact hA.2.2
    nlinarith [Real.sq_sqrt hA.2.1, Real.sq_sqrt hb.2.1, Real.sqrt_nonneg q]
  have left : ∃ a : ℝ, 0 ≤ a ∧ a ≤ q ∧ v < sigma K (samples K) (n+1) a := by
    rcases le_or_gt (π*sample (n+1)) K with hle | hgt
    · refine ⟨edge K (sample (n+1)), sq_nonneg _,?_, rows _ (by omega) hle⟩
      have hq' : K-π*sample (n+1) ≤ Real.sqrt q := by linarith
      have hpos := sub_nonneg.mpr hle
      have hsq := pow_le_pow_left₀ hpos hq' 2
      rw [Real.sq_sqrt hA.2.1] at hsq
      exact hsq
    · exact ⟨0,le_rfl,hA.2.1,disk hnK hgt⟩
  obtain ⟨l,hl,hql,hs⟩ := left
  have hconst : ∀ u ∈ Icc l b, Active K (sample n) u :=
    fun _ hu => hb.down (hl.trans hu.1) hu.2
  apply strip ⟨hql,hqb⟩ _ _ _ _ _ hs (rows n le_rfl hnK)
  · exact fun j hj => xInv_concave hl (active_earlier hb (by omega : j ≤ n))
  · intro j hj
    exact xInv_anti _ (fun u hu => active_earlier (hconst u hu) hj.le)
  · exact xInv_cont _ hconst
  · exact xInv_zero hb hb0
  · intro hx c hc he
    have hact := hconst c hc
    have hact' := hconst l ⟨le_rfl,hql.trans hqb⟩
    have h1 : (1:ℝ) ∈ Icc 0 K := ⟨zero_le_one,hx.le.trans (xInv_spec hact').1.2⟩
    have hlow := (xInv_lt_iff hact' h1).mp hx
    have heq := (xInv_spec hact).2
    change xInv K (sample n) c = 1 at he
    rw [he] at heq
    exact crossing_loss hl hc hb0 hact.sqrt_lt.le heq hlow

theorem long_strip (_hK : 0 < K) (h : Boundary K)
    (hn : 2 ≤ n) (hA : Active K (sample n) q) (hB : K-Real.sqrt q ≤ π*sample (n+1)) :
    2*K/25 < max (sigma K (samples K) (n+1) q) (sigma K (samples K) n q+1) :=
  strip_above _ (fun j hj => h.rows j (hn.trans hj)) (h.disk n hn) hA hB

theorem two_strip (hK : 64 ≤ K) (h : Boundary K)
    (hq : 0 ≤ q) (hlo : 3*π/2 ≤ K-Real.sqrt q) (hhi : K-Real.sqrt q ≤ π*sample 2) :
    2*K/25 < sigma K (samples K) 2 q := by
  have hT : π*(3/2) ≤ K := by linarith [Real.pi_lt_d4]
  have hn : π*sample 2 ≤ K := by norm_num [sample]; linarith [Real.pi_lt_d4]
  have h1 : edge K (sample 2) ≤ q := by
    have hh := pow_le_pow_left₀ (sub_nonneg.mpr hn)
      (show K-π*sample 2 ≤ Real.sqrt q by linarith) 2
    rw [Real.sq_sqrt hq] at hh
    exact hh
  have h2 : q ≤ edge K (3/2) := by
    have hh := pow_le_pow_left₀ (Real.sqrt_nonneg q)
      (show Real.sqrt q ≤ K-π*(3/2) by linarith) 2
    rw [Real.sq_sqrt hq] at hh
    exact hh
  have hc : ∀ j < 2, ConcaveOn ℝ (Icc (edge K (sample 2)) (edge K (3/2))) (samples K j) := by
    intro j hj
    apply xInv_concave (sq_nonneg _)
    exact active_edge (by interval_cases j <;> norm_num [sample]) hT
  exact segment_gt (sigma_concave hc K) ⟨le_rfl,h1.trans h2⟩ ⟨h1.trans h2,le_rfl⟩
    ⟨h1,h2⟩ (h.rows 2 le_rfl hn) h.short

theorem from_boundary (p : Polar a) (ha : a ∈ Ioo 0 1) (hp : PhaseRows p)
    (hb : ∀ K : ℝ, 64 ≤ K → Boundary K) : TailCount a p.spec := by
  intro K hK
  have h := hb K hK
  have hK0 : 0 < K := by linarith
  rcases le_or_gt (K*(1-a)) (3*π/2) with hthin | hw
  · exact Narrow.narrow_count p ha hK hthin
  let q := (a*K)^2
  have hq : Real.sqrt q = a*K := Real.sqrt_sq (mul_pos ha.1 hK0).le
  have hlo : 3*π/2 ≤ K-Real.sqrt q := by rw [hq]; linarith
  rcases le_or_gt (K-Real.sqrt q) (π*sample 2) with h2 | h2
  · have h1 : Active K (sample 1) q := by
      refine ⟨sample_pos _,sq_nonneg _,?_⟩
      norm_num [sample]
      linarith [Real.pi_pos]
    have hs := two_strip hK h (sq_nonneg (a*K)) hlo h2
    have hc := (le_max_left _ _).trans (width_cost p ha hK0 hp rfl h1)
    change sigma K (samples K) 2 q ≤ _ at hc
    linarith
  · let x := (K-Real.sqrt q)/π - 1/4
    let n := ⌊x⌋₊
    have hx : (2:ℝ) ≤ x := by
      have hm : sample 2 < (K-Real.sqrt q)/π := (lt_div_iff₀ Real.pi_pos).mpr
        (by linarith)
      norm_num [sample] at hm
      unfold x
      linarith
    have hn : 2 ≤ n := Nat.le_floor (by exact_mod_cast hx)
    have hleft := Nat.floor_le (show 0 ≤ x by linarith)
    have hright := Nat.lt_floor_add_one x
    have h1 : sample n ≤ (K-Real.sqrt q)/π := by
      unfold sample n
      unfold x at hleft ⊢
      linarith
    have h3 : (K-Real.sqrt q)/π ≤ sample (n+1) := by
      unfold sample n
      push_cast
      unfold x at hright ⊢
      linarith
    rw [le_div_iff₀ Real.pi_pos] at h1
    rw [div_le_iff₀ Real.pi_pos] at h3
    have hA : Active K (sample n) q := ⟨sample_pos _,sq_nonneg _,by linarith⟩
    have hs := long_strip hK0 h hn hA (by linarith)
    have hc := width_cost p ha hK0 hp rfl hA
    linarith

end Widths
end PlanarAnnulus

end
end

-- TwoRows.lean
section



/-!
# Initial width endpoints
Affine lower bounds on the first two inverse samples avoid differentiation of the inverse.
-/
noncomputable section
open Set Real
namespace PlanarAnnulus.Widths
open _root_.PlanarAnnulus.Action Sampling
variable {K μ s z w T p q : ℝ} {n : ℕ}

theorem sigma_two (K T : ℝ) :
    sigma K (samples K) 2 (edge K T) = 2*(samples K 0 (edge K T)+samples K 1 (edge K T)) -
      2 - (K^2 - (K-π*T)^2)/4 := by
  norm_num [sigma,Finset.sum_range_succ,edge]

theorem at_edge (hK : π*T ≤ K) (ht : sample n ≤ T) (hz : z ∈ Icc 0 K)
    (ha : π*sample n ≤ π*A K (K-π*T) z) : z ≤ samples K n (edge K T) := by
  unfold samples
  rw [xInv_le_iff (active_edge ht hK) hz,edge_sqrt hK]
  exact le_of_mul_le_mul_left ha Real.pi_pos

theorem short_bound (hK : 64 ≤ K) : 2*K/25 < sigma K (samples K) 2 (edge K (3/2)) := by
  let μ := K-π*(3/2)
  have hp := Real.pi_pos
  have hμ : 0.9*K ≤ μ := by unfold μ; linarith [Real.pi_lt_d4]
  have hm : 0 < μ := by linarith
  have hk : μ < K := by unfold μ; linarith
  have hlo : π*(3/2) ≤ K := by linarith [Real.pi_lt_d4]
  have h1 : 0.985*μ ≤ samples K 0 (edge K (3/2)) := by
    apply at_edge hlo (by norm_num [sample]) ⟨by positivity, by linarith⟩
    have hh := wave_left (show 0 ≤ 0.985*μ by positivity) (by linarith : 0.985*μ ≤ μ) hm hk
    have hl := wave_lower (w:=1/6) (z:=0.985*μ) hm (by nlinarith [sq_nonneg μ])
    have he : K-μ = π*(3/2) := by unfold μ; ring
    rw [he] at hh
    norm_num [sample]
    linarith only [hh,mul_le_mul_of_nonneg_left hl hp.le]
  have h2 : 0.55*μ ≤ samples K 1 (edge K (3/2)) := by
    apply at_edge hlo (by norm_num [sample]) ⟨by positivity, by linarith⟩
    have hh := wave_left (show 0 ≤ 0.55*μ by positivity) (by linarith : 0.55*μ ≤ μ) hm hk
    have hl := wave_lower (w:=5/6) (z:=0.55*μ) hm (by nlinarith [sq_nonneg μ])
    have he : K-μ = π*(3/2) := by unfold μ; ring
    rw [he] at hh
    norm_num [sample]
    linarith only [hh,mul_le_mul_of_nonneg_left hl hp.le]
  have hW : K^2-μ^2 ≤ 3*π*K := by
    unfold μ
    nlinarith only [sq_nonneg π]
  rw [sigma_two]
  have hh := mul_le_mul_of_nonneg_right (show π ≤ 3.142 by linarith [Real.pi_lt_d4])
    (show 0 ≤ K by linarith)
  unfold μ at h1 h2 hW hμ
  linarith only [h1,h2,hW,hh,hμ,hK]

theorem first_outer (hK : 64 ≤ K) (hμ : μ = K-π*(9/4)) :
    π*(1/4) ≤ π*A K μ (0.98*K-2.27) := by
  have hk : 0 < K := by linarith
  have hm : 0 < μ := by linarith [Real.pi_lt_d4]
  have hz : 0 < 0.98*K-2.27 := by linarith
  have hp := Real.pi_pos
  rcases le_total μ (0.98*K-2.27) with h | h
  · rw [A,G_terminal h,sub_zero]
    exact mul_le_mul_of_nonneg_left (linear_first hK) hp.le
  have hs : 2/9 ≤ wave (0.98*K-2.27) μ + wave (0.98*K-2.27) K := by
    rcases le_total K 300 with hw | hw
    · have hh : 0.98*K-2.27 ≤ 0.973*K := by linarith
      have hle := pow_le_pow_left₀ hz.le hh 2
      have hf := wave_lower (w:=2/9) (z:=0.98*K-2.27) hk (by nlinarith only [hle,sq_nonneg K])
      linarith only [hf,wave_nonneg hm (0.98*K-2.27)]
    · have hh : 0.98*K-2.27 ≤ 0.996*μ := by linarith [Real.pi_lt_d4]
      have hle := pow_le_pow_left₀ hz.le hh 2
      have hf := wave_lower (w:=0.08) (z:=0.98*K-2.27) hm (by nlinarith only [hle,sq_nonneg μ])
      have hh' := pow_le_pow_left₀ hz.le (show 0.98*K-2.27 ≤ 0.98*K by linarith) 2
      have hf' := wave_lower (w:=0.19) (z:=0.98*K-2.27) hk (by nlinarith only [hh',sq_nonneg K])
      linarith only [hf,hf']
  have hw := wave_secant hz.le h hm (show μ < K by linarith)
  rw [show K-μ = π*(9/4) by linarith] at hw
  linarith only [hw,mul_le_mul_of_nonneg_left hs hp.le]

theorem wave_poly (hk : 0 < K) (_hz : 0 ≤ z) (_hs : z ≤ s) (hs' : 0 < s)
    (h : (z*K)^2 ≤ s^2*(K^2-w^2)) :
    w/K ≤ wave z s := by
  apply wave_lower hs'
  apply le_of_mul_le_mul_right _ (sq_pos_of_pos hk)
  rw [← mul_pow,show w/K*s*K = w*s by field_simp]
  linarith only [h]

theorem second_inner (hK : 64 ≤ K) (hμ : μ = K-π*(9/4)) :
    π*(1+1/4) ≤ π*A K μ (0.83*K-3.12) := by
  have hk : 0 < K := by linarith
  have hp := Real.pi_pos
  have hm : K-7.0695 ≤ μ := by linarith [Real.pi_lt_d4]
  let z := 0.83*K-3.12
  have hz : 0 < z := by unfold z; linarith
  have h0 : z ≤ K-7.0695 := by unfold z; linarith
  have hl : 0 < K-7.0695 := by linarith
  have hw := wave_two hz.le (h0.trans hm) (hl.trans_le hm) (show μ < K by linarith)
  rw [show K-μ = π*(9/4) by linarith] at hw
  have hn := sub_nonneg.mpr hK
  have h2 := pow_nonneg hn 2
  have h3 := pow_nonneg hn 3
  have h4 := pow_nonneg hn 4
  have hL : (0.557*(K-64)+0.478*64)/K ≤ wave z μ := by
    refine le_trans ?_ (wave_mono hz.le h0 hl hm)
    apply wave_poly hk hz.le h0 hl
    unfold z
    linarith only [h4,h3,h2,hn]
  have hM : (0.557*(K-64)+0.562*64)/K ≤ wave z ((μ+K)/2) := by
    have h1 : z ≤ K-3.53475 := by linarith
    have hh : K-3.53475 ≤ (μ+K)/2 := by linarith
    refine le_trans ?_ (wave_mono hz.le h1 (by linarith) hh)
    apply wave_poly hk hz.le h1 (by linarith)
    unfold z
    linarith only [h4,h3,h2,hn]
  have hR : (0.557*(K-64)+0.624*64)/K ≤ wave z K := by
    apply wave_poly hk hz.le (by linarith) hk
    unfold z
    linarith only [h4,h3,h2,hn]
  have he : 4*5/9 ≤ wave z μ + 2*wave z ((μ+K)/2) + wave z K := by
    rw [div_le_iff₀ hk] at hL hM hR
    apply le_of_mul_le_mul_right _ hk
    linarith only [hK,hL,hM,hR]
  unfold z at hw he
  linarith only [hw,mul_le_mul_of_nonneg_left he hp.le]

theorem two_bound (hK : 64 ≤ K) :
    2*K/25 < sigma K (samples K) 2 (edge K (sample 2)) := by
  have hp := Real.pi_pos
  have ht : π*(9/4) ≤ K := by linarith [Real.pi_lt_d4]
  have h1 : 0.98*K-2.27 ≤ samples K 0 (edge K (9/4)) := by
    apply at_edge ht (by norm_num [sample]) ⟨by linarith,by linarith⟩
    simpa [sample] using first_outer hK rfl
  have h2 : 0.83*K-3.12 ≤ samples K 1 (edge K (9/4)) := by
    apply at_edge ht (by norm_num [sample]) ⟨by linarith,by linarith⟩
    simpa [sample] using second_inner hK rfl
  have hh := mul_le_mul_of_nonneg_right (show π ≤ 3.142 by linarith [Real.pi_lt_d4])
    (show 0 ≤ K by linarith)
  have hl := pow_le_pow_left₀ (show (0:ℝ) ≤ 3.14 by norm_num)
    (show (3.14:ℝ) ≤ π by linarith [Real.pi_gt_d2]) 2
  rw [show sample 2 = 9/4 by norm_num [sample],sigma_two]
  linarith only [h1,h2,hh,hl,hK]

end PlanarAnnulus.Widths
end
end

-- Endpoints.lean
section


/-!
# Numerical bounds at all width endpoints
Every constant is a real rational. The square-root estimates cover intervals
of z, with no interpolation at a finite set of radii.
-/
noncomputable section
open Real Set
namespace PlanarAnnulus.Endpoints
variable {z Z L B D S ℓ T K : ℝ}

def loss (T ℓ z : ℝ) :=
   ℓ * Real.sqrt (1-z) + (1-1/(4*T))/π * z + 1/(4*T)*Real.sqrt z

def control (T : ℝ) := 1/Real.sqrt (2*T) + 1/(16*T^2)

theorem sqrt_tangent (hz : z ∈ Icc 0 1) : Real.sqrt (1-z) ≤ 1-z/2 := by
  have he := Real.sq_sqrt (sub_nonneg.mpr hz.2)
  nlinarith [hz.1,hz.2,sq_nonneg z]

theorem control_anti {U : ℝ} (hT : 0 < T) (h : T ≤ U) : control U ≤ control T := by
  unfold control
  gcongr

theorem control_bound {r : ℝ} (hT : 0 < T) (hr : 0 < r)
    (hsq : r^2 ≤ 2*T) (hc : 1/r+1/(16*T^2) ≤ L) : control T ≤ L := by
  unfold control
  have hx : r ≤ Real.sqrt (2*T) := by
    nlinarith [Real.sq_sqrt (show 0 ≤ 2*T by positivity), Real.sqrt_nonneg (2*T)]
  refine le_trans ?_ hc
  gcongr

theorem control6 : control (25/4) ≤ 0.285 := by
  apply control_bound (r:=3.53) <;> norm_num

theorem control8 : control (33/4) ≤ 0.248 := by
  apply control_bound (r:=4.06) <;> norm_num

theorem control12 : control (49/4) ≤ 0.210 := by
  apply control_bound (r:=4.94) <;> norm_num

theorem row_estimate (hz : z ∈ Icc 0 1) (hℓ : ℓ ≤ L)
    (hb : (1-1/(4*T))/π ≤ B) (hd : 1/(4*T) ≤ D) (hZ : z ≤ Z)
    (hs : Z ≤ S^2) (hS : 0 ≤ S) (hD : 0 ≤ D) (hL : 0 ≤ L)
    (hinc : L/2 ≤ B) (hcheck : L + (B-L/2)*Z + D*S < 0.378) :
    loss T ℓ z < 0.378 := by
  have hi : Real.sqrt z ≤ S := by
    nlinarith only [hS,hZ,hs,Real.sq_sqrt hz.1,Real.sqrt_nonneg z]
  have h1 := mul_le_mul_of_nonneg_right hℓ (Real.sqrt_nonneg (1-z))
  have h2 := mul_le_mul_of_nonneg_left (sqrt_tangent hz) hL
  have h3 := mul_le_mul_of_nonneg_right hb hz.1
  have h4 := mul_le_mul_of_nonneg_right hd (Real.sqrt_nonneg z)
  have h5 := mul_le_mul_of_nonneg_left hi hD
  have h6 := mul_le_mul_of_nonneg_left hZ (sub_nonneg.mpr hinc)
  unfold loss
  linarith only [h1,h2,h3,h4,h5,h6,hcheck]

theorem three (hz : z ∈ Icc 0 1) (hℓ : ℓ ≤ 0.325) (hZ : z ≤ 0.160) :
    loss (13/4) ℓ z < 0.378 := by
  refine row_estimate hz hℓ (B:=0.295) (D:=0.077) (S:=0.400) ?_ ?_ hZ ?_ ?_ ?_ ?_ ?_ ?_
  · rw [div_le_iff₀ Real.pi_pos]
    linarith [Real.pi_gt_d2]
  all_goals norm_num

theorem four_five (hz : z ∈ Icc 0 1) (hL : ℓ ≤ 0.295)
    (hT : 17/4 ≤ T) (hT' : T ≤ 21/4) (hZ : z ≤ 0.258) :
    loss T ℓ z < 0.378 := by
  have hp : 0 < T := by linarith
  refine row_estimate hz hL (B:=0.304) (D:=0.059) (S:=0.508) ?_ ?_ hZ ?_ ?_ ?_ ?_ ?_ ?_
  · rw [div_le_iff₀ Real.pi_pos]
    have h : 1/21 ≤ 1/(4*T) := by
      apply one_div_le_one_div_of_le (by positivity)
      linarith
    linarith [Real.pi_gt_d2]
  · rw [div_le_iff₀ (by positivity)]
    linarith
  all_goals norm_num

theorem six_seven (hz : z ∈ Icc 0 1) (hℓ : ℓ ≤ control T)
    (hT : 25/4 ≤ T) (hT' : T ≤ 29/4) (hZ : z ≤ 0.357) :
    loss T ℓ z < 0.378 := by
  have hL := hℓ.trans ((control_anti (by norm_num : (0:ℝ) < 25/4) hT).trans control6)
  have hp : 0 < T := by linarith
  refine row_estimate hz hL (B:=0.308) (D:=0.040) (S:=0.598) ?_ ?_ hZ ?_ ?_ ?_ ?_ ?_ ?_
  · rw [div_le_iff₀ Real.pi_pos]
    have h : 1/29 ≤ 1/(4*T) := by
      apply one_div_le_one_div_of_le (by positivity)
      linarith
    linarith [Real.pi_gt_d2]
  · rw [div_le_iff₀ (by positivity)]
    linarith
  all_goals norm_num

theorem eight_eleven (hz : z ∈ Icc 0 1) (hℓ : ℓ ≤ control T)
    (hT : 33/4 ≤ T) (hT' : T ≤ 45/4) (hZ : z ≤ 0.553) :
    loss T ℓ z < 0.378 := by
  have hL := hℓ.trans ((control_anti (by norm_num : (0:ℝ) < 33/4) hT).trans control8)
  have hp : 0 < T := by linarith
  refine row_estimate hz hL (B:=0.312) (D:=0.031) (S:=0.744) ?_ ?_ hZ ?_ ?_ ?_ ?_ ?_ ?_
  · rw [div_le_iff₀ Real.pi_pos]
    have h : 1/45 ≤ 1/(4*T) := by
      apply one_div_le_one_div_of_le (by positivity)
      linarith
    linarith [Real.pi_gt_d2]
  · rw [div_le_iff₀ (by positivity)]
    linarith
  all_goals norm_num

theorem many (hz : z ∈ Icc 0 1) (hℓ : ℓ ≤ control T) (hT : 49/4 ≤ T) :
    loss T ℓ z < 0.378 := by
  have hL := hℓ.trans ((control_anti (by norm_num : (0:ℝ) < 49/4) hT).trans control12)
  have hp : 0 < T := by linarith
  have hr := Real.sqrt_nonneg z
  have hz' : z ≤ Real.sqrt z := by nlinarith [hz.1,hz.2,Real.sq_sqrt hz.1]
  have hπ : z / π ≤ z := by
    rw [div_le_iff₀ Real.pi_pos]
    exact le_mul_of_one_le_right hz.1 (by linarith [Real.pi_gt_d2])
  have hcoef : 1/(4*T) ≤ 1/33 := by
    exact one_div_le_one_div_of_le (by norm_num) (by linarith)
  have hcoeff : (1-1/33)/π ≤ 0.309 := by
    rw [div_le_iff₀ Real.pi_pos]
    linarith [Real.pi_gt_d2]
  have h01 := mul_le_mul_of_nonneg_left hcoef (sub_nonneg.mpr (hπ.trans hz'))
  have h02 := mul_le_mul_of_nonneg_right hcoeff hz.1
  have h03 := mul_le_mul_of_nonneg_right (show (1:ℝ)/33 ≤ 0.031 by norm_num) hr
  have hB : (1-1/(4*T))/π*z + 1/(4*T)*Real.sqrt z ≤
      0.309*z + 0.031 * Real.sqrt z := by
    rw [show (1-1/(4*T))/π*z+1/(4*T)*Real.sqrt z =
      z/π + (Real.sqrt z-z/π)*(1/(4*T)) by ring]
    have he : z/π + (Real.sqrt z-z/π)*(1/33) =
        (1-1/33)/π*z + 1/33*Real.sqrt z := by ring
    linarith only [h01,h02,h03,he]
  have hE := mul_le_mul_of_nonneg_right hL (Real.sqrt_nonneg (1-z))
  have hZ : Real.sqrt z ≤ 1-(1-z)/2 := by
    simpa using sqrt_tangent (show 1-z ∈ Icc (0:ℝ) 1 from ⟨by linarith [hz.2],by linarith [hz.1]⟩)
  have hsq := Real.sq_sqrt (sub_nonneg.mpr hz.2)
  have hs := sq_nonneg (649 * Real.sqrt (1-z) - 210)
  unfold loss
  linarith only [hB,hE,hZ,hsq,hs]

theorem all_endpoints {n : ℕ} (hn : 3 ≤ n) (hT : T = (n:ℝ)+1/4) (hK : 64 ≤ K)
    (hz : z ∈ Icc 0 1) (he : z*K = π*T) (h3 : n = 3 → ℓ ≤ 0.325)
    (h4 : 4 ≤ n → n ≤ 5 → ℓ ≤ 0.295) (h6 : 6 ≤ n → ℓ ≤ control T) : 2/25 < 1/2-0.042-loss T ℓ z := by
  have hz0 := hz.1
  have hbound : 64*z ≤ 3.142*T := by
    have ht : 0 ≤ T := by rw [hT]; positivity
    linarith only [he,mul_le_mul_of_nonneg_right
      (show π ≤ 3.142 by linarith [Real.pi_lt_d4]) ht, mul_le_mul_of_nonneg_left hK hz0]
  suffices hh : loss T ℓ z < 0.378 by linarith
  by_cases hn3 : n = 3
  · have ht : T = 13/4 := by rw [hT,hn3]; norm_num
    rw [ht]
    apply three hz (h3 hn3)
    linarith
  have hn4 : 4 ≤ n := by omega
  by_cases hn5 : n ≤ 5
  · have ht0 : (4:ℝ) ≤ n := by exact_mod_cast hn4
    have ht1 : (n:ℝ) ≤ 5 := by exact_mod_cast hn5
    exact four_five hz (h4 hn4 hn5) (by linarith) (by linarith) (by linarith)
  have hℓ := h6 (by omega)
  by_cases hn7 : n ≤ 7
  · have ht0 : (6:ℝ) ≤ n := by exact_mod_cast (show 6 ≤ n by omega)
    have ht1 : (n:ℝ) ≤ 7 := by exact_mod_cast hn7
    exact six_seven hz hℓ (by linarith) (by linarith) (by linarith)
  have ht0 : (8:ℝ) ≤ n := by exact_mod_cast (show 8 ≤ n by omega)
  by_cases hn11 : n ≤ 11
  · have ht1 : (n:ℝ) ≤ 11 := by exact_mod_cast hn11
    exact eight_eleven hz hℓ (by linarith) (by linarith) (by linarith)
  have ht1 : (12:ℝ) ≤ n := by exact_mod_cast (show 12 ≤ n by omega)
  exact many hz hℓ (by linarith)

theorem semicircle_three :
    7/80 < (2*Real.sqrt 42 + 12 + 2*Real.sqrt 22)/13 - 13*π/16 := by
  have h42 : 6.48 < Real.sqrt 42 := by
    nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 42 by norm_num),Real.sqrt_nonneg 42]
  have h22 : 4.69 < Real.sqrt 22 := by
    nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 22 by norm_num),Real.sqrt_nonneg 22]
  linarith [Real.pi_lt_d4]

end PlanarAnnulus.Endpoints
end
end

-- Semicircle.lean
section



/-!
# A shifted semicircle sum
The last cell is controlled by a square-root integral, and the other cells by supporting lines.
-/
noncomputable section
open Set Real
namespace PlanarAnnulus.Sampling
open _root_.PlanarAnnulus.Action Endpoints

def semi (T t : ℝ) := Real.sqrt (T^2-t^2)/T
def speed (T t : ℝ) := t/(T*Real.sqrt (T^2-t^2))
def ell (n : ℕ) := 2*(1/4 - err (semi (sample n)) n)

variable {T t y M : ℝ} {n : ℕ}

theorem semi_cont (T : ℝ) : Continuous (semi T) := by unfold semi; fun_prop

theorem semi_nonneg (hT : 0 < T) (t : ℝ) : 0 ≤ semi T t := wave_nonneg hT t

theorem semi_start (hT : 0 < T) : semi T 0 = 1 := by
  simp [semi, Real.sqrt_sq hT.le, hT.ne']

theorem semi_end (hT : 0 < T) (ht : T ≤ t) : semi T t = 0 := by
  rw [semi,Real.sqrt_eq_zero_of_nonpos (by nlinarith),zero_div]

theorem semi_anti (hT : 0 < T) : AntitoneOn (semi T) (Ici 0) := by
  intro x hx y hy hxy
  have h : 0 ≤ x := hx
  unfold semi
  gcongr

theorem semi_deriv (hT : 0 < T) (ht : t ∈ Ico 0 T) :
    HasDerivAt (semi T) (-speed T t) t := by
  have hq : 0 < T^2-t^2 := by nlinarith [ht.1,ht.2]
  have hr := Real.sqrt_pos.mpr hq
  convert! (((hasDerivAt_pow 2 t).const_sub (T^2)).sqrt hq.ne').div_const T using 1
  norm_num [speed]
  field_simp


theorem speed_mono (hT : 0 < T) : MonotoneOn (speed T) (Ico 0 T) := by
  intro x hx y hy hxy
  have h0 := hx.1
  have hq : 0 < T^2-y^2 := by nlinarith [hy.1,hy.2]
  exact div_le_div₀ hy.1 hxy (by positivity) (by gcongr)

theorem semi_concave (hT : 0 < T) : ConcaveOn ℝ (Icc 0 T) (semi T) := by
  apply AntitoneOn.concaveOn_of_deriv (convex_Icc _ _) (semi_cont T).continuousOn
  · rw [interior_Icc]
    exact fun t h => (semi_deriv hT ⟨h.1.le,h.2⟩).differentiableAt.differentiableWithinAt
  · rw [interior_Icc]
    intro t ht y hy hty
    rw [(semi_deriv hT ⟨ht.1.le,ht.2⟩).deriv,(semi_deriv hT ⟨hy.1.le,hy.2⟩).deriv]
    exact neg_le_neg (speed_mono hT ⟨ht.1.le,ht.2⟩ ⟨hy.1.le,hy.2⟩ hty)

theorem semi_integral (hT : 0 < T) : (∫ t in (0:ℝ)..T, semi T t) = π*T/4 := by
  let f := fun x : ℝ => Real.sqrt (1-x^2)
  have hc : Continuous f := by unfold f; fun_prop
  have he := intervalIntegral.integral_comp_neg f (a:=0) (b:=1)
  have hneg : (fun x => f (-x)) = f := by funext x; simp [f]
  rw [hneg, neg_zero] at he
  have hi := intervalIntegral.integral_add_adjacent_intervals (μ:=MeasureTheory.volume) (hc.intervalIntegrable (-1) 0)
    (hc.intervalIntegrable 0 1)
  have hfull : (∫ t in (-1:ℝ)..1, f t) = π/2 := integral_sqrt_one_sub_sq
  have hh : (∫ t in (0:ℝ)..1, f t) = π/4 := by linarith only [he,hi,hfull]
  have ht : semi T = fun t => f (t/T) := by
    funext t
    unfold semi f
    rw [show 1-(t/T)^2 = (T^2-t^2)/T^2 by field_simp,
      Real.sqrt_div' _ (sq_nonneg T),Real.sqrt_sq hT.le]
  rw [ht,intervalIntegral.integral_comp_div f hT.ne',zero_div,div_self hT.ne',hh,smul_eq_mul]
  ring

theorem semi_support (hT : 0 < T) (ht : t ∈ Ico 0 T) (hy : y ∈ Icc 0 T) :
    semi T y ≤ semi T t - speed T t*(y-t) := by
  have hq : 0 < T^2-t^2 := by nlinarith [ht.1,ht.2]
  have hq' : 0 ≤ T^2-y^2 := by nlinarith [hy.1,hy.2]
  have hr := Real.sqrt_pos.mpr hq
  unfold semi speed
  field_simp
  nlinarith only [Real.sq_sqrt hq.le,Real.sq_sqrt hq',
    sq_nonneg (t-y), sq_nonneg (Real.sqrt (T^2-t^2)-Real.sqrt (T^2-y^2))]

theorem err_neg (F : ℝ → ℝ) (n : ℕ) : err (-F) n = -err F n := by
  simp only [err, Pi.neg_apply,Finset.sum_neg_distrib,intervalIntegral.integral_neg]
  ring

theorem semi_before (ht : sample n < T) :
    err (semi T) 0 - speed T (sample n)/8 ≤ err (semi T) n := by
  have hT := (sample_nonneg n).trans_lt ht
  have hh := err_slope (n:=n) (semi_cont T).neg.continuousOn (speed T) (by
    intro j hj y hy
    have hj' := (sample_le hj).trans_lt ht
    have h := semi_support hT ⟨sample_nonneg j,hj'⟩
      (show y ∈ Icc 0 T from ⟨(sample_nonneg _).trans hy.1,hy.2.trans ht.le⟩)
    simp only [Pi.neg_apply]
    linarith only [h])
  rw [err_neg,err_neg] at hh
  have h0 : 0 ≤ speed T (sample 0) := by unfold speed sample; positivity
  linarith only [hh,h0]

theorem semi_initial (hT : 1 ≤ T) : 1/4-1/(32*T^2) ≤ err (semi T) 0 := by
  have hp : 0 < T := by linarith
  have h1 : 1 - 1/(16*T^2) ≤ semi T (1/4) := by
    apply wave_lower hp
    field_simp
    nlinarith [sq_nonneg T]
  have hi := intervalIntegral.integral_mono_on (μ:=MeasureTheory.volume) (show (0:ℝ) ≤ 1/4 by norm_num)
    ((semi_cont T).intervalIntegrable _ _) (intervalIntegrable_const (c:=(1:ℝ))) (by
      intro t ht
      rw [← semi_start hp]
      exact semi_anti hp (Set.mem_Ici.mpr le_rfl) ht.1 ht.1)
  rw [intervalIntegral.integral_const,smul_eq_mul] at hi
  rw [err_zero]
  have he : 1/(16*T^2) = 2*(1/(32*T^2)) := by field_simp; ring
  linarith only [h1,hi,he]

theorem terminal_integral (hT : 1 ≤ T) :
    (∫ t in T-1..T, semi T t) ≤ (4/3)/Real.sqrt (2*T) := by
  have hp : 0 < T := by linarith
  have ht : T-1 ≤ T := by linarith
  have hs : 0 < Real.sqrt (2*T) := by positivity
  let g := fun t => 2*Real.sqrt (T-t)/Real.sqrt (2*T)
  let P := fun t => -(4/3)*(Real.sqrt (T-t))^3/Real.sqrt (2*T)
  have hg : Continuous g := by unfold g; fun_prop
  have hP : Continuous P := by unfold P; fun_prop
  have hd : ∀ t ∈ Ioo (T-1) T, HasDerivAt P (g t) t := by
    intro t h
    have hm := sub_pos.mpr h.2
    have hr := Real.sqrt_pos.mpr hm
    have hD := (((hasDerivAt_id' t).const_sub T).sqrt hm.ne').pow 3
    convert! (hD.const_mul (-(4/3))).div_const (Real.sqrt (2*T)) using 1
    unfold g
    norm_num
    field_simp; ring

  have hi := intervalIntegral.integral_mono_on (μ:=MeasureTheory.volume) ht
    ((semi_cont T).intervalIntegrable _ _) (hg.intervalIntegrable _ _) (by
      intro t h
      have hx : 0 ≤ T^2-t^2 := by nlinarith [h.1,h.2]
      have hxt := sub_nonneg.mpr h.2
      have he : (Real.sqrt (T^2-t^2)*Real.sqrt (2*T))^2 ≤ (2*Real.sqrt (T-t)*T)^2 := by
        simp only [mul_pow,Real.sq_sqrt hx,Real.sq_sqrt (show 0 ≤ 2*T by positivity),Real.sq_sqrt hxt]
        linarith only [mul_nonneg hp.le (sq_nonneg (T-t))]
      unfold semi g
      rw [div_le_div_iff₀ hp hs]
      nlinarith only [he,show 0 ≤ 2*Real.sqrt (T-t)*T by positivity])
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht hP.continuousOn hd
    (hg.intervalIntegrable _ _)] at hi
  unfold P at hi
  rw [sub_self,show T-(T-1)=1 by ring,Real.sqrt_zero,Real.sqrt_one] at hi
  simpa only [zero_pow (by decide : (3:ℕ) ≠ 0),one_pow,mul_zero,mul_one,zero_div,
    zero_sub,neg_div,neg_neg] using hi

theorem semi_at_last (hT : 25/4 ≤ T) :
    1.918/Real.sqrt (2*T) ≤ semi T (T-1) ∧ speed T (T-1) ≤ 1/Real.sqrt (2*T) := by
  have hp : 0 < T := by linarith
  have hs : 0 < Real.sqrt (2*T) := by positivity
  have hq : 0 < T^2-(T-1)^2 := by linarith
  have hr := Real.sqrt_pos.mpr hq
  have he := Real.sq_sqrt (show 0 ≤ 2*T by positivity)
  have he' := Real.sq_sqrt hq.le
  constructor
  · unfold semi
    rw [div_le_div_iff₀ hs hp]
    have hh : (1.918*T)^2 ≤ (Real.sqrt (T^2-(T-1)^2)*Real.sqrt (2*T))^2 := by
      rw [mul_pow, mul_pow,he,he']
      nlinarith only [mul_nonneg hp.le (sub_nonneg.mpr hT),sq_nonneg T]
    nlinarith only [hh,mul_pos hr hs]
  · unfold speed
    rw [div_le_div_iff₀ (by positivity) hs]
    have hh : ((T-1)*Real.sqrt (2*T))^2 ≤ (T*Real.sqrt (T^2-(T-1)^2))^2 := by
      rw [mul_pow,mul_pow,he,he']
      nlinarith only [mul_nonneg hp.le (sub_nonneg.mpr hT),sq_nonneg T]
    nlinarith only [hh,mul_pos hp hr]

theorem semi_last (hT : 25/4 ≤ T) (ht : sample n = T-1) :
    2*(1/4 - err (semi T) (n+1)) ≤ control T := by
  have hp : 0 < T := by linarith
  have hu := semi_before (n:=n) (T:=T) (by linarith)
  have hv := semi_initial (show 1 ≤ T by linarith)
  have hw := terminal_integral (show 1 ≤ T by linarith)
  obtain ⟨h1,h2⟩ := semi_at_last hT
  rw [ht] at hu
  rw [err_step (semi_cont T).continuousOn,trap,ht,show T-1+1 = T by ring,semi_end hp le_rfl]
  unfold Endpoints.control
  have hh : 0 ≤ 1/Real.sqrt (2*T) := by positivity
  have he : 1/(16*T^2) = 2*(1/(32*T^2)) := by field_simp; ring
  have hf : (4/3)/Real.sqrt (2*T) = (4/3)*(1/Real.sqrt (2*T)) := by ring
  have hg : 1.918/Real.sqrt (2*T) = 1.918*(1/Real.sqrt (2*T)) := by ring
  rw [hf] at hw
  rw [hg] at h1
  linarith only [hu,hv,hw,h1,h2,hh,he]

theorem ell_large (hn : 6 ≤ n) : ell n ≤ control (sample n) := by
  cases n with
  | zero => omega
  | succ n =>
    apply semi_last
    · have ht : (6:ℝ) ≤ n+1 := by exact_mod_cast hn
      rw [sample_add]
      unfold sample
      linarith
    · rw [sample_add]; ring

theorem ell_sum (n : ℕ) : ell n =
    2*(1/4 - ((∑ j ∈ Finset.range n, semi (sample n) (sample j))-π*sample n/4)) := by
  have h : 0 < sample n := by unfold sample; positivity
  rw [ell,err,semi_end h le_rfl,semi_integral h]
  ring

theorem ell_three : ell 3 ≤ 0.325 := by
  have h0 : 0.997 ≤ semi (sample 3) (sample 0) := by apply wave_lower <;> norm_num [sample]
  have h1 : 0.923 ≤ semi (sample 3) (sample 1) := by apply wave_lower <;> norm_num [sample]
  have h2 : 0.7216 ≤ semi (sample 3) (sample 2) := by apply wave_lower <;> norm_num [sample]
  rw [ell_sum]
  simp only [Finset.sum_range_succ,Finset.sum_range_zero,zero_add]
  unfold sample at *
  push_cast at *
  linarith [Real.pi_lt_d4]

theorem ell_four : ell 4 ≤ 0.295 := by
  have h0 : 0.9982 ≤ semi (sample 4) (sample 0) := by apply wave_lower <;> norm_num [sample]
  have h1 : 0.9557 ≤ semi (sample 4) (sample 1) := by apply wave_lower <;> norm_num [sample]
  have h2 : 0.8483 ≤ semi (sample 4) (sample 2) := by apply wave_lower <;> norm_num [sample]
  have h3 : 0.6443 ≤ semi (sample 4) (sample 3) := by apply wave_lower <;> norm_num [sample]
  rw [ell_sum]
  simp only [Finset.sum_range_succ,Finset.sum_range_zero,zero_add]
  unfold sample at *
  push_cast at *
  linarith [Real.pi_lt_d4]

theorem ell_five : ell 5 ≤ 0.295 := by
  have h0 : 0.9988 ≤ semi (sample 5) (sample 0) := by apply wave_lower <;> norm_num [sample]
  have h1 : 0.9712 ≤ semi (sample 5) (sample 1) := by apply wave_lower <;> norm_num [sample]
  have h2 : 0.9035 ≤ semi (sample 5) (sample 2) := by apply wave_lower <;> norm_num [sample]
  have h3 : 0.7853 ≤ semi (sample 5) (sample 3) := by apply wave_lower <;> norm_num [sample]
  have h4 : 0.587 ≤ semi (sample 5) (sample 4) := by apply wave_lower <;> norm_num [sample]
  rw [ell_sum]
  simp only [Finset.sum_range_succ,Finset.sum_range_zero,zero_add]
  unfold sample at *
  push_cast at *
  linarith [Real.pi_lt_d4]

end PlanarAnnulus.Sampling
end
end

-- Jensen.lean
section



/-!
# Two moment inequalities for the inverse action
Tangent bounds are integrated through elementary primitives.
The first derivative is a square. The second is a nonnegative multiple of a square.
-/
noncomputable section
open Real Set Filter Topology
namespace PlanarAnnulus.Action
open Sampling
variable {K μ z a b x y t T : ℝ}

def height (K μ : ℝ) := Real.sqrt (μ*K)
def Y (K μ t : ℝ) := height K μ * semi (width K μ) t
def dAngle (K μ z : ℝ) := Real.arccos (z/K)-Real.arccos (z/μ)
def dRate (K μ z : ℝ) := 1/Real.sqrt (μ^2-z^2)-1/Real.sqrt (K^2-z^2)

theorem height_pos (hm : 0 < μ) (hk : μ < K) : 0 < height K μ :=
  Real.sqrt_pos.mpr (mul_pos hm (hm.trans hk))

theorem height_sq (hm : 0 < μ) (hk : μ < K) : height K μ ^2 = μ*K :=
  Real.sq_sqrt (mul_pos hm (hm.trans hk)).le

theorem width_mul (K μ : ℝ) : π*width K μ = K-μ := mul_div_cancel₀ _ Real.pi_pos.ne'

def mom1 (z a s : ℝ) := (1+a^2)*s + z^2/s - 2*a*π*G s z

theorem mom1_deriv (hz : 0 ≤ z) (hx : z < x) (a : ℝ) :
    HasDerivAt (mom1 z a) ((wave z x-a)^2) x := by
  have hp := hz.trans_lt hx
  have hπ := Real.pi_pos
  have hq : 0 ≤ x^2-z^2 := by nlinarith
  have hD := ((hasDerivAt_id' x).const_mul (1+a^2)).add
    ((hasDerivAt_const x (z^2)).div (hasDerivAt_id' x) hp.ne')
  convert! hD.sub ((G_deriv hz hx).const_mul (2*a*π)) using 1
  unfold wave
  norm_num
  field_simp
  linarith only [Real.sq_sqrt hq]

theorem mom1_bound (hm : 0 < μ) (hk : μ < K) (hz : z ∈ Icc 0 μ) (a : ℝ) :
    2*a*π*A K μ z ≤ (K-μ)*(1+a^2-z^2/(μ*K)) := by
  have hp := hm.trans hk
  have hc : ContinuousOn (mom1 z a) (Icc μ K) := by
    have hg := (G_cont hz.1).mono (show Icc μ K ⊆ Ici 0 from fun _ h => hm.le.trans h.1)
    exact ((continuousOn_const.mul continuousOn_id).add
      (continuousOn_const.div continuousOn_id (fun _ h => (hm.trans_le h.1).ne'))).sub
      (continuousOn_const.mul hg)
  have hh : MonotoneOn (mom1 z a) (Icc μ K) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _) hc
    · rw [interior_Icc]
      exact fun _ h => (mom1_deriv hz.1 (hz.2.trans_lt h.1) a).differentiableAt.differentiableWithinAt
    · rw [interior_Icc]
      intro x h
      rw [(mom1_deriv hz.1 (hz.2.trans_lt h.1) a).deriv]
      exact sq_nonneg _
  have he := hh ⟨le_rfl,hk.le⟩ ⟨hk.le,le_rfl⟩ hk.le
  have hid : (K-μ)*(z^2/(μ*K)) = z^2/μ-z^2/K := by field_simp
  unfold mom1 at he
  unfold A
  linarith only [hid,he]

theorem Y_bound (hm : 0 < μ) (hk : μ < K) (hz : z ∈ Icc 0 μ)
    (he : A K μ z = t) :
    z ≤ Y K μ t := by
  have hp := hm.trans hk
  have hT := width_pos hk
  have h₀ := height_pos hm hk
  have hte := A_range hm.le hk ⟨hz.1,hz.2.trans hk.le⟩
  rw [he] at hte
  have hq : 0 ≤ (width K μ)^2-t^2 := by nlinarith [hte.1,hte.2]
  have hl := mom1_bound hm hk hz (t/width K μ)
  rw [he,← width_mul K μ] at hl
  have ha : 2*(t/width K μ)*π*t =
      π*width K μ*(2*(t/width K μ)^2) := by field_simp
  rw [ha] at hl
  have hb := le_of_mul_le_mul_left hl (mul_pos Real.pi_pos hT)
  have hsq : z^2 ≤ (Y K μ t)^2 := by
    unfold Y semi
    rw [mul_pow,height_sq hm hk,div_pow,Real.sq_sqrt hq]
    field_simp at hb ⊢
    linarith only [hb]
  have hy := mul_nonneg h₀.le (semi_nonneg hT t)
  unfold Y at *
  nlinarith only [hsq,hy]

theorem dAngle_pos (hm : 0 < μ) (hk : μ < K) (hz : z ∈ Ioo 0 μ) :
    0 < dAngle K μ z := by
  have hp := hm.trans hk
  have hn := div_nonneg hz.1.le hp.le
  exact sub_pos.mpr (Real.arccos_lt_arccos (by linarith)
    (div_lt_div_of_pos_left hz.1 hm hk) ((div_lt_one hm).mpr hz.2).le)

theorem dAngle_deriv (_hm : 0 < μ) (hk : μ < K) (hz : z ∈ Ioo 0 μ) :
    HasDerivAt (dAngle K μ) (dRate K μ z) z := by
  convert! (arccos_scaled_deriv hz.1.le (hz.2.trans hk)).sub
    (arccos_scaled_deriv hz.1.le hz.2) using 1
  unfold dRate
  ring

def mom3 (a x : ℝ) := x/Real.sqrt (1-x^2)+3*a^2*Real.arccos x+2*a^3*x

theorem mom3_deriv (hx : x ∈ Ico 0 1) (a : ℝ) :
    HasDerivAt (mom3 a)
      ((1/Real.sqrt (1-x^2)-a)^2*(1/Real.sqrt (1-x^2)+2*a)) x := by
  have hq : 0 < 1-x^2 := by nlinarith [hx.1,hx.2]
  have hr := Real.sqrt_pos.mpr hq
  have hd := (hasDerivAt_id' x).div (((hasDerivAt_pow 2 x).const_sub 1).sqrt hq.ne') hr.ne'
  have he := (Real.hasDerivAt_arccos (by linarith [hx.1] : x ≠ -1) hx.2.ne).const_mul (3*a^2)
  convert! (hd.add he).add ((hasDerivAt_id' x).const_mul (2*a^3)) using 1
  norm_num
  field_simp
  ring_nf
  linarith only [Real.sq_sqrt hq.le]

theorem mom3_mono (ha : 0 ≤ a) : MonotoneOn (mom3 a) (Ico 0 1) := by
  have hd := fun x (hx : x ∈ Ico (0:ℝ) 1) => mom3_deriv hx a
  apply monotoneOn_of_deriv_nonneg (convex_Ico _ _)
  · exact fun x hx => (hd x hx).continuousAt.continuousWithinAt
  · exact fun x hx => (hd _ (interior_subset hx)).differentiableAt.differentiableWithinAt
  · intro x hx
    rw [(hd _ (interior_subset hx)).deriv]
    positivity

theorem slope_factor (hz : 0 ≤ z) (hk : z < K) :
    (z/K)/Real.sqrt (1-(z/K)^2) = z*(1/Real.sqrt (K^2-z^2)) := by
  have hp := hz.trans_lt hk
  have hr := Real.sqrt_pos.mpr (show 0 < K^2-z^2 by nlinarith)
  rw [show 1-(z/K)^2 = (K^2-z^2)/K^2 by field_simp,
    Real.sqrt_div' _ (sq_nonneg K),Real.sqrt_sq hp.le]
  field_simp

theorem mom3_bound (hm : 0 < μ) (hk : μ < K) (hz : z ∈ Ioo 0 μ) :
    (dAngle K μ z)^3 ≤ z*(z/μ-z/K)^2*dRate K μ z := by
  have hp := hm.trans hk
  have hu := div_lt_div_of_pos_left hz.1 hm hk
  have hd := dAngle_pos hm hk hz
  have hlen := sub_pos.mpr hu
  let a := dAngle K μ z/(z/μ-z/K)
  have ha : 0 < a := div_pos hd hlen
  have hm3 := mom3_mono ha.le
    ⟨div_nonneg hz.1.le hp.le,(div_lt_one hp).mpr (hz.2.trans hk)⟩
    ⟨div_nonneg hz.1.le hm.le,(div_lt_one hm).mpr hz.2⟩ hu.le
  unfold mom3 at hm3
  rw [slope_factor hz.1.le (hz.2.trans hk),slope_factor hz.1.le hz.2] at hm3
  have he : dAngle K μ z = a*(z/μ-z/K) := (div_mul_cancel₀ _ hlen.ne').symm
  have hh : a^3*(z/μ-z/K) ≤ z*dRate K μ z := by
    unfold dRate
    unfold dAngle at he
    linarith only [hm3,congrArg (fun t : ℝ => 3*a^2*t) he]
  rw [he]
  linarith only [mul_le_mul_of_nonneg_right hh (sq_nonneg (z/μ-z/K))]

theorem curvature_bound (hm : 0 < μ) (hk : μ < K) (hz : z ∈ Ioo 0 μ) :
    (height K μ)^4 / ((width K μ)^2*z^3) ≤ π^2*dRate K μ z / (dAngle K μ z)^3 := by
  have hp := hm.trans hk
  have hD := dAngle_pos hm hk hz
  have hT := width_pos hk
  have hz0 := hz.1
  have hs := height_sq hm hk
  have he : z/μ-z/K = z*π*width K μ/(μ*K) := by
    rw [mul_assoc z π,width_mul]
    field_simp

  have hh := mom3_bound hm hk hz
  rw [he] at hh
  rw [show (height K μ)^4 = (μ*K)^2 by rw [← hs]; ring]
  field_simp at hh ⊢
  linarith only [hh]

end PlanarAnnulus.Action
end
end

-- Curvature.lean
section


/-!
# The inner part of the inverse-width difference is convex
The inverse action and its derivative are used only on the open inner branch.
-/
noncomputable section
open Set Real Filter Topology
namespace PlanarAnnulus.Action
open Sampling
variable {K μ t z T : ℝ}

def slopeY (K μ t : ℝ) := height K μ * speed (width K μ) t
def slopeX (K μ t : ℝ) := π/dAngle K μ (X K μ t)
def bendY (K μ t : ℝ) := height K μ^4 / (width K μ^2*(Y K μ t)^3)
def bendX (K μ t : ℝ) := π^2*dRate K μ (X K μ t) / (dAngle K μ (X K μ t))^3
def peak (K μ : ℝ) := slopeY K μ (G K μ)

theorem crossing_eq (K μ : ℝ) : A K μ μ = G K μ := by rw [A,G_terminal le_rfl,sub_zero]

theorem cross_pos (hm : 0 < μ) (hk : μ < K) : 0 < G K μ := by
  have hh := G_strict_z (hm.trans hk) ⟨hm.le,hk.le⟩ ⟨(hm.trans hk).le,le_rfl⟩ hk
  rwa [G_terminal le_rfl] at hh

theorem cross_lt (hm : 0 < μ) (hk : μ < K) : G K μ < width K μ := by
  have hh := A_strict_z hm.le hk ⟨le_rfl,(hm.trans hk).le⟩ ⟨hm.le,hk.le⟩ hm
  rwa [crossing_eq,A_zero hm.le hk.le] at hh

theorem Y_cont (K μ : ℝ) : Continuous (Y K μ) :=
  continuous_const.mul (semi_cont _)

theorem Y_zeroth (hk : μ < K) : Y K μ 0 = height K μ := by
  rw [Y,semi_start (width_pos hk),mul_one]

theorem Y_terminal (hk : μ < K) (ht : width K μ ≤ t) : Y K μ t = 0 := by
  rw [Y,semi_end (width_pos hk) ht,mul_zero]

theorem Y_nonneg (hm : 0 < μ) (hk : μ < K) (t : ℝ) : 0 ≤ Y K μ t :=
  mul_nonneg (height_pos hm hk).le (semi_nonneg (width_pos hk) t)

theorem Y_deriv (hk : μ < K) (ht : t ∈ Ico 0 (width K μ)) :
    HasDerivAt (Y K μ) (-slopeY K μ t) t := by
  convert! (semi_deriv (width_pos hk) ht).const_mul (height K μ) using 1
  unfold slopeY
  ring

theorem speed_deriv (ht : t ∈ Ico 0 T) :
    HasDerivAt (speed T) (T/(Real.sqrt (T^2-t^2))^3) t := by
  have hp := ht.1.trans_lt ht.2
  have hq : 0 < T^2-t^2 := by nlinarith [ht.1,ht.2]
  have hr := Real.sqrt_pos.mpr hq
  have hs := (((hasDerivAt_pow 2 t).const_sub (T^2)).sqrt hq.ne').const_mul T
  convert! (hasDerivAt_id' t).div hs (mul_pos hp hr).ne' using 1
  norm_num
  field_simp
  linarith only [Real.sq_sqrt hq.le]

theorem slopeY_deriv (hm : 0 < μ) (hk : μ < K) (ht : t ∈ Ico 0 (width K μ)) :
    HasDerivAt (slopeY K μ) (bendY K μ t) t := by
  have hp := height_pos hm hk
  have hw := width_pos hk
  have hr : 0 < Real.sqrt (width K μ^2-t^2) := Real.sqrt_pos.mpr (by nlinarith [ht.1,ht.2])
  convert! (speed_deriv ht).const_mul (height K μ) using 1
  unfold bendY Y semi
  field_simp

theorem inner_data (hm : 0 < μ) (hk : μ < K) (ht : t ∈ Ioo (G K μ) (width K μ)) :
    X K μ t ∈ Ioo 0 μ := by
  have he := A_X hm.le hk ⟨(cross_pos hm hk).le.trans ht.1.le,ht.2.le⟩
  have ha := X_mem hm.le hk t
  constructor
  · rw [← (A_strict_z hm.le hk).lt_iff_gt ha ⟨le_rfl,(hm.trans hk).le⟩,
      he,A_zero hm.le hk.le]
    exact ht.2
  · rw [← (A_strict_z hm.le hk).lt_iff_gt ⟨hm.le,hk.le⟩ ha,crossing_eq,he]
    exact ht.1

theorem X_deriv (hm : 0 < μ) (hk : μ < K) (ht : t ∈ Ioo (G K μ) (width K μ)) :
    HasDerivAt (X K μ) (-slopeX K μ t) t := by
  have hz := inner_data hm hk ht
  have hd := dAngle_pos hm hk hz
  have hπ := Real.pi_pos
  have he : HasDerivAt (A K μ) (-dAngle K μ (X K μ t)/π) (X K μ t) := by
    convert! (G_deriv_z hz.1.le (hz.2.trans hk)).sub (G_deriv_z hz.1.le hz.2) using 1
    unfold dAngle
    ring
  have hi : ∀ᶠ r in 𝓝 t, A K μ (X K μ r) = r := by
    filter_upwards [Ioo_mem_nhds ((cross_pos hm hk).trans ht.1) ht.2] with r hr
    exact A_X hm.le hk ⟨hr.1.le,hr.2.le⟩
  convert! he.of_local_left_inverse (X_cont hm.le hk).continuousAt
    (div_ne_zero (neg_ne_zero.mpr hd.ne') hπ.ne') hi using 1
  unfold slopeX
  field_simp

theorem slopeX_deriv (hm : 0 < μ) (hk : μ < K) (ht : t ∈ Ioo (G K μ) (width K μ)) :
    HasDerivAt (slopeX K μ) (bendX K μ t) t := by
  have hz := inner_data hm hk ht
  have hd := dAngle_pos hm hk hz
  have h := (dAngle_deriv hm hk hz).comp t (X_deriv hm hk ht)
  convert! (hasDerivAt_const t π).div h hd.ne' using 1
  unfold bendX slopeX
  rw [Function.comp_apply]
  field_simp; ring


theorem bend_le (hm : 0 < μ) (hk : μ < K) (ht : t ∈ Ioo (G K μ) (width K μ)) :
    bendY K μ t ≤ bendX K μ t := by
  have hz := inner_data hm hk ht
  have hw := width_pos hk
  have ht0 := (cross_pos hm hk).trans ht.1
  have hy := Y_bound hm hk ⟨hz.1.le,hz.2.le⟩ (A_X hm.le hk ⟨ht0.le,ht.2.le⟩)
  apply le_trans _ (curvature_bound hm hk hz)
  unfold bendY
  have hx := hz.1
  apply div_le_div_of_nonneg_left (by positivity) (by positivity)
  gcongr

theorem inner_convex (hm : 0 < μ) (hk : μ < K) :
    ConvexOn ℝ (Icc (G K μ) (width K μ)) (Y K μ-X K μ) := by
  apply convexOn_of_hasDerivWithinAt2_nonneg (f':=fun t => slopeX K μ t-slopeY K μ t)
    (f'':=fun t => bendX K μ t-bendY K μ t) (convex_Icc _ _)
    ((Y_cont K μ).sub (X_cont hm.le hk)).continuousOn
  · rw [interior_Icc]
    intro t ht
    have hs := Y_deriv hk ⟨((cross_pos hm hk).trans ht.1).le,ht.2⟩
    convert! (hs.sub (X_deriv hm hk ht)).hasDerivWithinAt using 1
    ring
  · rw [interior_Icc]
    intro t ht
    exact ((slopeX_deriv hm hk ht).sub (slopeY_deriv hm hk
      ⟨((cross_pos hm hk).trans ht.1).le,ht.2⟩)).hasDerivWithinAt
  · rw [interior_Icc]
    exact fun _ h => sub_nonneg.mpr (bend_le hm hk h)

theorem inner_nonneg (hm : 0 < μ) (hk : μ < K) (ht : G K μ ≤ t) :
    0 ≤ (Y K μ-X K μ) t := by
  rw [Pi.sub_apply,sub_nonneg]
  rcases le_total (width K μ) t with h | h
  · rw [Y_terminal hk h,X_end hm.le hk h]
  have ht' : t ∈ Icc 0 (width K μ) := ⟨(cross_pos hm hk).le.trans ht,h⟩
  have hz := X_mem hm.le hk t
  have he := X_upper hm.le hk ⟨hm.le,hk.le⟩ ((crossing_eq K μ).le.trans ht)
  exact Y_bound hm hk ⟨hz.1,he⟩ (A_X hm.le hk ht')

theorem peak_nonneg (hm : 0 < μ) (hk : μ < K) : 0 ≤ peak K μ := by
  have hp := height_pos hm hk
  have hc := cross_pos hm hk
  have hw := width_pos hk
  unfold peak slopeY speed
  positivity

theorem peak_bound (hm : 0 < μ) (hk : μ < K) :
    peak K μ ≤ Real.sqrt (π*K/width K μ) := by
  have hp := hm.trans hk
  have hc := cross_pos hm hk
  have hT := width_pos hk
  have ht := cross_lt hm hk
  have hq : 0 < width K μ^2-G K μ^2 := by nlinarith
  have hr := Real.sqrt_pos.mpr hq
  have hy := Y_bound hm hk ⟨hm.le,le_rfl⟩ (crossing_eq K μ)
  have hs := pow_le_pow_left₀ hm.le hy 2
  unfold Y semi at hs
  rw [mul_pow,height_sq hm hk,div_pow, Real.sq_sqrt hq.le] at hs
  have h1 : μ*width K μ^2 ≤ K*(width K μ^2-G K μ^2) := by
    field_simp at hs
    exact hs
  have h2 : μ*G K μ^2 ≤ π*width K μ*(width K μ^2-G K μ^2) := by
    rw [width_mul]
    linarith only [h1]
  have hπ := Real.pi_pos
  apply Real.le_sqrt_of_sq_le
  unfold peak slopeY speed
  rw [mul_pow,height_sq hm hk,div_pow,mul_pow,Real.sq_sqrt hq.le]
  field_simp
  linarith only [h2]

end PlanarAnnulus.Action
end
end

-- Splice.lean
section


/-!
# A convex tail and its linear extension
This argument avoids singular endpoint derivatives at the end of the annular support.
-/
noncomputable section
open Real Set Filter Topology
namespace PlanarAnnulus.Sampling
open _root_.PlanarAnnulus.Action
variable {F H R : ℝ → ℝ} {x y c T M a b : ℝ} {n : ℕ}

theorem clip_min (ha : 0 ≤ a) (hb : 0 ≤ b) (he : a+b=1) (x y c : ℝ) :
    a*min x c + b*min y c ≤ min (a*x+b*y) c := by
  apply le_min
  · gcongr <;> exact min_le_left _ _
  · linarith only [mul_le_mul_of_nonneg_left (min_le_right x c) ha,
      mul_le_mul_of_nonneg_left (min_le_right y c) hb,congrArg (fun z : ℝ => z*c) he]

theorem clip_max (ha : 0 ≤ a) (hb : 0 ≤ b) (he : a+b=1) (x y c : ℝ) :
    max (a*x+b*y) c ≤ a*max x c + b*max y c := by
  apply max_le
  · gcongr <;> exact le_max_left _ _
  · linarith only [mul_le_mul_of_nonneg_left (le_max_right x c) ha,
      mul_le_mul_of_nonneg_left (le_max_right y c) hb,congrArg (fun z : ℝ => z*c) he]

theorem convex_end_anti (hc : ConvexOn ℝ (Icc c T) F) (hn : ∀ x, c ≤ x → 0 ≤ F x)
    (he : F T = 0) : AntitoneOn F (Icc c T) := by
  intro x hx y hy hxy
  have hs : y ∈ segment ℝ x T := by rw [segment_eq_Icc hx.2]; exact ⟨hxy,hy.2⟩
  have hh := hc.le_on_segment hx ⟨hx.1.trans hx.2,le_rfl⟩ hs
  rwa [he,max_eq_left (hn x hx.1)] at hh

theorem convex_extend (h : c ≤ T) (hc : ConvexOn ℝ (Icc c T) F)
    (hn : ∀ x, c ≤ x → 0 ≤ F x) (he : ∀ x, T ≤ x → F x = 0) :
    ConvexOn ℝ (Ici c) F := by
  have ha := convex_end_anti hc hn (he T le_rfl)
  have hclip : ∀ x, F (min x T) = F x := by
    intro x
    rcases le_total x T with hx | hx
    · rw [min_eq_left hx]
    · rw [min_eq_right hx,he T le_rfl,he x hx]
  refine ⟨convex_Ici _,?_⟩
  intro x hx y hy a b h₁ h₂ hab
  have hx' : min x T ∈ Icc c T := ⟨le_min hx h,min_le_right _ _⟩
  have hy' : min y T ∈ Icc c T := ⟨le_min hy h,min_le_right _ _⟩
  have hxy := hc.1 hx' hy' h₁ h₂ hab
  have hle := clip_min h₁ h₂ hab x y T
  have hu := ha hxy ⟨hxy.1.trans hle,min_le_right _ _⟩ hle
  have hh := hu.trans (hc.2 hx' hy' h₁ h₂ hab)
  simpa only [smul_eq_mul,hclip] using hh

theorem convex_compact_anti (hc : ConvexOn ℝ (Ici c) F)
    (hn : ∀ x, c ≤ x → 0 ≤ F x) (he : ∀ x, T ≤ x → F x = 0) :
    AntitoneOn F (Ici c) := by
  intro x hx y hy hxy
  have hu := hxy.trans (le_max_left y T)
  have hs : y ∈ segment ℝ x (max y T) := by rw [segment_eq_Icc hu]; exact ⟨hxy,le_max_left _ _⟩
  have hh := hc.le_on_segment hx (show max y T ∈ Ici c from (show c ≤ x from hx).trans hu) hs
  rwa [he _ (le_max_right y T),max_eq_left (hn x hx)] at hh

theorem slope_first (hc : ConvexOn ℝ (Ici c) F) (hr : HasDerivAt R (-M) c)
    (he : R c = F c) (hl : ∀ x, c < x → R x ≤ F x) (hy : c < y) :
    -M ≤ slope F c y := by
  apply le_of_tendsto ((hasDerivWithinAt_iff_tendsto_slope' self_notMem_Ioi).mp
    (hr.hasDerivWithinAt (s:=Ioi c)))
  simp_rw [eventually_nhdsWithin_iff]
  filter_upwards [eventually_lt_nhds hy] with x hx (hx' : c < x)
  have hh := hc.monotoneOn_slope_gt (Set.mem_Ici.mpr (le_rfl : c ≤ c))
    (show x ∈ {x | x ∈ Ici c ∧ c < x} from ⟨hx'.le,hx'⟩)
    (show y ∈ {y | y ∈ Ici c ∧ c < y} from ⟨hy.le,hy⟩) hx.le
  apply le_trans _ hh
  rw [slope_def_field,slope_def_field,he]
  exact div_le_div_of_nonneg_right (sub_le_sub (hl x hx') le_rfl) (sub_nonneg.mpr hx'.le)

theorem slope_after (hc : ConvexOn ℝ (Ici c) F) (hr : HasDerivAt R (-M) c)
    (he : R c = F c) (hl : ∀ x, c < x → R x ≤ F x) (hx : c ≤ x) (hy : x ≤ y) :
    -M*(y-x) ≤ F y-F x := by
  rcases hy.eq_or_lt with h | h
  · subst y; simp
  rw [← le_div_iff₀ (sub_pos.mpr h)]
  rcases hx.eq_or_lt with hh | hh
  · subst x
    simpa only [slope_def_field] using slope_first hc hr he hl h
  · have hh' := slope_first hc hr he hl hh
    rw [slope_def_field] at hh'
    exact hh'.trans (hc.slope_mono_adjacent (Set.mem_Ici.mpr le_rfl) (hh.trans h).le hh h)

def extension (F : ℝ → ℝ) (M c t : ℝ) := F (max t c)+M*(max t c-t)

theorem extension_convex (hf : ConvexOn ℝ (Ici c) F)
    (hl : ∀ x y, c ≤ x → x ≤ y → -M*(y-x) ≤ F y-F x) :
    ConvexOn ℝ (Ici 0) (extension F M c) := by
  refine ⟨convex_Ici _,?_⟩
  intro x hx y hy a b ha hb hab
  have h := hf.2 (Set.mem_Ici.mpr (le_max_right x c))
    (Set.mem_Ici.mpr (le_max_right y c)) ha hb hab
  have hh := hl _ _ (le_max_right _ c) (clip_max ha hb hab x y c)
  simp only [smul_eq_mul,extension] at h ⊢
  linarith only [h,hh]

theorem extension_anti (hm : 0 ≤ M) (hf : AntitoneOn F (Ici c)) :
    Antitone (extension F M c) := by
  intro x y h
  have hh := hf (Set.mem_Ici.mpr (le_max_right x c))
    (Set.mem_Ici.mpr (le_max_right y c)) (max_le_max_right c h)
  have he : max y c-y ≤ max x c-x := by
    rcases le_total y c with h'|h'
    · rw [max_eq_right h',max_eq_right (h.trans h')]; linarith
    · rw [max_eq_left h']; linarith [le_max_left x c]
  exact add_le_add hh (mul_le_mul_of_nonneg_left he hm)

theorem extension_slope (hl : ∀ x y, c ≤ x → x ≤ y → -M*(y-x) ≤ F y-F x)
    (h : x ≤ y) : -M*(y-x) ≤ extension F M c y - extension F M c x := by
  unfold extension
  linarith only [hl _ _ (le_max_right x c) (max_le_max_right c h)]

theorem remainder_concave (h0 : 0 ≤ c) (he : ∀ x ∈ Icc 0 c, F x = R x)
    (hr : ConcaveOn ℝ (Icc 0 c) R) (hd : HasDerivAt R (-M) c) :
    ConcaveOn ℝ (Ici 0) (F-extension F M c) := by
  let B := fun t => R t + M*t - (R c+M*c)
  have hb : ConcaveOn ℝ (Icc 0 c) B := by
    refine ⟨convex_Icc _ _,?_⟩
    intro x hx y hy a b ha hb hab
    have hh := hr.2 hx hy ha hb hab
    simp only [B,smul_eq_mul] at hh ⊢
    linarith only [hh,congrArg (fun z : ℝ => z*(R c+M*c)) hab]
  have hm : MonotoneOn B (Icc 0 c) := by
    intro x hx y hy hxy
    have hbc : B x ≤ B c := by
      rcases hx.2.eq_or_lt with hh | hh
      · rw [hh]
      have hs := hr.le_slope_of_hasDerivAt hx ⟨h0,le_rfl⟩ hh hd
      rw [slope_def_field,le_div_iff₀ (sub_pos.mpr hh)] at hs
      unfold B
      linarith only [hs]
    have hs : y ∈ segment ℝ x c := by rw [segment_eq_Icc hx.2]; exact ⟨hxy,hy.2⟩
    have he' := hb.ge_on_segment hx ⟨h0,le_rfl⟩ hs
    rwa [min_eq_left hbc] at he'
  have hclip : ∀ x, 0 ≤ x → (F-extension F M c) x = B (min x c) := by
    intro x hx
    rw [Pi.sub_apply,extension]
    rcases le_total x c with h | h
    · rw [max_eq_right h,min_eq_left h,he x ⟨hx,h⟩,he c ⟨h0,le_rfl⟩]
      unfold B
      ring
    · rw [max_eq_left h,min_eq_right h]
      unfold B
      ring
  refine ⟨convex_Ici _,?_⟩
  intro x hx y hy a b ha hb' hab
  have hx' : min x c ∈ Icc 0 c := ⟨le_min hx h0,min_le_right _ _⟩
  have hy' : min y c ∈ Icc 0 c := ⟨le_min hy h0,min_le_right _ _⟩
  have hh := hb.1 hx' hy' ha hb' hab
  have hu := clip_min ha hb' hab x y c
  have hv := hm hh ⟨hh.1.trans hu,min_le_right _ _⟩ hu
  simp only [smul_eq_mul]
  rw [hclip x hx,hclip y hy,hclip _ (add_nonneg (mul_nonneg ha hx) (mul_nonneg hb' hy))]
  exact (hb.2 hx' hy' ha hb' hab).trans hv

theorem splice (hF : Continuous F) (h0 : 0 ≤ c) (he : ∀ x ∈ Icc 0 c, F x = R x)
    (hr : ConcaveOn ℝ (Icc 0 c) R) (hd : HasDerivAt R (-M) c)
    (hl : ∀ x, c < x → R x ≤ F x) (hm : 0 ≤ M)
    (hc : ConvexOn ℝ (Ici c) F) (hf : AntitoneOn F (Ici 0)) (n : ℕ) :
    err F n ≤ F 0/4 + M/8 := by
  let H := extension F M c
  have hs := fun x y hx hy => slope_after hc hd (he c ⟨h0,le_rfl⟩).symm hl (x:=x) (y:=y) hx hy
  have hh : Continuous H := by unfold H extension; fun_prop
  have hsub : Icc (sample 0) (sample n) ⊆ Ici (0:ℝ) := fun _ h => (sample_nonneg _).trans h.1
  have ha := extension_anti hm (hf.mono (Ici_subset_Ici.mpr h0))
  exact split_bound hF.continuousOn hh.continuousOn (hf.mono (fun _ h => h.1)) hm
    ((extension_convex hc hs).subset hsub (convex_Icc _ _)) (ha.antitoneOn _)
    (fun _ _ _ _ h => extension_slope hs h.le)
    ((remainder_concave h0 he hr hd).subset hsub (convex_Icc _ _))

end PlanarAnnulus.Sampling
end
end

-- Quadrature.lean
section


/-!
# Shifted sampling inequality for the inverse of the annulus action
-/
noncomputable section
open Real Set Filter Topology
namespace PlanarAnnulus.Action
open Sampling
variable {K μ T : ℝ} {n : ℕ}

def remainder (K μ : ℝ) := (Y K μ-X K μ)+X K 0

theorem rem_cont (hm : 0 < μ) (hk : μ < K) : Continuous (remainder K μ) :=
  ((Y_cont K μ).sub (X_cont hm.le hk)).add (X_cont le_rfl (hm.trans hk))

theorem rem_early (hm : 0 < μ) (hk : μ < K) (x : ℝ) (hx : x ∈ Icc 0 (G K μ)) :
    remainder K μ x = Y K μ x := by
  simp only [remainder,Pi.add_apply,Pi.sub_apply,X_disk_eq hm.le hk hx.1 hx.2,sub_add_cancel]

theorem rem_above (hm : 0 < μ) (hk : μ < K) (x : ℝ) (hx : 0 ≤ x) :
    Y K μ x ≤ remainder K μ x := by
  simp only [remainder,Pi.add_apply,Pi.sub_apply]
  linarith only [X_disk_upper hm.le hk hx]

theorem rem_convex (hm : 0 < μ) (hk : μ < K) :
    ConvexOn ℝ (Ici (G K μ)) (remainder K μ) := by
  have h := convex_extend (cross_lt hm hk).le (inner_convex hm hk)
    (fun _ hx => inner_nonneg hm hk hx) (by
      intro x hx
      rw [Pi.sub_apply,Y_terminal hk hx, X_end hm.le hk hx, sub_zero])
  exact h.add ((X_disk_convex (hm.trans hk)).subset
    (Ici_subset_Ici.mpr (cross_pos hm hk).le) (convex_Ici _))

theorem rem_anti (hm : 0 < μ) (hk : μ < K) :
    AntitoneOn (remainder K μ) (Ici 0) := by
  have hc := cross_pos hm hk
  have hh : AntitoneOn (Y K μ) (Ici 0) := by
    intro x hx y hy hxy
    exact mul_le_mul_of_nonneg_left (semi_anti (width_pos hk) hx hy hxy) (height_pos hm hk).le
  have ht : AntitoneOn (remainder K μ) (Ici (G K μ)) := by
    apply convex_compact_anti (T:=width K 0) (rem_convex hm hk)
    · exact fun x hx => (Y_nonneg hm hk x).trans (rem_above hm hk x (hc.le.trans hx))
    · intro x hx
      have hT : width K μ ≤ width K 0 :=
        div_le_div_of_nonneg_right (by linarith) Real.pi_pos.le
      simp only [remainder,Pi.add_apply,Pi.sub_apply,Y_terminal hk (hT.trans hx),
        X_end hm.le hk (hT.trans hx),X_end le_rfl (hm.trans hk) hx,sub_zero,add_zero]
  intro x hx y hy hxy
  rcases le_total (G K μ) x with hl | hl
  · exact ht hl (hl.trans hxy) hxy
  rw [rem_early hm hk _ ⟨hx,hl⟩]
  rcases le_total y (G K μ) with hr | hr
  · rw [rem_early hm hk _ ⟨hy,hr⟩]
    exact hh hx hy hxy
  · apply (ht (Set.mem_Ici.mpr le_rfl) hr hr).trans
    rw [rem_early hm hk _ ⟨hc.le,le_rfl⟩]
    exact hh hx hc.le hl

theorem rem_err (hm : 0 < μ) (hk : μ < K) (n : ℕ) :
    err (remainder K μ) n ≤ height K μ/4 + peak K μ/8 := by
  have hc := cross_pos hm hk
  have ht := cross_lt hm hk
  have hv : ConcaveOn ℝ (Icc 0 (G K μ)) (Y K μ) := by
    have hh := (semi_concave (width_pos hk)).subset
      (Icc_subset_Icc le_rfl ht.le) (convex_Icc _ _)
    refine ⟨convex_Icc _ _,?_⟩
    intro x hx y hy a b ha hb hab
    have he := mul_le_mul_of_nonneg_left (hh.2 hx hy ha hb hab) (height_pos hm hk).le
    simp only [smul_eq_mul,Y] at he ⊢
    linarith only [he]
  have hu := splice (rem_cont hm hk) hc.le (rem_early hm hk) hv
    (Y_deriv hk ⟨hc.le,ht⟩) (fun _ hx => rem_above hm hk _ (hc.trans hx).le)
    (peak_nonneg hm hk) (rem_convex hm hk) (rem_anti hm hk) n
  rwa [rem_early hm hk _ ⟨le_rfl,hc.le⟩,Y_zeroth hk] at hu

theorem Y_err (K μ : ℝ) (n : ℕ) :
    err (Y K μ) n = height K μ * err (semi (width K μ)) n := by
  simp only [err,Y,← Finset.mul_sum,intervalIntegral.integral_const_mul]
  ring

theorem x_err (hK : 64 ≤ K) (hm : 0 < μ) (hk : μ < K) (ht : width K μ = sample n) :
    0.458*K - ell n * height K μ - Real.sqrt (π*K/sample n)/4 ≤ 2*err (X K μ) n := by
  have h := rem_err hm hk n
  have hc := (Y_cont K μ).continuousOn (s:=Icc 0 (sample n))
  have hd := (X_cont hm.le hk).continuousOn (s:=Icc 0 (sample n))
  have hh := (X_cont le_rfl (hm.trans hk)).continuousOn (s:=Icc 0 (sample n))
  unfold remainder at h
  rw [err_add (hc.sub hd) hh,err_sub hc hd,Y_err,ht] at h
  have hp := peak_bound hm hk
  rw [ht] at hp
  unfold ell
  linarith only [h,hp,disk_err hK n]

end PlanarAnnulus.Action
end
end

-- Boundary.lean
section



/-!
# Every inverse-width endpoint, and the uniform tail from the phase rows
-/
noncomputable section
open Set Real
namespace PlanarAnnulus.Widths
open _root_.PlanarAnnulus.Action Sampling Endpoints
variable {K μ z a : ℝ} {n : ℕ}

theorem sigma_err (hm : 0 ≤ μ) (hk : μ < K) (ht : width K μ ≤ sample n)
    (he : ∀ j < n, sample j ≤ width K μ) :
    sigma K (samples K) n (μ^2) = 2*err (X K μ) n - n := by
  have hh : (∑ j ∈ Finset.range n, samples K j (μ^2)) =
      ∑ j ∈ Finset.range n, X K μ (sample j) := by
    apply Finset.sum_congr rfl
    intro j hj
    exact (X_apply hm hk ⟨sample_nonneg _,he _ (Finset.mem_range.mp hj)⟩).symm
  rw [sigma,hh,area_err hm hk ht]
  ring

theorem disk_margin (hK : 64 ≤ K) (ht : width K 0 ≤ sample n)
    (he : ∀ j < n, sample j ≤ width K 0) (hn : (n:ℝ) ≤ width K 0 + 3/4) :
    0.108*K < sigma K (samples K) n 0 := by
  have hk : 0 < K := by linarith
  have hh := sigma_err le_rfl hk ht he
  rw [show (0:ℝ)^2 = 0 by norm_num] at hh
  rw [hh]
  have hu : width K 0 ≤ 0.319*K := by
    rw [width,div_le_iff₀ Real.pi_pos]
    linarith only [mul_le_mul_of_nonneg_left (show (3.14:ℝ) ≤ π by linarith [Real.pi_gt_d2]) hk.le,hK]
  linarith only [hK,hu,hn,disk_err hK n]

theorem disk_sigma (hK : 64 ≤ K) (ht : width K 0 ≤ sample n)
    (he : ∀ j < n, sample j ≤ width K 0) (hn : (n:ℝ) ≤ width K 0 + 3/4) :
    2*K/25 < sigma K (samples K) n 0 := by
  linarith only [hK,disk_margin hK ht he hn]

theorem disk_bound (hK : 64 ≤ K) (hl : π*sample n ≤ K) (hu : K < π*sample (n+1)) :
    2*K/25 < sigma K (samples K) (n+1) 0 := by
  have hp := Real.pi_pos
  have ht : sample n ≤ width K 0 := (le_div_iff₀ hp).mpr (by linarith)
  apply disk_sigma hK ((div_le_iff₀ hp).mpr (by linarith))
  · exact fun j hj => (sample_mono (by omega : j ≤ n)).trans ht
  · push_cast
    unfold sample at ht
    linarith

theorem loss_eq (hm : 0 < μ) (hk : μ < K) (ht : width K μ = sample n)
    (hz : z = (K-μ)/K) :
    loss (sample n) (ell n) z * K =
      ell n * height K μ + n + Real.sqrt (π*K/sample n)/4 := by
  have hp := hm.trans hk
  have hT := sample_pos n
  have hπ := Real.pi_pos
  have hz0 : 0 < z := hz.symm ▸ div_pos (sub_pos.mpr hk) hp
  have h1 : 0 ≤ 1-z := by rw [hz]; exact sub_nonneg.mpr ((div_le_one hp).mpr (by linarith))
  have he : z*K = K-μ := by rw [hz,div_mul_cancel₀ _ hp.ne']
  have hw : π*sample n = K-μ := by rw [← ht,width_mul]
  have hheight : Real.sqrt (1-z)*K = height K μ := by
    have hsq : (Real.sqrt (1-z)*K)^2 = height K μ^2 := by
      rw [mul_pow,Real.sq_sqrt h1,height_sq hm hk]
      linarith only [congrArg (fun r : ℝ => r*K) he]
    nlinarith only [hsq,height_pos hm hk,mul_nonneg (Real.sqrt_nonneg (1-z)) hp.le]
  have hpeak : Real.sqrt z*K/sample n = Real.sqrt (π*K/sample n) := by
    have hsq : (Real.sqrt z*K/sample n)^2 = (Real.sqrt (π*K/sample n))^2 := by
      rw [div_pow,mul_pow, Real.sq_sqrt hz0.le, Real.sq_sqrt (by positivity)]
      field_simp
      linarith only [he,hw]
    nlinarith only [hsq,Real.sqrt_nonneg (π*K/sample n),show 0 ≤ Real.sqrt z*K/sample n by positivity]
  have hn : (1-1/(4*sample n))/π*z*K = n := by
    rw [mul_assoc,he,← hw]
    field_simp
    unfold sample
    ring
  unfold loss
  rw [← hn,← hpeak,← hheight]
  ring

theorem many_bound (hK : 64 ≤ K) (hn : 3 ≤ n) (hm : 0 < μ) (hk : μ < K)
    (ht : width K μ = sample n) : 2*K/25 < sigma K (samples K) n (μ^2) := by
  let z := (K-μ)/K
  have hp := hm.trans hk
  have hz : z ∈ Icc 0 1 :=
    ⟨(div_pos (sub_pos.mpr hk) hp).le, (div_le_one hp).mpr (by linarith)⟩
  have he : z*K = π*sample n := by unfold z; rw [div_mul_cancel₀ _ hp.ne', ← ht,width_mul]
  have h := all_endpoints (ℓ:=ell n) hn (show sample n = (n:ℝ)+1/4 from rfl) hK hz he
    (fun h => by rw [h]; exact ell_three) (by
      intro h1 h2
      interval_cases n
      · exact ell_four
      · exact ell_five)
    ell_large
  have hb := mul_lt_mul_of_pos_right h hp
  rw [sub_mul,loss_eq hm hk ht rfl] at hb
  rw [sigma_err hm.le hk ht.le (fun j hj => (sample_mono hj.le).trans ht.ge)]
  linarith only [hb,x_err hK hm hk ht]

theorem row_bound (hK : 64 ≤ K) (hn : 2 ≤ n) (h : π*sample n ≤ K) :
    2*K/25 < sigma K (samples K) n (edge K (sample n)) := by
  by_cases h2 : n = 2
  · subst n; exact two_bound hK
  have ht : width K (K-π*sample n) = sample n := by
    unfold width
    have hπ := Real.pi_pos
    field_simp; ring

  have hp := mul_pos Real.pi_pos (sample_pos n)
  rcases h.eq_or_lt with he | he
  · rw [he,sub_self] at ht
    rw [edge,he,sub_self,zero_pow (by decide)]
    apply disk_sigma hK ht.le (fun _ hj => (sample_mono hj.le).trans ht.ge)
    rw [ht]
    unfold sample
    linarith
  · exact many_bound hK (by omega) (sub_pos.mpr he) (by linarith) ht

theorem all_boundary (K : ℝ) (hK : 64 ≤ K) : Boundary K :=
  ⟨short_bound hK, fun _ hn h => row_bound hK hn h, fun _ _ h₁ h₂ => disk_bound hK h₁ h₂⟩

theorem tail (p : Polar a) (ha : a ∈ Ioo 0 1) (hp : PhaseRows p) : TailCount a p.spec :=
  from_boundary p ha hp all_boundary

end PlanarAnnulus.Widths
end
end

-- PolarExistence.lean
section


/-!
# Constructing and ordering the radial max–min spectrum
The proof explicitly sorts all signed mode labels. Every finite energy cutoff
contains only finitely many labels, by angular and radial lower bounds.
-/
noncomputable section
open Set Real MeasureTheory
namespace PlanarAnnulus
open Radial _root_.PlanarAnnulus.Action

/-- The shooting statement used to give finite upper bounds on the levels. -/
def ActionUpper : Prop :=
  ∀ a ∈ Ioo (0:ℝ) 1, ∀ K : ℝ, 0 < K → ∀ j m : ℕ,
    sample j ≤ A K (a*K) (m:ℝ) →
      ∃ L : ℝ, L < K^2 ∧ L ∈ upperBounds (lowerTests a m j)

namespace Levels

variable {a b u v K z : ℝ} {j m : ℕ} {f g : Fn}

/-- A mode of radial index j obeys λ ≥ a²j²/4. On one cell the barrier
is a linear flux decreasing to zero at its right endpoint. -/
def coercive (a : ℝ) (j : ℕ) := a^2*(j:ℝ)^2/4

theorem cell_lower (ha : a ∈ Ioo 0 1) (hu : a ≤ u) (hv : v ≤ 1) (huv : u ≤ v)
    (hlen : (v-u)*(j:ℝ) ≤ 1) (hf : Test u v f g) (hz : f u = 0) :
    0 ≤ residual u v m (coercive a j) f g := by
  let c := a*(j:ℝ)^2/2
  let Y := fun s => c*(v-s)
  have hp := ha.1
  have hy : Test u v Y (fun _ => -c) := by
    refine ⟨by unfold Y; fun_prop,continuousOn_const,?_⟩
    intro s _
    convert! ((hasDerivAt_id' s).const_sub v).const_mul c using 1
    ring
  have hc : ∀ s ∈ Icc u v, 0 ≤ (m:ℝ)^2 - coercive a j*s^2 - Y s ^ 2 - s*(-c) := by
    intro s hs
    have h0 := hp.trans_le (hu.trans hs.1)
    have h1 := hs.2.trans hv
    have hs2 : s^2 ≤ 1 := by nlinarith
    have hja : 0 ≤ a^2*(j:ℝ)^2 := by positivity
    have hjs : 0 ≤ a*(j:ℝ)^2 := by positivity
    have hj : (v-s)*(j:ℝ) ≤ 1 := by
      exact le_trans (mul_le_mul_of_nonneg_right (by linarith [hs.1]) (by positivity)) hlen
    have hsq : ((v-s)*(j:ℝ))^2 ≤ 1 := by
      have h := mul_nonneg (sub_nonneg.mpr hs.2) (Nat.cast_nonneg (α:=ℝ) j)
      nlinarith
    unfold Y coercive c
    linarith only [sq_nonneg (m:ℝ),mul_le_mul_of_nonneg_right hs2 hja,
      mul_le_mul_of_nonneg_right hsq hja,mul_le_mul_of_nonneg_right (hu.trans hs.1) hjs]
  have h := lower_flux (hp.trans_le hu) huv hf hy hc
  simpa [Y,hz] using h

def point (a : ℝ) (j i : ℕ) := a + (i:ℝ)*(1-a)/j

theorem radial_lower (ha : a ∈ Ioo 0 1) (m j : ℕ) :
    coercive a j ∈ lowerTests a m j := by
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · refine ⟨0,fun f g hf _ => ?_⟩
    rw [residual_eq ha.1 ha.2.le hf]
    norm_num [coercive]
    exact energy_nonneg ha.1 ha.2.le m f g
  refine ⟨fun i => LinearMap.proj (point a j i),?_⟩
  intro f g hf hz
  have hp := ha.1
  have hq := sub_pos.mpr ha.2
  have hjp : 0 < (j:ℝ) := by exact_mod_cast hj
  have hstart : point a j 0 = a := by simp [point]
  have hend : point a j j = 1 := by unfold point; field_simp; ring
  have hm : Monotone (point a j) := by
    intro i k h
    unfold point
    gcongr
  have hu (i : ℕ) : a ≤ point a j i := hstart.ge.trans (hm (Nat.zero_le i))
  have hv (i : ℕ) (hi : i < j) : point a j (i+1) ≤ 1 := (hm hi).trans hend.le
  have hi : ∀ i < j, IntervalIntegrable (defect m (coercive a j) f g) volume
      (point a j i) (point a j (i+1)) := by
    intro i h
    exact (((hf.restrict (hu i) (hv i h)).defect (hp.trans_le (hu i)) m
      (coercive a j))).intervalIntegrable_of_Icc (hm (Nat.le_succ _))
  have he := intervalIntegral.sum_integral_adjacent_intervals hi
  rw [hstart,hend] at he
  rw [Radial.residual,← he]
  apply Finset.sum_nonneg
  intro i h
  have h' := Finset.mem_range.mp h
  have hlen : (point a j (i+1)-point a j i)*(j:ℝ) ≤ 1 := by
    have hh : (point a j (i+1)-point a j i)*(j:ℝ)=1-a := by
      unfold point
      push_cast
      field_simp; ring

    linarith
  exact cell_lower ha (hu i) (hv i h') (hm (Nat.le_succ _)) hlen
    (hf.restrict (hu i) (hv i h')) (hz ⟨i,h'⟩)

theorem disk_lower (hz : 0 ≤ z) (hk : z < K) :
    K-z-z*π ≤ π*G K z := by
  have hp := hz.trans_lt hk
  have hs : 0 ≤ K^2-z^2 := by nlinarith
  have hl : K-z ≤ Real.sqrt (K^2-z^2) := by
    nlinarith [Real.sq_sqrt hs,Real.sqrt_nonneg (K^2-z^2)]
  rw [G,ite_eq_left hk,mul_div_cancel₀ _ Real.pi_pos.ne']
  linarith only [hl,mul_le_mul_of_nonneg_left (Real.arccos_le_pi (z/K)) hz]

theorem disk_upper (hz : 0 ≤ z) (hk : 0 < K) : π*G K z ≤ K := by
  rcases le_or_gt K z with h | h
  · rw [G_terminal h,mul_zero]; exact hk.le
  have h1 := (G_strict_z hk).antitoneOn ⟨le_rfl,hk.le⟩ ⟨hz,h.le⟩ hz
  rw [G_zero hk.le] at h1
  linarith only [(le_div_iff₀ Real.pi_pos).mp h1]

theorem sample_reachable (ha : a ∈ Ioo 0 1) (m j : ℕ) :
    ∃ K : ℝ, 0 < K ∧ sample j ≤ A K (a*K) (m:ℝ) := by
  let K := ((m:ℝ)+(m:ℝ)*π+π*sample j)/(1-a)
  have h0 := ha.1
  have h1 := sub_pos.mpr ha.2
  have hs := Widths.sample_pos j
  have hπ := Real.pi_pos
  have hk : 0 < K := by unfold K; positivity
  have he : K*(1-a) = (m:ℝ)+(m:ℝ)*π+π*sample j := div_mul_cancel₀ _ h1.ne'
  have hm : (m:ℝ) < K := by
    linarith only [he,mul_pos hk h0,mul_nonneg (Nat.cast_nonneg (α:=ℝ) m) hπ.le,mul_pos hπ hs]
  refine ⟨K,hk,?_⟩
  apply le_of_mul_le_mul_left _ hπ
  unfold A
  linarith only [he,disk_lower (Nat.cast_nonneg _) hm,
    disk_upper (Nat.cast_nonneg (α:=ℝ) m) (mul_pos h0 hk)]

def value (a : ℝ) (m j : ℕ) := sSup (lowerTests a m j)

theorem value_spec (hu : ActionUpper) (ha : a ∈ Ioo 0 1) (m j : ℕ) :
    IsLUB (lowerTests a m j) (value a m j) := by
  obtain ⟨K,hk,hA⟩ := sample_reachable ha m j
  obtain ⟨L,_,hL⟩ := hu a ha K hk j m hA
  exact isLUB_csSup ⟨_,radial_lower ha m j⟩ ⟨L,hL⟩

theorem value_lower (hu : ActionUpper) (ha : a ∈ Ioo 0 1) (m j : ℕ) :
    (m:ℝ)^2 ≤ value a m j ∧ coercive a j ≤ value a m j := by
  have h := value_spec hu ha m j
  have hl : ground a m ∈ lowerTests a m j :=
    ⟨0,fun f g hf _ => residual_ground ha hf⟩
  exact ⟨(square_le_ground ha _).trans (h.1 hl),h.1 (radial_lower ha _ _)⟩

abbrev Index := ℤ × ℕ

def level (a : ℝ) (u : Index) := value a u.1.natAbs u.2

theorem sublevels (hu : ActionUpper) (ha : a ∈ Ioo 0 1) (E : ℝ) :
    {u : Index | level a u ≤ E}.Finite := by
  obtain ⟨M,hM⟩ := exists_nat_gt (|E|+1)
  obtain ⟨N,hN⟩ := exists_nat_gt (2*(|E|+1)/a)
  have hf := ((Finset.Icc (-(M:ℤ)) M) ×ˢ Finset.range N).finite_toSet
  apply hf.subset
  rintro ⟨z,j⟩ h
  have he : value a z.natAbs j ≤ E := h
  obtain ⟨h1,h2⟩ := value_lower hu ha z.natAbs j
  unfold coercive at h2
  have hz : (z.natAbs:ℝ) < M := by
    nlinarith only [h1,he,hM,le_abs_self E,sq_nonneg ((z.natAbs:ℝ)-1/2)]
  have hj : (j:ℝ) < N := by
    have hp := ha.1
    apply lt_of_mul_lt_mul_right _ hp.le
    nlinarith only [h2,he,(div_lt_iff₀ hp).mp hN,
      le_abs_self E,sq_nonneg (a*j-1)]
  have hm' : z.natAbs < M := by exact_mod_cast hz
  have hn' : j < N := by exact_mod_cast hj
  exact Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨by omega,by omega⟩,Finset.mem_range.mpr hn'⟩

def key (a : ℝ) (u : Index) : ℝ ×ₗ ℕ := toLex (level a u,Encodable.encode u)
def below (a : ℝ) (u : Index) := {v | key a v < key a u}
def rank (a : ℝ) (u : Index) := (below a u).ncard

theorem rank_lt (hu : ActionUpper) (ha : a ∈ Ioo 0 1) {u v : Index}
    (h : key a u < key a v) : rank a u < rank a v := by
  have hh : below a u ⊂ below a v := by
    refine ⟨fun _ hx => lt_trans hx h,?_⟩
    exact fun h' => lt_irrefl (key a u) (h' (show u ∈ below a v from h))
  have hf : (below a v).Finite := by
    apply (sublevels hu ha (level a v)).subset
    intro x hx
    exact Prod.Lex.monotone_fst (key a x) (key a v) (le_of_lt hx)
  exact Set.ncard_lt_ncard hh hf

theorem rank_inj (hu : ActionUpper) (ha : a ∈ Ioo 0 1) : Function.Injective (rank a) := by
  intro u v h
  rcases lt_trichotomy (key a u) (key a v) with hh | hh | hh
  · exact False.elim ((rank_lt hu ha hh).ne h)
  · exact Encodable.encode_injective (congrArg (fun z : ℝ ×ₗ ℕ => (ofLex z).2) hh)
  · exact False.elim ((rank_lt hu ha hh).ne h.symm)

noncomputable def labels (hu : ActionUpper) (ha : a ∈ Ioo 0 1) : ℕ ≃ Index := by
  letI : Infinite (range (rank a)) := (Set.infinite_range_of_injective (rank_inj hu ha)).to_subtype
  exact (Nat.Subtype.orderIsoOfNat (range (rank a))).toEquiv.trans
    (Equiv.ofInjective (rank a) (rank_inj hu ha)).symm

theorem sorted (hu : ActionUpper) (ha : a ∈ Ioo 0 1) :
    Monotone (fun i => level a (labels hu ha i)) := by
  let : Infinite (range (rank a)) := (Set.infinite_range_of_injective (rank_inj hu ha)).to_subtype
  let iso := Nat.Subtype.orderIsoOfNat (range (rank a))
  have hr (i : ℕ) : rank a (labels hu ha i) = (iso i).val :=
    Equiv.apply_ofInjective_symm (rank_inj hu ha) (iso i)
  intro i j h
  by_contra! hgt
  have hk : key a (labels hu ha j) < key a (labels hu ha i) :=
    Prod.Lex.toLex_lt_toLex.mpr (Or.inl hgt)
  have hlt := rank_lt hu ha hk
  rw [hr,hr] at hlt
  exact (not_lt.mpr (show (iso i).val ≤ (iso j).val from iso.monotone h)) hlt

noncomputable def polar (hu : ActionUpper) (ha : a ∈ Ioo 0 1) : Polar a where
  row := value a
  minmax := value_spec hu ha
  label := labels hu ha
  sorted := sorted hu ha

noncomputable def canonical (hu : ActionUpper) (a : ℝ) : Sequence :=
  if ha : a ∈ Ioo (0:ℝ) 1 then (polar hu ha).spec else 0

theorem canonical_family (hu : ActionUpper) : PolarFamily (canonical hu) := by
  intro a ha
  exact ⟨polar hu ha,by rw [canonical,dite_eq_left ha]⟩

theorem phaseRows (hu : ActionUpper) (ha : a ∈ Ioo 0 1) (p : Polar a) : PhaseRows p := by
  intro K hk j m h
  obtain ⟨L,hL,hb⟩ := hu a ha K hk j m h
  exact ((p.minmax m j).2 hb).trans_lt hL

theorem polar_tail (hu : ActionUpper) (ha : a ∈ Ioo 0 1) (p : Polar a) : TailCount a p.spec :=
  Widths.tail p ha (phaseRows hu ha p)

end Levels
end PlanarAnnulus
end
end

-- First.lean
section


/-!
# Standalone conclusions about the first positive mode
These require no estimate at high indices and no finite interval certificates.
-/
noncomputable section
open Set Filter Topology
namespace PlanarAnnulus
open Disk Radial

def firstScaled (a : ℝ) := D a * ground a 1

theorem firstScaled_pos {a : ℝ} (ha : a ∈ Ioo 0 1) : 0 < firstScaled a := by
  have hp : 1 ≤ ground a 1 := by simpa using square_le_ground ha 1
  exact mul_pos (D_pos ha) (zero_lt_one.trans_le hp)

theorem firstScaled_upper {a : ℝ} (ha : a ∈ Ioo 0 1) :
    firstScaled a ≤ alpha^2 - a^2 * alpha^2 := by
  have h := mul_le_mul_of_nonneg_left (disk_upper ha) (D_pos ha).le
  unfold firstScaled
  unfold D at h ⊢
  linarith only [h]

theorem firstScaled_strict {a : ℝ} (ha : a ∈ Ioo 0 1) : firstScaled a < alpha^2 := by
  have ha0 := ha.1
  have hα := alpha_pos
  have hp : 0 < a^2 * alpha^2 := by positivity
  linarith only [firstScaled_upper ha,hp]

theorem firstScaled_decreasing : StrictAntiOn firstScaled (Ioo 0 1) := by
  intro a ha b hb hab
  have hd : D b < D a := by unfold D; nlinarith [ha.1]
  have hp : 1 ≤ ground b 1 := by simpa using square_le_ground hb 1
  exact (mul_lt_mul_of_pos_right hd (zero_lt_one.trans_le hp)).trans_le
    (mul_le_mul_of_nonneg_left (ground_antitone 1 ha hb hab.le) (D_pos ha).le)

theorem firstScaled_disk_limit : Tendsto firstScaled (𝓝[>] (0:ℝ)) (𝓝 (alpha^2)) := by
  have hc : Continuous D := by unfold D; fun_prop
  have hd : Tendsto D (𝓝[>] (0:ℝ)) (𝓝 1) := by
    simpa [D] using (hc.continuousWithinAt (x:=(0:ℝ)) (s:=Ioi 0)).tendsto
  simpa [firstScaled] using! hd.mul disk_limit

theorem firstScaled_thin_limit : Tendsto firstScaled (𝓝[<] (1:ℝ)) (𝓝 0) := by
  have hc : Continuous (fun a => alpha^2-a^2*alpha^2) := by fun_prop
  have hu : Tendsto (fun a => alpha^2-a^2*alpha^2) (𝓝[<] (1:ℝ)) (𝓝 0) := by
    simpa using (hc.continuousWithinAt (x:=(1:ℝ)) (s:=Iio 1)).tendsto
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu
  · filter_upwards [Ioo_mem_nhdsLT (show (0:ℝ) < 1 by norm_num)] with a ha
    exact (firstScaled_pos ha).le
  · filter_upwards [Ioo_mem_nhdsLT (show (0:ℝ) < 1 by norm_num)] with a ha
    exact firstScaled_upper ha

theorem sharp_first :
    IsGLB ((fun a => 4 - firstScaled a) '' Ioo (0:ℝ) 1) (4 - alpha^2) := by
  constructor
  · rintro _ ⟨a,ha,rfl⟩
    linarith only [firstScaled_strict ha]
  · intro x hx
    refine ge_of_tendsto (f:=fun a => 4 - firstScaled a)
      (tendsto_const_nhds.sub firstScaled_disk_limit) ?_
    filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ) < 1 by norm_num)] with a ha
    exact hx ⟨a,ha,rfl⟩

theorem polar_first_pair {a : ℝ} (ha : a ∈ Ioo 0 1) (p : Polar a) :
    p.spec 1 = p.spec 2 ∧ D a * p.spec 1 < alpha^2 := by
  have h₂ : p.spec 2 ≤ ground a 1 := by simpa using p.ground_rank ha 1
  have h₁ := p.first ha
  exact ⟨le_antisymm ((p.ordered ha).mono (by decide)) (h₂.trans_eq h₁.symm),
    by rw [h₁]; exact firstScaled_strict ha⟩

theorem polar_first_surplus {a : ℝ} (ha : a ∈ Ioo 0 1) (p : Polar a) :
    surplus a p.spec (p.spec 1) = 1 - firstScaled a/4 := by
  have h1 := (p.low ha).first
  rw [surplus_first (p.ordered ha) (zero_lt_one.trans_le h1), p.first ha]
  rfl

end PlanarAnnulus


namespace PlanarAnnulus.Disk
open Finset (sum_range_succ)

/-- A monomial is n-Lipschitz on the positive unit interval. -/
theorem unit_power_error {x y : ℝ} (hx : 0 ≤ x) (h : x ≤ y) (hy : y ≤ 1) (n : ℕ) :
    y^n-x^n ≤ (n:ℝ)*(y-x) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hp := sub_nonneg.mpr h
    have ha : y^n ≤ 1 := pow_le_one₀ (hx.trans h) hy
    have hb := mul_le_mul_of_nonneg_left ih hx
    have hc := mul_le_mul_of_nonneg_right ha hp
    have hd := mul_le_of_le_one_left (mul_nonneg (Nat.cast_nonneg (α:=ℝ) n) hp)
      (h.trans hy)
    rw [pow_succ,pow_succ]
    push_cast
    linarith only [hb,hc,hd]

set_option maxHeartbeats 1800000 in
theorem derivative_lower_decimal {x : ℝ} (hx : x^2 ≤ 3.389957716670) : 0 < J' x := by
  let y := x^2/4
  let b : ℝ := 3.389957716670/4
  have h0 : 0 ≤ y := by unfold y; positivity
  have h1 : y ≤ b := by unfold y b; linarith
  have hb : b ≤ 1 := by norm_num [b]
  have hy : y ∈ Icc (0:ℝ) 1 := ⟨h0,h1.trans hb⟩
  have hlo := (coef_anti 0 hy).alternating_series_le_tendsto (coef_sum 0 y) 5
  have hhi := (coef_anti 1 hy).tendsto_le_alternating_series (coef_sum 1 y) 5
  have h2 := unit_power_error h0 h1 hb 2
  have h4 := unit_power_error h0 h1 hb 4
  have h6 := unit_power_error h0 h1 hb 6
  have h8 := unit_power_error h0 h1 hb 8
  have h3 : y^3 ≤ b^3 := by gcongr
  have h5 : y^5 ≤ b^5 := by gcongr
  have h7 : y^7 ≤ b^7 := by gcongr
  have h9 : y^9 ≤ b^9 := by gcongr
  have h10 : y^10 ≤ b^10 := by gcongr
  norm_num [coef,sum_range_succ,Nat.factorial] at hlo hhi
  norm_num [b] at h1 h2 h3 h4 h5 h6 h7 h8 h9 h10
  change 0 < T 0 y - T 1 y/2
  linarith only [hlo,hhi,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10]

set_option maxHeartbeats 1800000 in
theorem root_square_decimal : 3.389957716670 < alpha^2 ∧ alpha^2 < 3.389957716673 := by
  constructor
  · exact lt_of_not_ge fun h => (derivative_lower_decimal h).ne' alpha_spec.1.1.2
  by_contra! h
  let c : ℝ := 3.389957716673
  have hc : 0 < c := by norm_num [c]
  have hx : Real.sqrt c ∈ Ioc 0 alpha :=
    ⟨Real.sqrt_pos.mpr hc,(Real.sqrt_le_iff).mpr ⟨alpha_spec.1.1.1.le,h⟩⟩
  have hα := J'_initial hx
  rw [J',Real.sq_sqrt hc.le] at hα
  have hb : c/4 ∈ Icc (0:ℝ) 1 := by norm_num [c]
  have hlo := (coef_anti 1 hb).alternating_series_le_tendsto (coef_sum 1 (c/4)) 5
  have hhi := (coef_anti 0 hb).tendsto_le_alternating_series (coef_sum 0 (c/4)) 5
  norm_num [c,coef,sum_range_succ,Nat.factorial] at hlo hhi hα
  linarith only [hlo,hhi,hα]

theorem coefficient_decimal :
    0.610042283327 < 4-alpha^2 ∧ 4-alpha^2 < 0.610042283330 := by
  constructor <;> linarith only [root_square_decimal.1,root_square_decimal.2]

end PlanarAnnulus.Disk

namespace PlanarAnnulus.Disk

/-- The sharp coefficient uses the first positive critical point of the
usual real-axis Bessel function from Mathlib. -/
theorem first_bessel_critical :
    IsLeast {x : ℝ | 0 < x ∧
      deriv (fun t : ℝ => (Complex.besselJ 1 (t:ℂ)).re) x = 0} alpha := by
  have he : (fun t : ℝ => (Complex.besselJ 1 (t:ℂ)).re) = J := by
    funext t
    exact congrArg Complex.re (J_complex t).symm
  rw [he]
  exact first_zero_deriv

end PlanarAnnulus.Disk

end
end

-- Hartley.lean
section


/-!
# Real periodic angular modes
The signed Hartley basis cos(z θ)+sin(z θ) treats z=0 and the two angular
signs uniformly. Its Parseval identity follows from the complex Fourier one.
-/
noncomputable section
open Real Set Filter Topology MeasureTheory
namespace PlanarAnnulus.Fourier

def period := 2*π
def angles := Icc (0:ℝ) period
def avg (f : ℝ → ℝ) := (∫ t in (0:ℝ)..period, f t)/period
def H (z : ℤ) (t : ℝ) := Real.cos (z*t)+Real.sin (z*t)
def coeff (f : ℝ → ℝ) (z : ℤ) := avg (fun t => H z t*f t)
def sqAvg (f : ℝ → ℝ) := avg (fun t => (f t)^2)

variable {f g : ℝ → ℝ} {x : ℝ}

theorem period_pos : 0 < period := by unfold period; positivity
theorem H_cont (z : ℤ) : Continuous (H z) := by unfold H; fun_prop
theorem H_zero (z : ℤ) : H z 0 = 1 := by simp [H]
theorem H_end (z : ℤ) : H z period = 1 := by
  have hs := Real.sin_add_int_mul_two_pi 0 z
  simp only [zero_add, Real.sin_zero] at hs
  rw [H,period,Real.cos_int_mul_two_pi,hs,add_zero]

theorem H_deriv (z : ℤ) (t : ℝ) :
    HasDerivAt (H z) ((z:ℝ)*H (-z) t) t := by
  have hd := (hasDerivAt_id' t).const_mul (z:ℝ)
  convert! hd.cos.add hd.sin using 1
  simp only [H,Int.cast_neg,neg_mul,Real.cos_neg,Real.sin_neg]
  ring

theorem avg_add (hf : ContinuousOn f angles) (hg : ContinuousOn g angles) :
    avg (fun t => f t+g t) = avg f + avg g := by
  unfold avg
  rw [intervalIntegral.integral_add (hf.intervalIntegrable_of_Icc period_pos.le)
    (hg.intervalIntegrable_of_Icc period_pos.le),add_div]

theorem avg_sub (hf : ContinuousOn f angles) (hg : ContinuousOn g angles) :
    avg (fun t => f t-g t) = avg f - avg g := by
  unfold avg
  rw [intervalIntegral.integral_sub (hf.intervalIntegrable_of_Icc period_pos.le)
    (hg.intervalIntegrable_of_Icc period_pos.le),sub_div]

theorem avg_scale (c : ℝ) (f : ℝ → ℝ) : avg (fun t => c*f t) = c*avg f := by
  rw [avg,avg,intervalIntegral.integral_const_mul,mul_div_assoc]

theorem avg_congr (he : EqOn f g angles) : avg f = avg g := by
  unfold avg
  congr 1
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le period_pos.le]
  exact he

theorem avg_zero : avg (fun _ => 0) = 0 := by simp [avg]

theorem avg_sin (z : ℤ) : avg (fun t => Real.sin (z*t)) = 0 := by
  by_cases h : z = 0
  · simp [h,avg]
  have hn : (z:ℝ) ≠ 0 := by exact_mod_cast h
  rw [avg,intervalIntegral.integral_comp_mul_left Real.sin hn,integral_sin,
    mul_zero,Real.cos_zero,period,Real.cos_int_mul_two_pi]
  simp

theorem avg_cos (z : ℤ) : avg (fun t => Real.cos (z*t)) = if z=0 then 1 else 0 := by
  by_cases h : z = 0
  · have hp := period_pos
    simp [h,avg,div_self hp.ne']
  have hn : (z:ℝ) ≠ 0 := by exact_mod_cast h
  have hs := Real.sin_add_int_mul_two_pi 0 z
  simp only [zero_add,Real.sin_zero] at hs
  rw [avg,intervalIntegral.integral_comp_mul_left Real.cos hn,integral_cos,
    mul_zero,Real.sin_zero,period,hs,ite_eq_right h]
  simp

theorem H_orth (z w : ℤ) : avg (fun t => H z t*H w t) = if z=w then 1 else 0 := by
  have he : (fun t => H z t*H w t) =
      (fun t => Real.cos (((z-w:ℤ):ℝ)*t)+Real.sin (((z+w:ℤ):ℝ)*t)) := by
    funext t
    rw [Int.cast_sub,Int.cast_add,sub_mul,add_mul,Real.cos_sub,Real.sin_add,H,H]
    ring
  rw [he,avg_add (by fun_prop) (by fun_prop),avg_cos,avg_sin,add_zero]
  simp only [sub_eq_zero]

def Cc (f : ℝ → ℝ) (z : ℤ) := avg (fun t => Real.cos (z*t)*f t)
def Sc (f : ℝ → ℝ) (z : ℤ) := avg (fun t => Real.sin (z*t)*f t)

theorem trig_coeff (hf : ContinuousOn f angles) (z : ℤ) :
    coeff f z = Cc f z+Sc f z ∧ coeff f (-z) = Cc f z-Sc f z := by
  have hc : ContinuousOn (fun t => Real.cos (z*t)*f t) angles := by fun_prop
  have hs : ContinuousOn (fun t => Real.sin (z*t)*f t) angles := by fun_prop
  unfold coeff Cc Sc
  simp only [H,Int.cast_neg,neg_mul,Real.cos_neg,Real.sin_neg,← sub_eq_add_neg,add_mul,sub_mul]
  exact ⟨avg_add hc hs,avg_sub hc hs⟩

theorem fourier_formula (hf : ContinuousOn f angles) (z : ℤ) :
    fourierCoeffOn period_pos (fun t => (f t : ℂ)) z =
      (Cc f z : ℂ)-(Sc f z : ℂ)*Complex.I := by
  have hp := Real.pi_pos
  have he : (fun t : ℝ => fourier (-z) (t : AddCircle (period-0)) • (f t : ℂ)) =
      fun t => ((Real.cos (z*t)*f t : ℝ) : ℂ)-((Real.sin (z*t)*f t : ℝ) : ℂ)*Complex.I := by
    funext t
    rw [fourier_coe_apply,smul_eq_mul]
    have harg : 2*(π:ℂ)*Complex.I*(-z:ℤ)*t/((period-0:ℝ) : ℂ) =
        ((-((z:ℝ)*t):ℝ) : ℂ)*Complex.I := by
      unfold period
      push_cast
      have hn : (π:ℂ) ≠ 0 := by exact_mod_cast hp.ne'
      field_simp; ring

    rw [harg,Complex.exp_ofReal_mul_I,Real.cos_neg,Real.sin_neg]
    push_cast
    ring
  have hC : ContinuousOn (fun t => ((Real.cos (z*t)*f t : ℝ) : ℂ)) angles := by fun_prop
  have hS : ContinuousOn (fun t => ((Real.sin (z*t)*f t : ℝ) : ℂ)*Complex.I) angles := by fun_prop
  rw [fourierCoeffOn_eq_integral,he,
    intervalIntegral.integral_sub (hC.intervalIntegrable_of_Icc period_pos.le)
      (hS.intervalIntegrable_of_Icc period_pos.le),intervalIntegral.integral_mul_const,
    intervalIntegral.integral_ofReal,intervalIntegral.integral_ofReal]
  unfold Cc Sc avg
  rw [Complex.real_smul,sub_zero]
  push_cast
  ring

theorem coeff_pair (hf : ContinuousOn f angles) (z : ℤ) :
    (coeff f z)^2+(coeff f (-z))^2 =
      2 * ‖fourierCoeffOn period_pos (fun t => (f t : ℂ)) z‖^2 := by
  rw [(trig_coeff hf z).1,(trig_coeff hf z).2,fourier_formula hf,Complex.sq_norm,
    Complex.normSq_apply]
  simp; ring


theorem parseval (hf : ContinuousOn f angles) :
    HasSum (fun z : ℤ => (coeff f z)^2) (sqAvg f) := by
  have hc : ContinuousOn (fun t => (f t : ℂ)) (Icc 0 period) := by
    exact Complex.continuous_ofReal.comp_continuousOn hf
  have hl : MemLp (fun t => (f t : ℂ)) 2 (volume.restrict (Ioc 0 period)) := by
    apply (memLp_two_iff_integrable_sq_norm
      ((hc.mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc)).mpr
    exact ((hc.norm.pow 2).intervalIntegrable_of_Icc period_pos.le).1
  have hh := (hasSum_sq_fourierCoeffOn period_pos hl).mul_left (2:ℝ)
  have hp : HasSum (fun z : ℤ => (coeff f z)^2+(coeff f (-z))^2) (2*sqAvg f) := by
    simp only [coeff_pair hf, sqAvg, avg]
    simpa [smul_eq_mul,div_eq_inv_mul,Complex.norm_real,Real.norm_eq_abs] using hh
  have hs : Summable (fun z : ℤ => (coeff f z)^2) :=
    Summable.of_nonneg_of_le (fun _ => sq_nonneg _) (fun _ => le_add_of_nonneg_right (sq_nonneg _))
      hp.summable
  have hr := (Equiv.neg ℤ).hasSum_iff.mpr hs.hasSum
  have he := (hs.hasSum.add hr).unique hp
  apply hs.hasSum_iff.mpr
  linarith only [he]

theorem coeff_deriv (hf : ContinuousOn f angles) (hg : ContinuousOn g angles)
    (hd : ∀ t ∈ Ioo 0 period, HasDerivAt f (g t) t) (he : f period = f 0) (z : ℤ) :
    coeff g z = -(z:ℝ)*coeff f (-z) := by
  let p := fun t => H z t*f t
  let Z := fun t => (z:ℝ)*(H (-z) t*f t)
  let W := fun t => H z t*g t
  have hc : ContinuousOn p angles := (H_cont z).continuousOn.mul hf
  have hz : ContinuousOn Z angles := continuousOn_const.mul ((H_cont _).continuousOn.mul hf)
  have hw : ContinuousOn W angles := (H_cont z).continuousOn.mul hg
  have hp : ∀ t ∈ Ioo 0 period, HasDerivAt p (Z t+W t) t := by
    intro t ht
    convert! (H_deriv z t).mul (hd t ht) using 1
    unfold Z W
    ring
  have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (f':=fun t => Z t+W t)
    period_pos.le hc hp ((hz.add hw).intervalIntegrable_of_Icc period_pos.le)
  rw [intervalIntegral.integral_add (hz.intervalIntegrable_of_Icc period_pos.le)
    (hw.intervalIntegrable_of_Icc period_pos.le)] at hi
  unfold p Z W at hi
  rw [intervalIntegral.integral_const_mul,H_end,H_zero,he] at hi
  unfold coeff avg
  have hper := period_pos
  field_simp
  linarith only [hi]

theorem parseval_deriv (hf : ContinuousOn f angles) (hg : ContinuousOn g angles)
    (hd : ∀ t ∈ Ioo 0 period, HasDerivAt f (g t) t) (he : f period = f 0) :
    HasSum (fun z : ℤ => (z.natAbs:ℝ)^2*(coeff f z)^2) (sqAvg g) := by
  have hh := (Equiv.neg ℤ).hasSum_iff.mpr (parseval hg)
  apply hh.congr_fun
  intro z
  change _ = (coeff g (-z))^2
  rw [coeff_deriv hf hg hd he,neg_neg,Int.cast_neg,neg_neg,mul_pow]
  simp only [Nat.cast_natAbs,Int.cast_abs,sq_abs]

end PlanarAnnulus.Fourier
end
end

-- RadialBilin.lean
section


/-!
# Radial negative directions from the max–min problem
The derivative representative is immaterial, since two representatives agree
at every interior point. Extension of a linear functional is purely algebraic.
-/
noncomputable section
open Real Set Filter Topology MeasureTheory
namespace PlanarAnnulus.Fourier
open Radial

variable {a E : ℝ} {m j k : ℕ}

def Core (a : ℝ) : Submodule ℝ Fn where
  carrier := {f | ∃ g, Test a 1 f g}
  zero_mem' := ⟨0,continuousOn_const,continuousOn_const,fun x _ => hasDerivAt_const x 0⟩
  add_mem' := by
    rintro f g ⟨r,hr⟩ ⟨s,hs⟩
    exact ⟨r+s,hr.value.add hs.value,hr.slope.add hs.slope,
      fun x hx => (hr.deriv x hx).add (hs.deriv x hx)⟩
  smul_mem' := by
    rintro c f ⟨r,hr⟩
    exact ⟨c • r,continuousOn_const.mul hr.value,continuousOn_const.mul hr.slope,
      fun x hx => (hr.deriv x hx).const_mul c⟩

def slopeOf (f : Core a) : Fn := Classical.choose
  (show ∃ g, Test a 1 f.val g from f.property)

theorem coreTest (f : Core a) : Test a 1 f.val (slopeOf f) :=
  Classical.choose_spec (show ∃ g, Test a 1 f.val g from f.property)

theorem slope_add (u v : Core a) {s : ℝ} (hs : s ∈ Ioo a 1) :
    slopeOf (u+v) s = slopeOf u s+slopeOf v s :=
  ((coreTest (u+v)).deriv s hs).unique (((coreTest u).deriv s hs).add ((coreTest v).deriv s hs))

theorem slope_scale (c : ℝ) (u : Core a) {s : ℝ} (hs : s ∈ Ioo a 1) :
    slopeOf (c • u) s = c*slopeOf u s :=
  ((coreTest (c • u)).deriv s hs).unique (((coreTest u).deriv s hs).const_mul c)

def mixed (m : ℕ) (E : ℝ) (u v : Core a) (s : ℝ) :=
  s*slopeOf u s*slopeOf v s + ((m:ℝ)^2/s - E*s)*u.val s*v.val s

def pairing (m : ℕ) (E : ℝ) (u v : Core a) := ∫ s in a..1, mixed m E u v s

theorem mixed_cont (ha : a ∈ Ioo 0 1) (m : ℕ) (E : ℝ) (u v : Core a) :
    ContinuousOn (mixed m E u v) (Icc a 1) := by
  have hu := coreTest u
  have hv := coreTest v
  have hd : ContinuousOn (fun s : ℝ => (m:ℝ)^2/s) (Icc a 1) :=
    continuousOn_const.div continuousOn_id (fun _ h => (ha.1.trans_le h.1).ne')
  exact ((continuousOn_id.mul hu.slope).mul hv.slope).add
    (((hd.sub (continuousOn_const.mul continuousOn_id)).mul hu.value).mul hv.value)

theorem pairing_symm (m : ℕ) (E : ℝ) (u v : Core a) : pairing m E u v = pairing m E v u := by
  unfold pairing
  apply intervalIntegral.integral_congr
  intro s _
  unfold mixed
  ring

theorem pairing_add (ha : a ∈ Ioo 0 1) (m : ℕ) (E : ℝ) (u v w : Core a) :
    pairing m E (u+v) w = pairing m E u w+pairing m E v w := by
  unfold pairing
  rw [← intervalIntegral.integral_add ((mixed_cont ha m E u w).intervalIntegrable_of_Icc ha.2.le)
    ((mixed_cont ha m E v w).intervalIntegrable_of_Icc ha.2.le)]
  apply intervalIntegral.integral_congr_Ioo_of_le ha.2.le
  intro s hs
  simp only [mixed,slope_add u v hs,Submodule.coe_add,Pi.add_apply]
  ring

theorem pairing_mul (ha : a ∈ Ioo 0 1) (m : ℕ) (E c : ℝ) (u w : Core a) :
    pairing m E (c • u) w = c • pairing m E u w := by
  unfold pairing
  rw [smul_eq_mul,← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr_Ioo_of_le ha.2.le
  intro s hs
  simp only [mixed,slope_scale c u hs,Submodule.coe_smul,Pi.smul_apply,smul_eq_mul]
  ring

def radialForm (ha : a ∈ Ioo 0 1) (m : ℕ) (E : ℝ) : Core a →ₗ[ℝ] Core a →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ (pairing m E) (pairing_add ha m E) (pairing_mul ha m E)
    (fun u v w => by rw [pairing_symm,pairing_add ha,pairing_symm m E v,pairing_symm m E w])
    (fun c u v => by rw [pairing_symm,pairing_mul ha,pairing_symm m E v])

theorem form_residual (ha : a ∈ Ioo 0 1) (u : Core a) (g : Fn) (hg : Test a 1 u.val g) :
    radialForm ha m E u u = residual a 1 m E u.val g := by
  change pairing m E u u = _
  unfold pairing Radial.residual
  apply intervalIntegral.integral_congr_Ioo_of_le ha.2.le
  intro s hs
  have he := ((coreTest u).deriv s hs).unique (hg.deriv s hs)
  unfold mixed defect form dens
  rw [he]
  ring

def Negative {V : Type} [AddCommGroup V] [Module ℝ V]
    (B : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (u : Fin j → V) : Prop :=
  (∀ i, B (u i) (u i) < 0) ∧ ∀ i k, i ≠ k → B (u i) (u k) = 0

theorem negative_basis (p : Polar a) (ha : a ∈ Ioo 0 1)
    (h : ∀ i < j, p.row m i < E) :
    ∃ u : Fin j → Core a, Negative (radialForm ha m E) u := by
  induction j with
  | zero => exact ⟨Fin.elim0,fun i => Fin.elim0 i,fun i => Fin.elim0 i⟩
  | succ j ih =>
    obtain ⟨u,hu,horth⟩ := ih (fun i hi => h _ (by omega))
    let B := radialForm ha m E
    choose L hL using fun i => (B (u i)).exists_extend
    have hn : ∃ v : Core a, B v v < 0 ∧ ∀ i, B (u i) v = 0 := by
      by_contra! hnone
      have he : E ∈ lowerTests a m j := by
        refine ⟨L,?_⟩
        intro f g hf hz
        let v : Core a := ⟨f,g,hf⟩
        rw [← form_residual ha v g hf]
        by_contra! hv
        obtain ⟨i,hi⟩ := hnone v hv
        apply hi
        rw [← hL i]
        exact hz i
      exact (h j (Nat.lt_succ_self _)).not_ge ((p.minmax m j).1 he)
    obtain ⟨v,hv,he⟩ := hn
    refine ⟨Fin.cons v u,?_,?_⟩
    · intro i
      cases i using Fin.cases with
      | zero => simpa using hv
      | succ i => simpa using hu i
    · intro i l hil
      cases i using Fin.cases with
      | zero =>
        cases l using Fin.cases with
        | zero => exact False.elim (hil rfl)
        | succ l =>
          have hh : B v (u l) = B (u l) v := pairing_symm _ _ _ _
          simpa using hh.trans (he l)
      | succ i =>
        cases l using Fin.cases with
        | zero => simpa using he i
        | succ l => simpa using horth i l (fun h => hil (congrArg Fin.succ h))

theorem negative_intersection {V : Type} [AddCommGroup V] [Module ℝ V]
    {B : V →ₗ[ℝ] V →ₗ[ℝ] ℝ} {u : Fin (k+1) → V} (hn : Negative B u)
    (L : Fin k → (V →ₗ[ℝ] ℝ)) :
    ∃ v : V, (∀ i, L i v = 0) ∧ B v v < 0 := by
  let t : Fin (k+1) → Fin k → ℝ := fun j i => L i (u j)
  have hd : ¬LinearIndependent ℝ t := by
    intro h
    have hh := h.fintype_card_le_finrank
    simp only [Module.finrank_pi,Fintype.card_fin] at hh
    omega
  obtain ⟨c,hc,j,hj⟩ := Fintype.not_linearIndependent_iff.mp hd
  let v := ∑ i, c i • u i
  refine ⟨v,?_,?_⟩
  · intro i
    have hh := congrFun hc i
    simpa [v,t,map_sum,Finset.sum_apply] using hh
  · have he : B v v = ∑ i, (c i)^2 * B (u i) (u i) := by
      unfold v
      rw [LinearMap.map_sum₂]
      apply Finset.sum_congr rfl
      intro i _
      rw [LinearMap.map_smul₂,map_sum,Finset.sum_eq_single i]
      · rw [map_smul,smul_eq_mul,smul_eq_mul]
        ring
      · intro l _ hli
        rw [map_smul,hn.2 i l hli.symm,smul_zero]
      · simp
    rw [he]
    have hh : ∀ i, (c i)^2 * B (u i) (u i) ≤ 0 :=
      fun i => mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) (hn.1 i).le
    have hneg := mul_neg_of_pos_of_neg (sq_pos_of_ne_zero hj) (hn.1 j)
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
    exact add_neg_of_neg_of_nonpos hneg (Finset.sum_nonpos (fun i _ => hh i))

end PlanarAnnulus.Fourier
end
end

-- Separated.lean
section


/-!
# The max–min principle for an orthogonal angular decomposition
Every multiplicity is counted by the sorted signed labels.
-/
noncomputable section
open Real Set Filter Topology MeasureTheory
namespace PlanarAnnulus.Fourier
open Radial

variable {a E : ℝ} {m j k : ℕ}

theorem row_reaches (p : Polar a) (ha : a ∈ Ioo 0 1) (m : ℕ) (E : ℝ) :
    ∃ j : ℕ, E ≤ p.row m j := by
  obtain ⟨n,hn⟩ := exists_nat_gt (2*(|E|+1)/a)
  have hh := (div_lt_iff₀ ha.1).mp hn
  refine ⟨n,le_trans ?_ ((p.minmax m n).1 (Levels.radial_lower ha m n))⟩
  unfold Levels.coercive
  nlinarith only [hh,le_abs_self E,sq_nonneg (a*n-1)]

open Classical in
def stop (p : Polar a) (ha : a ∈ Ioo 0 1) (m : ℕ) (E : ℝ) :=
  Nat.find (row_reaches p ha m E)

theorem stop_upper (p : Polar a) (ha : a ∈ Ioo 0 1) (m : ℕ) (E : ℝ) :
    E ≤ p.row m (stop p ha m E) := by
  classical
  exact Nat.find_spec (row_reaches p ha m E)

theorem lt_stop (p : Polar a) (ha : a ∈ Ioo 0 1) :
    j < stop p ha m E ↔ p.row m j < E := by
  classical
  constructor
  · exact fun h => lt_of_not_ge (Nat.find_min (row_reaches p ha m E) h)
  · exact fun h => lt_of_not_ge fun h' => h.not_ge
      ((stop_upper p ha _ _).trans (p.row_radial_mono m h'))

theorem lower_below (p : Polar a) (ha : a ∈ Ioo 0 1) (h : E < p.row m j) :
    ∃ L : Fin j → (Core a →ₗ[ℝ] ℝ), ∀ u : Core a,
      (∀ i, L i u = 0) → 0 ≤ radialForm ha m E u u := by
  obtain ⟨b,⟨L,hL⟩,hb,_⟩ := (p.minmax m j).exists_between h
  refine ⟨fun i => (L i).comp (Core a).subtype,?_⟩
  intro u hu
  have ht := coreTest u
  have hh := hL u.val _ ht hu
  rw [form_residual ha u _ ht,residual_eq ha.1 ha.2.le ht]
  rw [residual_eq ha.1 ha.2.le ht] at hh
  linarith only [hh,mul_le_mul_of_nonneg_right hb.le (mass_nonneg ha.1 ha.2.le u.val)]

variable {V : Type} [AddCommGroup V] [Module ℝ V]

/-- The max–min test at level k uses k arbitrary linear constraints. -/
def fullLower (Q : ℝ → V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (k : ℕ) : Set ℝ :=
  {E | ∃ L : Fin k → (V →ₗ[ℝ] ℝ), ∀ u : V, (∀ i, L i u = 0) → 0 ≤ Q E u u}

structure Separation (ha : a ∈ Ioo 0 1) (Q : ℝ → V →ₗ[ℝ] V →ₗ[ℝ] ℝ) where
  mode : ℤ → Core a → V
  coord : ℤ → V →ₗ[ℝ] Core a
  orth : ∀ E z w u v, Q E (mode z u) (mode w v) =
    if z=w then radialForm ha z.natAbs E u v else 0
  total : ∀ E v, (∀ z : ℤ, 0 ≤ radialForm ha z.natAbs E (coord z v) (coord z v)) →
    0 ≤ Q E v v

namespace Separation
variable {ha : a ∈ Ioo 0 1} {Q : ℝ → V →ₗ[ℝ] V →ₗ[ℝ] ℝ}

theorem lower (d : Separation ha Q) (p : Polar a) (h : E < p.spec k) :
    E ∈ fullLower Q k := by
  let n := fun z : ℤ => stop p ha z.natAbs (p.spec k)
  choose L hL using fun z : ℤ =>
    lower_below p ha (h.trans_le (stop_upper p ha z.natAbs (p.spec k)))
  let B := fun u : ℤ × ℕ =>
    if hj : u.2 < n u.1 then (L u.1 ⟨u.2,hj⟩).comp (d.coord u.1) else 0
  refine ⟨fun i => B (p.label i.val),?_⟩
  intro v hv
  apply d.total
  intro z
  apply hL z
  intro i
  have hidx : p.label.symm (z,i.val) < k := by
    have he : p.spec (p.label.symm (z,i.val)) < p.spec k := by
      rw [p.at_label]
      exact (lt_stop p ha).mp i.isLt
    exact lt_of_not_ge (fun h' => he.not_ge (p.sorted h'))
  have hb := hv ⟨_,hidx⟩
  change B (p.label (p.label.symm (z,i.val))) v = 0 at hb
  rw [p.label.apply_symm_apply] at hb
  simpa [B,n,i.isLt] using hb

theorem upper (d : Separation ha Q) (p : Polar a) (h : E ∈ fullLower Q k) :
    E ≤ p.spec k := by
  by_contra! he
  obtain ⟨L,hL⟩ := h
  let n := fun z : ℤ => stop p ha z.natAbs E
  have hr : ∀ (z : ℤ) (i : ℕ), i < n z → p.row z.natAbs i < E :=
    fun _ _ hi => (lt_stop p ha).mp hi
  choose u hu using fun z => negative_basis p ha (hr z)
  let z := fun i : Fin (k+1) => (p.label i.val).1
  have hj (i : Fin (k+1)) : (p.label i.val).2 < n (z i) := by
    apply (lt_stop p ha).mpr
    exact (show p.spec i.val ≤ p.spec k from p.sorted (Nat.le_of_lt_succ i.isLt)).trans_lt he
  let j := fun i : Fin (k+1) => (⟨(p.label i.val).2,hj i⟩ : Fin (n (z i)))
  let v := fun i => d.mode (z i) (u (z i) (j i))
  have hneg : Negative (Q E) v := by
    constructor
    · intro i
      unfold v
      rw [d.orth,ite_eq_left rfl]
      exact (hu _).1 _
    · intro i l hil
      unfold v
      rw [d.orth]
      split_ifs with h
      · have hh : ∀ (w : ℤ) (r : Fin (n w)), z i = w → (j i).val ≠ r.val →
            radialForm ha (z i).natAbs E (u (z i) (j i)) (u w r) = 0 := by
          rintro _ r rfl hne
          exact (hu _).2 _ _ (fun h' => hne (congrArg Fin.val h'))
        apply hh _ _ h
        intro heq
        apply hil
        apply Fin.ext
        exact p.label.injective (Prod.ext h heq)
      · rfl
  obtain ⟨w,hw,hneg'⟩ := negative_intersection hneg L
  exact hneg'.not_ge (hL _ hw)

theorem level (d : Separation ha Q) (p : Polar a) (k : ℕ) :
    IsLUB (fullLower Q k) (p.spec k) := by
  refine ⟨fun _ h => d.upper p h,?_⟩
  intro b hb
  by_contra! h
  obtain ⟨E,hE,hE'⟩ := exists_between h
  exact hE.not_ge (hb (d.lower p hE'))

theorem spectrum (d : Separation ha Q) (p : Polar a) (k : ℕ) :
    sSup (fullLower Q k) = p.spec k := (d.level p k).csSup_eq
  ⟨p.spec k-1,d.lower p (by linarith)⟩

end Separation
end PlanarAnnulus.Fourier
end
end

-- Rectangle.lean
section



/-!
# Classical periodic tests in polar coordinates
Each test carries the continuous value and both continuous partial derivatives
on the closed rectangle [a,1] × [0,2π]. The two angular traces coincide.
-/
noncomputable section
open Real Set Filter Topology MeasureTheory
namespace PlanarAnnulus.Fourier
open Radial

abbrev Surface := ℝ → ℝ → ℝ
abbrev Jet := Surface × Surface × Surface
def domain (a : ℝ) := Icc a 1 ×ˢ angles
def Rect (a : ℝ) (f : Surface) : Prop := ContinuousOn (Function.uncurry f) (domain a)

variable {a s : ℝ} {f g h : Surface}

theorem Rect.add (hf : Rect a f) (hg : Rect a g) : Rect a (f+g) :=
  ContinuousOn.add hf hg

theorem Rect.sub (hf : Rect a f) (hg : Rect a g) : Rect a (f-g) :=
  ContinuousOn.sub hf hg

theorem Rect.mul (hf : Rect a f) (hg : Rect a g) : Rect a (f*g) :=
  ContinuousOn.mul hf hg

theorem Rect.scale (hf : Rect a f) (c : ℝ) : Rect a (c • f) :=
  ContinuousOn.mul continuousOn_const hf

theorem rect_zero (a : ℝ) : Rect a 0 := continuousOn_const

theorem rect_r {u : Fn} (hu : ContinuousOn u (Icc a 1)) :
    Rect a (fun r _ => u r) :=
  hu.comp' continuous_fst.continuousOn (fun _ h => h.1)

theorem rect_t {u : Fn} (hu : ContinuousOn u angles) :
    Rect a (fun _ t => u t) :=
  hu.comp' continuous_snd.continuousOn (fun _ h => h.2)

theorem rect_product {u v : Fn} (hu : ContinuousOn u (Icc a 1)) (hv : ContinuousOn v angles) :
    Rect a (fun r t => u r*v t) := (rect_r hu).mul (rect_t hv)

theorem Rect.angle (hf : Rect a f) (hs : s ∈ Icc a 1) : ContinuousOn (f s) angles :=
  ContinuousOn.comp' hf (f:=fun t => (s,t)) (by fun_prop) (fun _ h => ⟨hs,h⟩)

theorem Rect.radial (hf : Rect a f) {t : ℝ} (ht : t ∈ angles) :
    ContinuousOn (fun r => f r t) (Icc a 1) :=
  ContinuousOn.comp' hf (f:=fun r => (r,t)) (by fun_prop) (fun _ h => ⟨h,ht⟩)

theorem Rect.bound (hf : Rect a f) : ∃ C : ℝ, ∀ r ∈ Icc a 1, ∀ t ∈ angles, ‖f r t‖ ≤ C := by
  have hc : IsCompact (domain a) := isCompact_Icc.prod isCompact_Icc
  obtain ⟨C,hC⟩ := hc.exists_bound_of_continuousOn hf
  exact ⟨C,fun r hr t ht => hC (r,t) ⟨hr,ht⟩⟩

theorem Rect.avg_cont (hf : Rect a f) : ContinuousOn (fun s => avg (f s)) (Icc a 1) := by
  obtain ⟨C,hC⟩ := hf.bound
  intro s hs
  have hi : Tendsto (fun r => ∫ t in (0:ℝ)..period, f r t) (𝓝[Icc a 1] s)
      (𝓝 (∫ t in (0:ℝ)..period, f s t)) := by
    apply intervalIntegral.tendsto_integral_filter_of_dominated_convergence
      (F:=f) (f:=f s) (fun _ => C)
    · filter_upwards [self_mem_nhdsWithin] with r hr
      rw [uIoc_of_le period_pos.le]
      exact ((hf.angle hr).mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
    · filter_upwards [self_mem_nhdsWithin] with r hr
      apply Eventually.of_forall
      intro t ht
      rw [uIoc_of_le period_pos.le] at ht
      exact hC _ hr _ ⟨ht.1.le,ht.2⟩
    · exact intervalIntegrable_const
    · apply Eventually.of_forall
      intro t ht
      rw [uIoc_of_le period_pos.le] at ht
      exact (hf.radial ⟨ht.1.le,ht.2⟩ _ hs).tendsto
  exact hi.div_const period

theorem Rect.avg_deriv (hf : Rect a f) (hg : Rect a g) (hs : s ∈ Ioo a 1)
    (hd : ∀ r ∈ Ioo a 1, ∀ t ∈ angles, HasDerivAt (fun x => f x t) (g r t) r) :
    HasDerivAt (fun r => avg (f r)) (avg (g s)) s := by
  obtain ⟨C,hC⟩ := hg.bound
  have h₀ := Ioo_mem_nhds hs.1 hs.2
  have hc : ∀ h : Surface, Rect a h → ∀ r ∈ Ioo a 1,
      AEStronglyMeasurable (h r) (volume.restrict (uIoc 0 period)) := by
    intro h hh r hr
    rw [uIoc_of_le period_pos.le]
    exact ((hh.angle ⟨hr.1.le,hr.2.le⟩).mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
  have hi : HasDerivAt (fun r => ∫ t in (0:ℝ)..period, f r t) (∫ t in (0:ℝ)..period, g s t) s := by
    apply (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (F:=f) (F':=g) (bound:=fun _ => C) h₀
      (Eventually.mono (show ∀ᶠ r in 𝓝 s, r ∈ Ioo a 1 from h₀) (hc f hf))
      ((hf.angle ⟨hs.1.le,hs.2.le⟩).intervalIntegrable_of_Icc period_pos.le)
      (hc g hg s hs) ?_ intervalIntegrable_const ?_).2
    · apply Eventually.of_forall
      intro t ht r hr
      rw [uIoc_of_le period_pos.le] at ht
      exact hC _ ⟨hr.1.le,hr.2.le⟩ _ ⟨ht.1.le,ht.2⟩
    · apply Eventually.of_forall
      intro t ht r hr
      rw [uIoc_of_le period_pos.le] at ht
      exact hd _ hr _ ⟨ht.1.le,ht.2⟩
  exact hi.div_const period

structure Smooth (a : ℝ) (u : Jet) : Prop where
  val : Rect a u.1
  radial : Rect a u.2.1
  angular : Rect a u.2.2
  dr : ∀ r ∈ Ioo a 1, ∀ t ∈ angles, HasDerivAt (fun s => u.1 s t) (u.2.1 r t) r
  dt : ∀ r ∈ Icc a 1, ∀ t ∈ Ioo 0 period, HasDerivAt (u.1 r) (u.2.2 r t) t
  trace : ∀ r ∈ Icc a 1, u.1 r period = u.1 r 0
  trace_r : ∀ r ∈ Icc a 1, u.2.1 r period = u.2.1 r 0
  trace_t : ∀ r ∈ Icc a 1, u.2.2 r period = u.2.2 r 0

def Sheets (a : ℝ) : Submodule ℝ Jet where
  carrier := {u | Smooth a u}
  zero_mem' := ⟨rect_zero _,rect_zero _,rect_zero _,
    fun r _ _ _ => hasDerivAt_const r 0,fun _ _ t _ => hasDerivAt_const t 0,
    fun _ _ => rfl,fun _ _ => rfl,fun _ _ => rfl⟩
  add_mem' := by
    intro u v hu hv
    change Smooth a u at hu
    change Smooth a v at hv
    exact ⟨hu.val.add hv.val,hu.radial.add hv.radial,hu.angular.add hv.angular,
      fun r hr t ht => (hu.dr r hr t ht).add (hv.dr r hr t ht),
      fun r hr t ht => (hu.dt r hr t ht).add (hv.dt r hr t ht),
      fun r hr => congrArg₂ (·+·) (hu.trace r hr) (hv.trace r hr),
      fun r hr => congrArg₂ (·+·) (hu.trace_r r hr) (hv.trace_r r hr),
      fun r hr => congrArg₂ (·+·) (hu.trace_t r hr) (hv.trace_t r hr)⟩
  smul_mem' := by
    intro c u hu
    change Smooth a u at hu
    exact ⟨hu.val.scale c,hu.radial.scale c,hu.angular.scale c,
      fun r hr t ht => (hu.dr r hr t ht).const_mul c,
      fun r hr t ht => (hu.dt r hr t ht).const_mul c,
      fun r hr => congrArg (c*·) (hu.trace r hr),
      fun r hr => congrArg (c*·) (hu.trace_r r hr),
      fun r hr => congrArg (c*·) (hu.trace_t r hr)⟩

def value (u : Sheets a) : Surface := u.val.1
def radial (u : Sheets a) : Surface := u.val.2.1
def angular (u : Sheets a) : Surface := u.val.2.2

theorem sheet (u : Sheets a) : Smooth a u.val := u.property

theorem coefficient_test (u : Sheets a) (z : ℤ) :
    Test a 1 (fun r => coeff (value u r) z) (fun r => coeff (radial u r) z) := by
  have hH := rect_t (a:=a) (H_cont z).continuousOn
  have hF := hH.mul (sheet u).val
  have hR := hH.mul (sheet u).radial
  refine ⟨hF.avg_cont,hR.avg_cont,?_⟩
  intro r hr
  exact hF.avg_deriv hR hr (fun s hs t ht => ((sheet u).dr _ hs _ ht).const_mul (H z t))

/-- The zero extension outside [a,1] makes the coefficient map linear as a map of
global functions, even for unregulated representatives outside the test region. -/
def projectValue (u : Sheets a) (z : ℤ) (r : ℝ) :=
  if r ∈ Icc a 1 then coeff (value u r) z else 0

theorem project_test (u : Sheets a) (z : ℤ) :
    Test a 1 (projectValue u z) (fun r => coeff (radial u r) z) := by
  have ht := coefficient_test u z
  refine ⟨ht.value.congr (fun _ h => ite_eq_left h),ht.slope,?_⟩
  intro r hr
  apply (ht.deriv _ hr).congr_of_eventuallyEq
  filter_upwards [Icc_mem_nhds hr.1 hr.2] with s hs
  exact ite_eq_left hs

def project (z : ℤ) : Sheets a →ₗ[ℝ] Core a where
  toFun u := ⟨projectValue u z,_,project_test u z⟩
  map_add' u v := by
    apply Subtype.ext
    funext r
    change projectValue (u+v) z r = projectValue u z r + projectValue v z r
    unfold projectValue
    split_ifs with hr
    · have hc : ContinuousOn (fun t => H z t*value u r t) angles :=
        (H_cont z).continuousOn.mul ((sheet u).val.angle hr)
      have hd : ContinuousOn (fun t => H z t*value v r t) angles :=
        (H_cont z).continuousOn.mul ((sheet v).val.angle hr)
      unfold coeff
      rw [← avg_add hc hd]
      apply avg_congr
      intro t _
      exact mul_add _ _ _
    · simp
  map_smul' c u := by
    apply Subtype.ext
    funext r
    change projectValue (c • u) z r = c*projectValue u z r
    unfold projectValue
    split_ifs with hr
    · unfold coeff
      rw [← avg_scale]
      apply avg_congr
      intro t _
      exact mul_left_comm _ _ _
    · simp

theorem project_eq (u : Sheets a) (z : ℤ) (hs : s ∈ Icc a 1) :
    (project z u).val s = coeff (value u s) z := ite_eq_left hs

def pureMode (z : ℤ) (u : Core a) : Sheets a := by
  let f := fun r t => u.val r * H z t
  let g := fun r t => slopeOf u r * H z t
  let h := fun r t => ((z:ℝ)*u.val r) * H (-z) t
  have hu := coreTest u
  refine ⟨(f,g,h),rect_product hu.value (H_cont z).continuousOn,
    rect_product hu.slope (H_cont z).continuousOn,
    rect_product (continuousOn_const.mul hu.value) (H_cont (-z)).continuousOn,
    ?_,?_,?_,?_,?_⟩
  · exact fun r hr t _ => (hu.deriv _ hr).mul_const (H z t)
  · intro r _ t _
    change HasDerivAt (fun s => u.val r*H z s) (((z:ℝ)*u.val r)*H (-z) t) t
    convert! (H_deriv z t).const_mul (u.val r) using 1
    ring
  · intro r _; change f r period = f r 0; simp [f,H_end,H_zero]
  · intro r _; change g r period = g r 0; simp [g,H_end,H_zero]
  · intro r _; change h r period = h r 0; simp [h,H_end,H_zero]

end PlanarAnnulus.Fourier
end
end

-- NeumannForm.lean
section


/-!
# Polar Neumann energy and orthogonality
The factor 1/(2π) is used in both energy and mass and cancels in the quotient.
There is no boundary constraint on radial test values or derivatives.
-/
noncomputable section
open Real Set Filter Topology MeasureTheory
namespace PlanarAnnulus.Fourier
open Radial

variable {a E : ℝ} {f g : Surface}

def integral2 (a : ℝ) (f : Surface) := ∫ s in a..1, avg (f s)

theorem integral2_add (ha : a ≤ 1) (hf : Rect a f) (hg : Rect a g) :
    integral2 a (f+g) = integral2 a f + integral2 a g := by
  unfold integral2
  rw [← intervalIntegral.integral_add (hf.avg_cont.intervalIntegrable_of_Icc ha)
    (hg.avg_cont.intervalIntegrable_of_Icc ha)]
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le ha]
  exact fun _ hs => avg_add (hf.angle hs) (hg.angle hs)

theorem integral2_scale (a c : ℝ) (f : Surface) :
    integral2 a (c • f) = c*integral2 a f := by
  unfold integral2
  rw [← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  exact fun _ _ => avg_scale _ _

def density (E : ℝ) (u v : Sheets a) : Surface := fun s t =>
  s*(radial u s t*radial v s t) + 1/s*(angular u s t*angular v s t) -
    E*s*(value u s t*value v s t)

def formValue (E : ℝ) (u v : Sheets a) := integral2 a (density E u v)

theorem density_rect (ha : a ∈ Ioo 0 1) (E : ℝ) (u v : Sheets a) :
    Rect a (density E u v) := by
  have hs : Rect a (fun s _ => s) := rect_r continuousOn_id
  have hi : Rect a (fun s _ => 1/s) :=
    rect_r (continuousOn_const.div continuousOn_id (fun _ h => (ha.1.trans_le h.1).ne'))
  have hu := sheet u
  have hv := sheet v
  exact ((hs.mul (hu.radial.mul hv.radial)).add (hi.mul (hu.angular.mul hv.angular))).sub
    ((hs.scale E).mul (hu.val.mul hv.val))

theorem form_symm (E : ℝ) (u v : Sheets a) : formValue E u v = formValue E v u := by
  have he : density E u v = density E v u := by
    funext s t
    unfold density
    ring
  rw [formValue,formValue,he]

theorem form_add (ha : a ∈ Ioo 0 1) (E : ℝ) (u v w : Sheets a) :
    formValue E (u+v) w = formValue E u w + formValue E v w := by
  have he : density E (u+v) w = density E u w + density E v w := by
    funext s t
    simp only [density,radial,angular,value,Submodule.coe_add,Prod.fst_add,Prod.snd_add,
      Pi.add_apply]
    ring
  rw [formValue,he,integral2_add ha.2.le (density_rect ha _ _ _) (density_rect ha _ _ _)]
  rfl

theorem form_scale (E c : ℝ) (u v : Sheets a) :
    formValue E (c • u) v = c • formValue E u v := by
  have he : density E (c • u) v = c • density E u v := by
    funext s t
    simp only [density,radial,angular,value,Submodule.coe_smul,Prod.smul_fst,Prod.smul_snd,
      Pi.smul_apply,smul_eq_mul]
    ring
  rw [formValue,he,integral2_scale,smul_eq_mul]
  rfl

def neumannForm (ha : a ∈ Ioo 0 1) (E : ℝ) : Sheets a →ₗ[ℝ] Sheets a →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ (formValue E) (form_add ha E) (form_scale E)
    (fun u v w => by rw [form_symm,form_add ha,form_symm E v,form_symm E w])
    (fun c u v => by rw [form_symm,form_scale,form_symm E v])

theorem density_split (E : ℝ) (u v : Sheets a) {s : ℝ} (hs : s ∈ Icc a 1) :
    avg (density E u v s) =
      s*avg (fun t => radial u s t*radial v s t) +
      1/s*avg (fun t => angular u s t*angular v s t) -
      E*s*avg (fun t => value u s t*value v s t) := by
  have hr : ContinuousOn (fun t => radial u s t*radial v s t) angles :=
    ((sheet u).radial.angle hs).mul ((sheet v).radial.angle hs)
  have ht : ContinuousOn (fun t => angular u s t*angular v s t) angles :=
    ((sheet u).angular.angle hs).mul ((sheet v).angular.angle hs)
  have hf : ContinuousOn (fun t => value u s t*value v s t) angles :=
    ((sheet u).val.angle hs).mul ((sheet v).val.angle hs)
  unfold density
  have hr' : ContinuousOn (fun t => s*(radial u s t*radial v s t)) angles := continuousOn_const.mul hr
  have ht' : ContinuousOn (fun t => 1/s*(angular u s t*angular v s t)) angles := continuousOn_const.mul ht
  have hf' : ContinuousOn (fun t => E*s*(value u s t*value v s t)) angles := continuousOn_const.mul hf
  have hrs : ContinuousOn (fun t => s*(radial u s t*radial v s t) +
      1/s*(angular u s t*angular v s t)) angles := hr'.add ht'
  rw [avg_sub hrs hf',avg_add hr' ht',
    avg_scale,avg_scale,avg_scale]

theorem pure_avg (z w : ℤ) (u v : ℝ) :
    avg (fun t => u*H z t*(v*H w t)) = if z=w then u*v else 0 := by
  have he : (fun t => u*H z t*(v*H w t)) = fun t => (u*v)*(H z t*H w t) := by
    funext t
    ring
  rw [he,avg_scale,H_orth]
  split_ifs <;> ring

theorem mode_orth (ha : a ∈ Ioo 0 1) (E : ℝ) (z w : ℤ) (u v : Core a) :
    neumannForm ha E (pureMode z u) (pureMode w v) =
      if z=w then radialForm ha z.natAbs E u v else 0 := by
  have he : ∀ s ∈ Icc a 1, avg (density E (pureMode z u) (pureMode w v) s) =
      if z=w then mixed z.natAbs E u v s else 0 := by
    intro s hs
    rw [density_split _ _ _ hs]
    change s*avg (fun t => slopeOf u s*H z t*(slopeOf v s*H w t))+
      1/s*avg (fun t => ((z:ℝ)*u.val s)*H (-z) t*(((w:ℝ)*v.val s)*H (-w) t))-
      E*s*avg (fun t => u.val s*H z t*(v.val s*H w t)) = _
    rw [pure_avg,pure_avg,pure_avg]
    simp only [neg_inj]
    by_cases h : z=w
    · subst w
      simp only [ite_true,mixed,Nat.cast_natAbs,Int.cast_abs,sq_abs]
      ring
    · simp [h]
  change formValue E _ _ = _
  rw [formValue,integral2]
  split_ifs with h
  · change _ = pairing z.natAbs E u v
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le ha.2.le]
    exact fun s hs => (he s hs).trans (ite_eq_left h)
  · rw [← intervalIntegral.integral_zero (a:=a) (b:=(1:ℝ)) (μ:=volume)]
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le ha.2.le]
    exact fun s hs => (he s hs).trans (ite_eq_right h)

theorem density_self (E : ℝ) (u : Sheets a) {s : ℝ} (hs : s ∈ Icc a 1) :
    avg (density E u u s) =
      s*sqAvg (radial u s)+1/s*sqAvg (angular u s)-E*s*sqAvg (value u s) := by
  simpa only [sqAvg,pow_two] using density_split E u u hs

end PlanarAnnulus.Fourier
end
end

-- NeumannSpectrum.lean
section


/-!
# The Neumann variational spectrum of the complete periodic annulus
Parseval is applied to all three polar fields. The integrated series of defects
is justified by dominated convergence, including all signed angular frequencies.
-/
noncomputable section
open Real Set Filter Topology MeasureTheory
namespace PlanarAnnulus.Fourier
open Radial

variable {a s E : ℝ} {u : Sheets a}

def component (u : Sheets a) (E : ℝ) (z : ℤ) :=
  defect z.natAbs E (fun s => coeff (value u s) z) (fun s => coeff (radial u s) z)

theorem component_cont (ha : a ∈ Ioo 0 1) (u : Sheets a) (E : ℝ) (z : ℤ) :
    ContinuousOn (component u E z) (Icc a 1) :=
  (coefficient_test u z).defect ha.1 z.natAbs E

theorem component_sum (u : Sheets a) (E : ℝ) (hs : s ∈ Icc a 1) :
    HasSum (fun z => component u E z s) (avg (density E u u s)) := by
  have hu := sheet u
  have hf := parseval (hu.val.angle hs)
  have hr := parseval (hu.radial.angle hs)
  have ht := parseval_deriv (hu.val.angle hs) (hu.angular.angle hs)
    (hu.dt _ hs) (hu.trace _ hs)
  rw [density_self E u hs]
  apply (((hr.mul_left s).add (ht.mul_left (1/s))).sub (hf.mul_left (E*s))).congr_fun
  intro z
  change s*(coeff (radial u s) z)^2 + (z.natAbs:ℝ)^2/s*(coeff (value u s) z)^2 -
    E*(s*(coeff (value u s) z)^2) =
    s*(coeff (radial u s) z)^2 + 1/s*((z.natAbs:ℝ)^2*(coeff (value u s) z)^2) -
    E*s*(coeff (value u s) z)^2
  ring

theorem component_abs (u : Sheets a) (E : ℝ) (z : ℤ) (hs : 0 < s) :
    |component u E z s| ≤ component u (-|E|) z s := by
  let r := (fun t => coeff (radial u t) z)
  let v := (fun t => coeff (value u t) z)
  have hA : 0 ≤ form z.natAbs v r s := by unfold form; positivity
  have hM : 0 ≤ dens v s := by unfold dens; positivity
  change |form z.natAbs v r s-E*dens v s| ≤ form z.natAbs v r s- (-|E|) * dens v s
  rw [abs_le]
  constructor
  · linarith only [mul_le_mul_of_nonneg_right (le_abs_self E) hM,hA]
  · linarith only [mul_le_mul_of_nonneg_right (neg_le_abs E) hM]

theorem component_integral (ha : a ∈ Ioo 0 1) (u : Sheets a) (E : ℝ) (z : ℤ) :
    (∫ s in a..1, component u E z s) =
      radialForm ha z.natAbs E (project z u) (project z u) := by
  rw [form_residual ha (project z u) _ (project_test u z)]
  unfold Radial.residual
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le ha.2.le]
  intro s hs
  simp only [component,defect,form,dens,project_eq u z hs]

theorem full_parseval (ha : a ∈ Ioo 0 1) (u : Sheets a) (E : ℝ) :
    HasSum (fun z => radialForm ha z.natAbs E (project z u) (project z u))
      (neumannForm ha E u u) := by
  let P := fun (I : Finset ℤ) (s : ℝ) => ∑ z ∈ I, component u E z s
  let F := fun s => avg (density E u u s)
  let B := fun s => avg (density (-|E|) u u s)
  have hc (I : Finset ℤ) : ContinuousOn (P I) (Icc a 1) :=
    continuousOn_finsetSum _ fun z _ => component_cont ha u E z
  have hB : ContinuousOn B (Icc a 1) := (density_rect ha _ _ _).avg_cont
  have hbound : ∀ (I : Finset ℤ) s, s ∈ Icc a 1 → ‖P I s‖ ≤ B s := by
    intro I s hs
    have hp := ha.1.trans_le hs.1
    have ht := component_sum u (-|E|) hs
    rw [Real.norm_eq_abs]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine le_trans (Finset.sum_le_sum (fun z _ => component_abs u E z hp)) ?_
    exact sum_le_hasSum I (fun z _ => (abs_nonneg _).trans (component_abs u E z hp)) ht
  have hi : Tendsto (fun I => ∫ s in a..1, P I s) atTop (𝓝 (∫ s in a..1, F s)) := by
    apply intervalIntegral.tendsto_integral_filter_of_dominated_convergence (F:=P) (f:=F) B
    · apply Eventually.of_forall
      intro I
      rw [uIoc_of_le ha.2.le]
      exact ((hc I).mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
    · apply Eventually.of_forall
      intro I
      apply Eventually.of_forall
      intro s hs
      rw [uIoc_of_le ha.2.le] at hs
      exact hbound I s ⟨hs.1.le,hs.2⟩
    · exact hB.intervalIntegrable_of_Icc ha.2.le
    · apply Eventually.of_forall
      intro s hs
      rw [uIoc_of_le ha.2.le] at hs
      exact component_sum u E ⟨hs.1.le,hs.2⟩
  have he (I : Finset ℤ) : (∫ s in a..1, P I s) =
      ∑ z ∈ I, radialForm ha z.natAbs E (project z u) (project z u) := by
    unfold P
    rw [intervalIntegral.integral_finsetSum
      (fun z _ => (component_cont ha u E z).intervalIntegrable_of_Icc ha.2.le)]
    exact Finset.sum_congr rfl (fun z _ => component_integral ha u E z)
  simp_rw [he] at hi
  exact hi

def polarSeparation (ha : a ∈ Ioo 0 1) : Separation ha (neumannForm ha) where
  mode := pureMode
  coord := project
  orth := mode_orth ha
  total := by
    intro E u hu
    have h := full_parseval ha u E
    exact ge_of_tendsto h (Eventually.of_forall fun _ => Finset.sum_nonneg (fun z _ => hu z))

/-- Classical Neumann max–min on the full polar rectangle, indexed from zero. -/
def neumann (a : ℝ) : Sequence :=
  if ha : a ∈ Ioo (0:ℝ) 1 then fun k => sSup (fullLower (neumannForm ha) k) else 0

theorem neumann_eq (ha : a ∈ Ioo 0 1) (p : Polar a) : neumann a = p.spec := by
  rw [neumann,dite_eq_left ha]
  exact funext ((polarSeparation ha).spectrum p)

theorem neumann_family (hu : ActionUpper) : PolarFamily neumann := by
  intro a ha
  exact ⟨Levels.polar hu ha,(neumann_eq ha _).symm⟩

end PlanarAnnulus.Fourier
end
end

-- ClosureIndex.lean
section


/-!
# Finite negative index on a dense core
A finite family of negative, mutually orthogonal test vectors can be extended
from the core whenever the corresponding orthogonal complement in the completion
still contains a negative vector. Subtracting the finite projection preserves
membership in the core. No continuity of the original max–min constraints is
needed.
-/
noncomputable section
open Set Filter Topology
namespace PlanarAnnulus.Fourier

variable {V W : Type} [AddCommGroup V] [Module ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W]
variable {Q : ℝ → V →ₗ[ℝ] V →ₗ[ℝ] ℝ} {B : ℝ → W →ₗ[ℝ] W →ₗ[ℝ] ℝ}
  {E : ℝ} {j k : ℕ}

structure FormCore (Q : ℝ → V →ₗ[ℝ] V →ₗ[ℝ] ℝ)
    (B : ℝ → W →ₗ[ℝ] W →ₗ[ℝ] ℝ) where
  incl : V →ₗ[ℝ] W
  approx : ∀ w : W, ∃ f : ℕ → V, Tendsto (fun n => incl (f n)) atTop (𝓝 w)
  restrict : ∀ E u v, B E (incl u) (incl v) = Q E u v
  symm : ∀ E u v, Q E u v = Q E v u
  cont : ∀ E, Continuous (fun x : W × W => B E x.1 x.2)

namespace FormCore
variable (d : FormCore Q B)

theorem project_neg (u : Fin j → V) (hu : Negative (Q E) u)
    (w : W) (hw : B E w w < 0) (ho : ∀ i, B E (d.incl (u i)) w = 0) :
    ∃ v : V, Q E v v < 0 ∧ ∀ i, Q E (u i) v = 0 := by
  obtain ⟨f,hf⟩ := d.approx w
  let c := fun (i : Fin j) (n : ℕ) => Q E (u i) (f n)/Q E (u i) (u i)
  let v := fun (n : ℕ) => f n - ∑ i, c i n • u i
  have hv (n : ℕ) (i : Fin j) : Q E (u i) (v n) = 0 := by
    unfold v
    rw [map_sub,map_sum,Finset.sum_eq_single i]
    · rw [map_smul,smul_eq_mul]
      exact sub_eq_zero.mpr (div_mul_cancel₀ _ (hu.1 i).ne).symm
    · intro l _ hli
      rw [map_smul,hu.2 i l hli.symm,smul_zero]
    · simp
  have hc (i : Fin j) : Tendsto (c i) atTop (𝓝 0) := by
    have hpair : Tendsto (fun n => (d.incl (u i),d.incl (f n))) atTop
        (𝓝 (d.incl (u i),w)) := tendsto_const_nhds.prodMk_nhds hf
    have he := ((d.cont E).continuousAt.tendsto.comp hpair).div_const (Q E (u i) (u i))
    simpa only [Function.comp_def,ho,d.restrict,zero_div,c] using he
  have hs : Tendsto (fun n => ∑ i, c i n • d.incl (u i)) atTop (𝓝 0) := by
    have hg : Tendsto (fun n => ∑ i, c i n • d.incl (u i)) atTop
        (𝓝 (∑ _i : Fin j, (0 : W))) := by
      refine tendsto_finsetSum _ (fun i _ => ?_)
      simpa only [zero_smul] using (hc i).smul
        (tendsto_const_nhds (x:=d.incl (u i)) (f:=atTop (α:=ℕ)))
    simpa using hg
  have ht : Tendsto (fun n => d.incl (v n)) atTop (𝓝 w) := by
    simpa only [v,map_sub,map_sum,map_smul,sub_zero] using hf.sub hs
  have hh : Tendsto (fun n => Q E (v n) (v n)) atTop (𝓝 (B E w w)) := by
    simpa only [Function.comp_def,d.restrict] using
      (d.cont E).continuousAt.tendsto.comp (ht.prodMk_nhds ht)
  obtain ⟨n,hn⟩ := (hh.eventually (gt_mem_nhds hw)).exists
  exact ⟨v n,hn,hv n⟩

include d in
theorem extend (h : E ∉ fullLower B k) (hj : j ≤ k)
    (u : Fin j → V) (hu : Negative (Q E) u) :
    ∃ v : V, Q E v v < 0 ∧ ∀ i, Q E (u i) v = 0 := by
  have hh : ∃ w : W, B E w w < 0 ∧ ∀ i, B E (d.incl (u i)) w = 0 := by
    by_contra! hw
    apply h
    refine ⟨fun i => if hi : i.val < j then B E (d.incl (u ⟨i.val,hi⟩)) else 0,?_⟩
    intro w he
    by_contra! hn
    obtain ⟨i,hi⟩ := hw w hn
    exact hi (by simpa [Fin.castLE,i.isLt] using he (Fin.castLE hj i))
  obtain ⟨w,hw,ho⟩ := hh
  exact d.project_neg u hu w hw ho

include d in
theorem negative (h : E ∉ fullLower B k) (hj : j ≤ k+1) :
    ∃ u : Fin j → V, Negative (Q E) u := by
  induction j with
  | zero => exact ⟨Fin.elim0,fun i => Fin.elim0 i,fun i => Fin.elim0 i⟩
  | succ j ih =>
    obtain ⟨u,hu⟩ := ih (by omega)
    obtain ⟨v,hv,ho⟩ := d.extend h (by omega) u hu
    refine ⟨Fin.cons v u,?_,?_⟩
    · intro i
      cases i using Fin.cases with
      | zero => simpa using hv
      | succ i => simpa using hu.1 i
    · intro i l hil
      cases i using Fin.cases with
      | zero =>
        cases l using Fin.cases with
        | zero => exact False.elim (hil rfl)
        | succ l => simpa using (d.symm E v (u l)).trans (ho l)
      | succ i =>
        cases l using Fin.cases with
        | zero => simpa using ho i
        | succ l => simpa using hu.2 i l (fun h' => hil (congrArg Fin.succ h'))

include d in
theorem fullLower_eq (k : ℕ) : fullLower B k = fullLower Q k := by
  ext E
  constructor
  · rintro ⟨L,hL⟩
    refine ⟨fun i => (L i).comp d.incl,?_⟩
    intro v hv
    rw [← d.restrict]
    exact hL _ hv
  · rintro ⟨L,hL⟩
    by_contra h
    obtain ⟨u,hu⟩ := d.negative h (le_refl (k+1))
    obtain ⟨v,hv,hn⟩ := negative_intersection hu L
    exact hn.not_ge (hL _ hv)

end FormCore
end PlanarAnnulus.Fourier
end
end

-- FormCompletion.lean
section


/-!
# Hilbert completion of a pair of nonnegative forms
The closure of the diagonal in the product of the two Hilbert completions
uses the larger of the two seminorms when they are comparable.
-/
noncomputable section
open Set Filter Topology UniformSpace
open scoped RealInnerProductSpace
namespace PlanarAnnulus.Fourier

variable {V : Type} [AddCommGroup V] [Module ℝ V]

structure PositiveForm (V : Type) [AddCommGroup V] [Module ℝ V] where
  B : V →ₗ[ℝ] V →ₗ[ℝ] ℝ
  symm : ∀ x y, B x y = B y x
  nonneg : ∀ x, 0 ≤ B x x

namespace PositiveForm
variable (A D : PositiveForm V)

/-- Give the original vector space the seminorm of a particular form. -/
def Model (_ : PositiveForm V) := V

instance modelGroup : AddCommGroup A.Model := inferInstanceAs (AddCommGroup V)
instance modelModule : Module ℝ A.Model := inferInstanceAs (Module ℝ V)

def enter : V →ₗ[ℝ] A.Model := (LinearMap.id : V →ₗ[ℝ] V)
def exit : A.Model →ₗ[ℝ] V := (LinearMap.id : V →ₗ[ℝ] V)

@[instance_reducible] def pre : PreInnerProductSpace.Core ℝ A.Model where
  inner x y := A.B (A.exit x) (A.exit y)
  conj_inner_symm x y := by simp [A.symm (A.exit y) (A.exit x)]
  re_inner_nonneg x := by simpa using A.nonneg (A.exit x)
  add_left x y z := by simp [map_add]
  smul_left x y r := by simp [map_smul]

instance modelSemi : SeminormedAddCommGroup A.Model :=
  InnerProductSpace.Core.toSeminormedAddCommGroup (c:=A.pre)

instance modelInner : InnerProductSpace ℝ A.Model :=
  InnerProductSpace.ofCore A.pre

abbrev H := Completion A.Model

def into : V →ₗ[ℝ] A.H := (Completion.toComplₗᵢ (𝕜:=ℝ) (E:=A.Model)).toLinearMap.comp A.enter

theorem into_inner (x y : V) : ⟪A.into x,A.into y⟫ = A.B x y := by
  change ⟪(A.enter x : A.H),(A.enter y : A.H)⟫ = _
  rw [Completion.inner_coe]
  rfl

def diagonal : V →ₗ[ℝ] A.H × D.H := A.into.prod D.into
def closedSpace : Submodule ℝ (A.H × D.H) :=
  (LinearMap.range (A.diagonal D)).topologicalClosure

def lift : V →ₗ[ℝ] A.closedSpace D :=
  (A.diagonal D).codRestrict (A.closedSpace D)
    (fun x => (LinearMap.range (A.diagonal D)).le_topologicalClosure ⟨x,rfl⟩)

theorem dense (w : A.closedSpace D) :
    ∃ f : ℕ → V, Tendsto (fun n => A.lift D (f n)) atTop (𝓝 w) := by
  have hw : w.val ∈ closure (LinearMap.range (A.diagonal D) : Set (A.H × D.H)) := w.property
  obtain ⟨g,hg,ht⟩ := mem_closure_iff_seq_limit.mp hw
  change ∀ n, ∃ x, A.diagonal D x = g n at hg
  choose f hf using hg
  refine ⟨f,tendsto_subtype_rng.mpr ?_⟩
  change Tendsto (fun n => A.diagonal D (f n)) atTop (𝓝 w.val)
  simp_rw [hf]
  exact ht

theorem lift_norm (h : ∀ x, A.B x x ≤ D.B x x) (x : V) :
    ‖A.lift D x‖^2 = D.B x x := by
  have he : ‖A.into x‖ ≤ ‖D.into x‖ := by
    have hs := h x
    rw [← A.into_inner,← D.into_inner,real_inner_self_eq_norm_sq,
      real_inner_self_eq_norm_sq] at hs
    exact le_of_sq_le_sq hs (norm_nonneg _)
  change ‖(A.into x,D.into x)‖^2 = _
  rw [Prod.norm_def,max_eq_right he,← real_inner_self_eq_norm_sq,D.into_inner]

def joint (E : ℝ) (x y : A.closedSpace D) :=
  (1+E)*⟪x.val.1,y.val.1⟫ - E*⟪x.val.2,y.val.2⟫

def form (E : ℝ) : A.closedSpace D →ₗ[ℝ] A.closedSpace D →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ (A.joint D E)
    (fun x y z => by
      simp only [joint,Submodule.coe_add,Prod.fst_add,Prod.snd_add,inner_add_left]
      ring)
    (fun c x y => by
      simp only [joint,Submodule.coe_smul,Prod.smul_fst,Prod.smul_snd,real_inner_smul_left,smul_eq_mul]
      ring)
    (fun x y z => by
      simp only [joint,Submodule.coe_add,Prod.fst_add,Prod.snd_add,inner_add_right]
      ring)
    (fun c x y => by
      simp only [joint,Submodule.coe_smul,Prod.smul_fst,Prod.smul_snd,real_inner_smul_right,smul_eq_mul]
      ring)

theorem form_restrict (E : ℝ) (x y : V) :
    A.form D E (A.lift D x) (A.lift D y) = (1+E)*A.B x y-E*D.B x y := by
  change (1+E)*⟪A.into x,A.into y⟫ - E*⟪D.into x,D.into y⟫ = _
  rw [A.into_inner,D.into_inner]

theorem form_cont (E : ℝ) : Continuous (fun p : A.closedSpace D × A.closedSpace D =>
    A.form D E p.1 p.2) := by
  have h₁ : Continuous (fun p : A.closedSpace D × A.closedSpace D => p.1.val) :=
    continuous_subtype_val.comp continuous_fst
  have h₂ : Continuous (fun p : A.closedSpace D × A.closedSpace D => p.2.val) :=
    continuous_subtype_val.comp continuous_snd
  change Continuous (fun p : A.closedSpace D × A.closedSpace D =>
    (1+E)*⟪p.1.val.1,p.2.val.1⟫ - E*⟪p.1.val.2,p.2.val.2⟫)
  exact (continuous_const.mul (h₁.fst.inner h₂.fst)).sub
    (continuous_const.mul (h₁.snd.inner h₂.snd))

end PositiveForm
end PlanarAnnulus.Fourier
end
end

-- SobolevSpectrum.lean
section



/-!
# The energy completion of the annulus test space
The diagonal inclusion into the closed form domain has squared norm
∫ (|∇u|²+u²) r dr dθ / (2π). Its dense image has exactly the same
max–min values at every level.
-/
noncomputable section
open Real Set Filter Topology MeasureTheory
namespace PlanarAnnulus.Fourier

variable {a : ℝ} (ha : a ∈ Ioo 0 1)

theorem sqAvg_nonneg (f : ℝ → ℝ) : 0 ≤ sqAvg f :=
  div_nonneg (intervalIntegral.integral_nonneg period_pos.le
    (fun _ _ => sq_nonneg _)) period_pos.le

theorem form_nonneg {E : ℝ} (hE : E ≤ 0) (u : Sheets a) : 0 ≤ neumannForm ha E u u := by
  change 0 ≤ integral2 a (density E u u)
  apply intervalIntegral.integral_nonneg ha.2.le
  intro s hs
  rw [density_self E u hs]
  have hp := ha.1.trans_le hs.1
  exact sub_nonneg.mpr ((mul_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonpos_of_nonneg hE hp.le) (sqAvg_nonneg _)).trans
    (add_nonneg (mul_nonneg hp.le (sqAvg_nonneg _))
      (mul_nonneg (by positivity) (sqAvg_nonneg _))))

theorem form_grad_le (u : Sheets a) :
    neumannForm ha 0 u u ≤ neumannForm ha (-1) u u := by
  change integral2 a (density 0 u u) ≤ integral2 a (density (-1) u u)
  apply intervalIntegral.integral_mono_on ha.2.le
    ((density_rect ha 0 u u).avg_cont.intervalIntegrable_of_Icc ha.2.le)
    ((density_rect ha (-1) u u).avg_cont.intervalIntegrable_of_Icc ha.2.le)
  intro s hs
  rw [density_self 0 u hs,density_self (-1) u hs]
  linarith only [mul_nonneg (ha.1.trans_le hs.1).le (sqAvg_nonneg (value u s))]

theorem form_affine (E : ℝ) (u v : Sheets a) :
    (1+E)*neumannForm ha 0 u v - E*neumannForm ha (-1) u v = neumannForm ha E u v := by
  have he : density E u v = (1+E) • density 0 u v + (-E) • density (-1) u v := by
    funext s t
    simp only [density,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    ring
  change (1+E)*integral2 a (density 0 u v) -
    E*integral2 a (density (-1) u v) = integral2 a (density E u v)
  rw [he,integral2_add ha.2.le ((density_rect ha _ _ _).scale (1+E))
    ((density_rect ha _ _ _).scale (-E)),integral2_scale,integral2_scale]
  ring

def gradientForm : PositiveForm (Sheets a) where
  B := neumannForm ha 0
  symm := form_symm 0
  nonneg := form_nonneg ha le_rfl

def energyForm : PositiveForm (Sheets a) where
  B := neumannForm ha (-1)
  symm := form_symm (-1)
  nonneg := form_nonneg ha (by norm_num)

/-- The completion of periodic smooth polar jets in the H¹ norm. -/
abbrev H1 := (gradientForm ha).closedSpace (energyForm ha)

/-- Action of energy minus E times the mass on the form domain. -/
def h1Form := (gradientForm ha).form (energyForm ha)

def smoothCore : FormCore (neumannForm ha) (h1Form ha) where
  incl := (gradientForm ha).lift (energyForm ha)
  approx := (gradientForm ha).dense (energyForm ha)
  restrict := by
    intro E u v
    exact ((gradientForm ha).form_restrict (energyForm ha) E u v).trans (form_affine ha E u v)
  symm := form_symm
  cont := (gradientForm ha).form_cont (energyForm ha)

theorem h1_norm (u : Sheets a) :
    ‖(smoothCore ha).incl u‖^2 = neumannForm ha (-1) u u :=
  (gradientForm ha).lift_norm (energyForm ha) (form_grad_le ha) u

/-- Ordered Neumann max–min eigenvalues on the energy completion. -/
def sobolev (a : ℝ) : Sequence :=
  if ha : a ∈ Ioo (0:ℝ) 1 then fun k => sSup (fullLower (h1Form ha) k) else 0

theorem sobolev_eq : sobolev a = neumann a := by
  by_cases h : a ∈ Ioo (0:ℝ) 1
  · rw [sobolev,neumann,dite_eq_left h,dite_eq_left h]
    funext k
    rw [(smoothCore h).fullLower_eq k]
  · rw [sobolev,neumann,dite_eq_right h,dite_eq_right h]

theorem sobolev_family (hu : ActionUpper) : PolarFamily sobolev := by
  have he : sobolev = neumann := funext fun _ => sobolev_eq
  rw [he]
  exact neumann_family hu

end PlanarAnnulus.Fourier

namespace PlanarAnnulus.Fourier
open Set

variable {r R : ℝ}

theorem ratio_valid (hr : 0 < r) (hrR : r < R) : r/R ∈ Ioo (0:ℝ) 1 :=
  ⟨div_pos hr (hr.trans hrR),(div_lt_one (hr.trans hrR)).mpr hrR⟩

/-- After the change of radial variable s = radius / R, the planar Dirichlet
energy has factor one and the mass has factor R². Use these factors in the
variational problem on the fixed reference rectangle. -/
def annulus (r R : ℝ) : Sequence :=
  if h : 0 < r ∧ r < R then
    fun k => sSup (fullLower (fun E => h1Form (ratio_valid h.1 h.2) (E*R^2)) k)
  else 0

theorem sobolev_lub (hu : ActionUpper) {a : ℝ} (ha : a ∈ Ioo 0 1) (k : ℕ) :
    IsLUB (fullLower (h1Form ha) k) (sobolev a k) := by
  obtain ⟨p,hp⟩ := sobolev_family hu a ha
  rw [← hp,(smoothCore ha).fullLower_eq k]
  exact (polarSeparation ha).level p k

theorem dilation (hu : ActionUpper) (hr : 0 < r) (hrR : r < R) (k : ℕ) :
    annulus r R k = sobolev (r/R) k / R^2 := by
  have hp := sq_pos_of_pos (hr.trans hrR)
  have ha := ratio_valid hr hrR
  have hh := sobolev_lub hu ha k
  let B := fun E => h1Form ha (E*R^2)
  have he (E : ℝ) : E ∈ fullLower B k ↔ E*R^2 ∈ fullLower (h1Form ha) k := Iff.rfl
  have hl : IsLUB (fullLower B k) (sobolev (r/R) k / R^2) := by
    constructor
    · intro E hE
      exact (le_div_iff₀ hp).mpr (hh.1 ((he E).mp hE))
    · intro b hb
      apply (div_le_iff₀ hp).mpr
      apply hh.2
      intro E hE
      have hc : E/R^2 ∈ fullLower B k := by rw [he,div_mul_cancel₀ _ hp.ne']; exact hE
      exact (div_le_iff₀ hp).mp (hb hc)
  rw [annulus,dite_eq_left (show 0 < r ∧ r < R from ⟨hr,hrR⟩)]
  apply hl.csSup_eq
  obtain ⟨p,hp'⟩ := sobolev_family hu _ ha
  refine ⟨(p.spec k-1)/R^2,?_⟩
  rw [he,div_mul_cancel₀ _ hp.ne',(smoothCore ha).fullLower_eq]
  exact (polarSeparation ha).lower p (by linarith)

theorem dilation_index (hu : ActionUpper) (hr : 0 < r) (hrR : r < R) (k : ℕ) :
    (R^2-r^2)*annulus r R k = D (r/R)*sobolev (r/R) k := by
  have hR := hr.trans hrR
  rw [dilation hu hr hrR,D]
  field_simp

theorem dilation_surplus (hu : ActionUpper) (hr : 0 < r) (hrR : r < R) (E : ℝ) :
    (({k | annulus r R k < E}.ncard:ℝ) - (R^2-r^2)*E/4) =
      surplus (r/R) (sobolev (r/R)) (E*R^2) := by
  have hR := hr.trans hrR
  have he : {k | annulus r R k < E} = {k | sobolev (r/R) k < E*R^2} := by
    ext k
    simp only [Set.mem_ofPred_eq,dilation hu hr hrR,div_lt_iff₀ (sq_pos_of_pos hR)]
  have ho : Ordered (sobolev (r/R)) := by
    obtain ⟨p,hp⟩ := sobolev_family hu _ (ratio_valid hr hrR)
    rw [← hp]
    exact p.ordered (ratio_valid hr hrR)
  rw [he,surplus,count_eq_card ho,D]
  field_simp

end PlanarAnnulus.Fourier

namespace PlanarAnnulus
open Set Filter Topology
variable {s : ℝ → Sequence} {Λ ρ E : ℝ}

/-- The best radius-independent additive correction is strict at every
positive energy and every genuine annulus. -/
theorem surplus_lower (h : FamilyInputs s Λ) (hρ : ρ ∈ Ioo 0 1) (hE : 0 < E) :
    1-Λ/4 < surplus ρ (s ρ) E := by
  have hp : 0 < s ρ 1 := zero_lt_one.trans_le (h.low _ hρ).first
  have hm : 1-Λ/4 < surplus ρ (s ρ) (s ρ 1) := by
    have hh := sharp_strict h hρ (le_rfl : (1:ℕ) ≤ 1)
    rw [correction_one] at hh
    rw [surplus_first (h.ordered _ hρ) hp]
    linarith only [hh]
  rcases eq_or_ne E (s ρ 1) with he | he
  · exact he.symm ▸ hm
  exact hm.trans (surplus_unique hρ (h.ordered _ hρ) (h.tail _ hρ)
    (h.finite _ hρ) (h.low _ hρ) hE he)

/-- The sharp additive coefficient follows by approaching the disk
along the first nonzero eigenvalue. -/
theorem surplus_glb (h : FamilyInputs s Λ) :
    IsGLB {x | ∃ ρ ∈ Ioo (0:ℝ) 1, ∃ E : ℝ, 0 < E ∧ x = surplus ρ (s ρ) E}
      (1-Λ/4) := by
  constructor
  · rintro _ ⟨r,hr,t,ht,rfl⟩
    exact (surplus_lower h hr ht).le
  · intro x hx
    apply ge_of_tendsto (min_surplus_disk_limit h)
    filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ) < 1 by norm_num)] with r hr
    exact hx ⟨r,hr,s r 1,zero_lt_one.trans_le (h.low _ hr).first,rfl⟩

end PlanarAnnulus

end
end

-- CourantFischer.lean
section


/-!
# Courant–Fischer on the completed polar H¹ space
The k-th level is the infimum of the real constants bounding all Rayleigh
quotients on an independent (k+1)-plane. Positive mass is a requirement
for each nonzero vector of the trial plane, and is proved for all the
planes witnessing the upper bound.
-/
noncomputable section
open Set Filter Topology
open scoped RealInnerProductSpace
namespace PlanarAnnulus.Fourier

variable {a E : ℝ} {ha : a ∈ Ioo 0 1} {k j : ℕ}

def dirichletEnergy (x : H1 ha) := ‖x.val.1‖^2
def massL2 (x : H1 ha) := ‖x.val.2‖^2 - dirichletEnergy x
def rayleigh (x : H1 ha) := dirichletEnergy x / massL2 x

theorem h1_self (E : ℝ) (x : H1 ha) :
    h1Form ha E x x = dirichletEnergy x - E*massL2 x := by
  change (1+E)*⟪x.val.1,x.val.1⟫ - E*⟪x.val.2,x.val.2⟫ = _
  rw [real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq]
  unfold massL2 dirichletEnergy
  ring

theorem energy_smooth (ha : a ∈ Ioo 0 1) (u : Sheets a) :
    dirichletEnergy ((smoothCore ha).incl u) = neumannForm ha 0 u u := by
  have h := (smoothCore ha).restrict 0 u u
  rw [h1_self,zero_mul,sub_zero] at h
  exact h

theorem mass_smooth (ha : a ∈ Ioo 0 1) (u : Sheets a) :
    massL2 ((smoothCore ha).incl u) = integral2 a (fun r t => r*(value u r t)^2) := by
  let m := fun r t => r*(value u r t)^2
  have hm : Rect a m := by
    simp only [m,pow_two]
    have hr : Rect a (fun r _ => r) := rect_r continuousOn_id
    exact hr.mul ((sheet u).val.mul (sheet u).val)
  have hd : density (-1) u u = density 0 u u + m := by
    funext r t
    simp only [density,Pi.add_apply,m]
    ring
  have h := (smoothCore ha).restrict (-1) u u
  rw [h1_self,energy_smooth] at h
  change integral2 a (density 0 u u) - (-1)*massL2 ((smoothCore ha).incl u) =
    integral2 a (density (-1) u u) at h
  rw [hd,integral2_add ha.2.le (density_rect ha 0 u u) hm] at h
  change _ = integral2 a m
  linarith only [h]

theorem h1_grad_le (x : H1 ha) : ‖x.val.1‖ ≤ ‖x.val.2‖ := by
  obtain ⟨u,hu⟩ := (smoothCore ha).approx x
  have h₁ : Continuous (fun y : H1 ha => ‖y.val.1‖) := continuous_subtype_val.fst.norm
  have h₂ : Continuous (fun y : H1 ha => ‖y.val.2‖) := continuous_subtype_val.snd.norm
  refine le_of_tendsto_of_tendsto' ((h₁.tendsto x).comp hu) ((h₂.tendsto x).comp hu) ?_
  intro n
  change ‖(gradientForm ha).into (u n)‖ ≤ ‖(energyForm ha).into (u n)‖
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [← real_inner_self_eq_norm_sq,← real_inner_self_eq_norm_sq,
    PositiveForm.into_inner,PositiveForm.into_inner]
  exact form_grad_le ha (u n)

theorem massL2_nonneg (x : H1 ha) : 0 ≤ massL2 x :=
  sub_nonneg.mpr (pow_le_pow_left₀ (norm_nonneg _) (h1_grad_le x) 2)

theorem energy_mass_norm (x : H1 ha) :
    dirichletEnergy x + massL2 x = ‖x‖^2 := by
  change dirichletEnergy x + (‖x.val.2‖^2-dirichletEnergy x) = ‖x.val‖^2
  rw [Prod.norm_def,max_eq_right (h1_grad_le x)]
  ring

theorem nonpositive_rayleigh (x : H1 ha) (hx : x ≠ 0) :
    h1Form ha E x x ≤ 0 ↔ 0 < massL2 x ∧ rayleigh x ≤ E := by
  rw [h1_self]
  constructor
  · intro he
    have hp : 0 < massL2 x := by
      by_contra! h
      have hz := le_antisymm h (massL2_nonneg x)
      rw [hz,mul_zero,sub_zero] at he
      have hn := sq_pos_of_pos (norm_pos_iff.mpr hx)
      linarith only [hz,he,hn,energy_mass_norm x]
    exact ⟨hp,(div_le_iff₀ hp).mpr (sub_nonpos.mp he)⟩
  · rintro ⟨hp,hq⟩
    exact sub_nonpos.mpr ((div_le_iff₀ hp).mp hq)

section
variable {V : Type} [AddCommGroup V] [Module ℝ V]

/-- Every independent (k+1)-plane meets every intersection of k kernels
in a nonzero vector. -/
theorem plane_kernel {u : Fin (k+1) → V} (hu : LinearIndependent ℝ u)
    (L : Fin k → (V →ₗ[ℝ] ℝ)) :
    ∃ x ∈ Submodule.span ℝ (Set.range u), x ≠ 0 ∧ ∀ i, L i x = 0 := by
  let t : Fin (k+1) → Fin k → ℝ := fun j i => L i (u j)
  have hd : ¬LinearIndependent ℝ t := by
    intro h
    have hh := h.fintype_card_le_finrank
    simp only [Module.finrank_pi,Fintype.card_fin] at hh
    omega
  obtain ⟨c,hc,j,hj⟩ := Fintype.not_linearIndependent_iff.mp hd
  refine ⟨∑ i, c i • u i,(Submodule.mem_span_range_iff_exists_fun ℝ).mpr ⟨c,rfl⟩,?_,?_⟩
  · exact fun he => hj (Fintype.linearIndependent_iff.mp hu c he j)
  · intro i
    have hh := congrFun hc i
    simpa [t,map_sum,Finset.sum_apply] using hh

variable {B : V →ₗ[ℝ] V →ₗ[ℝ] ℝ} {u : Fin j → V}

theorem negative_sum (hn : Negative B u) (c : Fin j → ℝ) {i : Fin j} (hi : c i ≠ 0) :
    B (∑ l, c l • u l) (∑ l, c l • u l) < 0 := by
  have he : B (∑ l, c l • u l) (∑ l, c l • u l) = ∑ l, (c l)^2 * B (u l) (u l) := by
    rw [LinearMap.map_sum₂]
    apply Finset.sum_congr rfl
    intro l _
    rw [LinearMap.map_smul₂,map_sum,Finset.sum_eq_single l]
    · rw [map_smul,smul_eq_mul,smul_eq_mul]
      ring
    · intro r _ hrl
      rw [map_smul,hn.2 l r hrl.symm,smul_zero]
    · simp
  rw [he]
  have hh : ∀ l, (c l)^2 * B (u l) (u l) ≤ 0 :=
    fun l => mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) (hn.1 l).le
  have ht := mul_neg_of_pos_of_neg (sq_pos_of_ne_zero hi) (hn.1 i)
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
  exact add_neg_of_neg_of_nonpos ht (Finset.sum_nonpos (fun l _ => hh l))

theorem negative_independent (hn : Negative B u) : LinearIndependent ℝ u := by
  refine Fintype.linearIndependent_iff.mpr ?_
  intro c hc i
  by_contra hi
  have h := negative_sum hn c hi
  rw [hc,map_zero] at h
  exact lt_irrefl _ h

theorem negative_on_span (hn : Negative B u) {x : V}
    (hx : x ∈ Submodule.span ℝ (Set.range u)) (h : x ≠ 0) : B x x < 0 := by
  obtain ⟨c,rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp hx
  by_cases hc : ∀ i, c i = 0
  · exact False.elim (h (by simp [hc]))
  obtain ⟨i,hi⟩ := not_forall.mp hc
  exact negative_sum hn c hi
end

/-- Uniform upper bounds on every Rayleigh quotient in a trial plane.
The independent generators make the dimension requirement explicit. -/
def trialBounds (ha : a ∈ Ioo 0 1) (k : ℕ) : Set ℝ :=
  {E | ∃ u : Fin (k+1) → H1 ha, LinearIndependent ℝ u ∧
    ∀ x ∈ Submodule.span ℝ (Set.range u), x ≠ 0 → 0 < massL2 x ∧ rayleigh x ≤ E}

theorem trial_of_missing_lower (h : E ∉ fullLower (h1Form ha) k) : E ∈ trialBounds ha k := by
  let d := smoothCore ha
  obtain ⟨u,hu⟩ := d.negative h (le_refl (k+1))
  let v := fun i => d.incl (u i)
  have hn : Negative (h1Form ha E) v := by
    constructor
    · intro i
      exact (d.restrict E (u i) (u i)).trans_lt (hu.1 i)
    · intro i l hil
      exact (d.restrict E (u i) (u l)).trans (hu.2 i l hil)
  refine ⟨v,negative_independent hn,?_⟩
  intro x hx hne
  exact (nonpositive_rayleigh x hne).mp (negative_on_span hn hx hne).le

theorem lower_le_trial {L : ℝ} (hL : L ∈ fullLower (h1Form ha) k)
    (hE : E ∈ trialBounds ha k) : L ≤ E := by
  obtain ⟨u,hu,hq⟩ := hE
  obtain ⟨A,hA⟩ := hL
  obtain ⟨x,hx,hn,hk⟩ := plane_kernel hu A
  obtain ⟨hp,he⟩ := hq x hx hn
  have h := hA x hk
  rw [h1_self] at h
  exact ((le_div_iff₀ hp).mpr (sub_nonneg.mp h)).trans he

/-- Variational Courant–Fischer for the concrete completed Neumann form. -/
theorem courantFischer (hu : ActionUpper) {a : ℝ} (ha : a ∈ Ioo 0 1) (k : ℕ) :
    IsGLB (trialBounds ha k) (sobolev a k) := by
  have hl := sobolev_lub hu ha k
  constructor
  · intro E hE
    exact hl.2 (fun _ hL => lower_le_trial hL hE)
  · intro r hr
    by_contra! h
    obtain ⟨E,hE,hEr⟩ := exists_between h
    have hn : E ∉ fullLower (h1Form ha) k := fun he => hE.not_ge (hl.1 he)
    exact hEr.not_ge (hr (trial_of_missing_lower hn))

variable {r R : ℝ}

/-- The physical mass of a pullback to the unit outer radius acquires
the area factor R². Dirichlet energy is unchanged in two dimensions. -/
def annulusTrialBounds (hr : 0 < r) (hrR : r < R) (k : ℕ) : Set ℝ :=
  {E | ∃ u : Fin (k+1) → H1 (ratio_valid hr hrR), LinearIndependent ℝ u ∧
    ∀ x ∈ Submodule.span ℝ (Set.range u), x ≠ 0 → 0 < massL2 x ∧
      dirichletEnergy x / (massL2 x * R^2) ≤ E}

/-- Courant–Fischer with the physical Rayleigh quotient at arbitrary radii. -/
theorem annulusCourantFischer (hu : ActionUpper) (hr : 0 < r) (hrR : r < R) (k : ℕ) :
    IsGLB (annulusTrialBounds hr hrR k) (annulus r R k) := by
  have hp := sq_pos_of_pos (hr.trans hrR)
  have hh := courantFischer hu (ratio_valid hr hrR) k
  have he (E : ℝ) : E ∈ annulusTrialBounds hr hrR k ↔
      E*R^2 ∈ trialBounds (ratio_valid hr hrR) k := by
    simp only [annulusTrialBounds, trialBounds, Set.mem_ofPred_eq, rayleigh, ← div_div,
      div_le_iff₀ hp]
  rw [dilation hu hr hrR]
  constructor
  · intro E hE
    exact (div_le_iff₀ hp).mpr (hh.1 ((he E).mp hE))
  · intro b hb
    apply (le_div_iff₀ hp).mpr
    apply hh.2
    intro E hE
    have hc : E/R^2 ∈ annulusTrialBounds hr hrR k := by
      rw [he,div_mul_cancel₀ _ hp.ne']
      exact hE
    exact (le_div_iff₀ hp).mp (hb hc)

end PlanarAnnulus.Fourier

end
end

-- ZeroTrace.lean
section


/-!
# Polynomial tests with both endpoints fixed
Any continuous function on the compact radial interval can be approximated
in the reciprocal-radius L² norm by polynomials vanishing at both endpoints.
-/
noncomputable section
open Real Set Filter Topology MeasureTheory
open scoped Polynomial
namespace PlanarAnnulus.Fourier.Closure
open Radial

variable {a : ℝ} {g : Fn}

def zeroWeight (a x : ℝ) := (x-a)*(1-x)

theorem zeroWeight_cont (a : ℝ) : Continuous (zeroWeight a) :=
  (continuous_id.sub continuous_const).mul (continuous_const.sub continuous_id)

theorem zeroWeight_mem (ha : a ∈ Ioo 0 1) {x : ℝ} (hx : x ∈ Icc a 1) :
    zeroWeight a x ∈ Icc (0:ℝ) 1 := by
  have hx0 := ha.1.trans_le hx.1
  exact ⟨mul_nonneg (sub_nonneg.mpr hx.1) (sub_nonneg.mpr hx.2),
    (mul_le_of_le_one_left (sub_nonneg.mpr hx.2)
      (show x-a ≤ 1 by linarith [ha.1,hx.2])).trans (by linarith [hx0])⟩

theorem zeroWeight_control {x d t q : ℝ} (hd : d ∈ Icc (0:ℝ) 1)
    (ht : 0 < t) (hl : t ≤ 1) (hq : |q-x/(d+t)| < t) :
    |x - d*q| ≤ |x|+1 := by
  have hs : 0 < d+t := add_pos_of_nonneg_of_pos hd.1 ht
  have he : x - d*q = x*(t/(d+t)) + d*(x/(d+t)-q) := by field_simp; ring
  have ht' : |t/(d+t)| ≤ 1 := by
    rw [abs_of_pos (div_pos ht hs)]
    exact (div_le_one hs).mpr (le_add_of_nonneg_left hd.1)
  have hq' : |x/(d+t)-q| ≤ 1 := by rw [abs_sub_comm]; exact hq.le.trans hl
  rw [he]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) ht'
  · rw [abs_mul,abs_of_nonneg hd.1]
    exact (mul_le_of_le_one_left (abs_nonneg _) hd.2).trans hq'

theorem zeroWeight_limit {x d : ℝ} {t q : ℕ → ℝ} (hd : 0 < d)
    (ht : Tendsto t atTop (𝓝 0)) (hq : ∀ n, |q n - x/(d+t n)| < t n) :
    Tendsto (fun n => d*q n) atTop (𝓝 x) := by
  have hh : Tendsto (fun n => x/(d+t n)) atTop (𝓝 (x/d)) := by
    have hv := (tendsto_const_nhds (x:=x)).div
      ((tendsto_const_nhds (x:=d)).add ht) (by simpa using hd.ne')
    rw [add_zero] at hv
    exact hv
  have he : Tendsto q atTop (𝓝 (x/d)) := by
    have h₁ := hh.sub ht
    have h₂ := hh.add ht
    rw [sub_zero] at h₁
    rw [add_zero] at h₂
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le h₁ h₂ ?_ ?_
    · intro n
      linarith only [(abs_lt.mp (hq n)).1]
    · intro n
      linarith only [(abs_lt.mp (hq n)).2]
  simpa only [mul_div_cancel₀ _ hd.ne'] using he.const_mul d

def pError (g : Fn) (p : ℝ[X]) (s : ℝ) := (g s-p.eval s)^2/s

theorem pError_cont (ha : a ∈ Ioo 0 1) (hg : ContinuousOn g (Icc a 1)) (p : ℝ[X]) :
    ContinuousOn (pError g p) (Icc a 1) :=
  ((hg.sub p.continuousOn).pow 2).div continuousOn_id (fun _ h => (ha.1.trans_le h.1).ne')

theorem polynomial_zero_approx (ha : a ∈ Ioo 0 1) (hg : ContinuousOn g (Icc a 1))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ p : ℝ[X], p.eval a = 0 ∧ p.eval 1 = 0 ∧ (∫ s in a..1, pError g p s) < ε := by
  let t : ℕ → ℝ := fun n => 1/((n:ℝ)+1)
  have ht : Tendsto t atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have ht0 (n : ℕ) : 0 < t n := by unfold t; positivity
  have ht1 (n : ℕ) : t n ≤ 1 := by
    unfold t
    exact div_le_one_of_le₀ (le_add_of_nonneg_left (Nat.cast_nonneg n)) (by positivity)
  have hq : ∀ n : ℕ, ∃ q : ℝ[X], ∀ s ∈ Icc a 1,
      |q.eval s-g s/(zeroWeight a s+t n)| < t n := by
    intro n
    refine exists_polynomial_near_of_continuousOn a 1 _ ?_ _ (ht0 n)
    exact hg.div ((zeroWeight_cont a).continuousOn.add continuousOn_const)
      (fun _ hs => (add_pos_of_nonneg_of_pos (zeroWeight_mem ha hs).1 (ht0 n)).ne')
  choose q hq using hq
  let p := fun n : ℕ => (Polynomial.X-Polynomial.C a)*(1-Polynomial.X)*(q n)
  have hp (n : ℕ) (s : ℝ) : (p n).eval s = zeroWeight a s*(q n).eval s := by
    simp [p,zeroWeight]
  let B := fun s => (|g s|+1)^2/s
  have hB : ContinuousOn B (Icc a 1) :=
    ((hg.abs.add continuousOn_const).pow 2).div continuousOn_id
      (fun _ h => (ha.1.trans_le h.1).ne')
  have hi : Tendsto (fun n => ∫ s in a..1, pError g (p n) s) atTop (𝓝 0) := by
    have hh : Tendsto (fun n => ∫ s in a..1, pError g (p n) s) atTop
        (𝓝 (∫ _s in a..(1:ℝ), (0:ℝ))) := by
      apply intervalIntegral.tendsto_integral_filter_of_dominated_convergence
        (F:=fun n => pError g (p n)) (f:=fun _ => (0:ℝ)) B
      · apply Eventually.of_forall
        intro n
        rw [uIoc_of_le ha.2.le]
        exact ((pError_cont ha hg (p n)).mono Ioc_subset_Icc_self).aestronglyMeasurable
          measurableSet_Ioc
      · apply Eventually.of_forall
        intro n
        apply Eventually.of_forall
        intro s hs
        rw [uIoc_of_le ha.2.le] at hs
        have hs' := Ioc_subset_Icc_self hs
        have hs0 := ha.1.trans hs.1
        have hb := zeroWeight_control (zeroWeight_mem ha hs') (ht0 n) (ht1 n) (hq n s hs')
        unfold pError B
        rw [hp,Real.norm_eq_abs,abs_of_nonneg (div_nonneg (sq_nonneg _) hs0.le)]
        apply div_le_div_of_nonneg_right _ hs0.le
        simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hb 2
      · exact hB.intervalIntegrable_of_Icc ha.2.le
      · filter_upwards [Measure.ae_ne volume (1:ℝ)] with s hne
        intro hs
        rw [uIoc_of_le ha.2.le] at hs
        have hd : 0 < zeroWeight a s :=
          mul_pos (sub_pos.mpr hs.1) (sub_pos.mpr (lt_of_le_of_ne hs.2 hne))
        have hl := zeroWeight_limit hd ht (q:=fun n => (q n).eval s)
          (fun n => hq n s (Ioc_subset_Icc_self hs))
        have he := (((tendsto_const_nhds (x:=g s)).sub hl).pow 2).div_const s
        simpa only [pError,hp,sub_self,zero_pow (by decide : 2 ≠ 0),zero_div] using he
    simpa using hh
  obtain ⟨n,hn⟩ := (hi.eventually (gt_mem_nhds hε)).exists
  exact ⟨p n,by simp [hp,zeroWeight],by simp [hp,zeroWeight],hn⟩

end PlanarAnnulus.Fourier.Closure
end
end

-- RadialLower.lean
section


/-!
# Lower semicontinuity in one angular frequency

Complete squares against a polynomial p that vanishes at both ends.
The mixed total derivative integrates to zero. Let the penalty parameter
decrease to zero after fixing p. The estimate works without assuming traces
of the limiting functions or pointwise convergence of their derivatives.
-/
noncomputable section
open Real Set Filter Topology MeasureTheory
open scoped Polynomial
namespace PlanarAnnulus.Fourier.Closure
open Radial

variable {a θ ε : ℝ} {m : ℕ} {p : ℝ[X]}

theorem dual_square {s : ℝ} (hs : 0 < s) (ht : 0 < θ)
    (u v U V y z M : ℝ) (hM : 0 ≤ M) :
    s*V^2 + M/s*v^2 ≤ s*(V-U)^2 + M/s*(v-u)^2 + (s*V-y)^2/s +
      θ*((z-M/s*v)^2/s) + (1/θ)*(s*u^2) + 2*(U*y+u*z) := by
  have he : s*(V-U)^2 + M/s*(v-u)^2 + (s*V-y)^2/s +
      θ*((z-M/s*v)^2/s) + (1/θ)*(s*u^2) + 2*(U*y+u*z) =
      s*V^2 + M/s*v^2 + (s*(V-U)-y)^2/s + M/s*u^2 +
        (s*u+θ*(z-M/s*v))^2/(s*θ) := by
    field_simp
    ring
  rw [he]
  have h₁ := div_nonneg (sq_nonneg (s*(V-U)-y)) hs.le
  have h₂ := mul_nonneg (div_nonneg hM hs.le) (sq_nonneg u)
  have h₃ := div_nonneg (sq_nonneg (s*u+θ*(z-M/s*v))) (mul_pos hs ht).le
  linarith only [h₁,h₂,h₃]

def totalD (p : ℝ[X]) (u : Core a) (s : ℝ) :=
  slopeOf u s*p.eval s+u.val s*p.derivative.eval s

theorem totalD_cont (p : ℝ[X]) (u : Core a) :
    ContinuousOn (totalD p u) (Icc a 1) :=
  ((coreTest u).slope.mul p.continuousOn).add ((coreTest u).value.mul p.derivative.continuousOn)

theorem totalD_zero (ha : a ∈ Ioo 0 1) (u : Core a) (h₀ : p.eval a = 0) (h₁ : p.eval 1 = 0) :
    (∫ s in a..1, totalD p u s) = 0 := by
  have hd : ∀ s ∈ Ioo a 1,
      HasDerivAt (fun s => u.val s * p.eval s) (totalD p u s) s :=
    fun s hs => ((coreTest u).deriv s hs).mul (p.hasDerivAt s)
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ha.2.le
    ((coreTest u).value.mul p.continuousOn) hd
    ((totalD_cont p u).intervalIntegrable_of_Icc ha.2.le)
  simpa [h₀,h₁] using h

def penalty (p : ℝ[X]) (m : ℕ) (v : Core a) (s : ℝ) :=
  (p.derivative.eval s-(m:ℝ)^2/s*v.val s)^2/s

theorem penalty_cont (ha : a ∈ Ioo 0 1) (p : ℝ[X]) (m : ℕ) (v : Core a) :
    ContinuousOn (penalty p m v) (Icc a 1) := by
  have hn : ∀ s ∈ Icc a 1, id s ≠ (0:ℝ) := fun _ h => (ha.1.trans_le h.1).ne'
  exact ((p.derivative.continuousOn.sub ((continuousOn_const.div continuousOn_id hn).mul
    (coreTest v).value)).pow 2).div continuousOn_id hn

def flux (v : Core a) (s : ℝ) := s*slopeOf v s

theorem flux_cont (v : Core a) : ContinuousOn (flux v) (Icc a 1) :=
  continuousOn_id.mul (coreTest v).slope

theorem energy_eq (ha : a ∈ Ioo 0 1) (m : ℕ) (v : Core a) {g : Fn}
    (h : Test a 1 v.val g) :
    radialForm ha m 0 v v = energy a 1 m v.val g := by
  rw [form_residual ha _ _ h,residual_eq ha.1 ha.2.le h,zero_mul,sub_zero]

theorem sub_test (v u : Core a) :
    Test a 1 (v-u).val (slopeOf v-slopeOf u) :=
  ⟨(coreTest v).value.sub (coreTest u).value,
   (coreTest v).slope.sub (coreTest u).slope,
   fun _ hs => ((coreTest v).deriv _ hs).sub ((coreTest u).deriv _ hs)⟩

theorem dual_bound (ha : a ∈ Ioo 0 1) (ht : 0 < θ)
    (h₀ : p.eval a = 0) (h₁ : p.eval 1 = 0) (m : ℕ) (v u : Core a) :
    radialForm ha m 0 v v ≤
      radialForm ha m 0 (v-u) (v-u) + (∫ s in a..1, pError (flux v) p s) +
      θ*(∫ s in a..1, penalty p m v s) + (1/θ)*mass a 1 u.val := by
  rw [energy_eq ha m v (coreTest v),energy_eq ha m (v-u) (sub_test v u)]
  have hv := ((coreTest v).form ha.1 m).intervalIntegrable_of_Icc (μ:=volume) ha.2.le
  have hs := ((sub_test v u).form ha.1 m).intervalIntegrable_of_Icc (μ:=volume) ha.2.le
  have he := (pError_cont ha (flux_cont v) p).intervalIntegrable_of_Icc (μ:=volume) ha.2.le
  have hp := (penalty_cont ha p m v).intervalIntegrable_of_Icc (μ:=volume) ha.2.le
  have hm := (coreTest u).dens.intervalIntegrable_of_Icc (μ:=volume) ha.2.le
  have hd := (totalD_cont p u).intervalIntegrable_of_Icc (μ:=volume) ha.2.le
  have h₁' := hs.add he
  have h₂' := h₁'.add (hp.const_mul θ)
  have h₃' := h₂'.add (hm.const_mul (1/θ))
  have hh := intervalIntegral.integral_mono_on ha.2.le hv (h₃'.add (hd.const_mul 2))
    (fun s h => dual_square (ha.1.trans_le h.1) ht (u.val s) (v.val s) (slopeOf u s)
      (slopeOf v s) (p.eval s) (p.derivative.eval s) ((m:ℝ)^2) (sq_nonneg _))
  rw [intervalIntegral.integral_add h₃' (hd.const_mul 2),
      intervalIntegral.integral_add h₂' (hm.const_mul (1/θ)),
      intervalIntegral.integral_add h₁' (hp.const_mul θ),
      intervalIntegral.integral_add hs he,intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,
      totalD_zero ha u h₀ h₁,mul_zero,add_zero] at hh
  exact hh

/-- For fixed v, each positive tolerance permits a finite mass penalty. -/
theorem radial_penalty (ha : a ∈ Ioo 0 1) (m : ℕ) (v : Core a) (hε : 0 < ε) :
    ∃ L : ℝ, 0 < L ∧ ∀ u : Core a,
      radialForm ha m 0 v v ≤ radialForm ha m 0 (v-u) (v-u) + ε + L*mass a 1 u.val := by
  obtain ⟨p,h₀,h₁,hp⟩ := polynomial_zero_approx ha (flux_cont v) (half_pos hε)
  let t := fun n : ℕ => 1/((n:ℝ)+1)
  have ht : Tendsto t atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hd := ht.mul_const (∫ s in a..1, penalty p m v s)
  rw [zero_mul] at hd
  obtain ⟨n,hn⟩ := (hd.eventually (gt_mem_nhds (half_pos hε))).exists
  have hn0 : 0 < t n := by unfold t; positivity
  refine ⟨1/t n,by positivity,fun u => ?_⟩
  refine (dual_bound ha hn0 h₀ h₁ m v u).trans ?_
  linarith only [hp,hn]

end PlanarAnnulus.Fourier.Closure
end
end

-- PositiveMass.lean
section


/-!
# Positive mass for every nonzero element of the annular energy completion

A massless limit of smooth tests is orthogonal in the energy norm to the
gradient of every smooth test. The proof estimates finite Fourier sums first
and then passes to the entire gradient by Parseval.
-/
noncomputable section
open Real Set Filter Topology MeasureTheory
namespace PlanarAnnulus.Fourier
open Radial
namespace Closure

variable {a : ℝ} {ha : a ∈ Ioo 0 1} {ε : ℝ}

def modeEnergy (ha : a ∈ Ioo 0 1) (v : Sheets a) (z : ℤ) :=
  radialForm ha z.natAbs 0 (project z v) (project z v)

theorem modeEnergy_nonneg (ha : a ∈ Ioo 0 1) (v : Sheets a) (z : ℤ) :
    0 ≤ modeEnergy ha v z := by
  unfold modeEnergy
  rw [energy_eq ha _ _ (coreTest _)]
  exact energy_nonneg ha.1 ha.2.le _ _ _

theorem mass_mode (ha : a ∈ Ioo 0 1) (v : Sheets a) (z : ℤ) :
    mass a 1 (project z v).val ≤ massL2 ((smoothCore ha).incl v) := by
  have hv := (full_parseval ha v (-1)).sub (full_parseval ha v 0)
  have hm : HasSum (fun i : ℤ => mass a 1 (project i v).val)
      (massL2 ((smoothCore ha).incl v)) := by
    have he : neumannForm ha (-1) v v - neumannForm ha 0 v v =
        massL2 ((smoothCore ha).incl v) := by
      rw [← (smoothCore ha).restrict (-1),← (smoothCore ha).restrict 0,h1_self,h1_self]
      ring
    rw [he] at hv
    apply hv.congr_fun
    intro i
    change mass a 1 (project i v).val =
      radialForm ha i.natAbs (-1) (project i v) (project i v) -
      radialForm ha i.natAbs 0 (project i v) (project i v)
    rw [form_residual ha _ _ (coreTest _), form_residual ha _ _ (coreTest _),
        residual_eq ha.1 ha.2.le (coreTest _),residual_eq ha.1 ha.2.le (coreTest _)]
    ring
  simpa using sum_le_hasSum ({z} : Finset ℤ)
    (fun i _ => mass_nonneg ha.1 ha.2.le (project i v).val) hm

theorem finite_penalty (ha : a ∈ Ioo 0 1) (v : Sheets a) (I : Finset ℤ)
    (hε : 0 < ε) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ u : Sheets a,
      (∑ z ∈ I, modeEnergy ha v z) ≤ (∑ z ∈ I, modeEnergy ha (v-u) z) +
        ε + L*massL2 ((smoothCore ha).incl u) := by
  induction I using Finset.induction_on generalizing ε with
  | empty =>
    exact ⟨0,le_rfl,fun _ => by simpa using hε.le⟩
  | @insert i I hi ih =>
    obtain ⟨A,hA,ha'⟩ := ih (half_pos hε)
    obtain ⟨B,hB,hb'⟩ := radial_penalty ha i.natAbs (project i v) (half_pos hε)
    refine ⟨A+B,add_nonneg hA hB.le,fun u => ?_⟩
    have hl : modeEnergy ha v i ≤ modeEnergy ha (v-u) i + ε/2 +
        B * mass a 1 (project i u).val := by
      unfold modeEnergy
      rw [map_sub]
      exact hb' (project i u)
    have hm := mul_le_mul_of_nonneg_left (mass_mode ha u i) hB.le
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    linarith only [hl,hm,ha' u]

theorem energy_penalty (ha : a ∈ Ioo 0 1) (v : Sheets a) (I : Finset ℤ)
    (hε : 0 < ε) :
    ∃ L : ℝ, ∀ u : Sheets a, (∑ z ∈ I, modeEnergy ha v z) ≤
      dirichletEnergy ((smoothCore ha).incl v - (smoothCore ha).incl u) +
        ε + L*massL2 ((smoothCore ha).incl u) := by
  obtain ⟨L,_,hL⟩ := finite_penalty ha v I hε
  refine ⟨L,fun u => (hL u).trans ?_⟩
  rw [← map_sub,energy_smooth]
  have hh : HasSum (modeEnergy ha (v-u)) (neumannForm ha 0 (v-u) (v-u)) :=
    full_parseval ha (v-u) 0
  exact add_le_add (add_le_add
    (sum_le_hasSum I (fun i _ => modeEnergy_nonneg ha (v-u) i) hh) le_rfl) le_rfl

theorem energy_cont {a : ℝ} {ha : a ∈ Ioo 0 1} :
    Continuous (fun x : H1 ha => dirichletEnergy x) :=
  continuous_subtype_val.fst.norm.pow 2

theorem mass_cont {a : ℝ} {ha : a ∈ Ioo 0 1} :
    Continuous (fun x : H1 ha => massL2 x) :=
  (continuous_subtype_val.snd.norm.pow 2).sub energy_cont

theorem massless_bound {x : H1 ha} (hx : massL2 x = 0) (v : Sheets a) :
    dirichletEnergy ((smoothCore ha).incl v) ≤
    dirichletEnergy ((smoothCore ha).incl v - x) := by
  obtain ⟨u,hu⟩ := (smoothCore ha).approx x
  rw [energy_smooth]
  apply le_of_tendsto (full_parseval ha v 0)
  apply Eventually.of_forall
  intro I
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨L,hL⟩ := energy_penalty ha v I hε
  have hm : Tendsto (fun n => massL2 ((smoothCore ha).incl (u n))) atTop (𝓝 0) := by
    rw [← hx]
    exact (mass_cont.tendsto x).comp hu
  have he : Tendsto (fun n =>
      dirichletEnergy ((smoothCore ha).incl v-(smoothCore ha).incl (u n))) atTop
      (𝓝 (dirichletEnergy ((smoothCore ha).incl v-x))) :=
    (energy_cont.tendsto _).comp (tendsto_const_nhds.sub hu)
  have hh := (he.add_const ε).add (hm.const_mul L)
  rw [mul_zero,add_zero] at hh
  exact ge_of_tendsto hh (Eventually.of_forall fun n => hL (u n))

end Closure
open Closure

variable {a : ℝ} {ha : a ∈ Ioo 0 1} {r R : ℝ}

/-- The L² mass detects every nonzero element in the completed form domain. -/
theorem massL2_pos {x : H1 ha} (hx : x ≠ 0) : 0 < massL2 x := by
  by_contra! h
  have hz := le_antisymm h (massL2_nonneg x)
  obtain ⟨u,hu⟩ := (smoothCore ha).approx x
  have he : dirichletEnergy x ≤ dirichletEnergy (x-x) :=
    le_of_tendsto_of_tendsto' ((energy_cont.tendsto _).comp hu)
      ((energy_cont.tendsto _).comp (hu.sub tendsto_const_nhds))
      (fun n => massless_bound hz (u n))
  have h0 : dirichletEnergy (0 : H1 ha) = 0 := by simp [dirichletEnergy]
  rw [sub_self,h0] at he
  linarith only [hz,he,energy_mass_norm x,sq_pos_of_pos (norm_pos_iff.mpr hx)]

/-- Courant–Fischer on all independent planes, with no auxiliary mass condition. -/
theorem fullCourantFischer (hu : ActionUpper) (ha : a ∈ Ioo 0 1) (k : ℕ) :
    IsGLB {E | ∃ u : Fin (k+1) → H1 ha, LinearIndependent ℝ u ∧
      ∀ x ∈ Submodule.span ℝ (Set.range u), x ≠ 0 → rayleigh x ≤ E}
      (sobolev a k) := by
  have he : trialBounds ha k = {E | ∃ u : Fin (k+1) → H1 ha, LinearIndependent ℝ u ∧
      ∀ x ∈ Submodule.span ℝ (Set.range u), x ≠ 0 → rayleigh x ≤ E} := by
    ext E
    constructor
    · rintro ⟨u,hu,h⟩
      exact ⟨u,hu,fun x hx hn => (h x hx hn).2⟩
    · rintro ⟨u,hu,h⟩
      exact ⟨u,hu,fun x hx hn => ⟨massL2_pos hn,h x hx hn⟩⟩
  rw [← he]
  exact courantFischer hu ha k

/-- The unconstrained physical Rayleigh quotient for arbitrary positive radii. -/
theorem fullAnnulusCourantFischer (hu : ActionUpper) (hr : 0 < r) (hrR : r < R) (k : ℕ) :
    IsGLB {E | ∃ u : Fin (k+1) → H1 (ratio_valid hr hrR), LinearIndependent ℝ u ∧
      ∀ x ∈ Submodule.span ℝ (Set.range u), x ≠ 0 →
        dirichletEnergy x / (massL2 x * R^2) ≤ E} (annulus r R k) := by
  have he : annulusTrialBounds hr hrR k =
      {E | ∃ u : Fin (k+1) → H1 (ratio_valid hr hrR), LinearIndependent ℝ u ∧
      ∀ x ∈ Submodule.span ℝ (Set.range u), x ≠ 0 →
        dirichletEnergy x / (massL2 x * R^2) ≤ E} := by
    ext E
    constructor
    · rintro ⟨u,hu,h⟩
      exact ⟨u,hu,fun x hx hn => (h x hx hn).2⟩
    · rintro ⟨u,hu,h⟩
      exact ⟨u,hu,fun x hx hn => ⟨massL2_pos hn,h x hx hn⟩⟩
  rw [← he]
  exact annulusCourantFischer hu hr hrR k

end PlanarAnnulus.Fourier
end
end

-- LowSeparation.lean
section


/-!
# Analytic low-index separation on a planar Neumann annulus
The order-three and order-four polynomial trials are independent of the
interval certificate and of the phase estimate. At index 7 an excited
radial test supplies the eighth direction on the small-hole side.
-/
noncomputable section
open Set MeasureTheory
namespace PlanarAnnulus.LowSeparation
open Radial Excited

variable {a x : ℝ} {k : ℕ}

def f3 (s : ℝ) := 7*s^3-7*s^5+2*s^7
def g3 (s : ℝ) := 21*s^2-35*s^4+14*s^6
def f4 (s : ℝ) := 5*s^4-6*s^6+2*s^8
def g4 (s : ℝ) := 20*s^3-36*s^5+16*s^7

theorem test3 (a : ℝ) : Test a 1 f3 g3 := by
  constructor
  · unfold f3; fun_prop
  · unfold g3; fun_prop
  · intro s _
    unfold f3 g3
    convert! ((((hasDerivAt_pow 3 s).const_mul (7:ℝ)).sub
      ((hasDerivAt_pow 5 s).const_mul (7:ℝ))).add
      ((hasDerivAt_pow 7 s).const_mul (2:ℝ))) using 1
    norm_num
    ring

theorem test4 (a : ℝ) : Test a 1 f4 g4 := by
  constructor
  · unfold f4; fun_prop
  · unfold g4; fun_prop
  · intro s _
    unfold f4 g4
    convert! ((((hasDerivAt_pow 4 s).const_mul (5:ℝ)).sub
      ((hasDerivAt_pow 6 s).const_mul (6:ℝ))).add
      ((hasDerivAt_pow 8 s).const_mul (2:ℝ))) using 1
    norm_num
    ring

def P3 (s : ℝ) :=
  147*s^6 - (6836/17)*s^8 + (7201/17)*s^10 - (25696/119)*s^12 +
      (43212/833)*s^14 - (3676/833)*s^16

def P4 (s : ℝ) :=
  100*s^8 - (2483/8)*s^10 + (1507/4)*s^12 - (7781/35)*s^14 +
      (2489/40)*s^16 - (563/90)*s^18

set_option maxHeartbeats 1200000 in
theorem P3_deriv (hx : 0 < x) :
    HasDerivAt P3 (defect 3 (14704/833) f3 g3 x) x := by
  unfold P3
  convert! (((((((hasDerivAt_pow 6 x).const_mul (147:ℝ)).sub
    ((hasDerivAt_pow 8 x).const_mul (6836/17:ℝ))).add
    ((hasDerivAt_pow 10 x).const_mul (7201/17:ℝ))).sub
    ((hasDerivAt_pow 12 x).const_mul (25696/119:ℝ))).add
    ((hasDerivAt_pow 14 x).const_mul (43212/833:ℝ))).sub
    ((hasDerivAt_pow 16 x).const_mul (3676/833:ℝ))) using 1
  norm_num [defect,form,dens,f3,g3]
  field_simp
  ring

set_option maxHeartbeats 1200000 in
theorem P4_deriv (hx : 0 < x) :
    HasDerivAt P4 (defect 4 (563/20) f4 g4 x) x := by
  unfold P4
  convert! (((((((hasDerivAt_pow 8 x).const_mul (100:ℝ)).sub
    ((hasDerivAt_pow 10 x).const_mul (2483/8:ℝ))).add
    ((hasDerivAt_pow 12 x).const_mul (1507/4:ℝ))).sub
    ((hasDerivAt_pow 14 x).const_mul (7781/35:ℝ))).add
    ((hasDerivAt_pow 16 x).const_mul (2489/40:ℝ))).sub
    ((hasDerivAt_pow 18 x).const_mul (563/90:ℝ))) using 1
  norm_num [defect,form,dens,f4,g4]
  field_simp
  ring

theorem P3_nonneg (ha : a ∈ Ioo 0 1) (h : a ≤ 1/2) : 0 ≤ P3 a := by
  have ha0 := ha.1
  have he : P3 a = a^6*(147-6836/17*a^2) + a^10*(7201/17-25696/119*a^2) +
      a^14*(43212/833-3676/833*a^2) := by unfold P3; ring
  have hb : a^2 ≤ 1/4 := by nlinarith
  rw [he]
  exact add_nonneg (add_nonneg (mul_nonneg (by positivity) (by linarith))
    (mul_nonneg (by positivity) (by linarith))) (mul_nonneg (by positivity) (by linarith))

theorem ground3_small (ha : a ∈ Ioo 0 1) (hs : a ≤ 1/2) : ground a 3 ≤ 14704/833 := by
  have hm : 0 < mass a 1 f3 := by
    apply mass_pos ha.1 ha.2 (test3 a)
    intro s h
    have h0 := ha.1.trans h.1
    have h1 : 0 < 1-s^2 := by nlinarith [h.2]
    have he : f3 s = s^3*(7*(1-s^2)+2*s^4) := by unfold f3;ring
    rw [he]
    positivity
  apply ground_le_of_residual ha (test3 a) hm
  unfold Radial.residual
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (f:=P3) ha.2.le
    (by unfold P3;fun_prop) (fun _ h => P3_deriv (ha.1.trans h.1))
    (((test3 a).defect ha.1 _ _).intervalIntegrable_of_Icc ha.2.le)]
  exact sub_nonpos.mpr (by rw [show P3 1 = 0 by norm_num [P3]]; exact P3_nonneg ha hs)

theorem ground3 (ha : a ∈ Ioo 0 1) : ground a 3 ≤ 14704/833 := by
  rcases le_total a (1/2) with h|h
  · exact ground3_small ha h
  have hb : (1/2:ℝ) ∈ Ioo 0 1 := by norm_num
  exact (ground_antitone 3 hb ha h).trans (ground3_small hb le_rfl)

set_option maxHeartbeats 1000000 in
theorem ground4_fixed : ground (12/31) 4 ≤ 563/20 := by
  have ha : (12/31:ℝ) ∈ Ioo 0 1 := by norm_num
  have hm : 0 < mass (12/31) 1 f4 := by
    apply mass_pos ha.1 ha.2 (test4 _)
    intro s h
    have h0 := ha.1.trans h.1
    have h1 : 0 < 1-s^2 := by nlinarith [h.2]
    have he : f4 s = s^4*(1+2*(1-s^2)+2*(1-s^2)^2) := by unfold f4;ring
    rw [he]
    positivity
  apply ground_le_of_residual ha (test4 _) hm
  unfold Radial.residual
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (f:=P4) ha.2.le
    (by unfold P4;fun_prop) (fun _ h => P4_deriv (ha.1.trans h.1))
    (((test4 _).defect ha.1 _ _).intervalIntegrable_of_Icc ha.2.le)]
  norm_num [P4]

def Y (s : ℝ) := 2*(s-1/4)*(1-s)
def Y' (s : ℝ) := 5/2-4*s

theorem quarter_barrier : (9/4:ℝ) ≤ ground (1/4) 1 := by
  have ha : (1/4:ℝ) ∈ Ioo 0 1 := by norm_num
  have hy : Test (1/4) 1 Y Y' := by
    constructor
    · unfold Y; fun_prop
    · unfold Y'; fun_prop
    · intro s _
      have hi := hasDerivAt_id' s
      unfold Y Y'
      convert! (((hi.sub_const (1/4)).const_mul 2).mul (hi.const_sub 1)) using 1
      ring
  refine le_ground ha fun f g hf _ => ?_
  have hc : ∀ s ∈ Icc (1/4:ℝ) 1, 0 ≤ ((1:ℕ):ℝ)^2 - 9/4*s^2 - Y s ^ 2 - s*Y' s := by
    intro s hs
    have h0 : 0 ≤ Y s :=
      mul_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr hs.1)) (sub_nonneg.mpr hs.2)
    have h1 : Y s ≤ 9/32 := by unfold Y; nlinarith [sq_nonneg (s-5/8)]
    have h2 := pow_le_pow_left₀ h0 h1 2
    unfold Y'
    push_cast
    nlinarith only [h2,sq_nonneg (s-5/7)]
  have hh := lower_flux ha.1 ha.2.le hf hy hc
  norm_num [Y] at hh
  exact hh

theorem radial_scaled (ha : a ∈ Ioo 0 1) (p : Polar a) (hs : a ≤ 12/31) :
    D a * p.row 0 1 < 383/16 := by
  have ha0 := ha.1
  have hb := sub_pos.mpr ha.2
  have hd := ratio_mem ha
  have hlo : 19/43 ≤ ratio a :=
    (le_div_iff₀ (by linarith : 0 < 1+a)).mpr (by linarith)
  have hd2 : (ratio a)^2 ≤ 1 := by nlinarith [hd.1,hd.2]
  have hp : 0 < 85 - 28*(ratio a)^2 := by linarith
  have he : 0 ≤ 85 - 28*((ratio a)^2+ratio a*(19/43)+(19/43)^2) := by
    linarith [hd.2]
  have hm := mul_nonneg (sub_nonneg.mpr hlo) he
  calc
    _ ≤ D a * (Q (ratio a)/(1-a)^2+((0:ℕ):ℝ)^2/a^2) :=
      mul_le_mul_of_nonneg_left (first_upper p ha 0) (D_pos ha).le
    _ = Q (ratio a)/ratio a := by
      norm_num
      have hu : 0 < 1+a := by linarith
      generalize Q (ratio a) = z
      unfold D ratio
      field_simp
      ring
    _ < _ := by
      rw [div_lt_iff₀ hd.1, Q, div_lt_iff₀ hp]
      nlinarith only [hm]

theorem seven (ha : a ∈ Ioo 0 1) (p : Polar a) : D a * p.spec 7 < 383/16 := by
  rcases le_total a (12/31) with hs|hs
  · have hg : D a * ground a 3 < 383/16 :=
      (mul_le_mul_of_nonneg_left (ground3 ha) (D_pos ha).le).trans_lt
        ((mul_le_of_le_one_left (by norm_num) (D_le_one a)).trans_lt (by norm_num))
    let b := fun i : ℕ => if i=0 then 3 else 0
    have hh : ∀ i < 2, p.row (b i) i < 383/16 / D a := by
      intro i hi
      rw [lt_div_iff₀ (D_pos ha),mul_comm]
      interval_cases i
      · change D a * p.row 3 0 < 383/16
        rw [p.bottom ha]
        exact hg
      · exact radial_scaled ha p hs
    have hc : 8 ≤ count p.spec (383/16 / D a) := by
      simpa [Finset.sum_range_succ,b] using p.count_rows ha hh
    have hb : p.spec 7 < 383/16 / D a := (lt_count_iff (p.ordered ha)).mp (by omega)
    rw [lt_div_iff₀ (D_pos ha),mul_comm] at hb
    exact hb
  · have hg := (ground_antitone 4 (show (12/31:ℝ) ∈ Ioo 0 1 by norm_num) ha hs).trans
      ground4_fixed
    have ht := ((p.ordered ha).mono (show 7 ≤ 2*4 by decide)).trans
      ((p.ground_rank ha 4).trans hg)
    have hd : D a ≤ 1-(12/31)^2 := by unfold D; nlinarith
    exact (mul_le_mul_of_nonneg_left ht (D_pos ha).le).trans_lt
      ((mul_le_mul_of_nonneg_right hd (by norm_num)).trans_lt (by norm_num))

theorem rank_gap (ha : a ∈ Ioo 0 1) (p : Polar a) {L T : ℝ}
    (h : p.spec k ≤ L) (hpos : 9/4 ≤ L) (small : L-9/4 < T)
    (mid : (15/16)*(L-2) < T) (large : (8/9)*(L-1) < T) :
    D a * (p.spec k-p.spec 1) < T := by
  have hd := (D_pos ha).le
  rcases le_total a (1/4) with h₁|h₁
  · have hb : 9/4 ≤ p.spec 1 := by
      rw [p.first ha]
      exact quarter_barrier.trans (ground_antitone 1 ha (show (1/4:ℝ) ∈ Ioo 0 1 by norm_num) h₁)
    exact (mul_le_mul_of_nonneg_left (sub_le_sub h hb) hd).trans_lt
      ((mul_le_of_le_one_left (by linarith) (D_le_one a)).trans_lt small)
  rcases le_total a (1/3) with h₂|h₂
  · have hb := (p.low ha).inner h₂
    have hx : D a ≤ 15/16 := by unfold D; nlinarith
    exact (mul_le_mul_of_nonneg_left (sub_le_sub h hb) hd).trans_lt
      ((mul_le_mul_of_nonneg_right hx (by linarith)).trans_lt mid)
  · have hb := (p.low ha).first
    have hx : D a ≤ 8/9 := by unfold D; nlinarith
    exact (mul_le_mul_of_nonneg_left (sub_le_sub h hb) hd).trans_lt
      ((mul_le_mul_of_nonneg_right hx (by linarith)).trans_lt large)

theorem spec_bound (ha : a ∈ Ioo 0 1) (p : Polar a) {m : ℕ}
    (hk : k ≤ 2*m) (hm : 1 ≤ m) (hm' : m ≤ 4) : p.spec k ≤ q m :=
  ((p.ordered ha).mono hk).trans ((p.low ha).trial m hm hm')

theorem through_six (ha : a ∈ Ioo 0 1) (p : Polar a) (hk : k ≤ 6) :
    p.spec k ≤ 14704/833 :=
  ((p.ordered ha).mono hk).trans ((p.ground_rank ha 3).trans (ground3 ha))

theorem seven_gap (ha : a ∈ Ioo 0 1) (p : Polar a) :
    D a * (p.spec 7-p.spec 1) < 4*(((7:ℕ):ℝ)-1)-1/2 := by
  have h₁ := mul_le_mul_of_nonneg_left (p.low ha).first (D_pos ha).le
  rw [mul_sub]
  norm_num
  rcases le_total (1/2) (D a) with h|h
  · linarith [seven ha p]
  · have hb := spec_bound ha p (k:=7) (m:=4) (by decide) (by decide) (by decide)
    have he := (mul_le_mul_of_nonneg_left hb (D_pos ha).le).trans
      (mul_le_mul_of_nonneg_right h (show 0 ≤ q 4 by norm_num [q]))
    norm_num [q] at he
    linarith [D_pos ha]

set_option maxHeartbeats 1200000 in
theorem index_half (ha : a ∈ Ioo 0 1) (p : Polar a) (h₂ : 2 ≤ k) (h₈ : k ≤ 8) :
    D a * (p.spec k-p.spec 1) < 4*((k:ℝ)-1)-1/2 := by
  interval_cases k
  · apply rank_gap ha p (spec_bound ha p (k:=2) (m:=1) (by decide) (by decide) (by decide))
      <;> norm_num [q]
  · apply rank_gap ha p (spec_bound ha p (k:=3) (m:=2) (by decide) (by decide) (by decide))
      <;> norm_num [q]
  · apply rank_gap ha p (spec_bound ha p (k:=4) (m:=2) (by decide) (by decide) (by decide))
      <;> norm_num [q]
  · apply rank_gap ha p (through_six ha p (k:=5) (by decide)) <;> norm_num
  · apply rank_gap ha p (through_six ha p (k:=6) (by decide)) <;> norm_num
  · exact seven_gap ha p
  · apply rank_gap ha p (spec_bound ha p (k:=8) (m:=4) (by decide) (by decide) (by decide))
      <;> norm_num [q]

end PlanarAnnulus.LowSeparation

end
end

-- QuarterGap.lean
section


/-!
# A quarter-unit of isolation above the first spectral level

At very small indices two polynomial fluxes improve the lower bound on the
first mode. Through index 34 we use a two-row count on the large-hole side.
The argument takes the remaining scaled upper bounds as explicit inputs.
-/
noncomputable section
open Set
namespace PlanarAnnulus.QuarterGap
open Radial Excited LowSeparation

variable {a l r : ℝ} {k j m n : ℕ}

def F (s : ℝ) := (s-1/6)*(1-s)*(3-s)
def F' (s : ℝ) := 3*s^2-25/3*s+11/3

set_option maxHeartbeats 1000000 in
theorem sixth_barrier : (8/3:ℝ) ≤ ground (1/6) 1 := by
  have ha : (1/6:ℝ) ∈ Ioo 0 1 := by norm_num
  have hy : Test (1/6) 1 F F' := by
    constructor
    · unfold F; fun_prop
    · unfold F'; fun_prop
    · intro s _
      have hi := hasDerivAt_id' s
      unfold F F'
      convert! (((hi.sub_const (1/6)).mul (hi.const_sub 1)).mul (hi.const_sub 3)) using 1
      simp only [Pi.mul_apply]
      ring
  refine le_ground ha fun f g hf _ => ?_
  have hc : ∀ s ∈ Icc (1/6:ℝ) 1, 0 ≤ ((1:ℕ):ℝ)^2 - 8/3*s^2 - F s^2 - s*F' s := by
    intro s hs
    have h0 : 0 ≤ s := by linarith [hs.1]
    have h1 := sub_nonneg.mpr hs.2
    have h2 : 0 ≤ 17569/1764-130/21*s := by linarith [hs.2]
    have he : ((1:ℕ):ℝ)^2 - 8/3*s^2 - F s^2 - s*F' s =
        (1-s)*(17261/605052 + 1987/86436*s +
          (s-4/7)^2*(s^3+s*(17569/1764-130/21*s)+27283/12348)) := by
      unfold F F'
      push_cast
      ring
    rw [he]
    exact mul_nonneg h1 (add_nonneg (by positivity) (mul_nonneg (sq_nonneg _)
      (add_nonneg (add_nonneg (by positivity) (mul_nonneg h0 h2)) (by norm_num))))
  have hh := lower_flux ha.1 ha.2.le hf hy hc
  norm_num [F] at hh
  exact hh

def H (s : ℝ) := (3/2)*(s-0.59)*(1-s)
def H' (s : ℝ) := (3/2)*(1.59-2*s)

theorem second_barrier : (1.54:ℝ) ≤ ground 0.59 1 := by
  have ha : (0.59:ℝ) ∈ Ioo 0 1 := by norm_num
  have hy : Test 0.59 1 H H' := by
    constructor
    · unfold H; fun_prop
    · unfold H'; fun_prop
    · intro s _
      have hi := hasDerivAt_id' s
      unfold H H'
      convert! (((hi.sub_const 0.59).const_mul (3/2)).mul (hi.const_sub 1)) using 1
      ring
  refine le_ground ha fun f g hf _ => ?_
  have hc : ∀ s ∈ Icc (0.59:ℝ) 1, 0 ≤ ((1:ℕ):ℝ)^2 - 1.54*s^2 - H s^2 - s*H' s := by
    intro s hs
    have h0 : 0 ≤ H s :=
      mul_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr hs.1)) (sub_nonneg.mpr hs.2)
    have h1 : H s ≤ 1/15 := by unfold H; nlinarith [sq_nonneg (s-0.795)]
    have h2 := pow_le_pow_left₀ h0 h1 2
    unfold H'
    push_cast
    nlinarith only [h2,sq_nonneg (s-477/584)]
  have hh := lower_flux ha.1 ha.2.le hf hy hc
  norm_num [H] at hh ⊢
  exact hh

theorem first_lower (ha : a ∈ Ioo 0 1) (p : Polar a) (hs : a ≤ 0.59) :
    1.54 ≤ p.spec 1 := by
  rw [p.first ha]
  exact second_barrier.trans (ground_antitone 1 ha (show (0.59:ℝ) ∈ Ioo 0 1 by norm_num) hs)

theorem scaled_first (ha : a ∈ Ioo 0 1) (p : Polar a) (hs : a ≤ 0.59) :
    1 ≤ D a * p.spec 1 := by
  have hd : 1-0.59^2 ≤ D a := by unfold D; nlinarith [ha.1]
  exact (show (1:ℝ) ≤ (1-0.59^2)*1.54 by norm_num).trans
    ((mul_le_mul_of_nonneg_right hd (by norm_num)).trans
      (mul_le_mul_of_nonneg_left (first_lower ha p hs) (D_pos ha).le))

theorem rank_estimate (ha : a ∈ Ioo 0 1) (p : Polar a) {L T : ℝ}
    (h : p.spec k ≤ L) (hpos : 8/3 ≤ L) (h₀ : L-8/3 < T)
    (h₁ : 35/36*(L-9/4) < T) (h₂ : 15/16*(L-2) < T)
    (h₃ : 8/9*(L-1.54) < T) (h₄ : (1-0.59^2)*(L-1) < T) :
    D a * (p.spec k-p.spec 1) < T := by
  have hd := (D_pos ha).le
  rcases le_total a (1/6) with he|he
  · have hb : 8/3 ≤ p.spec 1 := by
      rw [p.first ha]
      exact sixth_barrier.trans (ground_antitone 1 ha (show (1/6:ℝ) ∈ Ioo 0 1 by norm_num) he)
    exact (mul_le_mul_of_nonneg_left (sub_le_sub h hb) hd).trans_lt
      ((mul_le_of_le_one_left (by linarith) (D_le_one a)).trans_lt h₀)
  rcases le_total a (1/4) with hf|hf
  · have hb : 9/4 ≤ p.spec 1 := by
      rw [p.first ha]
      exact quarter_barrier.trans (ground_antitone 1 ha (show (1/4:ℝ) ∈ Ioo 0 1 by norm_num) hf)
    have hx : D a ≤ 35/36 := by unfold D; nlinarith
    exact (mul_le_mul_of_nonneg_left (sub_le_sub h hb) hd).trans_lt
      ((mul_le_mul_of_nonneg_right hx (by linarith)).trans_lt h₁)
  rcases le_total a (1/3) with hg|hg
  · have hb := (p.low ha).inner hg
    have hx : D a ≤ 15/16 := by unfold D; nlinarith
    exact (mul_le_mul_of_nonneg_left (sub_le_sub h hb) hd).trans_lt
      ((mul_le_mul_of_nonneg_right hx (by linarith)).trans_lt h₂)
  rcases le_total a 0.59 with hj|hj
  · have hb := first_lower ha p hj
    have hx : D a ≤ 8/9 := by unfold D; nlinarith
    exact (mul_le_mul_of_nonneg_left (sub_le_sub h hb) hd).trans_lt
      ((mul_le_mul_of_nonneg_right hx (by linarith)).trans_lt h₃)
  · have hb := (p.low ha).first
    have hx : D a ≤ 1-0.59^2 := by unfold D; nlinarith
    exact (mul_le_mul_of_nonneg_left (sub_le_sub h hb) hd).trans_lt
      ((mul_le_mul_of_nonneg_right hx (by linarith)).trans_lt h₄)

theorem seven_one (ha : a ∈ Ioo 0 1) (p : Polar a) :
    D a * (p.spec 7-p.spec 1) < 4*(((7:ℕ):ℝ)-1)-1 := by
  rw [mul_sub]
  norm_num
  rcases le_total a 0.59 with h|h
  · linarith only [seven ha p,scaled_first ha p h]
  · have hd : D a ≤ 1-0.59^2 := by unfold D; nlinarith
    have hb := spec_bound ha p (k:=7) (m:=4) (by decide) (by decide) (by decide)
    have he := (mul_le_mul_of_nonneg_left hb (D_pos ha).le).trans
      (mul_le_mul_of_nonneg_right hd (show 0 ≤ q 4 by norm_num [q]))
    norm_num [q] at he
    linarith only [he,mul_pos (D_pos ha) (zero_lt_one.trans_le (p.low ha).first)]

set_option maxHeartbeats 1800000 in
theorem low_one (ha : a ∈ Ioo 0 1) (p : Polar a) (h₂ : 2 ≤ k) (h₈ : k ≤ 8) :
    D a * (p.spec k-p.spec 1) < 4*((k:ℝ)-1)-1 := by
  interval_cases k
  · apply rank_estimate ha p (spec_bound ha p (k:=2) (m:=1) (by decide) (by decide) (by decide))
      <;> norm_num [q]
  · apply rank_estimate ha p (spec_bound ha p (k:=3) (m:=2) (by decide) (by decide) (by decide))
      <;> norm_num [q]
  · apply rank_estimate ha p (spec_bound ha p (k:=4) (m:=2) (by decide) (by decide) (by decide))
      <;> norm_num [q]
  · apply rank_estimate ha p (through_six ha p (k:=5) (by decide)) <;> norm_num
  · apply rank_estimate ha p (through_six ha p (k:=6) (by decide)) <;> norm_num
  · exact seven_one ha p
  · apply rank_estimate ha p (spec_bound ha p (k:=8) (m:=4) (by decide) (by decide) (by decide))
      <;> norm_num [q]


def cut (k : ℕ) : ℝ := 4*(k:ℝ)-5

theorem cut_mono (h : j ≤ k) : cut j ≤ cut k := by
  have hc : (j:ℝ) ≤ k := by exact_mod_cast h
  unfold cut
  linarith

theorem floor_bound (ha : a ∈ Ioo 0 1) (hl : 0 < l) (hl' : l ≤ a) (m : ℕ) :
    D a * ground a m ≤ (m:ℝ)^2 * (1/l-l) := by
  have ha0 := ha.1
  calc
    _ ≤ D a * ((m:ℝ)^2/a) :=
      mul_le_mul_of_nonneg_left (const_upper ha m) (D_pos ha).le
    _ = (m:ℝ)^2 * (1/a-a) := by unfold D; field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (sub_le_sub (one_div_le_one_div_of_le hl hl') hl') (sq_nonneg _)

theorem excited_bound (ha : a ∈ Ioo 0 1) (p : Polar a) (hl : 0.59 ≤ l)
    (hl' : l ≤ a) (hr : a ≤ r) (hr' : r < 1) (n : ℕ) :
    D a * p.row n 1 ≤ (81/8)*(1+r)/(1-r)+(n:ℝ)^2*(1/l^2-1) := by
  have hl0 : 0 < l := by linarith
  have ha0 := ha.1
  have h1 := sub_pos.mpr ha.2
  have h2 := sub_pos.mpr hr'
  have hd : ratio a ≤ 41/159 :=
    (div_le_iff₀ (by linarith : 0 < 1+a)).mpr (by linarith)
  have hd2 : (ratio a)^2 ≤ (41/159:ℝ)^2 :=
    pow_le_pow_left₀ (ratio_mem ha).1.le hd 2
  have hq : Q (ratio a) ≤ 81/8 := by
    unfold Q
    rw [div_le_iff₀ (by linarith : 0 < 85-28*(ratio a)^2)]
    linarith
  have hi : 1/a^2 ≤ 1/l^2 :=
    one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ hl0.le hl' 2)
  have hu : Q (ratio a) * (1+a)/(1-a) ≤ (81/8)*(1+r)/(1-r) := by
    have hh := mul_le_mul_of_nonneg_right hq (show 0 ≤ 1+a by linarith)
    rw [div_le_div_iff₀ h1 h2]
    exact (mul_le_mul_of_nonneg_right hh h2.le).trans (by nlinarith)
  calc
    _ ≤ D a * (Q (ratio a)/(1-a)^2 + (n:ℝ)^2/a^2) :=
      mul_le_mul_of_nonneg_left (first_upper p ha n) (D_pos ha).le
    _ = Q (ratio a)*(1+a)/(1-a)+(n:ℝ)^2*(1/a^2-1) := by unfold D; field_simp; ring
    _ ≤ _ := add_le_add hu (mul_le_mul_of_nonneg_left (sub_le_sub hi (le_refl (1:ℝ))) (sq_nonneg _))

theorem one_row (ha : a ∈ Ioo 0 1) (p : Polar a) (hj : j ≤ k) (hk : k ≤ 2*m)
    (hg : D a * ground a m < cut j) :
    D a * p.spec k < cut k := by
  exact (mul_le_mul_of_nonneg_left
    (((p.ordered ha).mono hk).trans (p.ground_rank ha m)) (D_pos ha).le).trans_lt
    (hg.trans_le (cut_mono hj))

theorem two_rows (ha : a ∈ Ioo 0 1) (p : Polar a) (hj : j ≤ k)
    (hk : k ≤ 2*m+2*n+1) (hg : D a * ground a m < cut j)
    (he : D a * p.row n 1 < cut j) :
    D a * p.spec k < cut k := by
  let b := fun i : ℕ => if i=0 then m else n
  have hh : ∀ i < 2, p.row (b i) i < cut j / D a := by
    intro i hi
    rw [lt_div_iff₀ (D_pos ha),mul_comm]
    interval_cases i
    · change D a * p.row m 0 < cut j
      rw [p.bottom ha]
      exact hg
    · exact he
  have hc : 2*m+1+(2*n+1) ≤ count p.spec (cut j / D a) := by
    simpa [Finset.sum_range_succ,b] using p.count_rows ha hh
  have hb : p.spec k < cut j / D a :=
    (lt_count_iff (p.ordered ha)).mp (by omega)
  rw [lt_div_iff₀ (D_pos ha),mul_comm] at hb
  exact hb.trans_le (cut_mono hj)


theorem polynomial_bound (ha : a ∈ Ioo 0 1) (hl : 0 < l) (hl' : l ≤ a)
    (m : ℕ) (hm : 1 ≤ m) : D a * ground a m ≤ (1-l^2) * q m := by
  have hd : D a ≤ 1-l^2 := by unfold D; nlinarith
  have hq : 0 ≤ q m := by unfold q; positivity
  exact (mul_le_mul_of_nonneg_left (Radial.trial_upper ha hm).le (D_pos ha).le).trans
    (mul_le_mul_of_nonneg_right hd hq)

set_option maxHeartbeats 2200000 in
theorem slab0 (ha : a ∈ Ioo 0 1) (p : Polar a) (hl : 0.59 ≤ a)
    (hr : a ≤ 0.64) (hk : 9 ≤ k) (he : k ≤ 34) : D a * p.spec k < cut k := by
  have hg := floor_bound ha (l:=0.59) (by norm_num) hl
  have hq := polynomial_bound ha (l:=0.59) (by norm_num) hl
  have ht := excited_bound ha p (l:=0.59) (r:=0.64) (by norm_num) hl hr (by norm_num)
  by_cases h0 : k ≤ 10
  · apply one_row ha p (k:=k) (j:=9) (m:=5) (by omega) (by omega)
    · exact (hg 5).trans_lt (by norm_num [cut])
  by_cases h1 : k ≤ 12
  · apply one_row ha p (k:=k) (j:=11) (m:=6) (by omega) (by omega)
    · exact (hq 6 (by decide)).trans_lt (by norm_num [cut,q])
  by_cases h2 : k ≤ 13
  · apply two_rows ha p (k:=k) (j:=13) (m:=6) (n:=0) (by omega) (by omega)
    · exact (hg 6).trans_lt (by norm_num [cut])
    · exact (ht 0).trans_lt (by norm_num [cut])
  by_cases h3 : k ≤ 17
  · apply two_rows ha p (k:=k) (j:=14) (m:=7) (n:=1) (by omega) (by omega)
    · exact (hq 7 (by decide)).trans_lt (by norm_num [cut,q])
    · exact (ht 1).trans_lt (by norm_num [cut])
  by_cases h4 : k ≤ 23
  · apply two_rows ha p (k:=k) (j:=18) (m:=8) (n:=3) (by omega) (by omega)
    · exact (hq 8 (by decide)).trans_lt (by norm_num [cut,q])
    · exact (ht 3).trans_lt (by norm_num [cut])
  by_cases h5 : k ≤ 27
  · apply two_rows ha p (k:=k) (j:=24) (m:=9) (n:=4) (by omega) (by omega)
    · exact (hg 9).trans_lt (by norm_num [cut])
    · exact (ht 4).trans_lt (by norm_num [cut])
  by_cases h6 : k ≤ 31
  · apply two_rows ha p (k:=k) (j:=28) (m:=10) (n:=5) (by omega) (by omega)
    · exact (hq 10 (by decide)).trans_lt (by norm_num [cut,q])
    · exact (ht 5).trans_lt (by norm_num [cut])
  apply two_rows ha p (k:=k) (j:=32) (m:=11) (n:=6) (by omega) (by omega)
  · exact (hq 11 (by decide)).trans_lt (by norm_num [cut,q])
  · exact (ht 6).trans_lt (by norm_num [cut])

set_option maxHeartbeats 2200000 in
theorem slab1 (ha : a ∈ Ioo 0 1) (p : Polar a) (hl : 0.64 ≤ a)
    (hr : a ≤ 0.685) (hk : 9 ≤ k) (he : k ≤ 34) : D a * p.spec k < cut k := by
  have hg := floor_bound ha (l:=0.64) (by norm_num) hl
  have hq := polynomial_bound ha (l:=0.64) (by norm_num) hl
  have ht := excited_bound ha p (l:=0.64) (r:=0.685) (by norm_num) hl hr (by norm_num)
  by_cases h0 : k ≤ 10
  · apply one_row ha p (k:=k) (j:=9) (m:=5) (by omega) (by omega)
    · exact (hg 5).trans_lt (by norm_num [cut])
  by_cases h1 : k ≤ 12
  · apply one_row ha p (k:=k) (j:=11) (m:=6) (by omega) (by omega)
    · exact (hg 6).trans_lt (by norm_num [cut])
  by_cases h2 : k ≤ 14
  · apply one_row ha p (k:=k) (j:=13) (m:=7) (by omega) (by omega)
    · exact (hg 7).trans_lt (by norm_num [cut])
  by_cases h3 : k ≤ 15
  · apply two_rows ha p (k:=k) (j:=15) (m:=7) (n:=0) (by omega) (by omega)
    · exact (hg 7).trans_lt (by norm_num [cut])
    · exact (ht 0).trans_lt (by norm_num [cut])
  by_cases h4 : k ≤ 19
  · apply two_rows ha p (k:=k) (j:=16) (m:=8) (n:=1) (by omega) (by omega)
    · exact (hq 8 (by decide)).trans_lt (by norm_num [cut,q])
    · exact (ht 1).trans_lt (by norm_num [cut])
  by_cases h5 : k ≤ 25
  · apply two_rows ha p (k:=k) (j:=20) (m:=9) (n:=3) (by omega) (by omega)
    · exact (hg 9).trans_lt (by norm_num [cut])
    · exact (ht 3).trans_lt (by norm_num [cut])
  by_cases h6 : k ≤ 31
  · apply two_rows ha p (k:=k) (j:=26) (m:=10) (n:=5) (by omega) (by omega)
    · exact (hg 10).trans_lt (by norm_num [cut])
    · exact (ht 5).trans_lt (by norm_num [cut])
  apply two_rows ha p (k:=k) (j:=32) (m:=12) (n:=6) (by omega) (by omega)
  · exact (hq 12 (by decide)).trans_lt (by norm_num [cut,q])
  · exact (ht 6).trans_lt (by norm_num [cut])

set_option maxHeartbeats 2200000 in
theorem slab2 (ha : a ∈ Ioo 0 1) (p : Polar a) (hl : 0.685 ≤ a)
    (hr : a ≤ 0.75) (hk : 9 ≤ k) (he : k ≤ 34) : D a * p.spec k < cut k := by
  have hg := floor_bound ha (l:=0.685) (by norm_num) hl
  have ht := excited_bound ha p (l:=0.685) (r:=0.75) (by norm_num) hl hr (by norm_num)
  by_cases h0 : k ≤ 12
  · apply one_row ha p (k:=k) (j:=9) (m:=6) (by omega) (by omega)
    · exact (hg 6).trans_lt (by norm_num [cut])
  by_cases h1 : k ≤ 14
  · apply one_row ha p (k:=k) (j:=13) (m:=7) (by omega) (by omega)
    · exact (hg 7).trans_lt (by norm_num [cut])
  by_cases h2 : k ≤ 16
  · apply one_row ha p (k:=k) (j:=15) (m:=8) (by omega) (by omega)
    · exact (hg 8).trans_lt (by norm_num [cut])
  by_cases h3 : k ≤ 18
  · apply one_row ha p (k:=k) (j:=17) (m:=9) (by omega) (by omega)
    · exact (hg 9).trans_lt (by norm_num [cut])
  by_cases h4 : k ≤ 19
  · apply two_rows ha p (k:=k) (j:=19) (m:=9) (n:=0) (by omega) (by omega)
    · exact (hg 9).trans_lt (by norm_num [cut])
    · exact (ht 0).trans_lt (by norm_num [cut])
  by_cases h5 : k ≤ 21
  · apply two_rows ha p (k:=k) (j:=20) (m:=9) (n:=1) (by omega) (by omega)
    · exact (hg 9).trans_lt (by norm_num [cut])
    · exact (ht 1).trans_lt (by norm_num [cut])
  by_cases h6 : k ≤ 27
  · apply two_rows ha p (k:=k) (j:=22) (m:=10) (n:=3) (by omega) (by omega)
    · exact (hg 10).trans_lt (by norm_num [cut])
    · exact (ht 3).trans_lt (by norm_num [cut])
  by_cases h7 : k ≤ 33
  · apply two_rows ha p (k:=k) (j:=28) (m:=11) (n:=5) (by omega) (by omega)
    · exact (hg 11).trans_lt (by norm_num [cut])
    · exact (ht 5).trans_lt (by norm_num [cut])
  apply two_rows ha p (k:=k) (j:=34) (m:=13) (n:=7) (by omega) (by omega)
  · exact (hg 13).trans_lt (by norm_num [cut])
  · exact (ht 7).trans_lt (by norm_num [cut])

set_option maxHeartbeats 2200000 in
theorem slab3 (ha : a ∈ Ioo 0 1) (p : Polar a) (hl : 0.75 ≤ a)
    (hr : a ≤ 0.805) (hk : 9 ≤ k) (he : k ≤ 34) : D a * p.spec k < cut k := by
  have hg := floor_bound ha (l:=0.75) (by norm_num) hl
  have ht := excited_bound ha p (l:=0.75) (r:=0.805) (by norm_num) hl hr (by norm_num)
  by_cases h0 : k ≤ 14
  · apply one_row ha p (k:=k) (j:=9) (m:=7) (by omega) (by omega)
    · exact (hg 7).trans_lt (by norm_num [cut])
  by_cases h1 : k ≤ 18
  · apply one_row ha p (k:=k) (j:=15) (m:=9) (by omega) (by omega)
    · exact (hg 9).trans_lt (by norm_num [cut])
  by_cases h2 : k ≤ 22
  · apply one_row ha p (k:=k) (j:=19) (m:=11) (by omega) (by omega)
    · exact (hg 11).trans_lt (by norm_num [cut])
  by_cases h3 : k ≤ 24
  · apply one_row ha p (k:=k) (j:=23) (m:=12) (by omega) (by omega)
    · exact (hg 12).trans_lt (by norm_num [cut])
  by_cases h4 : k ≤ 27
  · apply two_rows ha p (k:=k) (j:=25) (m:=12) (n:=1) (by omega) (by omega)
    · exact (hg 12).trans_lt (by norm_num [cut])
    · exact (ht 1).trans_lt (by norm_num [cut])
  apply two_rows ha p (k:=k) (j:=28) (m:=13) (n:=4) (by omega) (by omega)
  · exact (hg 13).trans_lt (by norm_num [cut])
  · exact (ht 4).trans_lt (by norm_num [cut])

set_option maxHeartbeats 2200000 in
theorem slab4 (ha : a ∈ Ioo 0 1) (p : Polar a) (hl : 0.805 ≤ a)
    (hk : 9 ≤ k) (he : k ≤ 34) : D a * p.spec k < cut k := by
  have hg := floor_bound ha (l:=0.805) (by norm_num) hl
  by_cases h0 : k ≤ 16
  · apply one_row ha p (k:=k) (j:=9) (m:=8) (by omega) (by omega)
    · exact (hg 8).trans_lt (by norm_num [cut])
  by_cases h1 : k ≤ 24
  · apply one_row ha p (k:=k) (j:=17) (m:=12) (by omega) (by omega)
    · exact (hg 12).trans_lt (by norm_num [cut])
  by_cases h2 : k ≤ 28
  · apply one_row ha p (k:=k) (j:=25) (m:=14) (by omega) (by omega)
    · exact (hg 14).trans_lt (by norm_num [cut])
  by_cases h3 : k ≤ 30
  · apply one_row ha p (k:=k) (j:=29) (m:=15) (by omega) (by omega)
    · exact (hg 15).trans_lt (by norm_num [cut])
  by_cases h4 : k ≤ 32
  · apply one_row ha p (k:=k) (j:=31) (m:=16) (by omega) (by omega)
    · exact (hg 16).trans_lt (by norm_num [cut])
  apply one_row ha p (k:=k) (j:=33) (m:=17) (by omega) (by omega)
  · exact (hg 17).trans_lt (by norm_num [cut])


theorem thin (ha : a ∈ Ioo 0 1) (p : Polar a) (hl : 0.59 ≤ a)
    (hk : 9 ≤ k) (he : k ≤ 34) : D a * p.spec k < 4*(k:ℝ)-5 := by
  rcases le_total a 0.64 with h₁ | h₁
  · exact slab0 ha p hl h₁ hk he
  rcases le_total a 0.685 with h₂ | h₂
  · exact slab1 ha p h₁ h₂ hk he
  rcases le_total a 0.75 with h₃ | h₃
  · exact slab2 ha p h₂ h₃ hk he
  rcases le_total a 0.805 with h₄ | h₄
  · exact slab3 ha p h₃ h₄ hk he
  exact slab4 ha p h₄ hk he

theorem through_34 (ha : a ∈ Ioo 0 1) (p : Polar a) (hk : 2 ≤ k) (he : k ≤ 34)
    (hc : 9 ≤ k → D a * p.spec k < 4*((k:ℝ)-1)) :
    D a * (p.spec k-p.spec 1) < 4*((k:ℝ)-1)-1 := by
  by_cases h₈ : k ≤ 8
  · exact low_one ha p hk h₈
  have h₉ : 9 ≤ k := by omega
  rw [mul_sub]
  rcases le_total a 0.59 with h|h
  · linarith only [hc h₉,scaled_first ha p h]
  · linarith only [thin ha p h h₉ he,
      mul_pos (D_pos ha) (zero_lt_one.trans_le (p.low ha).first)]

theorem uniform_rank (ha : a ∈ Ioo 0 1) (p : Polar a) (hk : 2 ≤ k)
    (low : 9 ≤ k → k ≤ 22 → D a * p.spec k < 4*((k:ℝ)-1))
    (high : 23 ≤ k → D a * p.spec k < 4*(k:ℝ) - (17/20)*Real.sqrt k) :
    D a * (p.spec k-p.spec 1) < 4*((k:ℝ)-1)-1 := by
  have hs := Real.sq_sqrt (Nat.cast_nonneg (α:=ℝ) k)
  have hn := Real.sqrt_nonneg (k:ℝ)
  by_cases he : k ≤ 34
  · refine through_34 ha p hk he fun h₉ => ?_
    by_cases h₂₂ : k ≤ 22
    · exact low h₉ h₂₂
    have hk' : 23 ≤ k := by omega
    have hr : (23:ℝ) ≤ k := by exact_mod_cast hk'
    have hh : 80/17 < Real.sqrt k := by nlinarith only [hs,hn,hr]
    linarith only [high hk',hh]
  have hr : (35:ℝ) ≤ k := by exact_mod_cast (show 35 ≤ k by omega)
  have hh : 100/17 < Real.sqrt k := by nlinarith only [hs,hn,hr]
  rw [mul_sub]
  linarith only [high (by omega),hh,mul_pos (D_pos ha) (zero_lt_one.trans_le (p.low ha).first)]

end PlanarAnnulus.QuarterGap

end
end

-- Stability.lean
section

/-! # A radius-independent separation after the first positive eigenvalue -/
noncomputable section
namespace PlanarAnnulus.Isolation
open Set
variable {a : ℝ} {k : ℕ}

def Higher : Prop := ∀ (a : ℝ), a ∈ Ioo 0 1 → ∀ (p : Polar a) (k : ℕ),
    2 ≤ k → D a*p.spec k < 4*(k:ℝ)-(17/20)*Real.sqrt k

theorem uniform_rank (ha : a ∈ Ioo 0 1) (p : Polar a)
    (ht : TailCount a p.spec) (hf : FiniteCount a p.spec) (hu : Higher) (hk : 2 ≤ k) :
    D a * (p.spec k - p.spec 1) < 4*((k:ℝ)-1)-1 := by
  refine QuarterGap.uniform_rank ha p hk ?_ (fun _ => hu a ha p k hk)
  intro h₁ h₂
  have h := subcritical ha (p.ordered ha) ht hf hk (by omega)
  have he : C k = 4*((k:ℝ)-1) := by
    unfold C
    rw [ite_eq_right (by omega),ite_eq_left (by omega)]
  rwa [he] at h

theorem after_first (ha : a ∈ Ioo 0 1) (p : Polar a)
    (ht : TailCount a p.spec) (hf : FiniteCount a p.spec) (hu : Higher)
    {E : ℝ} (hE : p.spec 1 < E) :
    surplus a p.spec (p.spec 1) + 1/4 < surplus a p.spec E := by
  have hν := p.ordered ha
  rw [surplus_first hν (zero_lt_one.trans_le (p.low ha).first)]
  have hk : 1 < count p.spec E := (lt_count_iff hν).mpr hE
  have h := uniform_rank ha p ht hf hu hk
  rw [mul_sub] at h
  unfold surplus
  linarith only [h,mul_le_mul_of_nonneg_left (count_le_level hν E) (D_pos ha).le]

theorem before_first {s : Sequence} (h : Ordered s) {E : ℝ} (hE : 0 < E)
    (he : E ≤ s 1) : surplus a s E = surplus a s (s 1) + D a * (s 1 - E)/4 := by
  rw [surplus_first h (hE.trans_le he)]
  have h0 : 0 < count s E := (lt_count_iff h).mpr (h.zero.trans_lt hE)
  have h1 : ¬ 1 < count s E := by rw [lt_count_iff h]; exact not_lt.mpr he
  unfold surplus
  rw [show count s E = 1 by omega]
  push_cast
  ring

end PlanarAnnulus.Isolation

end
end

-- NearMinimum.lean
section

/-! # Exact criterion for minimizing sequences of the additive remainder -/
noncomputable section
namespace PlanarAnnulus.Isolation
open Set Filter Topology

variable {s : ℝ → Sequence} {a Λ : ℝ}

theorem isolation (h : FamilyInputs s Λ) (hp : PolarFamily s) (hu : Higher)
    (ha : a ∈ Ioo 0 1) {E : ℝ} (he : s a 1 < E) :
    surplus a (s a) (s a 1) + 1/4 < surplus a (s a) E := by
  obtain ⟨p,heq⟩ := hp a ha
  have ht := h.tail a ha
  have hf := h.finite a ha
  rw [← heq] at ht hf he ⊢
  exact after_first ha p ht hf hu he

theorem below_first {ν : Sequence} (h : Ordered ν) {E : ℝ}
    (hE : 0 < E) (he : E ≤ ν 1) :
    surplus a ν E = 1 - D a * E / 4 := by
  rw [before_first h hE he,surplus_first h (hE.trans_le he)]
  ring

theorem additive_stability (h : FamilyInputs s Λ) (hp : PolarFamily s) (hu : Higher)
    (ha : a ∈ Ioo 0 1) {E : ℝ} (hE : 0 < E) :
    1 - Λ/4 + a^2 * Λ/4 + (if E ≤ s a 1 then D a * (s a 1 - E) / 4 else 1/4)
      ≤ surplus a (s a) E := by
  have hb : 1 - Λ/4 + a^2 * Λ/4 ≤ surplus a (s a) (s a 1) := by
    rw [surplus_first (h.ordered _ ha) (zero_lt_one.trans_le (h.low _ ha).first)]
    have hx := mul_le_mul_of_nonneg_left (first_le_disk h ha) (D_pos ha).le
    unfold D at hx ⊢
    linarith
  split
  next he =>
    rw [before_first (h.ordered _ ha) hE he]
    exact add_le_add_left hb _
  next he => exact (add_le_add_left hb _).trans (isolation h hp hu ha (lt_of_not_ge he)).le

theorem approaching (h : FamilyInputs s Λ) (hp : PolarFamily s) (hu : Higher)
    {r E : ℕ → ℝ} (hr : ∀ n, r n ∈ Ioo 0 1) (hE : ∀ n, 0 < E n) :
    Tendsto (fun n => surplus (r n) (s (r n)) (E n)) atTop (𝓝 (1 - Λ/4)) ↔
    (∀ᶠ n in atTop, E n ≤ s (r n) 1) ∧ Tendsto E atTop (𝓝 Λ) ∧ Tendsto r atTop (𝓝 0) := by
  have hpos : 0 < Λ := by linarith [h.disk_lb]
  constructor
  · intro hl
    have he : ∀ᶠ n in atTop, E n ≤ s (r n) 1 := by
      have ht := hl.eventually (gt_mem_nhds (show 1 - Λ/4 < 1 - Λ/4 + 1/4 by linarith))
      filter_upwards [ht] with n hn
      by_contra hne
      have hb := additive_stability h hp hu (hr n) (hE n)
      rw [ite_eq_right hne] at hb
      have hnn : 0 ≤ r n ^ 2 * Λ / 4 := by positivity
      linarith only [hb, hn, hnn]
    have ht : Tendsto (fun n => D (r n) * E n) atTop (𝓝 Λ) := by
      have hl' := ((tendsto_const_nhds (x:=(1:ℝ))).sub hl).mul_const 4
      rw [show (1 - (1 - Λ/4))*4 = Λ by ring] at hl'
      apply hl'.congr'
      filter_upwards [he] with n hn
      rw [below_first (h.ordered _ (hr n)) (hE n) hn]
      ring
    have hlim : Tendsto E atTop (𝓝 Λ) := by
      apply tendsto_of_tendsto_of_tendsto_of_le_of_le' ht tendsto_const_nhds
      · exact Eventually.of_forall fun n => mul_le_of_le_one_left (hE n).le (D_le_one _)
      · filter_upwards [he] with n hn
        exact hn.trans (first_le_disk h (hr n))
    refine ⟨he, hlim, ?_⟩
    have hs : Tendsto (fun n => r n ^ 2) atTop (𝓝 0) := by
      have hx := (tendsto_const_nhds (x:=(1:ℝ))).sub (ht.div hlim hpos.ne')
      rw [div_self hpos.ne', sub_self] at hx
      apply hx.congr'
      filter_upwards with n
      change 1 - D (r n) * E n / E n = r n ^ 2
      rw [mul_div_cancel_right₀ _ (hE n).ne']
      unfold D
      ring
    have hu := hs.sqrt
    rw [Real.sqrt_zero] at hu
    exact hu.congr' (Eventually.of_forall fun n => Real.sqrt_sq (hr n).1.le)
  · rintro ⟨he,hlim,h0⟩
    have hd : Tendsto (fun n => D (r n)) atTop (𝓝 1) := by
      simpa only [D, sq, zero_mul, sub_zero] using
        (tendsto_const_nhds (x:=(1:ℝ))).sub (h0.mul h0)
    have hx := (tendsto_const_nhds (x:=(1:ℝ))).sub ((hd.mul hlim).div_const 4)
    rw [one_mul] at hx
    apply hx.congr'
    filter_upwards [he] with n hn
    exact (below_first (h.ordered _ (hr n)) (hE n) hn).symm

end PlanarAnnulus.Isolation
end
end

-- ImprovedLoss.lean
section


/-!
# Sharper loss at the long-width endpoints
For n from 6 to 17 use a tangent to √(1−z) at the positive square A².
The resulting affine upper estimate is increasing through the full range of z.
Above that range, combine the two z terms before completing the square.
-/
noncomputable section
open Real Set
namespace PlanarAnnulus.ImprovedLoss
open PlanarAnnulus.Endpoints

variable {z T ℓ U V A L S c : ℝ}

theorem tangent (hz : z ∈ Icc 0 1) (hA : 0 < A) (hL : 0 ≤ L) :
    L*Real.sqrt (1-z) ≤ L/(2*A)*(1-z+A^2) := by
  have hu : Real.sqrt (1-z) ≤ (1-z+A^2)/(2*A) := by
    rw [le_div_iff₀ (by positivity)]
    nlinarith only [Real.sq_sqrt (sub_nonneg.mpr hz.2),sq_nonneg (Real.sqrt (1-z)-A)]
  exact (mul_le_mul_of_nonneg_left hu hL).trans_eq (by ring)

theorem band (hz : z ∈ Icc 0 1) (hℓ : ℓ ≤ Endpoints.control T)
    (hbound : 64*z ≤ 3.142*T) (ht : U ≤ T) (hv : T ≤ V)
    (hU : 0 < U) (hV : V ≤ 69/4) (hctl : Endpoints.control U ≤ L)
    (hL : 0 ≤ L) (hA : 0 < A) (hS : 0 ≤ S) (hs : 3.142*V/64 ≤ S^2)
    (hinc : L/(2*A) ≤ 0.314)
    (hcheck : L/(2*A)*(1-3.142*V/64+A^2) + 0.314*(3.142*V/64) + 1/(4*U)*S < c) :
    loss T ℓ z < c := by
  have hp := hU.trans_le ht
  have hZ : z ≤ 3.142*V/64 := by linarith only [hv,hbound]
  have hi : Real.sqrt z ≤ S := by
    nlinarith only [hS,hZ,hs,Real.sq_sqrt hz.1,Real.sqrt_nonneg z]
  have hcoef : 1/69 ≤ 1/(4*T) :=
    one_div_le_one_div_of_le (by positivity) (by linarith only [hv,hV])
  have hb : (1-1/(4*T))/π ≤ 0.314 := by
    rw [div_le_iff₀ Real.pi_pos]
    linarith only [hcoef,Real.pi_gt_d4]
  have hd : 1/(4*T) ≤ 1/(4*U) :=
    one_div_le_one_div_of_le (by positivity) (by linarith only [ht])
  have h1 := mul_le_mul_of_nonneg_right (hℓ.trans ((control_anti hU ht).trans hctl))
    (Real.sqrt_nonneg (1-z))
  have h2 := tangent hz hA hL
  have h3 := mul_le_mul_of_nonneg_right hb hz.1
  have h4 := mul_le_mul_of_nonneg_right hd (Real.sqrt_nonneg z)
  have h5 := mul_le_mul_of_nonneg_left hi (show 0 ≤ 1/(4*U) by positivity)
  have h6 := mul_le_mul_of_nonneg_left hZ (sub_nonneg.mpr hinc)
  unfold loss
  linarith only [h1,h2,h3,h4,h5,h6,hcheck]

theorem from_eighteen (hz : z ∈ Icc 0 1) (hℓ : ℓ ≤ Endpoints.control T) (hT : 73/4 ≤ T) :
    loss T ℓ z < 0.3505 := by
  have hctl : Endpoints.control (73/4) ≤ 0.166 := by
    apply control_bound (r:=6.04) <;> norm_num
  have hL := hℓ.trans ((control_anti (by norm_num : (0:ℝ) < 73/4) hT).trans hctl)
  have hr := Real.sqrt_nonneg z
  have hz' : z ≤ Real.sqrt z := by nlinarith [hz.1,hz.2,Real.sq_sqrt hz.1]
  have hπ : z / π ≤ z := by
    rw [div_le_iff₀ Real.pi_pos]
    exact le_mul_of_one_le_right hz.1 (by linarith [Real.pi_gt_d2])
  have hcoef : 1/(4*T) ≤ 1/73 := by
    exact one_div_le_one_div_of_le (by norm_num) (by linarith)
  have hcoeff : (1-1/73)/π ≤ 0.314 := by
    rw [div_le_iff₀ Real.pi_pos]
    linarith [Real.pi_gt_d4]
  have h01 := mul_le_mul_of_nonneg_left hcoef (sub_nonneg.mpr (hπ.trans hz'))
  have h02 := mul_le_mul_of_nonneg_right hcoeff hz.1
  have h03 := mul_le_mul_of_nonneg_right (show (1:ℝ)/73 ≤ 0.0137 by norm_num) hr
  have hB : (1-1/(4*T))/π*z + 1/(4*T)*Real.sqrt z ≤
      0.314*z + 0.0137 * Real.sqrt z := by
    rw [show (1-1/(4*T))/π*z+1/(4*T)*Real.sqrt z =
      z/π + (Real.sqrt z-z/π)*(1/(4*T)) by ring]
    have he : z/π + (Real.sqrt z-z/π)*(1/73) =
        (1-1/73)/π*z + 1/73*Real.sqrt z := by ring
    linarith only [h01,h02,h03,he]
  have hE := mul_le_mul_of_nonneg_right hL (Real.sqrt_nonneg (1-z))
  have hZ : Real.sqrt z ≤ 1-(1-z)/2 := by
    simpa using sqrt_tangent (show 1-z ∈ Icc (0:ℝ) 1 from ⟨by linarith [hz.2],by linarith [hz.1]⟩)
  have hsq := Real.sq_sqrt (sub_nonneg.mpr hz.2)
  have hs := sq_nonneg (6417 * Real.sqrt (1-z) - 1660)
  unfold loss
  linarith only [hB,hE,hZ,hsq,hs]

set_option maxHeartbeats 2400000 in
theorem loss_cap {n : ℕ} {T K z ℓ : ℝ} (hn : 6 ≤ n) (hT : T = (n:ℝ)+1/4)
    (hK : 64 ≤ K) (hz : z ∈ Set.Icc 0 1) (he : z*K = Real.pi*T)
    (hL : ℓ ≤ PlanarAnnulus.Endpoints.control T) :
    PlanarAnnulus.Endpoints.loss T ℓ z < (if n = 6 then 0.365 else 0.3505) := by
  have hbound : 64*z ≤ 3.142*T := by
    have ht : 0 ≤ T := by rw [hT]; positivity
    linarith only [he,mul_le_mul_of_nonneg_right
      (show π ≤ 3.142 by linarith [Real.pi_lt_d4]) ht, mul_le_mul_of_nonneg_left hK hz.1]
  by_cases h6 : n = 6
  · rw [ite_eq_left h6]
    have ht : T = 25/4 := by rw [hT,h6]; norm_num
    apply band hz hL hbound (U:=25/4) (V:=25/4) (L:=0.285) (A:=0.8) (S:=0.56)
      ht.ge ht.le (by norm_num) (by norm_num) control6 <;> norm_num
  rw [ite_eq_right h6]
  by_cases h7 : n = 7
  · have ht : T = 29/4 := by rw [hT,h7]; norm_num
    have hc : Endpoints.control (29/4) ≤ 0.265 := by apply control_bound (r:=3.8) <;> norm_num
    apply band hz hL hbound (U:=29/4) (V:=29/4) (L:=0.265) (A:=0.8) (S:=0.6)
      ht.ge ht.le (by norm_num) (by norm_num) hc <;> norm_num
  by_cases h9 : n ≤ 9
  · have h₁ : (8:ℝ) ≤ n := by exact_mod_cast (show 8 ≤ n by omega)
    have h₂ : (n:ℝ) ≤ 9 := by exact_mod_cast h9
    apply band hz hL hbound (U:=33/4) (V:=37/4) (L:=0.248) (A:=0.7) (S:=0.68)
      (by linarith) (by linarith) (by norm_num) (by norm_num) control8 <;> norm_num
  by_cases h12 : n ≤ 12
  · have h₁ : (10:ℝ) ≤ n := by exact_mod_cast (show 10 ≤ n by omega)
    have h₂ : (n:ℝ) ≤ 12 := by exact_mod_cast h12
    have hc : Endpoints.control (41/4) ≤ 0.222 := by apply control_bound (r:=4.52) <;> norm_num
    apply band hz hL hbound (U:=41/4) (V:=49/4) (L:=0.222) (A:=0.6) (S:=0.78)
      (by linarith) (by linarith) (by norm_num) (by norm_num) hc <;> norm_num
  by_cases h15 : n ≤ 15
  · have h₁ : (13:ℝ) ≤ n := by exact_mod_cast (show 13 ≤ n by omega)
    have h₂ : (n:ℝ) ≤ 15 := by exact_mod_cast h15
    have hc : Endpoints.control (53/4) ≤ 0.195 := by apply control_bound (r:=5.14) <;> norm_num
    apply band hz hL hbound (U:=53/4) (V:=61/4) (L:=0.195) (A:=0.5) (S:=0.87)
      (by linarith) (by linarith) (by norm_num) (by norm_num) hc <;> norm_num
  by_cases h17 : n ≤ 17
  · have h₁ : (16:ℝ) ≤ n := by exact_mod_cast (show 16 ≤ n by omega)
    have h₂ : (n:ℝ) ≤ 17 := by exact_mod_cast h17
    have hc : Endpoints.control (65/4) ≤ 0.176 := by apply control_bound (r:=5.7) <;> norm_num
    apply band hz hL hbound (U:=65/4) (V:=69/4) (L:=0.176) (A:=0.4) (S:=0.93)
      (by linarith) (by linarith) (by norm_num) (by norm_num) hc <;> norm_num
  have h₁ : (18:ℝ) ≤ n := by exact_mod_cast (show 18 ≤ n by omega)
  exact from_eighteen hz hL (by linarith)

end PlanarAnnulus.ImprovedLoss

end
end

-- ImprovedTail.lean
section




/-! # A radius-sensitive high-frequency count

The margin needed in the index estimate scales with the square root of area.
Keep the uniform two-row estimate for thin annuli. For wider annuli the
number of active radial rows forces a better quadrature bound on both
endpoints of the relevant strip.
-/
noncomputable section
open Set Real
namespace PlanarAnnulus.Widths
open _root_.PlanarAnnulus.Action Sampling Endpoints Improved

variable {K μ a q : ℝ} {j n : ℕ}

def rate (n : ℕ) : ℝ := if n = 6 then 0.093 else 0.1075

theorem rate_mono (hn : 6 ≤ n) (hj : n ≤ j) : rate n ≤ rate j := by
  unfold rate
  split_ifs <;> norm_num
  omega

theorem rate_cap (n : ℕ) : rate n ≤ 0.108 := by
  unfold rate
  split <;> norm_num

theorem wide_sigma (hK : 64 ≤ K) (hn : 6 ≤ n) (hm : 0 < μ) (hk : μ < K)
    (ht : width K μ = sample n) : rate n*K < sigma K (samples K) n (μ^2) := by
  let z := (K-μ)/K
  have hp := hm.trans hk
  have hz : z ∈ Icc 0 1 :=
    ⟨(div_pos (sub_pos.mpr hk) hp).le, (div_le_one hp).mpr (by linarith)⟩
  have he : z*K = π*sample n := by unfold z; rw [div_mul_cancel₀ _ hp.ne', ← ht,width_mul]
  have hl := ImprovedLoss.loss_cap hn (show sample n = (n:ℝ)+1/4 from rfl)
    hK hz he (ell_large hn)
  have h : rate n < 0.458 - loss (sample n) (ell n) z := by
    unfold rate
    split_ifs at hl ⊢ <;> linarith
  have hb := mul_lt_mul_of_pos_right h hp
  rw [sub_mul,loss_eq hm hk ht rfl] at hb
  rw [sigma_err hm.le hk ht.le (fun j hj => (sample_mono hj.le).trans ht.ge)]
  linarith only [hb,x_err hK hm hk ht]

theorem strong_row (hK : 64 ≤ K) (hn : 6 ≤ n) (h : π*sample n ≤ K) :
    rate n*K < sigma K (samples K) n (edge K (sample n)) := by
  have ht : width K (K-π*sample n) = sample n := by
    unfold width
    have hπ := Real.pi_pos
    field_simp; ring
  have hp := mul_pos Real.pi_pos (sample_pos n)
  rcases h.eq_or_lt with he|he
  · rw [he,sub_self] at ht
    rw [edge,he,sub_self,zero_pow (by decide)]
    refine lt_of_le_of_lt (mul_le_mul_of_nonneg_right (rate_cap n) (by linarith : 0 ≤ K)) ?_
    apply disk_margin hK ht.le (fun _ hj => (sample_mono hj.le).trans ht.ge)
    rw [ht]
    unfold sample
    linarith
  · exact wide_sigma hK hn (sub_pos.mpr he) (by linarith) ht

theorem strong_strip (hK : 64 ≤ K) (hn : 6 ≤ n)
    (hA : Active K (sample n) q) (hB : K-Real.sqrt q ≤ π*sample (n+1)) :
    rate n*K < max (sigma K (samples K) (n+1) q) (sigma K (samples K) n q+1) := by
  refine strip_above _ ?_ ?_ hA hB
  · intro j hj h
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right (rate_mono hn hj) (by linarith : 0 ≤ K))
      (strong_row hK (hn.trans hj) h)
  · intro hl hu
    have hp := Real.pi_pos
    have ht : sample n ≤ width K 0 := (le_div_iff₀ hp).mpr (by linarith)
    refine lt_of_le_of_lt (mul_le_mul_of_nonneg_right (rate_cap n) (by linarith : 0 ≤ K)) ?_
    apply disk_margin hK ((div_le_iff₀ hp).mpr (by linarith))
    · exact fun j hj => (sample_mono (by omega : j ≤ n)).trans ht
    · push_cast
      unfold sample at ht
      linarith

theorem radius_sqrt {ρ : ℝ} (hK : 64 ≤ K) (h : D a ≤ ρ^2) (hρ : 0 ≤ ρ) :
    Real.sqrt (D a*K^2) ≤ ρ*K := by
  apply (Real.sqrt_le_iff).mpr
  refine ⟨mul_nonneg hρ (by linarith), ?_⟩
  rw [mul_pow]
  exact mul_le_mul_of_nonneg_right h (sq_nonneg _)

theorem premium (p : Polar a) (ha : a ∈ Ioo 0 1) (hp : PhaseRows p) :
    Premium a p.spec := by
  intro K hK
  have hK0 : 0 < K := by linarith
  by_cases ha69 : 0.69 ≤ a
  · have h : D a ≤ (0.73:ℝ)^2 := by unfold D; nlinarith
    linarith only [radius_sqrt hK h (by norm_num), tail p ha hp K hK, hK]
  let q := (a*K)^2
  let x := (K-Real.sqrt q)/π - 1/4
  let n := ⌊x⌋₊
  have hq : Real.sqrt q = a*K := Real.sqrt_sq (mul_pos ha.1 hK0).le
  have hw : 6 ≤ x := by
    unfold x
    rw [hq]
    have he : 25/4 < (K-a*K)/π := by
      rw [lt_div_iff₀ Real.pi_pos]
      linarith only [mul_lt_mul_of_pos_right (lt_of_not_ge ha69) hK0,Real.pi_lt_d4,hK]
    linarith
  have hn : 6 ≤ n := Nat.le_floor (by exact_mod_cast hw)
  have hleft := Nat.floor_le (show 0 ≤ x by linarith)
  have hright := Nat.lt_floor_add_one x
  have h1 : sample n ≤ (K-Real.sqrt q)/π := by
    unfold sample n
    unfold x at hleft ⊢
    linarith
  have h3 : (K-Real.sqrt q)/π ≤ sample (n+1) := by
    unfold sample n
    push_cast
    unfold x at hright ⊢
    linarith
  rw [le_div_iff₀ Real.pi_pos] at h1
  rw [div_le_iff₀ Real.pi_pos] at h3
  have hA : Active K (sample n) q := ⟨sample_pos _,sq_nonneg _,by linarith⟩
  have hs := strong_strip hK hn hA (by linarith)
  have hc := width_cost p ha hK0 hp rfl hA
  have hm : 0.1075*Real.sqrt (D a*K^2) ≤ rate n*K := by
    unfold rate
    split
    next he =>
      have ha64 : 0.64 ≤ a := by
        rw [he, hq] at h3
        norm_num [sample] at h3
        by_contra! h
        linarith only [h3,Real.pi_lt_d4,hK,mul_lt_mul_of_pos_right h hK0]
      have hd : D a ≤ (0.8:ℝ)^2 := by unfold D; nlinarith
      linarith only [radius_sqrt hK hd (by norm_num),hK]
    next =>
      have hd : D a ≤ (1:ℝ)^2 := by simpa using D_le_one a
      linarith only [radius_sqrt hK hd (by norm_num)]
  linarith only [hm,hs,hc]

end PlanarAnnulus.Widths
end
end

-- ScaledLow.lean
section


/-!
# Explicit square-root improvement at the small indices
The bound is unconditional on the radius. At k = 5 the exact square test
has small margin, so this file keeps the order-three polynomial quotient.
-/
noncomputable section
open Set
namespace PlanarAnnulus.LowSeparation

variable {a : ℝ} {k : ℕ}

theorem scale_le (ha : a ∈ Ioo 0 1) (p : Polar a) {L : ℝ}
    (hb : p.spec k ≤ L) (hp : 0 ≤ L) : D a * p.spec k ≤ L :=
  (mul_le_mul_of_nonneg_left hb (D_pos ha).le).trans
    (mul_le_of_le_one_left hp (D_le_one a))

theorem from_bound (p : Polar a) {L : ℝ}
    (hb : D a * p.spec k ≤ L) (hp : 0 < 4*(k:ℝ)-L)
    (hs : (21/20:ℝ)^2*k < (4*(k:ℝ)-L)^2) :
    D a * p.spec k < 4*(k:ℝ)-(21/20)*Real.sqrt k := by
  have hh : ((21/20)*Real.sqrt (k:ℝ))^2 < (4*(k:ℝ)-L)^2 := by
    rw [mul_pow,Real.sq_sqrt (Nat.cast_nonneg _)]
    exact hs
  have ht : (21/20)*Real.sqrt (k:ℝ) < 4*(k:ℝ)-L := by
    by_contra! hn
    exact hh.not_ge (pow_le_pow_left₀ hp.le hn 2)
  linarith only [hb,ht]

set_option maxHeartbeats 1400000 in
theorem scaled_gap (ha : a ∈ Ioo 0 1) (p : Polar a) (h₂ : 2 ≤ k) (h₈ : k ≤ 8) :
    D a * p.spec k < 4*(k:ℝ)-(21/20)*Real.sqrt k := by
  interval_cases k
  · apply from_bound p (scale_le ha p
      (spec_bound ha p (k:=2) (m:=1) (by decide) (by decide) (by decide)) (by norm_num [q]))
      <;> norm_num [q]
  · apply from_bound p (scale_le ha p
      (spec_bound ha p (k:=3) (m:=2) (by decide) (by decide) (by decide)) (by norm_num [q]))
      <;> norm_num [q]
  · apply from_bound p (scale_le ha p
      (spec_bound ha p (k:=4) (m:=2) (by decide) (by decide) (by decide)) (by norm_num [q]))
      <;> norm_num [q]
  · apply from_bound p (scale_le ha p (through_six ha p (k:=5) (by decide)) (by norm_num))
      <;> norm_num
  · apply from_bound p (scale_le ha p (through_six ha p (k:=6) (by decide)) (by norm_num))
      <;> norm_num
  · apply from_bound p (seven ha p).le <;> norm_num
  · apply from_bound p (scale_le ha p
      (spec_bound ha p (k:=8) (m:=4) (by decide) (by decide) (by decide)) (by norm_num [q]))
      <;> norm_num [q]

end PlanarAnnulus.LowSeparation

end
end

-- FinalAnnulus.lean
section











/-!
# Sharp correction and strict spectral surplus for circular annuli

The definition uses the closed polar Neumann form on the energy completion.
Its separation into radial levels is proved by Fourier expansion.
The index starts at zero. Signed angular modes account for multiplicity.
-/
noncomputable section
namespace PlanarAnnulus
open Set Filter Topology Disk

theorem radial_estimate : ActionUpper := Shoot.action_upper

theorem radial_grid {a : ℝ} (ha : a ∈ Ioo 0 1) (p : Polar a) :
    Improved.Grid a p.spec := by
  refine Box.grid_of_data p ha ?_ Box.intervalTable
  exact fun K hK m j => Levels.phaseRows radial_estimate ha p K hK j m

theorem radial_higher {a : ℝ} (ha : a ∈ Ioo 0 1) (p : Polar a)
    {k : ℕ} (hk : 2 ≤ k) : D a * p.spec k < 4*(k:ℝ)-(17/20)*Real.sqrt k :=
  Improved.strengthened ha (p.ordered ha) (Levels.polar_tail radial_estimate ha p)
    (Widths.premium p ha (Levels.phaseRows radial_estimate ha p)) (radial_grid ha p) hk

theorem all_higher_orders : Isolation.Higher :=
  fun _ ha p _ hk => radial_higher ha p hk

theorem radial_finite {a : ℝ} (ha : a ∈ Ioo 0 1) (p : Polar a) :
    FiniteCount a p.spec :=
  Improved.original ha (p.ordered ha) (Levels.polar_tail radial_estimate ha p)
    (Widths.premium p ha (Levels.phaseRows radial_estimate ha p)) (radial_grid ha p)

theorem family_complete {s : ℝ → Sequence} (hp : PolarFamily s) :
    FamilyInputs s (alpha^2) := by
  apply family_of_polar hp
  · intro a ha
    obtain ⟨p,he⟩ := hp a ha
    rw [← he]
    exact Levels.polar_tail radial_estimate ha p
  · intro a ha
    obtain ⟨p,he⟩ := hp a ha
    rw [← he]
    exact radial_finite ha p

namespace Annulus

abbrev ν := Fourier.sobolev

theorem rayleigh {a : ℝ} (ha : a ∈ Ioo 0 1) (k : ℕ) :
    IsGLB (Fourier.trialBounds ha k) (ν a k) :=
  Fourier.courantFischer radial_estimate ha k

theorem physical_rayleigh {r R : ℝ} (hr : 0 < r) (hrR : r < R) (k : ℕ) :
    IsGLB (Fourier.annulusTrialBounds hr hrR k) (Fourier.annulus r R k) :=
  Fourier.annulusCourantFischer radial_estimate hr hrR k

/-- All independent planes of the completed polar form are eligible. -/
theorem full_rayleigh {a : ℝ} (ha : a ∈ Ioo 0 1) (k : ℕ) :
    IsGLB {E | ∃ u : Fin (k+1) → Fourier.H1 ha, LinearIndependent ℝ u ∧
      ∀ x ∈ Submodule.span ℝ (Set.range u), x ≠ 0 → Fourier.rayleigh x ≤ E} (ν a k) :=
  Fourier.fullCourantFischer radial_estimate ha k

theorem full_physical_rayleigh {r R : ℝ} (hr : 0 < r) (hrR : r < R) (k : ℕ) :
    IsGLB {E | ∃ u : Fin (k+1) → Fourier.H1 (Fourier.ratio_valid hr hrR), LinearIndependent ℝ u ∧
      ∀ x ∈ Submodule.span ℝ (Set.range u), x ≠ 0 →
        Fourier.dirichletEnergy x / (Fourier.massL2 x * R^2) ≤ E} (Fourier.annulus r R k) :=
  Fourier.fullAnnulusCourantFischer radial_estimate hr hrR k

theorem inputs : FamilyInputs ν (alpha^2) :=
  family_complete (Fourier.sobolev_family radial_estimate)

/-- The order-one root is specified by its series, actual derivative
and least positive zero. -/
theorem first_zero :
    IsLeast {x : ℝ | 0 < x ∧ deriv J x = 0} alpha ∧ 27/8 < alpha^2 := by
  have hD : deriv J = J' := funext fun x => (J_deriv x).deriv
  rw [hD]
  exact ⟨alpha_spec.1,alpha_spec.2.2⟩

theorem classical_root :
    IsLeast {x : ℝ | 0 < x ∧
      deriv (fun t : ℝ => (Complex.besselJ 1 (t:ℂ)).re) x = 0} alpha :=
  Disk.first_bessel_critical

theorem higher {ρ : ℝ} (hρ : ρ ∈ Ioo 0 1) {k : ℕ} (hk : 2 ≤ k) :
    (1-ρ^2)*ν ρ k < 4*(k:ℝ)-(17/20)*Real.sqrt k := by
  obtain ⟨p,hp⟩ := Fourier.sobolev_family radial_estimate ρ hρ
  change D ρ * Fourier.sobolev ρ k < _
  rw [← hp]
  exact radial_higher hρ p hk

theorem first_eight {ρ : ℝ} (hρ : ρ ∈ Ioo 0 1) {k : ℕ} (hk : 2 ≤ k) (he : k ≤ 8) :
    (1-ρ^2)*ν ρ k < 4*(k:ℝ)-(21/20)*Real.sqrt k := by
  obtain ⟨p,hp⟩ := Fourier.sobolev_family radial_estimate ρ hρ
  change D ρ * Fourier.sobolev ρ k < _
  rw [← hp]
  exact LowSeparation.scaled_gap hρ p hk he

theorem sharp :
    IsGLB {x | ∃ ρ ∈ Ioo (0:ℝ) 1, ∃ k : ℕ, 1 ≤ k ∧
      x = (4*(k:ℝ)-(1-ρ^2)*ν ρ k)/Real.sqrt k} (4-alpha^2) :=
  sharp_glb inputs

theorem strict {ρ : ℝ} (hρ : ρ ∈ Ioo 0 1) {k : ℕ} (hk : 1 ≤ k) :
    4-alpha^2 < (4*(k:ℝ)-(1-ρ^2)*ν ρ k)/Real.sqrt k :=
  sharp_strict inputs hρ hk

theorem only_approach {r : ℕ → ℝ} {k : ℕ → ℕ}
    (hr : ∀ n, r n ∈ Ioo 0 1) (hk : ∀ n, 1 ≤ k n)
    (hlim : Tendsto (fun n => correction (r n) (ν (r n)) (k n)) atTop (𝓝 (4-alpha^2))) :
    (∀ᶠ n in atTop, k n = 1) ∧ Tendsto r atTop (𝓝 0) :=
  minimizing_sequence inputs hr hk hlim

theorem iff_approach {r : ℕ → ℝ} {k : ℕ → ℕ}
    (hr : ∀ n, r n ∈ Ioo 0 1) (hk : ∀ n, 1 ≤ k n) :
    Tendsto (fun n => correction (r n) (ν (r n)) (k n)) atTop (𝓝 (4-alpha^2)) ↔
    (∀ᶠ n in atTop, k n = 1) ∧ Tendsto r atTop (𝓝 0) := by
  refine ⟨only_approach hr hk,?_⟩
  rintro ⟨he,h0⟩
  have hs : Tendsto r atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨h0,Eventually.of_forall fun n => (hr n).1⟩
  have h := (to_disk inputs).comp hs
  apply (tendsto_const_nhds.sub h).congr'
  filter_upwards [he] with n hn
  rw [hn,correction_one]
  rfl

/-- The strict counting convention, including the origin exactly once. -/
def difference (ρ E : ℝ) : ℝ :=
  (({k | ν ρ k < E}.ncard : ℝ)-(1-ρ^2)*E/4)

theorem difference_eq {ρ : ℝ} (hρ : ρ ∈ Ioo 0 1) (E : ℝ) :
    difference ρ E = surplus ρ (ν ρ) E := by
  unfold difference surplus
  rw [count_eq_card (inputs.ordered _ hρ)]
  rfl

theorem unique_minimum {ρ : ℝ} (hρ : ρ ∈ Ioo 0 1) :
    0 < ν ρ 1 ∧ difference ρ (ν ρ 1) = 1-(1-ρ^2)*ν ρ 1/4 ∧
    ∀ E : ℝ, 0 < E → E ≠ ν ρ 1 → difference ρ (ν ρ 1) < difference ρ E := by
  have h1 : 0 < ν ρ 1 := lt_of_lt_of_le zero_lt_one (inputs.low _ hρ).first
  refine ⟨h1,?_,?_⟩
  · rw [difference_eq hρ]
    exact surplus_first (inputs.ordered _ hρ) h1 ρ
  · intro E hE hne
    rw [difference_eq hρ,difference_eq hρ]
    exact surplus_unique hρ (inputs.ordered _ hρ) (inputs.tail _ hρ)
      (inputs.finite _ hρ) (inputs.low _ hρ) hE hne

/-- A uniform gap to every strictly higher energy, including multiplicities. -/
theorem gap {ρ E : ℝ} (hρ : ρ ∈ Ioo 0 1) (hE : ν ρ 1 < E) :
    difference ρ (ν ρ 1) + 1/4 < difference ρ E := by
  rw [difference_eq hρ, difference_eq hρ]
  exact Isolation.isolation inputs (Fourier.sobolev_family radial_estimate) all_higher_orders hρ hE

theorem stability {ρ E : ℝ} (hρ : ρ ∈ Ioo 0 1) (hE : 0 < E) :
    1 - alpha^2/4 + ρ^2 * alpha^2/4 +
      (if E ≤ ν ρ 1 then (1-ρ^2) * (ν ρ 1 - E) / 4 else 1/4) ≤ difference ρ E := by
  rw [difference_eq hρ]
  exact Isolation.additive_stability inputs (Fourier.sobolev_family radial_estimate) all_higher_orders hρ hE

theorem additive_iff {r E : ℕ → ℝ}
    (hr : ∀ n, r n ∈ Ioo 0 1) (hE : ∀ n, 0 < E n) :
    Tendsto (fun n => difference (r n) (E n)) atTop (𝓝 (1 - alpha^2/4)) ↔
    (∀ᶠ n in atTop, E n ≤ ν (r n) 1) ∧ Tendsto E atTop (𝓝 (alpha^2)) ∧
      Tendsto r atTop (𝓝 0) := by
  have he : (fun n => difference (r n) (E n)) =
      (fun n => surplus (r n) (ν (r n)) (E n)) :=
    funext fun n => difference_eq (hr n) _
  rw [he]
  exact Isolation.approaching inputs (Fourier.sobolev_family radial_estimate) all_higher_orders hr hE

theorem strict_additive {ρ E : ℝ} (hρ : ρ ∈ Ioo 0 1) (hE : 0 < E) :
    1-alpha^2/4 < difference ρ E := by
  rw [difference_eq hρ]
  exact surplus_lower inputs hρ hE

theorem optimal_additive :
    IsGLB {x | ∃ ρ ∈ Ioo (0:ℝ) 1, ∃ E : ℝ, 0 < E ∧ x = difference ρ E}
      (1-alpha^2/4) := by
  have he : {x | ∃ ρ ∈ Ioo (0:ℝ) 1, ∃ E : ℝ, 0 < E ∧ x = difference ρ E} =
      {x | ∃ ρ ∈ Ioo (0:ℝ) 1, ∃ E : ℝ, 0 < E ∧ x = surplus ρ (ν ρ) E} := by
    ext x
    exact ⟨fun ⟨ρ,hρ,E,hE,hx⟩ => ⟨ρ,hρ,E,hE,hx.trans (difference_eq hρ E)⟩,
      fun ⟨ρ,hρ,E,hE,hx⟩ => ⟨ρ,hρ,E,hE,hx.trans (difference_eq hρ E).symm⟩⟩
  rw [he]
  exact surplus_glb inputs

theorem variation :
    StrictMonoOn (fun ρ => surplus ρ (ν ρ) (ν ρ 1)) (Ioo 0 1) ∧
    Tendsto (fun ρ => surplus ρ (ν ρ) (ν ρ 1)) (𝓝[>] (0:ℝ)) (𝓝 (1-alpha^2/4)) ∧
    Tendsto (fun ρ => surplus ρ (ν ρ) (ν ρ 1)) (𝓝[<] (1:ℝ)) (𝓝 1) :=
  ⟨first_surplus_strictMono inputs,min_surplus_disk_limit inputs,min_surplus_thin_limit inputs⟩









end Annulus
end PlanarAnnulus
end
end

-- Check every theorem in this unit.
#print axioms PlanarAnnulus.Action.G_atan
#print axioms PlanarAnnulus.Action.U_deriv
#print axioms PlanarAnnulus.Action.U_mono
#print axioms PlanarAnnulus.Action.G_mono
#print axioms PlanarAnnulus.Action.G_nonneg
#print axioms PlanarAnnulus.Action.G_cont
#print axioms PlanarAnnulus.Action.G_deriv
#print axioms PlanarAnnulus.Action.arc_cont
#print axioms PlanarAnnulus.Action.arc_deriv
#print axioms PlanarAnnulus.Action.sign_anti
#print axioms PlanarAnnulus.Action.arc_sign
#print axioms PlanarAnnulus.Action.arc_left
#print axioms PlanarAnnulus.Action.arc_rising
#print axioms PlanarAnnulus.Action.arc_falling
#print axioms PlanarAnnulus.Action.fixed_min
#print axioms PlanarAnnulus.Shoot.speed_form
#print axioms PlanarAnnulus.Shoot.cos_sq_lip
#print axioms PlanarAnnulus.Shoot.cos_sq_bound
#print axioms PlanarAnnulus.Shoot.speed_bounds
#print axioms PlanarAnnulus.Shoot.angle_exists
#print axioms PlanarAnnulus.Shoot.Angle.cont
#print axioms PlanarAnnulus.Shoot.Angle.right
#print axioms PlanarAnnulus.Shoot.Angle.inner
#print axioms PlanarAnnulus.Shoot.Angle.low
#print axioms PlanarAnnulus.Shoot.speed_gap
#print axioms PlanarAnnulus.Shoot.endpoint_cont
#print axioms PlanarAnnulus.Shoot.level
#print axioms PlanarAnnulus.Turn.safe
#print axioms PlanarAnnulus.Turn.rot_sq
#print axioms PlanarAnnulus.Turn.sin_lift
#print axioms PlanarAnnulus.Turn.cos_lift
#print axioms PlanarAnnulus.Turn.lift_lt
#print axioms PlanarAnnulus.Turn.tilt_int_iff
#print axioms PlanarAnnulus.Turn.tilt_lt_iff
#print axioms PlanarAnnulus.Turn.tilt_first
#print axioms PlanarAnnulus.Turn.tilt_zero
#print axioms PlanarAnnulus.Turn.tilt_cont
#print axioms PlanarAnnulus.Turn.arg_deriv
#print axioms PlanarAnnulus.Turn.lift_deriv
#print axioms PlanarAnnulus.Turn.tilt_deriv
#print axioms PlanarAnnulus.Turn.tilt_sq
#print axioms PlanarAnnulus.Phase.arctan_lower
#print axioms PlanarAnnulus.Phase.U_bound
#print axioms PlanarAnnulus.Phase.U_pos
#print axioms PlanarAnnulus.Phase.x_pos
#print axioms PlanarAnnulus.Phase.p_sq
#print axioms PlanarAnnulus.Phase.p_pos
#print axioms PlanarAnnulus.Phase.action_eq
#print axioms PlanarAnnulus.Phase.action_pos
#print axioms PlanarAnnulus.Phase.action_zero
#print axioms PlanarAnnulus.Phase.action_zero_order
#print axioms PlanarAnnulus.Phase.action_cont
#print axioms PlanarAnnulus.Phase.time_der
#print axioms PlanarAnnulus.Phase.time_strict
#print axioms PlanarAnnulus.Phase.V_pos
#print axioms PlanarAnnulus.Phase.V_zero
#print axioms PlanarAnnulus.Phase.envelope
#print axioms PlanarAnnulus.Phase.V_bound
#print axioms PlanarAnnulus.Phase.p_der
#print axioms PlanarAnnulus.Phase.H_der
#print axioms PlanarAnnulus.Phase.rotate_nonzero
#print axioms PlanarAnnulus.Phase.speed_id
#print axioms PlanarAnnulus.Phase.beta_der
#print axioms PlanarAnnulus.Phase.beta_cont
#print axioms PlanarAnnulus.Phase.barrier
#print axioms PlanarAnnulus.Phase.compare
#print axioms PlanarAnnulus.Phase.speed_comparison
#print axioms PlanarAnnulus.Phase.sin_lip
#print axioms PlanarAnnulus.Phase.flow_comparison
#print axioms PlanarAnnulus.Phase.time_unit
#print axioms PlanarAnnulus.Phase.Ray.dB
#print axioms PlanarAnnulus.Phase.Ray.dLag
#print axioms PlanarAnnulus.Phase.Ray.dLag_nonpos
#print axioms PlanarAnnulus.Phase.Ray.lag_anti
#print axioms PlanarAnnulus.Phase.Ray.initial
#print axioms PlanarAnnulus.Phase.Ray.above_minus_pi
#print axioms PlanarAnnulus.Phase.Ray.lower
#print axioms PlanarAnnulus.Phase.Ray.quarter_le
#print axioms PlanarAnnulus.Phase.Ray.quarter
#print axioms PlanarAnnulus.Disk.term_le
#print axioms PlanarAnnulus.Disk.term_summable
#print axioms PlanarAnnulus.Disk.shift
#print axioms PlanarAnnulus.Disk.term_deriv
#print axioms PlanarAnnulus.Disk.T_deriv
#print axioms PlanarAnnulus.Disk.T_cont
#print axioms PlanarAnnulus.Disk.contiguous
#print axioms PlanarAnnulus.Disk.J_deriv
#print axioms PlanarAnnulus.Disk.J_second
#print axioms PlanarAnnulus.Disk.J_cont
#print axioms PlanarAnnulus.Disk.J'_cont
#print axioms PlanarAnnulus.Disk.coef_anti
#print axioms PlanarAnnulus.Disk.coef_sum
#print axioms PlanarAnnulus.Disk.T1_pos
#print axioms PlanarAnnulus.Disk.T2_pos
#print axioms PlanarAnnulus.Disk.J_pos
#print axioms PlanarAnnulus.Disk.xJ'_le
#print axioms PlanarAnnulus.Disk.J'_positive
#print axioms PlanarAnnulus.Disk.J'_negative_two
#print axioms PlanarAnnulus.Disk.alpha_spec
#print axioms PlanarAnnulus.Disk.J'_initial
#print axioms PlanarAnnulus.Disk.first_zero_deriv
#print axioms PlanarAnnulus.Disk.J_complex
#print axioms PlanarAnnulus.Disk.T₂_le_T₁
#print axioms PlanarAnnulus.Disk.xJ'_lower
#print axioms PlanarAnnulus.Disk.T_adjacent
#print axioms PlanarAnnulus.Disk.Jm_cont
#print axioms PlanarAnnulus.Disk.Jm_zero
#print axioms PlanarAnnulus.Disk.Jm_one
#print axioms PlanarAnnulus.Disk.Dm_zero
#print axioms PlanarAnnulus.Disk.Jm_adjacent
#print axioms PlanarAnnulus.Disk.Dm_succ
#print axioms PlanarAnnulus.Disk.Jm_deriv
#print axioms PlanarAnnulus.Disk.Dm_deriv
#print axioms PlanarAnnulus.Disk.Jm_ODE
#print axioms PlanarAnnulus.Disk.T_basic
#print axioms PlanarAnnulus.Disk.T_init
#print axioms PlanarAnnulus.Disk.Jm_init
#print axioms PlanarAnnulus.Disk.Dm_init
#print axioms PlanarAnnulus.Disk.Jm_zero_value
#print axioms PlanarAnnulus.Disk.Jm_zero_deriv
#print axioms PlanarAnnulus.Disk.T_zero
#print axioms PlanarAnnulus.Disk.flux_pos_on
#print axioms PlanarAnnulus.Disk.Jm_range
#print axioms PlanarAnnulus.Disk.Dm_range
#print axioms PlanarAnnulus.Disk.pairEnergy_deriv
#print axioms PlanarAnnulus.Disk.gronwall_lower
#print axioms PlanarAnnulus.Disk.pairEnergy_bound
#print axioms PlanarAnnulus.Disk.Jm_nonzero
#print axioms PlanarAnnulus.Phase.Regular.q_der
#print axioms PlanarAnnulus.Phase.Regular.L_pos
#print axioms PlanarAnnulus.Phase.Regular.R_pos
#print axioms PlanarAnnulus.Phase.Regular.R_sq
#print axioms PlanarAnnulus.Phase.Regular.R_der
#print axioms PlanarAnnulus.Phase.Regular.freq_cont
#print axioms PlanarAnnulus.Phase.Regular.freq_int
#print axioms PlanarAnnulus.Phase.Regular.ang_der
#print axioms PlanarAnnulus.Phase.Regular.anchor
#print axioms PlanarAnnulus.Phase.Regular.branch
#print axioms PlanarAnnulus.Phase.Regular.before
#print axioms PlanarAnnulus.Phase.Regular.C_der
#print axioms PlanarAnnulus.Phase.Regular.S_der
#print axioms PlanarAnnulus.Phase.Regular.start
#print axioms PlanarAnnulus.Phase.Regular.direction
#print axioms PlanarAnnulus.Phase.Regular.solves_ang
#print axioms PlanarAnnulus.Phase.Regular.rot_scale
#print axioms PlanarAnnulus.Phase.Regular.lift_scale
#print axioms PlanarAnnulus.Phase.Regular.rotated
#print axioms PlanarAnnulus.Phase.Regular.scaled
#print axioms PlanarAnnulus.Phase.Regular.phase_direction
#print axioms PlanarAnnulus.Phase.Regular.zero_scale
#print axioms PlanarAnnulus.Phase.Regular.ang_small
#print axioms PlanarAnnulus.Phase.Regular.small
#print axioms PlanarAnnulus.Disk.conv_zero
#print axioms PlanarAnnulus.Disk.conv_comm
#print axioms PlanarAnnulus.Disk.conv_eq
#print axioms PlanarAnnulus.Disk.integral_unit_deriv
#print axioms PlanarAnnulus.Disk.conv_deriv
#print axioms PlanarAnnulus.Disk.y0_cont
#print axioms PlanarAnnulus.Disk.y1_cont
#print axioms PlanarAnnulus.Disk.y2_cont
#print axioms PlanarAnnulus.Disk.y0_zero
#print axioms PlanarAnnulus.Disk.y1_zero
#print axioms PlanarAnnulus.Disk.dy0
#print axioms PlanarAnnulus.Disk.dy1
#print axioms PlanarAnnulus.Disk.y1_eq
#print axioms PlanarAnnulus.Disk.y1_flux
#print axioms PlanarAnnulus.Disk.W_deriv
#print axioms PlanarAnnulus.Disk.W'_deriv
#print axioms PlanarAnnulus.Disk.W_cont
#print axioms PlanarAnnulus.Disk.W'_cont
#print axioms PlanarAnnulus.Disk.conv_identity
#print axioms PlanarAnnulus.Disk.W_second
#print axioms PlanarAnnulus.Disk.W_spec
#print axioms PlanarAnnulus.Disk.cosine_integral
#print axioms PlanarAnnulus.Disk.sine_integral
#print axioms PlanarAnnulus.Disk.dw
#print axioms PlanarAnnulus.Disk.dv
#print axioms PlanarAnnulus.Disk.dpotential
#print axioms PlanarAnnulus.Disk.dEnergy
#print axioms PlanarAnnulus.Disk.initial_values
#print axioms PlanarAnnulus.Disk.energy_bound
#print axioms PlanarAnnulus.Disk.oscillator_bound
#print axioms PlanarAnnulus.Disk.A_deriv
#print axioms PlanarAnnulus.Disk.B_deriv
#print axioms PlanarAnnulus.Disk.convergence
#print axioms PlanarAnnulus.Disk.mul_unit
#print axioms PlanarAnnulus.Disk.A_limit
#print axioms PlanarAnnulus.Disk.B_limit
#print axioms PlanarAnnulus.Disk.bounded_product
#print axioms PlanarAnnulus.Disk.p_cont
#print axioms PlanarAnnulus.Disk.q_cont
#print axioms PlanarAnnulus.Disk.pq_limit
#print axioms PlanarAnnulus.Disk.cp_cont
#print axioms PlanarAnnulus.Disk.weighted_cont
#print axioms PlanarAnnulus.Disk.positive_bound
#print axioms PlanarAnnulus.Disk.normalized_limit
#print axioms PlanarAnnulus.Disk.LR
#print axioms PlanarAnnulus.Disk.weighted_integral
#print axioms PlanarAnnulus.Disk.rot_coeff
#print axioms PlanarAnnulus.Disk.rotating_integrals
#print axioms PlanarAnnulus.Disk.projection_values
#print axioms PlanarAnnulus.Disk.scale_eq
#print axioms PlanarAnnulus.Disk.rot_back
#print axioms PlanarAnnulus.Disk.order_zero_asymptote
#print axioms PlanarAnnulus.Disk.vanishing_order
#print axioms PlanarAnnulus.Disk.higher_asymptote
#print axioms PlanarAnnulus.Disk.Jm_asymptote
#print axioms PlanarAnnulus.Disk.Dm_asymptote
#print axioms PlanarAnnulus.count_le_level
#print axioms PlanarAnnulus.lt_count_iff
#print axioms PlanarAnnulus.count_eq_card
#print axioms PlanarAnnulus.D_pos
#print axioms PlanarAnnulus.D_le_one
#print axioms PlanarAnnulus.C_bounds
#print axioms PlanarAnnulus.target_bounds
#print axioms PlanarAnnulus.exists_frequency
#print axioms PlanarAnnulus.subcritical
#print axioms PlanarAnnulus.all_higher
#print axioms PlanarAnnulus.trial_gap
#print axioms PlanarAnnulus.index_gap
#print axioms PlanarAnnulus.surplus_first
#print axioms PlanarAnnulus.surplus_unique
#print axioms PlanarAnnulus.correction_one
#print axioms PlanarAnnulus.correction_high
#print axioms PlanarAnnulus.first_le_disk
#print axioms PlanarAnnulus.correction_separation
#print axioms PlanarAnnulus.sharp_strict
#print axioms PlanarAnnulus.to_disk
#print axioms PlanarAnnulus.sharp_glb
#print axioms PlanarAnnulus.first_surplus_strictMono
#print axioms PlanarAnnulus.min_surplus_disk_limit
#print axioms PlanarAnnulus.min_surplus_thin_limit
#print axioms PlanarAnnulus.minimizing_sequence
#print axioms PlanarAnnulus.Radial.Test.restrict
#print axioms PlanarAnnulus.Radial.Test.dens
#print axioms PlanarAnnulus.Radial.Test.form
#print axioms PlanarAnnulus.Radial.Test.defect
#print axioms PlanarAnnulus.Radial.residual_eq
#print axioms PlanarAnnulus.Radial.mass_nonneg
#print axioms PlanarAnnulus.Radial.mass_pos
#print axioms PlanarAnnulus.Radial.energy_nonneg
#print axioms PlanarAnnulus.Radial.test_const
#print axioms PlanarAnnulus.Radial.quot_nonempty
#print axioms PlanarAnnulus.Radial.quot_bdd
#print axioms PlanarAnnulus.Radial.ground_le
#print axioms PlanarAnnulus.Radial.ground_le_of_residual
#print axioms PlanarAnnulus.Radial.le_ground
#print axioms PlanarAnnulus.Radial.residual_ground
#print axioms PlanarAnnulus.Radial.potential
#print axioms PlanarAnnulus.Radial.square_le_ground
#print axioms PlanarAnnulus.Radial.const_upper
#print axioms PlanarAnnulus.Radial.ground_antitone
#print axioms PlanarAnnulus.Radial.square_identity
#print axioms PlanarAnnulus.Radial.flux_integral
#print axioms PlanarAnnulus.Radial.lower_flux
#print axioms PlanarAnnulus.Radial.third_barrier
#print axioms PlanarAnnulus.Radial.inner_lower
#print axioms PlanarAnnulus.Radial.hasDerivAt_monomial
#print axioms PlanarAnnulus.Radial.trial_test
#print axioms PlanarAnnulus.Radial.trial_pos
#print axioms PlanarAnnulus.Radial.P_pos
#print axioms PlanarAnnulus.Radial.P_deriv
#print axioms PlanarAnnulus.Radial.trial_upper
#print axioms PlanarAnnulus.Disk.alpha_pos
#print axioms PlanarAnnulus.Disk.alpha_zero
#print axioms PlanarAnnulus.Disk.scale
#print axioms PlanarAnnulus.Disk.F_pos
#print axioms PlanarAnnulus.Disk.F_deriv
#print axioms PlanarAnnulus.Disk.G_deriv
#print axioms PlanarAnnulus.Disk.F_cont
#print axioms PlanarAnnulus.Disk.G_cont
#print axioms PlanarAnnulus.Disk.F_test
#print axioms PlanarAnnulus.Disk.Y_range
#print axioms PlanarAnnulus.Disk.Y_one
#print axioms PlanarAnnulus.Disk.Y_deriv
#print axioms PlanarAnnulus.Disk.Y_test
#print axioms PlanarAnnulus.Disk.riccati
#print axioms PlanarAnnulus.Disk.disk_upper
#print axioms PlanarAnnulus.Disk.cost_pos
#print axioms PlanarAnnulus.Disk.w_test
#print axioms PlanarAnnulus.Disk.adjusted_test
#print axioms PlanarAnnulus.Disk.adjusted_endpoints
#print axioms PlanarAnnulus.Disk.w_shape
#print axioms PlanarAnnulus.Disk.w_polynomial
#print axioms PlanarAnnulus.Disk.adjusted_inequality
#print axioms PlanarAnnulus.Disk.disk_lower
#print axioms PlanarAnnulus.Disk.disk_limit
#print axioms PlanarAnnulus.Polar.at_label
#print axioms PlanarAnnulus.Polar.lower_ground
#print axioms PlanarAnnulus.Polar.bottom
#print axioms PlanarAnnulus.Polar.row_angular_mono
#print axioms PlanarAnnulus.Polar.row_radial_mono
#print axioms PlanarAnnulus.Polar.ground_zero
#print axioms PlanarAnnulus.Polar.ordered
#print axioms PlanarAnnulus.Polar.Bbarrier
#print axioms PlanarAnnulus.Polar.excited_zero
#print axioms PlanarAnnulus.Polar.nonzero_mode
#print axioms PlanarAnnulus.Polar.first
#print axioms PlanarAnnulus.Polar.ground_rank
#print axioms PlanarAnnulus.Polar.low
#print axioms PlanarAnnulus.Polar.cells_disjoint
#print axioms PlanarAnnulus.Polar.cell_count
#print axioms PlanarAnnulus.Polar.count_rows
#print axioms PlanarAnnulus.family_of_polar
#print axioms PlanarAnnulus.Shoot.Angle.growth_cont
#print axioms PlanarAnnulus.Shoot.Angle.amp_der
#print axioms PlanarAnnulus.Shoot.Angle.amp_cont
#print axioms PlanarAnnulus.Shoot.Angle.wave_der
#print axioms PlanarAnnulus.Shoot.Angle.flux_der
#print axioms PlanarAnnulus.Shoot.Angle.wave_initial
#print axioms PlanarAnnulus.Shoot.Angle.flux_initial
#print axioms PlanarAnnulus.Shoot.Mode.test
#print axioms PlanarAnnulus.Shoot.Mode.pair_cont
#print axioms PlanarAnnulus.Shoot.Mode.density_cont
#print axioms PlanarAnnulus.Shoot.Mode.green
#print axioms PlanarAnnulus.Shoot.Mode.orthogonal
#print axioms PlanarAnnulus.Shoot.Mode.positive
#print axioms PlanarAnnulus.Shoot.mix_apply
#print axioms PlanarAnnulus.Shoot.combined_test
#print axioms PlanarAnnulus.Shoot.defect_sum
#print axioms PlanarAnnulus.Shoot.residual_sum
#print axioms PlanarAnnulus.Shoot.residual_negative
#print axioms PlanarAnnulus.Shoot.family_upper
#print axioms PlanarAnnulus.Shoot.crossing_upper
#print axioms PlanarAnnulus.Shoot.crossing_bound
#print axioms PlanarAnnulus.Phase.flight_nonneg
#print axioms PlanarAnnulus.Phase.flight_pos
#print axioms PlanarAnnulus.Phase.flight_le
#print axioms PlanarAnnulus.Phase.flight_der
#print axioms PlanarAnnulus.Phase.Ray.closedB_cont
#print axioms PlanarAnnulus.Phase.Ray.closedB_der
#print axioms PlanarAnnulus.Phase.Ray.closedB_lower
#print axioms PlanarAnnulus.Phase.Ray.shifted
#print axioms PlanarAnnulus.Phase.outer_crossing
#print axioms PlanarAnnulus.Phase.rescaled_crossing
#print axioms PlanarAnnulus.Phase.action_upper_of_rays
#print axioms PlanarAnnulus.Phase.Regular.p_gap
#print axioms PlanarAnnulus.Phase.Regular.p_growth
#print axioms PlanarAnnulus.Phase.Regular.p_ratio
#print axioms PlanarAnnulus.Phase.Regular.h_zero
#print axioms PlanarAnnulus.Phase.Regular.time_gap
#print axioms PlanarAnnulus.Phase.Regular.vcos
#print axioms PlanarAnnulus.Phase.Regular.vsin
#print axioms PlanarAnnulus.Phase.Regular.y_gap
#print axioms PlanarAnnulus.Phase.Regular.x_gap
#print axioms PlanarAnnulus.Phase.Regular.along_one
#print axioms PlanarAnnulus.Phase.Regular.across_zero
#print axioms PlanarAnnulus.Phase.Regular.along_norm
#print axioms PlanarAnnulus.Phase.Regular.asymptotic_direction
#print axioms PlanarAnnulus.Phase.Regular.far
#print axioms PlanarAnnulus.Shoot.action_upper
#print axioms PlanarAnnulus.Pade.d_hiN
#print axioms PlanarAnnulus.Pade.d_hiD
#print axioms PlanarAnnulus.Pade.hiDpos
#print axioms PlanarAnnulus.Pade.d_hiErr
#print axioms PlanarAnnulus.Pade.hi_bound
#print axioms PlanarAnnulus.Pade.d_loN
#print axioms PlanarAnnulus.Pade.d_loD
#print axioms PlanarAnnulus.Pade.loDpos
#print axioms PlanarAnnulus.Pade.d_loErr
#print axioms PlanarAnnulus.Pade.lo_bound
#print axioms PlanarAnnulus.Box.S_pos
#print axioms PlanarAnnulus.Box.SS_sq
#print axioms PlanarAnnulus.Box.pi_lo
#print axioms PlanarAnnulus.Box.pi_hi
#print axioms PlanarAnnulus.Box.td
#print axioms PlanarAnnulus.Box.bd
#print axioms PlanarAnnulus.Box.top_ratio
#print axioms PlanarAnnulus.Box.bot_ratio
#print axioms PlanarAnnulus.Box.inv_U
#print axioms PlanarAnnulus.Box.lower_spec
#print axioms PlanarAnnulus.Box.upper_spec
#print axioms PlanarAnnulus.Box.gap_spec
#print axioms PlanarAnnulus.Box.scaled_G
#print axioms PlanarAnnulus.Box.endpoint_spec
#print axioms PlanarAnnulus.Box.Frame.sq_left
#print axioms PlanarAnnulus.Box.Frame.wp_real
#print axioms PlanarAnnulus.Box.Frame.energy_real
#print axioms PlanarAnnulus.Box.Frame.width_real
#print axioms PlanarAnnulus.Box.Frame.height
#print axioms PlanarAnnulus.Box.Frame.uh
#print axioms PlanarAnnulus.Box.Frame.ah
#print axioms PlanarAnnulus.Box.Frame.phase
#print axioms PlanarAnnulus.Excited.trial_test
#print axioms PlanarAnnulus.Excited.transform
#print axioms PlanarAnnulus.Excited.avg_poly
#print axioms PlanarAnnulus.Excited.mass_average
#print axioms PlanarAnnulus.Excited.grad_average
#print axioms PlanarAnnulus.Excited.mass_eval
#print axioms PlanarAnnulus.Excited.grad_eval
#print axioms PlanarAnnulus.Excited.ratio_mem
#print axioms PlanarAnnulus.Excited.Qpos
#print axioms PlanarAnnulus.Excited.first_form
#print axioms PlanarAnnulus.Excited.second_form
#print axioms PlanarAnnulus.Excited.linear_eval
#print axioms PlanarAnnulus.Excited.solve_one
#print axioms PlanarAnnulus.Excited.solve_two
#print axioms PlanarAnnulus.Excited.first_choice
#print axioms PlanarAnnulus.Excited.second_choice
#print axioms PlanarAnnulus.Excited.energy_est
#print axioms PlanarAnnulus.Excited.trial_bound
#print axioms PlanarAnnulus.Excited.first_upper
#print axioms PlanarAnnulus.Excited.second_upper
#print axioms PlanarAnnulus.Box.Frame.floor_strict
#print axioms PlanarAnnulus.Box.Frame.b_pos_real
#print axioms PlanarAnnulus.Box.Frame.b_as_real
#print axioms PlanarAnnulus.Box.Frame.den_pos
#print axioms PlanarAnnulus.Box.Frame.Q_compare
#print axioms PlanarAnnulus.Box.Frame.test_scaled
#print axioms PlanarAnnulus.Box.Frame.first_strict
#print axioms PlanarAnnulus.Box.Frame.second_strict
#print axioms PlanarAnnulus.Improved.ceiling_bounds
#print axioms PlanarAnnulus.Improved.ceiling_large
#print axioms PlanarAnnulus.Improved.no_grid_needed
#print axioms PlanarAnnulus.Improved.high_margin
#print axioms PlanarAnnulus.Improved.small_margin
#print axioms PlanarAnnulus.Improved.at_rank
#print axioms PlanarAnnulus.Improved.strengthened
#print axioms PlanarAnnulus.Improved.original
#print axioms PlanarAnnulus.Box.mass_sum
#print axioms PlanarAnnulus.Box.one_row
#print axioms PlanarAnnulus.Box.row_list
#print axioms PlanarAnnulus.Box.leaf_good
#print axioms PlanarAnnulus.Box.cover_good
#print axioms PlanarAnnulus.Box.target_correct
#print axioms PlanarAnnulus.Box.grid_of_data
#print axioms PlanarAnnulus.Action.G_profile
#print axioms PlanarAnnulus.Action.G_cont_z
#print axioms PlanarAnnulus.Action.prof_deriv
#print axioms PlanarAnnulus.Action.G_deriv_z
#print axioms PlanarAnnulus.Action.G_zero
#print axioms PlanarAnnulus.Action.G_terminal
#print axioms PlanarAnnulus.Action.G_strict_z
#print axioms PlanarAnnulus.Action.A_cont_z
#print axioms PlanarAnnulus.Action.A_strict_z
#print axioms PlanarAnnulus.Action.A_zero
#print axioms PlanarAnnulus.Action.A_at_end
#print axioms PlanarAnnulus.Action.A_cont_q
#print axioms PlanarAnnulus.Action.Active.sqrt_lt
#print axioms PlanarAnnulus.Action.Active.width
#print axioms PlanarAnnulus.Action.Active.down
#print axioms PlanarAnnulus.Action.xInv_spec
#print axioms PlanarAnnulus.Action.xInv_le_iff
#print axioms PlanarAnnulus.Action.xInv_lt_iff
#print axioms PlanarAnnulus.Action.xInv_gt_iff
#print axioms PlanarAnnulus.Action.xInv_zero
#print axioms PlanarAnnulus.Action.xInv_anti
#print axioms PlanarAnnulus.Action.xInv_cont
#print axioms PlanarAnnulus.Sampling.affine_integral
#print axioms PlanarAnnulus.Sampling.chord_integral
#print axioms PlanarAnnulus.Sampling.trap_concave
#print axioms PlanarAnnulus.Sampling.trap_neg
#print axioms PlanarAnnulus.Sampling.trap_convex
#print axioms PlanarAnnulus.Sampling.support_convex
#print axioms PlanarAnnulus.Sampling.trap_support
#print axioms PlanarAnnulus.Sampling.sample_add
#print axioms PlanarAnnulus.Sampling.sample_nonneg
#print axioms PlanarAnnulus.Sampling.sample_le
#print axioms PlanarAnnulus.Sampling.err_zero
#print axioms PlanarAnnulus.Sampling.err_step
#print axioms PlanarAnnulus.Sampling.err_sub
#print axioms PlanarAnnulus.Sampling.err_add
#print axioms PlanarAnnulus.Sampling.sum_traps
#print axioms PlanarAnnulus.Sampling.err_lower
#print axioms PlanarAnnulus.Sampling.err_upper
#print axioms PlanarAnnulus.Sampling.err_slope
#print axioms PlanarAnnulus.Sampling.err_initial
#print axioms PlanarAnnulus.Sampling.split_bound
#print axioms PlanarAnnulus.Action.width_pos
#print axioms PlanarAnnulus.Action.A_range
#print axioms PlanarAnnulus.Action.X_apply
#print axioms PlanarAnnulus.Action.X_all
#print axioms PlanarAnnulus.Action.X_mem
#print axioms PlanarAnnulus.Action.A_X
#print axioms PlanarAnnulus.Action.X_A
#print axioms PlanarAnnulus.Action.X_first
#print axioms PlanarAnnulus.Action.X_end
#print axioms PlanarAnnulus.Action.X_lower
#print axioms PlanarAnnulus.Action.X_anti
#print axioms PlanarAnnulus.Action.X_cont
#print axioms PlanarAnnulus.Action.areaPrim_cont
#print axioms PlanarAnnulus.Action.areaPrim_zero
#print axioms PlanarAnnulus.Action.areaPrim_terminal
#print axioms PlanarAnnulus.Action.areaPrim_deriv
#print axioms PlanarAnnulus.Action.areaSum_cont
#print axioms PlanarAnnulus.Action.areaSum_deriv
#print axioms PlanarAnnulus.Action.area_eq
#print axioms PlanarAnnulus.Action.area_extend
#print axioms PlanarAnnulus.Action.area_err
#print axioms PlanarAnnulus.Action.err_stable
#print axioms PlanarAnnulus.Action.A_disk
#print axioms PlanarAnnulus.Action.G_convex
#print axioms PlanarAnnulus.Action.A_X_le
#print axioms PlanarAnnulus.Action.X_upper
#print axioms PlanarAnnulus.Action.X_disk_convex
#print axioms PlanarAnnulus.Action.X_disk_upper
#print axioms PlanarAnnulus.Action.X_disk_eq
#print axioms PlanarAnnulus.Action.profile_disk
#print axioms PlanarAnnulus.Action.disk_first
#print axioms PlanarAnnulus.Action.disk_err
#print axioms PlanarAnnulus.Action.wave_nonneg
#print axioms PlanarAnnulus.Action.wave_eq
#print axioms PlanarAnnulus.Action.wave_lower
#print axioms PlanarAnnulus.Action.wave_mono
#print axioms PlanarAnnulus.Action.wave_deriv
#print axioms PlanarAnnulus.Action.wave_cont
#print axioms PlanarAnnulus.Action.wave_concave
#print axioms PlanarAnnulus.Action.wave_integral
#print axioms PlanarAnnulus.Action.wave_secant
#print axioms PlanarAnnulus.Action.wave_two
#print axioms PlanarAnnulus.Action.wave_left
#print axioms PlanarAnnulus.Action.linear_first_profile
#print axioms PlanarAnnulus.Action.linear_first
#print axioms PlanarAnnulus.Action.rootFactor_pos
#print axioms PlanarAnnulus.Action.arccos_scaled_deriv
#print axioms PlanarAnnulus.Action.weight_increasing
#print axioms PlanarAnnulus.Action.weight_deriv
#print axioms PlanarAnnulus.Action.weight_decreasing
#print axioms PlanarAnnulus.Action.score_anti
#print axioms PlanarAnnulus.Action.G_path
#print axioms PlanarAnnulus.Action.along_deriv
#print axioms PlanarAnnulus.Action.along_cont
#print axioms PlanarAnnulus.Action.along_outer
#print axioms PlanarAnnulus.Action.along_rising
#print axioms PlanarAnnulus.Action.along_falling
#print axioms PlanarAnnulus.Action.along_min
#print axioms PlanarAnnulus.Action.xInv_combo
#print axioms PlanarAnnulus.Action.xInv_concave
#print axioms PlanarAnnulus.Widths.sigma_succ
#print axioms PlanarAnnulus.Widths.sigma_concave
#print axioms PlanarAnnulus.Widths.segment_gt
#print axioms PlanarAnnulus.Widths.drop_bound
#print axioms PlanarAnnulus.Widths.comparison_mono
#print axioms PlanarAnnulus.Widths.crossing_loss
#print axioms PlanarAnnulus.Widths.strip
#print axioms PlanarAnnulus.Widths.floor_weight
#print axioms PlanarAnnulus.Widths.row_cost
#print axioms PlanarAnnulus.Narrow.last_bounds
#print axioms PlanarAnnulus.Narrow.lower_ratio
#print axioms PlanarAnnulus.Narrow.ground_fit
#print axioms PlanarAnnulus.Narrow.excited_fit
#print axioms PlanarAnnulus.Narrow.narrow_count
#print axioms PlanarAnnulus.Widths.sample_pos
#print axioms PlanarAnnulus.Widths.sample_mono
#print axioms PlanarAnnulus.Widths.edge_sqrt
#print axioms PlanarAnnulus.Widths.active_edge
#print axioms PlanarAnnulus.Widths.active_earlier
#print axioms PlanarAnnulus.Widths.width_cost
#print axioms PlanarAnnulus.Widths.strip_above
#print axioms PlanarAnnulus.Widths.long_strip
#print axioms PlanarAnnulus.Widths.two_strip
#print axioms PlanarAnnulus.Widths.from_boundary
#print axioms PlanarAnnulus.Widths.sigma_two
#print axioms PlanarAnnulus.Widths.at_edge
#print axioms PlanarAnnulus.Widths.short_bound
#print axioms PlanarAnnulus.Widths.first_outer
#print axioms PlanarAnnulus.Widths.wave_poly
#print axioms PlanarAnnulus.Widths.second_inner
#print axioms PlanarAnnulus.Widths.two_bound
#print axioms PlanarAnnulus.Endpoints.sqrt_tangent
#print axioms PlanarAnnulus.Endpoints.control_anti
#print axioms PlanarAnnulus.Endpoints.control_bound
#print axioms PlanarAnnulus.Endpoints.control6
#print axioms PlanarAnnulus.Endpoints.control8
#print axioms PlanarAnnulus.Endpoints.control12
#print axioms PlanarAnnulus.Endpoints.row_estimate
#print axioms PlanarAnnulus.Endpoints.three
#print axioms PlanarAnnulus.Endpoints.four_five
#print axioms PlanarAnnulus.Endpoints.six_seven
#print axioms PlanarAnnulus.Endpoints.eight_eleven
#print axioms PlanarAnnulus.Endpoints.many
#print axioms PlanarAnnulus.Endpoints.all_endpoints
#print axioms PlanarAnnulus.Endpoints.semicircle_three
#print axioms PlanarAnnulus.Sampling.semi_cont
#print axioms PlanarAnnulus.Sampling.semi_nonneg
#print axioms PlanarAnnulus.Sampling.semi_start
#print axioms PlanarAnnulus.Sampling.semi_end
#print axioms PlanarAnnulus.Sampling.semi_anti
#print axioms PlanarAnnulus.Sampling.semi_deriv
#print axioms PlanarAnnulus.Sampling.speed_mono
#print axioms PlanarAnnulus.Sampling.semi_concave
#print axioms PlanarAnnulus.Sampling.semi_integral
#print axioms PlanarAnnulus.Sampling.semi_support
#print axioms PlanarAnnulus.Sampling.err_neg
#print axioms PlanarAnnulus.Sampling.semi_before
#print axioms PlanarAnnulus.Sampling.semi_initial
#print axioms PlanarAnnulus.Sampling.terminal_integral
#print axioms PlanarAnnulus.Sampling.semi_at_last
#print axioms PlanarAnnulus.Sampling.semi_last
#print axioms PlanarAnnulus.Sampling.ell_large
#print axioms PlanarAnnulus.Sampling.ell_sum
#print axioms PlanarAnnulus.Sampling.ell_three
#print axioms PlanarAnnulus.Sampling.ell_four
#print axioms PlanarAnnulus.Sampling.ell_five
#print axioms PlanarAnnulus.Action.height_pos
#print axioms PlanarAnnulus.Action.height_sq
#print axioms PlanarAnnulus.Action.width_mul
#print axioms PlanarAnnulus.Action.mom1_deriv
#print axioms PlanarAnnulus.Action.mom1_bound
#print axioms PlanarAnnulus.Action.Y_bound
#print axioms PlanarAnnulus.Action.dAngle_pos
#print axioms PlanarAnnulus.Action.dAngle_deriv
#print axioms PlanarAnnulus.Action.mom3_deriv
#print axioms PlanarAnnulus.Action.mom3_mono
#print axioms PlanarAnnulus.Action.slope_factor
#print axioms PlanarAnnulus.Action.mom3_bound
#print axioms PlanarAnnulus.Action.curvature_bound
#print axioms PlanarAnnulus.Action.crossing_eq
#print axioms PlanarAnnulus.Action.cross_pos
#print axioms PlanarAnnulus.Action.cross_lt
#print axioms PlanarAnnulus.Action.Y_cont
#print axioms PlanarAnnulus.Action.Y_zeroth
#print axioms PlanarAnnulus.Action.Y_terminal
#print axioms PlanarAnnulus.Action.Y_nonneg
#print axioms PlanarAnnulus.Action.Y_deriv
#print axioms PlanarAnnulus.Action.speed_deriv
#print axioms PlanarAnnulus.Action.slopeY_deriv
#print axioms PlanarAnnulus.Action.inner_data
#print axioms PlanarAnnulus.Action.X_deriv
#print axioms PlanarAnnulus.Action.slopeX_deriv
#print axioms PlanarAnnulus.Action.bend_le
#print axioms PlanarAnnulus.Action.inner_convex
#print axioms PlanarAnnulus.Action.inner_nonneg
#print axioms PlanarAnnulus.Action.peak_nonneg
#print axioms PlanarAnnulus.Action.peak_bound
#print axioms PlanarAnnulus.Sampling.clip_min
#print axioms PlanarAnnulus.Sampling.clip_max
#print axioms PlanarAnnulus.Sampling.convex_end_anti
#print axioms PlanarAnnulus.Sampling.convex_extend
#print axioms PlanarAnnulus.Sampling.convex_compact_anti
#print axioms PlanarAnnulus.Sampling.slope_first
#print axioms PlanarAnnulus.Sampling.slope_after
#print axioms PlanarAnnulus.Sampling.extension_convex
#print axioms PlanarAnnulus.Sampling.extension_anti
#print axioms PlanarAnnulus.Sampling.extension_slope
#print axioms PlanarAnnulus.Sampling.remainder_concave
#print axioms PlanarAnnulus.Sampling.splice
#print axioms PlanarAnnulus.Action.rem_cont
#print axioms PlanarAnnulus.Action.rem_early
#print axioms PlanarAnnulus.Action.rem_above
#print axioms PlanarAnnulus.Action.rem_convex
#print axioms PlanarAnnulus.Action.rem_anti
#print axioms PlanarAnnulus.Action.rem_err
#print axioms PlanarAnnulus.Action.Y_err
#print axioms PlanarAnnulus.Action.x_err
#print axioms PlanarAnnulus.Widths.sigma_err
#print axioms PlanarAnnulus.Widths.disk_margin
#print axioms PlanarAnnulus.Widths.disk_sigma
#print axioms PlanarAnnulus.Widths.disk_bound
#print axioms PlanarAnnulus.Widths.loss_eq
#print axioms PlanarAnnulus.Widths.many_bound
#print axioms PlanarAnnulus.Widths.row_bound
#print axioms PlanarAnnulus.Widths.all_boundary
#print axioms PlanarAnnulus.Widths.tail
#print axioms PlanarAnnulus.Levels.cell_lower
#print axioms PlanarAnnulus.Levels.radial_lower
#print axioms PlanarAnnulus.Levels.disk_lower
#print axioms PlanarAnnulus.Levels.disk_upper
#print axioms PlanarAnnulus.Levels.sample_reachable
#print axioms PlanarAnnulus.Levels.value_spec
#print axioms PlanarAnnulus.Levels.value_lower
#print axioms PlanarAnnulus.Levels.sublevels
#print axioms PlanarAnnulus.Levels.rank_lt
#print axioms PlanarAnnulus.Levels.rank_inj
#print axioms PlanarAnnulus.Levels.sorted
#print axioms PlanarAnnulus.Levels.canonical_family
#print axioms PlanarAnnulus.Levels.phaseRows
#print axioms PlanarAnnulus.Levels.polar_tail
#print axioms PlanarAnnulus.firstScaled_pos
#print axioms PlanarAnnulus.firstScaled_upper
#print axioms PlanarAnnulus.firstScaled_strict
#print axioms PlanarAnnulus.firstScaled_decreasing
#print axioms PlanarAnnulus.firstScaled_disk_limit
#print axioms PlanarAnnulus.firstScaled_thin_limit
#print axioms PlanarAnnulus.sharp_first
#print axioms PlanarAnnulus.polar_first_pair
#print axioms PlanarAnnulus.polar_first_surplus
#print axioms PlanarAnnulus.Disk.unit_power_error
#print axioms PlanarAnnulus.Disk.derivative_lower_decimal
#print axioms PlanarAnnulus.Disk.root_square_decimal
#print axioms PlanarAnnulus.Disk.coefficient_decimal
#print axioms PlanarAnnulus.Disk.first_bessel_critical
#print axioms PlanarAnnulus.Fourier.period_pos
#print axioms PlanarAnnulus.Fourier.H_cont
#print axioms PlanarAnnulus.Fourier.H_zero
#print axioms PlanarAnnulus.Fourier.H_end
#print axioms PlanarAnnulus.Fourier.H_deriv
#print axioms PlanarAnnulus.Fourier.avg_add
#print axioms PlanarAnnulus.Fourier.avg_sub
#print axioms PlanarAnnulus.Fourier.avg_scale
#print axioms PlanarAnnulus.Fourier.avg_congr
#print axioms PlanarAnnulus.Fourier.avg_zero
#print axioms PlanarAnnulus.Fourier.avg_sin
#print axioms PlanarAnnulus.Fourier.avg_cos
#print axioms PlanarAnnulus.Fourier.H_orth
#print axioms PlanarAnnulus.Fourier.trig_coeff
#print axioms PlanarAnnulus.Fourier.fourier_formula
#print axioms PlanarAnnulus.Fourier.coeff_pair
#print axioms PlanarAnnulus.Fourier.parseval
#print axioms PlanarAnnulus.Fourier.coeff_deriv
#print axioms PlanarAnnulus.Fourier.parseval_deriv
#print axioms PlanarAnnulus.Fourier.coreTest
#print axioms PlanarAnnulus.Fourier.slope_add
#print axioms PlanarAnnulus.Fourier.slope_scale
#print axioms PlanarAnnulus.Fourier.mixed_cont
#print axioms PlanarAnnulus.Fourier.pairing_symm
#print axioms PlanarAnnulus.Fourier.pairing_add
#print axioms PlanarAnnulus.Fourier.pairing_mul
#print axioms PlanarAnnulus.Fourier.form_residual
#print axioms PlanarAnnulus.Fourier.negative_basis
#print axioms PlanarAnnulus.Fourier.negative_intersection
#print axioms PlanarAnnulus.Fourier.row_reaches
#print axioms PlanarAnnulus.Fourier.stop_upper
#print axioms PlanarAnnulus.Fourier.lt_stop
#print axioms PlanarAnnulus.Fourier.lower_below
#print axioms PlanarAnnulus.Fourier.Separation.lower
#print axioms PlanarAnnulus.Fourier.Separation.upper
#print axioms PlanarAnnulus.Fourier.Separation.level
#print axioms PlanarAnnulus.Fourier.Separation.spectrum
#print axioms PlanarAnnulus.Fourier.Rect.add
#print axioms PlanarAnnulus.Fourier.Rect.sub
#print axioms PlanarAnnulus.Fourier.Rect.mul
#print axioms PlanarAnnulus.Fourier.Rect.scale
#print axioms PlanarAnnulus.Fourier.rect_zero
#print axioms PlanarAnnulus.Fourier.rect_r
#print axioms PlanarAnnulus.Fourier.rect_t
#print axioms PlanarAnnulus.Fourier.rect_product
#print axioms PlanarAnnulus.Fourier.Rect.angle
#print axioms PlanarAnnulus.Fourier.Rect.radial
#print axioms PlanarAnnulus.Fourier.Rect.bound
#print axioms PlanarAnnulus.Fourier.Rect.avg_cont
#print axioms PlanarAnnulus.Fourier.Rect.avg_deriv
#print axioms PlanarAnnulus.Fourier.sheet
#print axioms PlanarAnnulus.Fourier.coefficient_test
#print axioms PlanarAnnulus.Fourier.project_test
#print axioms PlanarAnnulus.Fourier.project_eq
#print axioms PlanarAnnulus.Fourier.integral2_add
#print axioms PlanarAnnulus.Fourier.integral2_scale
#print axioms PlanarAnnulus.Fourier.density_rect
#print axioms PlanarAnnulus.Fourier.form_symm
#print axioms PlanarAnnulus.Fourier.form_add
#print axioms PlanarAnnulus.Fourier.form_scale
#print axioms PlanarAnnulus.Fourier.density_split
#print axioms PlanarAnnulus.Fourier.pure_avg
#print axioms PlanarAnnulus.Fourier.mode_orth
#print axioms PlanarAnnulus.Fourier.density_self
#print axioms PlanarAnnulus.Fourier.component_cont
#print axioms PlanarAnnulus.Fourier.component_sum
#print axioms PlanarAnnulus.Fourier.component_abs
#print axioms PlanarAnnulus.Fourier.component_integral
#print axioms PlanarAnnulus.Fourier.full_parseval
#print axioms PlanarAnnulus.Fourier.neumann_eq
#print axioms PlanarAnnulus.Fourier.neumann_family
#print axioms PlanarAnnulus.Fourier.FormCore.project_neg
#print axioms PlanarAnnulus.Fourier.FormCore.extend
#print axioms PlanarAnnulus.Fourier.FormCore.negative
#print axioms PlanarAnnulus.Fourier.FormCore.fullLower_eq
#print axioms PlanarAnnulus.Fourier.PositiveForm.into_inner
#print axioms PlanarAnnulus.Fourier.PositiveForm.dense
#print axioms PlanarAnnulus.Fourier.PositiveForm.lift_norm
#print axioms PlanarAnnulus.Fourier.PositiveForm.form_restrict
#print axioms PlanarAnnulus.Fourier.PositiveForm.form_cont
#print axioms PlanarAnnulus.Fourier.sqAvg_nonneg
#print axioms PlanarAnnulus.Fourier.form_nonneg
#print axioms PlanarAnnulus.Fourier.form_grad_le
#print axioms PlanarAnnulus.Fourier.form_affine
#print axioms PlanarAnnulus.Fourier.h1_norm
#print axioms PlanarAnnulus.Fourier.sobolev_eq
#print axioms PlanarAnnulus.Fourier.sobolev_family
#print axioms PlanarAnnulus.Fourier.ratio_valid
#print axioms PlanarAnnulus.Fourier.sobolev_lub
#print axioms PlanarAnnulus.Fourier.dilation
#print axioms PlanarAnnulus.Fourier.dilation_index
#print axioms PlanarAnnulus.Fourier.dilation_surplus
#print axioms PlanarAnnulus.surplus_lower
#print axioms PlanarAnnulus.surplus_glb
#print axioms PlanarAnnulus.Fourier.h1_self
#print axioms PlanarAnnulus.Fourier.energy_smooth
#print axioms PlanarAnnulus.Fourier.mass_smooth
#print axioms PlanarAnnulus.Fourier.h1_grad_le
#print axioms PlanarAnnulus.Fourier.massL2_nonneg
#print axioms PlanarAnnulus.Fourier.energy_mass_norm
#print axioms PlanarAnnulus.Fourier.nonpositive_rayleigh
#print axioms PlanarAnnulus.Fourier.plane_kernel
#print axioms PlanarAnnulus.Fourier.negative_sum
#print axioms PlanarAnnulus.Fourier.negative_independent
#print axioms PlanarAnnulus.Fourier.negative_on_span
#print axioms PlanarAnnulus.Fourier.trial_of_missing_lower
#print axioms PlanarAnnulus.Fourier.lower_le_trial
#print axioms PlanarAnnulus.Fourier.courantFischer
#print axioms PlanarAnnulus.Fourier.annulusCourantFischer
#print axioms PlanarAnnulus.Fourier.Closure.zeroWeight_cont
#print axioms PlanarAnnulus.Fourier.Closure.zeroWeight_mem
#print axioms PlanarAnnulus.Fourier.Closure.zeroWeight_control
#print axioms PlanarAnnulus.Fourier.Closure.zeroWeight_limit
#print axioms PlanarAnnulus.Fourier.Closure.pError_cont
#print axioms PlanarAnnulus.Fourier.Closure.polynomial_zero_approx
#print axioms PlanarAnnulus.Fourier.Closure.dual_square
#print axioms PlanarAnnulus.Fourier.Closure.totalD_cont
#print axioms PlanarAnnulus.Fourier.Closure.totalD_zero
#print axioms PlanarAnnulus.Fourier.Closure.penalty_cont
#print axioms PlanarAnnulus.Fourier.Closure.flux_cont
#print axioms PlanarAnnulus.Fourier.Closure.energy_eq
#print axioms PlanarAnnulus.Fourier.Closure.sub_test
#print axioms PlanarAnnulus.Fourier.Closure.dual_bound
#print axioms PlanarAnnulus.Fourier.Closure.radial_penalty
#print axioms PlanarAnnulus.Fourier.Closure.modeEnergy_nonneg
#print axioms PlanarAnnulus.Fourier.Closure.mass_mode
#print axioms PlanarAnnulus.Fourier.Closure.finite_penalty
#print axioms PlanarAnnulus.Fourier.Closure.energy_penalty
#print axioms PlanarAnnulus.Fourier.Closure.energy_cont
#print axioms PlanarAnnulus.Fourier.Closure.mass_cont
#print axioms PlanarAnnulus.Fourier.Closure.massless_bound
#print axioms PlanarAnnulus.Fourier.massL2_pos
#print axioms PlanarAnnulus.Fourier.fullCourantFischer
#print axioms PlanarAnnulus.Fourier.fullAnnulusCourantFischer
#print axioms PlanarAnnulus.LowSeparation.test3
#print axioms PlanarAnnulus.LowSeparation.test4
#print axioms PlanarAnnulus.LowSeparation.P3_deriv
#print axioms PlanarAnnulus.LowSeparation.P4_deriv
#print axioms PlanarAnnulus.LowSeparation.P3_nonneg
#print axioms PlanarAnnulus.LowSeparation.ground3_small
#print axioms PlanarAnnulus.LowSeparation.ground3
#print axioms PlanarAnnulus.LowSeparation.ground4_fixed
#print axioms PlanarAnnulus.LowSeparation.quarter_barrier
#print axioms PlanarAnnulus.LowSeparation.radial_scaled
#print axioms PlanarAnnulus.LowSeparation.seven
#print axioms PlanarAnnulus.LowSeparation.rank_gap
#print axioms PlanarAnnulus.LowSeparation.spec_bound
#print axioms PlanarAnnulus.LowSeparation.through_six
#print axioms PlanarAnnulus.LowSeparation.seven_gap
#print axioms PlanarAnnulus.LowSeparation.index_half
#print axioms PlanarAnnulus.QuarterGap.sixth_barrier
#print axioms PlanarAnnulus.QuarterGap.second_barrier
#print axioms PlanarAnnulus.QuarterGap.first_lower
#print axioms PlanarAnnulus.QuarterGap.scaled_first
#print axioms PlanarAnnulus.QuarterGap.rank_estimate
#print axioms PlanarAnnulus.QuarterGap.seven_one
#print axioms PlanarAnnulus.QuarterGap.low_one
#print axioms PlanarAnnulus.QuarterGap.cut_mono
#print axioms PlanarAnnulus.QuarterGap.floor_bound
#print axioms PlanarAnnulus.QuarterGap.excited_bound
#print axioms PlanarAnnulus.QuarterGap.one_row
#print axioms PlanarAnnulus.QuarterGap.two_rows
#print axioms PlanarAnnulus.QuarterGap.polynomial_bound
#print axioms PlanarAnnulus.QuarterGap.slab0
#print axioms PlanarAnnulus.QuarterGap.slab1
#print axioms PlanarAnnulus.QuarterGap.slab2
#print axioms PlanarAnnulus.QuarterGap.slab3
#print axioms PlanarAnnulus.QuarterGap.slab4
#print axioms PlanarAnnulus.QuarterGap.thin
#print axioms PlanarAnnulus.QuarterGap.through_34
#print axioms PlanarAnnulus.QuarterGap.uniform_rank
#print axioms PlanarAnnulus.Isolation.uniform_rank
#print axioms PlanarAnnulus.Isolation.after_first
#print axioms PlanarAnnulus.Isolation.before_first
#print axioms PlanarAnnulus.Isolation.isolation
#print axioms PlanarAnnulus.Isolation.below_first
#print axioms PlanarAnnulus.Isolation.additive_stability
#print axioms PlanarAnnulus.Isolation.approaching
#print axioms PlanarAnnulus.ImprovedLoss.tangent
#print axioms PlanarAnnulus.ImprovedLoss.band
#print axioms PlanarAnnulus.ImprovedLoss.from_eighteen
#print axioms PlanarAnnulus.ImprovedLoss.loss_cap
#print axioms PlanarAnnulus.Widths.rate_mono
#print axioms PlanarAnnulus.Widths.rate_cap
#print axioms PlanarAnnulus.Widths.wide_sigma
#print axioms PlanarAnnulus.Widths.strong_row
#print axioms PlanarAnnulus.Widths.strong_strip
#print axioms PlanarAnnulus.Widths.radius_sqrt
#print axioms PlanarAnnulus.Widths.premium
#print axioms PlanarAnnulus.LowSeparation.scale_le
#print axioms PlanarAnnulus.LowSeparation.from_bound
#print axioms PlanarAnnulus.LowSeparation.scaled_gap
#print axioms PlanarAnnulus.radial_estimate
#print axioms PlanarAnnulus.radial_grid
#print axioms PlanarAnnulus.radial_higher
#print axioms PlanarAnnulus.all_higher_orders
#print axioms PlanarAnnulus.radial_finite
#print axioms PlanarAnnulus.family_complete
#print axioms PlanarAnnulus.Annulus.rayleigh
#print axioms PlanarAnnulus.Annulus.physical_rayleigh
#print axioms PlanarAnnulus.Annulus.full_rayleigh
#print axioms PlanarAnnulus.Annulus.full_physical_rayleigh
#print axioms PlanarAnnulus.Annulus.inputs
#print axioms PlanarAnnulus.Annulus.first_zero
#print axioms PlanarAnnulus.Annulus.classical_root
#print axioms PlanarAnnulus.Annulus.higher
#print axioms PlanarAnnulus.Annulus.first_eight
#print axioms PlanarAnnulus.Annulus.sharp
#print axioms PlanarAnnulus.Annulus.strict
#print axioms PlanarAnnulus.Annulus.only_approach
#print axioms PlanarAnnulus.Annulus.iff_approach
#print axioms PlanarAnnulus.Annulus.difference_eq
#print axioms PlanarAnnulus.Annulus.unique_minimum
#print axioms PlanarAnnulus.Annulus.gap
#print axioms PlanarAnnulus.Annulus.stability
#print axioms PlanarAnnulus.Annulus.additive_iff
#print axioms PlanarAnnulus.Annulus.strict_additive
#print axioms PlanarAnnulus.Annulus.optimal_additive
#print axioms PlanarAnnulus.Annulus.variation
