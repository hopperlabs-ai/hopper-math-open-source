import Annulus

set_option maxHeartbeats 1800000

-- SecondBessel.lean
section


/-!
# First positive critical point of the order-two Bessel function
The variable y is x²/4. The entire scalar factor V in J₂'(x) = x V(y)/2
is strictly decreasing until y = 5/2. Alternating sums give a rational bracket.
-/
noncomputable section
open Real Set
open Finset (sum_range_succ)
namespace PlanarAnnulus.SecondDisk
open PlanarAnnulus.Disk

variable {x y : ℝ} {m : ℕ}

def V (t : ℝ) := T 2 t - t*T 3 t

theorem anti (hm : 2 ≤ m) (hy : y ∈ Icc 0 (5/2)) : Antitone (coef m y) := by
  have h0 := hy.1
  have hm' : (2:ℝ) ≤ m := by exact_mod_cast hm
  apply antitone_nat_of_succ_le
  intro n
  have hh : y ≤ ((n:ℝ)+1)*((n:ℝ)+m+1) := by
    nlinarith [hy.2, Nat.cast_nonneg (α:=ℝ) n,Nat.cast_nonneg (α:=ℝ) m]
  have he : coef m y (n+1) = coef m y n *
      (y / (((n:ℝ)+1)*((n:ℝ)+m+1))) := by
    unfold coef
    rw [show n+1+m = n+m+1 by omega,Nat.factorial_succ,Nat.factorial_succ]
    push_cast
    rw [pow_succ]
    field_simp
  rw [he]
  exact mul_le_of_le_one_right (by unfold coef; positivity) ((div_le_one (by positivity)).mpr hh)

theorem T2positive (hy : y ∈ Icc 0 (5/2)) : 0 < T 2 y := by
  have h := (anti (m:=2) le_rfl hy).alternating_series_le_tendsto (coef_sum 2 y) 1
  norm_num [coef,sum_range_succ,Nat.factorial] at h
  linarith [hy.2]

theorem T3lower (hy : y ∈ Icc 0 (5/2)) : 1/16 ≤ T 3 y := by
  have h := (anti (m:=3) (by decide) hy).alternating_series_le_tendsto (coef_sum 3 y) 1
  norm_num [coef,sum_range_succ,Nat.factorial] at h
  linarith [hy.2]

theorem T4upper (hy : y ∈ Icc 0 (5/2)) : T 4 y ≤ 1/24 := by
  have h := (anti (m:=4) (by decide) hy).tendsto_le_alternating_series (coef_sum 4 y) 0
  norm_num [coef,sum_range_succ,Nat.factorial] at h
  linarith

theorem V_deriv (y : ℝ) : HasDerivAt V (-2*T 3 y + y*T 4 y) y := by
  convert! (T_deriv 2 y).sub ((hasDerivAt_id' y).mul (T_deriv 3 y)) using 1
  norm_num
  ring

theorem V_cont : Continuous V :=
  continuous_iff_continuousAt.mpr fun x => (V_deriv x).continuousAt

theorem V_strict : StrictAntiOn V (Icc 0 (5/2)) := by
  apply strictAntiOn_of_deriv_neg (convex_Icc _ _) V_cont.continuousOn
  rw [interior_Icc]
  intro y hy
  have h : y ∈ Icc 0 (5/2) := ⟨hy.1.le,hy.2.le⟩
  rw [(V_deriv y).deriv]
  linarith only [T3lower h,mul_le_mul_of_nonneg_left (T4upper h) h.1,h.2]

def lo : ℝ := 9.328363/4
def hi : ℝ := 9.328364/4

set_option maxHeartbeats 1800000 in
theorem Vlo : 0 < V lo := by
  have h : lo ∈ Icc 0 (5/2) := by norm_num [lo]
  have hl := (anti (m:=2) le_rfl h).alternating_series_le_tendsto (coef_sum 2 lo) 5
  have hu := (anti (m:=3) (by decide) h).tendsto_le_alternating_series (coef_sum 3 lo) 4
  norm_num [coef,sum_range_succ,Nat.factorial,lo] at hl hu
  norm_num [V,lo]
  linarith only [hl,hu]

set_option maxHeartbeats 1800000 in
theorem Vhi : V hi < 0 := by
  have h : hi ∈ Icc 0 (5/2) := by norm_num [hi]
  have hu := (anti (m:=2) le_rfl h).tendsto_le_alternating_series (coef_sum 2 hi) 4
  have hl := (anti (m:=3) (by decide) h).alternating_series_le_tendsto (coef_sum 3 hi) 4
  norm_num [coef,sum_range_succ,Nat.factorial,hi] at hl hu
  norm_num [V,hi]
  linarith only [hl,hu]

theorem Vroot : ∃ u ∈ Ioo lo hi, V u = 0 := by
  obtain ⟨u,hu,hv⟩ := intermediate_value_Icc' (show lo ≤ hi by norm_num [lo,hi])
    V_cont.continuousOn (show (0:ℝ) ∈ Icc (V hi) (V lo) from ⟨Vhi.le,Vlo.le⟩)
  refine ⟨u,⟨lt_of_le_of_ne hu.1 ?_,lt_of_le_of_ne hu.2 ?_⟩,hv⟩
  · intro h
    exact Vlo.ne' ((congrArg V h).trans hv)
  · intro h
    exact Vhi.ne ((congrArg V h).symm.trans hv)

def root := Vroot.choose
def beta := Real.sqrt (4*root)

theorem root_mem : root ∈ Ioo lo hi := Vroot.choose_spec.1
theorem root_zero : V root = 0 := Vroot.choose_spec.2
theorem root_pos : 0 < root := (show 0 < lo by norm_num [lo]).trans root_mem.1
theorem root_le : root ≤ 5/2 := root_mem.2.le.trans (by norm_num [hi])
theorem beta_pos : 0 < beta := Real.sqrt_pos.mpr (mul_pos (by norm_num) root_pos)
theorem beta_sq : beta^2 = 4*root := Real.sq_sqrt (mul_pos (by norm_num) root_pos).le

theorem beta_bounds : 9.328363 < beta^2 ∧ beta^2 < 9.328364 := by
  rw [beta_sq]
  have h := root_mem
  unfold lo hi at h
  constructor <;> linarith [h.1,h.2]

theorem D2 (hx : 0 < x) : Dm 2 x = x/2 * V (x^2/4) := by
  unfold Dm Jm V
  norm_num
  field_simp
  ring

theorem beta_zero : Dm 2 beta = 0 := by
  rw [D2 beta_pos,beta_sq,show 4*root/4=root by ring,root_zero,mul_zero]

theorem before (hx : x ∈ Ioo 0 beta) : 0 < Dm 2 x := by
  have hy : x^2/4 < root := by nlinarith only [hx.1,hx.2,beta_sq]
  have hp := V_strict (show x^2/4 ∈ Icc 0 (5/2) from ⟨by positivity,hy.le.trans root_le⟩)
    (show root ∈ Icc 0 (5/2) from ⟨root_pos.le,root_le⟩) hy
  rw [root_zero] at hp
  rw [D2 hx.1]
  exact mul_pos (half_pos hx.1) hp

theorem D2nonneg (hx : x ∈ Ioc 0 beta) : 0 ≤ Dm 2 x := by
  rcases hx.2.eq_or_lt with he|he
  · rw [he,beta_zero]
  · exact (before ⟨hx.1,he⟩).le

theorem scaled (hx : x ∈ Ioc 0 beta) : x^2/4 ∈ Icc 0 (5/2) := by
  exact ⟨by positivity, (show x^2/4 ≤ root by nlinarith only [hx.1,hx.2,beta_sq]).trans root_le⟩

theorem J2pos (hx : x ∈ Ioc 0 beta) : 0 < Jm 2 x :=
  mul_pos (pow_pos (half_pos hx.1) _) (T2positive (scaled hx))

theorem J3pos (hx : x ∈ Ioc 0 beta) : 0 < Jm 3 x :=
  mul_pos (pow_pos (half_pos hx.1) _) ((show (0:ℝ) < 1/16 by norm_num).trans_le (T3lower (scaled hx)))

theorem first_critical :
    IsLeast {x : ℝ | 0 < x ∧ deriv (Jm 2) x = 0} beta := by
  refine ⟨⟨beta_pos,(Jm_deriv 2 beta_pos).deriv.trans beta_zero⟩,?_⟩
  rintro x ⟨hx,he⟩
  rw [(Jm_deriv 2 hx).deriv] at he
  exact le_of_not_gt fun h => (before ⟨hx,h⟩).ne' he

theorem J2complex (x : ℝ) : (Jm 2 x : ℂ) = Complex.besselJ 2 (x:ℂ) := by
  unfold Jm T Complex.besselJ
  rw [Complex.cpow_two, Complex.ofReal_mul,Complex.ofReal_pow,Complex.ofReal_div,
    Complex.ofReal_ofNat,Complex.ofReal_tsum,Complex.regularizedHGFun,FormalMultilinearSeries.sum]
  congr 1
  refine tsum_congr ?_
  intro n
  have hg : Complex.Gamma ((2:ℂ)+1+n) = ((n+2).factorial : ℂ) := by
    rw [show (2:ℂ)+1+n = ((↑(n+2) : ℂ)+1) by push_cast; ring]
    exact Complex.Gamma_nat_eq_factorial _
  rw [Complex.regularizedHGFunSeries,FormalMultilinearSeries.ofScalars_apply_eq,
    smul_eq_mul]
  have hc : Complex.regularizedHGFunCoeff 0 {(2:ℂ)+1} n =
      1 / ((n.factorial : ℂ) * ((n+2).factorial : ℂ)) := by
    simp only [Complex.regularizedHGFunCoeff,Multiset.map_zero,Multiset.prod_zero,
      Multiset.map_singleton,Multiset.prod_singleton,hg]
  rw [hc]
  unfold term
  push_cast
  rw [show -((x:ℂ)/2)^2 = -((x:ℂ)^2/4) by ring]
  ring

theorem classical_root :
    IsLeast {x : ℝ | 0 < x ∧ deriv (fun t : ℝ => (Complex.besselJ 2 (t:ℂ)).re) x = 0} beta := by
  have he : (fun t : ℝ => (Complex.besselJ 2 (t:ℂ)).re) = Jm 2 := by
    funext t
    exact congrArg Complex.re (J2complex t).symm
  rw [he]
  exact first_critical

end PlanarAnnulus.SecondDisk

end
end

-- SecondDisk.lean
section



/-!
# The order-two Neumann ground level on a small-holed annulus
We estimate the eigenvalue loss from below by cutting off the logarithmic
derivative in a Riccati square completion. The cutoff has quartic error in
the hole radius, so the quadratic coefficient in the area-scaled gap is exact.
-/
noncomputable section
open Set Filter Topology
namespace PlanarAnnulus.SecondDisk
open PlanarAnnulus.Disk Radial
variable {a s w y : ℝ}

def F2 (s : ℝ) := Jm 2 (beta*s)
def G2 (s : ℝ) := beta * Dm 2 (beta*s)
def Y2 (s : ℝ) := s * G2 s / F2 s
def Y2' (s : ℝ) := (4 - beta^2*s^2 - Y2 s ^ 2)/s

theorem scale2 (hs : s ∈ Ioc 0 1) : beta*s ∈ Ioc 0 beta :=
  ⟨mul_pos beta_pos hs.1, mul_le_of_le_one_right beta_pos.le hs.2⟩

theorem F2_pos (hs : s ∈ Ioc 0 1) : 0 < F2 s := J2pos (scale2 hs)

theorem F2_deriv (hs : 0 < s) : HasDerivAt F2 (G2 s) s := by
  unfold F2 G2
  simpa [Function.comp_def, mul_comm] using!
    (Jm_deriv 2 (mul_pos beta_pos hs)).comp s ((hasDerivAt_id' s).const_mul beta)

theorem G2_deriv (hs : 0 < s) :
    HasDerivAt G2 ((4/s^2-beta^2)*F2 s - G2 s/s) s := by
  have hp := beta_pos
  have h := ((Dm_deriv 2 (mul_pos hp hs)).comp s ((hasDerivAt_id' s).const_mul beta)).const_mul beta
  convert! h using 1
  unfold F2 G2
  norm_num
  field_simp

theorem F2_test (ha : a ∈ Ioo 0 1) : Test a 1 F2 G2 :=
  ⟨fun _ hs => (F2_deriv (ha.1.trans_le hs.1)).continuousAt.continuousWithinAt,
   fun _ hs => (G2_deriv (ha.1.trans_le hs.1)).continuousAt.continuousWithinAt,
   fun _ hs => F2_deriv (ha.1.trans hs.1)⟩

theorem Y2_range (hs : s ∈ Ioc 0 1) : Y2 s ∈ Icc 0 2 := by
  have hf := F2_pos hs
  have hp := beta_pos
  have hs0 := hs.1
  constructor
  · exact div_nonneg (mul_nonneg hs0.le (mul_nonneg hp.le (D2nonneg (scale2 hs)))) hf.le
  · rw [Y2, div_le_iff₀ hf]
    unfold G2 F2 Dm
    push_cast
    have he : s*(beta*(2/(beta*s)*Jm 2 (beta*s)))=2*Jm 2 (beta*s) := by field_simp
    have hJ := J3pos (scale2 hs)
    linarith only [he, show 0 ≤ s*beta*Jm 3 (beta*s) by positivity]

theorem Y2_one : Y2 1 = 0 := by simp [Y2, G2, beta_zero]

theorem Y2_deriv (hs : s ∈ Ioc 0 1) : HasDerivAt Y2 (Y2' s) s := by
  have hs0 := hs.1
  have hf := F2_pos hs
  have h := ((hasDerivAt_id' s).mul (G2_deriv hs0)).div (F2_deriv hs0) hf.ne'
  convert! h using 1
  unfold Y2' Y2
  simp only [Pi.mul_apply]
  field_simp; ring

theorem Y2_test (ha : a ∈ Ioo 0 1) : Test a 1 Y2 Y2' := by
  have hs : ∀ s ∈ Icc a 1, id s ≠ 0 := fun _ h => (ha.1.trans_le h.1).ne'
  have hc : ContinuousOn Y2 (Icc a 1) :=
    fun _ h => (Y2_deriv ⟨ha.1.trans_le h.1,h.2⟩).continuousAt.continuousWithinAt
  exact ⟨hc, ((continuousOn_const.sub (continuousOn_const.mul
    (continuousOn_id.pow 2))).sub (hc.pow 2)).div continuousOn_id hs,
    fun _ h => Y2_deriv ⟨ha.1.trans h.1,h.2.le⟩⟩

theorem riccati2 (hs : 0 < s) : 4 - beta^2*s^2 - Y2 s ^ 2 - s*Y2' s = 0 := by
  unfold Y2'
  field_simp; ring

theorem disk2_upper (ha : a ∈ Ioo 0 1) : ground a 2 ≤ beta^2 := by
  have hf := F2_test ha
  refine ground_le_of_residual ha hf (mass_pos ha.1 ha.2 hf
    (fun s hs => (F2_pos ⟨ha.1.trans hs.1,hs.2.le⟩).ne')) ?_
  have hres : Radial.residual a 1 2 (beta^2) F2 G2 =
      ∫ s in a..(1:ℝ), fluxD Y2 Y2' F2 G2 s := by
    apply intervalIntegral.integral_congr
    intro s hs
    rw [uIcc_of_le ha.2.le] at hs
    have hs0 := ha.1.trans_le hs.1
    have hpos := F2_pos (show s ∈ Ioc 0 1 from ⟨hs0,hs.2⟩)
    have he : G2 s - Y2 s * F2 s / s = 0 := by
      unfold Y2
      field_simp; ring
    rw [← sub_eq_zero, square_identity hs0, show ((2:ℕ):ℝ)^2 = 4 by norm_num]
    simp [he, riccati2 hs0]
  rw [hres, flux_integral ha.2.le hf (Y2_test ha), Y2_one, zero_mul, zero_sub]
  exact neg_nonpos.mpr (mul_nonneg (Y2_range ⟨ha.1,ha.2.le⟩).1 (sq_nonneg _))

def H (s : ℝ) := (s^2 / (1+3*s^2))^2
def cut (a s : ℝ) := (H s-H a)/(H s+H a)
def cut' (a s : ℝ) := 2*(1-cut a s^2)/(s*(1+3*s^2))

theorem H_pos (hs : 0 < s) : 0 < H s := by unfold H; positivity

theorem H_mono (ha : 0 < a) (hs : a ≤ s) : H a ≤ H s := by
  unfold H
  apply pow_le_pow_left₀ (by positivity)
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith

theorem H_deriv (hs : 0 < s) : HasDerivAt H (4*H s / (s*(1+3*s^2))) s := by
  have h := hasDerivAt_pow 2 s
  have hd : 0 < 1+3*s^2 := by positivity
  convert! (h.div ((h.const_mul 3).const_add 1) hd.ne').pow 2 using 1
  norm_num [H, Pi.div_apply]
  field_simp [hd.ne']; ring

theorem cut_mem (ha : 0 < a) (hs : a ≤ s) : cut a s ∈ Icc 0 1 := by
  have h := H_pos ha
  have h' := H_pos (ha.trans_le hs)
  exact ⟨div_nonneg (sub_nonneg.mpr (H_mono ha hs)) (by positivity),
    (div_le_one (add_pos h' h)).mpr (by linarith)⟩

theorem cut_deriv (ha : 0 < a) (hs : a ≤ s) : HasDerivAt (cut a) (cut' a s) s := by
  have hp := ha.trans_le hs
  have hd := add_pos (H_pos hp) (H_pos ha)
  have h := H_deriv hp
  convert! (h.sub_const (H a)).div (h.add_const (H a)) hd.ne' using 1
  unfold cut' cut
  field_simp; ring

theorem cut_test (ha : a ∈ Ioo 0 1) : Test a 1 (cut a) (cut' a) := by
  have hc : ContinuousOn (cut a) (Icc a 1) :=
    fun _ h => (cut_deriv ha.1 h.1).continuousAt.continuousWithinAt
  refine ⟨hc, ?_, fun _ h => cut_deriv ha.1 h.1.le⟩
  exact (continuousOn_const.mul (continuousOn_const.sub (hc.pow 2))).div
    (continuousOn_id.mul (continuousOn_const.add (continuousOn_const.mul (continuousOn_id.pow 2))))
    (fun x hx => (mul_pos (ha.1.trans_le hx.1) (by change 0 < 1+3*x^2; positivity)).ne')

theorem cut_ratio (ha : 0 < a) (hs : a ≤ s) : (1-cut a s)*H s ≤ 2*a^4 := by
  have hp := H_pos ha
  have hd := add_pos (H_pos (ha.trans_le hs)) hp
  have ha' : H a ≤ a^4 := by
    rw [H,show a^4=(a^2)^2 by ring]
    exact pow_le_pow_left₀ (by positivity) (div_le_self (sq_nonneg _)
      (by nlinarith [sq_nonneg a])) 2
  have he : (1-cut a s)*(H s+H a) = 2*H a := by
    unfold cut
    field_simp; ring
  linarith only [he,ha',mul_nonneg (sub_nonneg.mpr (cut_mem ha hs).2) hp.le]

def core (s w y : ℝ) := 4+w*y^2-2/(1+3*s^2)*(1+w)*y

theorem core_lower (s : ℝ) (hw : w ∈ Icc 0 1) (hy : y ∈ Icc 0 2) :
    12*s^2/(1+3*s^2) ≤ core s w y := by
  have hd : 0 < 1+3*s^2 := by positivity
  have he : core s w y - 12*s^2/(1+3*s^2) =
      ((1-w)*2*(2-y) + w*(2-y)^2 + 3*w*s^2*y^2)/(1+3*s^2) := by
    unfold core
    field_simp; ring
  have hw0 := hw.1
  have hw1 := sub_nonneg.mpr hw.2
  have hy2 := sub_nonneg.mpr hy.2
  rw [← sub_nonneg,he]
  positivity

theorem control_loss (s : ℝ) : beta^2 - 12/(1+3*s^2) ≤ 124*H s := by
  have hd : 0 < 1+3*s^2 := by positivity
  have h : 75/8 - 12/(1+3*s^2) ≤ 124*H s := by
    unfold H
    field_simp
    linarith only [sq_nonneg (s^2-81/317)]
  linarith only [h,beta_bounds.2]

theorem core_bound (ha : 0 < a) (hs : a ≤ s) (hy : y ∈ Icc 0 2) :
    0 ≤ (1-cut a s)*(core s (cut a s) y - beta^2*s^2) + 248*a^4*s^2 := by
  have hw := cut_mem ha hs
  have hh := sub_nonneg.mpr hw.2
  have he : beta^2*s^2-core s (cut a s) y ≤ 124*H s*s^2 := by
    have hc := core_lower s hw hy
    rw [show 12*s^2/(1+3*s^2) = 12/(1+3*s^2)*s^2 by ring] at hc
    linarith only [hc,mul_le_mul_of_nonneg_right (control_loss s) (sq_nonneg s)]
  linarith only [mul_le_mul_of_nonneg_left he hh,
    mul_le_mul_of_nonneg_right (cut_ratio ha hs) (sq_nonneg s)]

def adjusted2 (a s : ℝ) := cut a s * Y2 s
def adjusted2' (a s : ℝ) := cut' a s * Y2 s + cut a s * Y2' s

theorem adjusted2_test (ha : a ∈ Ioo 0 1) : Test a 1 (adjusted2 a) (adjusted2' a) :=
  ⟨(cut_test ha).value.mul (Y2_test ha).value,
    ((cut_test ha).slope.mul (Y2_test ha).value).add ((cut_test ha).value.mul (Y2_test ha).slope),
    fun s hs => ((cut_test ha).deriv s hs).mul ((Y2_test ha).deriv s hs)⟩

set_option maxHeartbeats 700000 in
theorem flux_equation (hs : 0 < s) :
    4 - (beta^2-248*a^4)*s^2 - adjusted2 a s ^ 2 - s*adjusted2' a s =
      (1-cut a s)*(core s (cut a s) (Y2 s) - beta^2*s^2) + 248*a^4*s^2 := by
  have hd : 0 < 1+3*s^2 := by positivity
  unfold adjusted2 adjusted2' core cut' Y2'
  field_simp; ring

theorem disk2_lower (ha : a ∈ Ioo 0 1) : beta^2 - 248*a^4 ≤ ground a 2 := by
  refine le_ground ha fun f g hf _ => ?_
  have hsign : ∀ s ∈ Icc a 1, 0 ≤ ((2:ℕ):ℝ)^2 - (beta^2-248*a^4)*s^2 -
      adjusted2 a s ^ 2 - s * adjusted2' a s := by
    intro s hs
    have hp := ha.1.trans_le hs.1
    rw [show ((2:ℕ):ℝ)^2 = 4 by norm_num,flux_equation hp]
    exact core_bound ha.1 hs.1 (Y2_range ⟨hp,hs.2⟩)
  have hh := lower_flux ha.1 ha.2.le hf (adjusted2_test ha) hsign
  have hl : adjusted2 a a = 0 := by simp [adjusted2,cut]
  have hr : adjusted2 a 1 = 0 := by simp [adjusted2,Y2_one]
  rw [hl,hr,zero_mul,zero_mul,sub_zero] at hh
  exact hh

theorem disk2_limit :
    Tendsto (fun a => ground a 2) (𝓝[>] (0:ℝ)) (𝓝 (beta^2)) := by
  have hc : ContinuousAt (fun a : ℝ => beta^2 - 248*a^4) 0 := by fun_prop
  have hl : Tendsto (fun a => beta^2 - 248*a^4) (𝓝[>] (0:ℝ)) (𝓝 (beta^2)) := by
    simpa using (hc.continuousWithinAt (s:=Ioi (0:ℝ))).tendsto
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hl tendsto_const_nhds
  · filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ) < 1 by norm_num)] with a ha
    exact disk2_lower ha
  · filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ) < 1 by norm_num)] with a ha
    exact disk2_upper ha

end PlanarAnnulus.SecondDisk

end
end

-- SecondRadial.lean
section


/-!
# Identification of the second positive Neumann level
A single point evaluation separates the first radial excitation from the
order-two doublet. No assumptions about noncrossing of general Bessel levels
are used.
-/
noncomputable section
open Set
namespace PlanarAnnulus.SecondDisk
open Radial
variable {a s : ℝ} {f g : Fn}

def L (s : ℝ) := -150*s^2/(32-75*s^2)
def L' (s : ℝ) := -9600*s/(32-75*s^2)^2

theorem left_barrier (ha : 0 < a) (hb : a ≤ 3/5)
    (hf : Test a (3/5) f g) (hz : f (3/5) = 0) :
    0 ≤ Radial.residual a (3/5) 0 (75/8) f g := by
  have hd : ∀ s ∈ Icc a (3/5), 0 < 32-75*s^2 := by
    intro s hs
    nlinarith [hs.1,hs.2]
  have ht : Test a (3/5) L L' := by
    constructor
    · unfold L
      exact (continuousOn_const.mul (continuousOn_id.pow 2)).div
        (continuousOn_const.sub (continuousOn_const.mul (continuousOn_id.pow 2)))
        (fun x hx => (hd x hx).ne')
    · unfold L'
      exact (continuousOn_const.mul continuousOn_id).div
        ((continuousOn_const.sub (continuousOn_const.mul (continuousOn_id.pow 2))).pow 2)
        (fun x hx => pow_ne_zero _ (hd x hx).ne')
    · intro s hs
      have hpos := hd s ⟨hs.1.le, hs.2.le⟩
      have u := hasDerivAt_pow 2 s
      have h := (u.const_mul (-150)).div ((u.const_mul 75).const_sub 32) hpos.ne'
      convert! h using 1
      unfold L'
      norm_num
      field_simp; ring
  have hsign : ∀ s ∈ Icc a (3/5), 0 ≤ ((0:ℕ):ℝ)^2 - 75/8*s^2 - L s ^ 2 - s * L' s := by
    intro s hs
    have hpos := hd s hs
    have he : ((0:ℕ):ℝ)^2 - 75/8*s^2 - L s ^ 2 - s * L' s =
        5625*s^4/(8*(32-75*s^2)) := by
      unfold L L'
      push_cast
      field_simp; ring
    rw [he]
    positivity
  have h := lower_flux ha hb hf ht hsign
  have hl : L a ≤ 0 := div_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonpos_of_nonneg (by norm_num) (sq_nonneg _))
    (hd _ ⟨le_rfl,hb⟩).le
  simp only [hz, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, zero_sub] at h
  exact le_trans (neg_nonneg.mpr (mul_nonpos_of_nonpos_of_nonneg hl (sq_nonneg _))) h

def P (s : ℝ) := 1-6*(1-s)^2
def R (s : ℝ) := 12*s*(1-s)/P s
def R' (s : ℝ) := 12*(1-2*s-6*(1-s)^2)/P s^2

theorem P_pos (hs : s ∈ Icc (3/5) 1) : 0 < P s := by
  unfold P
  nlinarith [hs.1,hs.2]

theorem R_deriv (hs : s ∈ Icc (3/5) 1) : HasDerivAt R (R' s) s := by
  have hi := hasDerivAt_id' s
  have hp := P_pos hs
  have h₁ := (hi.const_mul 12).mul (hi.const_sub 1)
  have h₂ := (((hi.const_sub 1).pow 2).const_mul 6).const_sub 1
  convert! h₁.div h₂ hp.ne' using 1
  unfold R' P
  unfold P at hp
  norm_num [Pi.mul_apply, Pi.pow_apply]
  field_simp [hp.ne']; ring

theorem R_test (ha : 3/5 ≤ a) : Test a 1 R R' := by
  have hd : ∀ s ∈ Icc a 1, 0 < P s := fun _ hs => P_pos ⟨ha.trans hs.1,hs.2⟩
  refine ⟨fun _ hs => (R_deriv ⟨ha.trans hs.1,hs.2⟩).continuousAt.continuousWithinAt,
    ?_, fun _ hs => R_deriv ⟨ha.trans hs.1.le,hs.2.le⟩⟩
  have hc : Continuous P := by unfold P; fun_prop
  unfold R'
  exact (show Continuous (fun s : ℝ => 12*(1-2*s-6*(1-s)^2)) by fun_prop).continuousOn.div
    (hc.continuousOn.pow 2) (fun x hx => pow_ne_zero _ (hd x hx).ne')

theorem right_bound (hs : s ∈ Icc (3/5) 1) :
    0 ≤ ((0:ℕ):ℝ)^2 - 75/8*s^2 - R s ^ 2 - s * R' s := by
  have hp := P_pos hs
  have h := sub_nonneg.mpr hs.2
  have hu : 20*(1-s) ≤ 12-75/8*P s := by
    unfold P
    linarith only [sq_nonneg ((1-s)-8/45)]
  have hv : 12*(1-s) ≤ s*(12-75/8*P s) := by
    linarith only [mul_le_mul hs.1 hu (by positivity) (by linarith [hs.1])]
  have he : ((0:ℕ):ℝ)^2 - 75/8*s^2 - R s ^ 2 - s * R' s =
      s*(s*(12-75/8*P s)-12*(1-s))/P s := by
    unfold R R'
    push_cast
    field_simp [hp.ne']
    unfold P
    ring
  rw [he]
  exact div_nonneg (mul_nonneg (by linarith [hs.1]) (sub_nonneg.mpr hv)) hp.le

theorem right_barrier (ha : 3/5 ≤ a) (hb : a ≤ 1)
    (hf : Test a 1 f g) (hz : f a = 0) : 0 ≤ Radial.residual a 1 0 (75/8) f g := by
  have h := lower_flux (by linarith : 0 < a) hb hf (R_test ha)
    (fun _ h => right_bound ⟨ha.trans h.1,h.2⟩)
  have hr : R 1 = 0 := by norm_num [R]
  simpa only [hr, hz, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
    zero_mul, sub_zero] using h

theorem excited (ha : a ∈ Ioo 0 1) (p : Polar a) {j : ℕ} (hj : 1 ≤ j) :
    75/8 ≤ p.row 0 j := by
  apply (p.minmax 0 j).1
  rcases le_total a (3/5) with hb|hb
  · refine ⟨fun _ => LinearMap.proj (3/5:ℝ), ?_⟩
    intro f g hf hz
    have h₀ : f (3/5) = 0 := hz ⟨0,hj⟩
    have h₁ : (3/5:ℝ) ≤ 1 := by norm_num
    have h₂ : (0:ℝ) < 3/5 := by norm_num
    have hl := hf.restrict le_rfl h₁
    have hr := hf.restrict hb le_rfl
    unfold Radial.residual
    rw [← intervalIntegral.integral_add_adjacent_intervals
      ((hl.defect ha.1 0 (75/8)).intervalIntegrable_of_Icc hb)
      ((hr.defect h₂ 0 (75/8)).intervalIntegrable_of_Icc h₁)]
    exact add_nonneg (left_barrier ha.1 hb hl h₀) (right_barrier le_rfl h₁ hr h₀)
  · refine ⟨fun _ => LinearMap.proj a, ?_⟩
    intro f g hf hz
    exact right_barrier hb ha.2.le hf (hz ⟨0,hj⟩)

theorem small_label (ha : a ∈ Ioo 0 1) (p : Polar a) {m j : ℕ}
    (h : p.row m j < ground a 2) : m ≤ 1 ∧ j = 0 := by
  constructor
  · by_contra! hm
    have hle : ground a 2 ≤ p.row m j := by
      rw [← p.bottom ha]
      exact (p.row_angular_mono ha 0 hm).trans (p.row_radial_mono m (Nat.zero_le _))
    exact h.not_ge hle
  · by_contra hj
    have hl : 75/8 ≤ p.row m j :=
      (excited ha p (j:=j) (by omega)).trans (p.row_angular_mono ha j (Nat.zero_le _))
    have hu := trial_upper ha (show 1 ≤ 2 by decide)
    exact (hl.trans_lt (h.trans hu)).not_ge (by norm_num [q])

theorem third (ha : a ∈ Ioo 0 1) (p : Polar a) : p.spec 3 = ground a 2 := by
  refine le_antisymm (((p.ordered ha).mono (show 3 ≤ 2*2 by decide)).trans
    (p.ground_rank ha 2)) ?_
  by_contra! hh
  have hlabel : ∀ i ∈ Finset.range 4, (p.label i).1.natAbs ≤ 1 ∧ (p.label i).2 = 0 := by
    intro i hi
    have hn := Finset.mem_range.mp hi
    exact small_label ha p (((p.ordered ha).mono (show i ≤ 3 by omega)).trans_lt hh)
  let idx := fun i : ℕ => (p.label i).1
  have maps : Set.MapsTo idx (↑(Finset.range 4) : Set ℕ) (↑(Finset.Icc (-1:ℤ) 1) : Set ℤ) := by
    intro i hi
    have h := (hlabel i hi).1
    exact Finset.mem_Icc.mpr (by unfold idx; omega)
  have hinj : Set.InjOn idx (↑(Finset.range 4) : Set ℕ) := by
    intro x hx y hy he
    exact p.label.injective (Prod.ext he ((hlabel x hx).2.trans (hlabel y hy).2.symm))
  have hc := Finset.card_le_card_of_injOn idx maps hinj
  rw [Finset.card_range,Int.card_Icc] at hc
  omega

theorem fourth (ha : a ∈ Ioo 0 1) (p : Polar a) : p.spec 4 = ground a 2 :=
  le_antisymm (p.ground_rank ha 2) ((third ha p).symm.le.trans ((p.ordered ha).mono (by decide)))

theorem first_lt_third (ha : a ∈ Ioo 0 1) (p : Polar a) : p.spec 1 < p.spec 3 := by
  rw [third ha p,p.first ha]
  exact (trial_upper ha (show 1 ≤ 1 by decide)).trans_le
    ((show q 1 ≤ ((2:ℕ):ℝ)^2 by norm_num [q]).trans (square_le_ground ha 2))

theorem count_third (ha : a ∈ Ioo 0 1) (p : Polar a) :
    count p.spec (p.spec 3) = 3 := by
  have h₂ : 2 < count p.spec (p.spec 3) := (lt_count_iff (p.ordered ha)).mpr
    ((polar_first_pair ha p).1.symm.trans_lt (first_lt_third ha p))
  have h₃ : ¬3 < count p.spec (p.spec 3) := fun h =>
    (lt_irrefl _) ((lt_count_iff (p.ordered ha)).mp h)
  omega

end PlanarAnnulus.SecondDisk

end
end

-- BeyondFirst.lean
section




/-!
# A sharp additive bound past the first positive level
The strict counting convention assigns count 3 to the second positive level.
The surplus there controls the sharp infimum globally for energies above the
first level. The quantitative bound keeps all counts above 3 uniformly away.
-/
noncomputable section
open Set Filter Topology
namespace PlanarAnnulus.SecondDisk
open Radial Excited LowSeparation

variable {a E Λ : ℝ} {k : ℕ} {s : ℝ → Sequence}

def floorValue : ℝ := 3-beta^2/4

theorem floor_bounds : 0.667909 < floorValue ∧ floorValue < 0.66790925 := by
  unfold floorValue
  constructor <;> linarith [beta_bounds.1,beta_bounds.2]

theorem floor_small : floorValue < 7/10 := by linarith [floor_bounds.2]

theorem radial_small (ha : a ∈ Ioo 0 1) (p : Polar a) (hs : a ≤ 1/6) :
    D a * p.row 0 1 < 86/5 := by
  have ha0 := ha.1
  have hb := sub_pos.mpr ha.2
  have hd := ratio_mem ha
  have hlo : 5/7 ≤ ratio a :=
    (le_div_iff₀ (by linarith : 0 < 1+a)).mpr (by linarith)
  have hd2 : (ratio a)^2 ≤ 1 := by nlinarith [hd.1,hd.2]
  have hp : 0 < 85 - 28*(ratio a)^2 := by linarith
  have he : 0 ≤ 85 - 28*((ratio a)^2+ratio a*(5/7)+(5/7)^2) := by linarith [hd.2]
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
      rw [div_lt_iff₀ hd.1,Q,div_lt_iff₀ hp]
      linarith only [hm]

theorem fifth (ha : a ∈ Ioo 0 1) (p : Polar a) : D a * p.spec 5 < 86/5 := by
  rcases le_total a (1/6) with hs|hs
  · have hg : D a * ground a 2 < 86/5 :=
      (mul_le_mul_of_nonneg_left (disk2_upper ha) (D_pos ha).le).trans_lt
        ((mul_le_of_le_one_left (sq_nonneg beta) (D_le_one a)).trans_lt
          (by linarith [beta_bounds.2]))
    let b := fun i : ℕ => if i=0 then 2 else 0
    have hh : ∀ i < 2, p.row (b i) i < 86/5 / D a := by
      intro i hi
      rw [lt_div_iff₀ (D_pos ha),mul_comm]
      interval_cases i
      · change D a * p.row 2 0 < 86/5
        rw [p.bottom ha]
        exact hg
      · exact radial_small ha p hs
    have hc : 6 ≤ count p.spec (86/5 / D a) := by
      simpa [Finset.sum_range_succ,b] using p.count_rows ha hh
    have hb : p.spec 5 < 86/5 / D a := (lt_count_iff (p.ordered ha)).mp (by omega)
    rw [lt_div_iff₀ (D_pos ha),mul_comm] at hb
    exact hb
  · have hd : D a ≤ 35/36 := by unfold D; nlinarith
    exact (mul_le_mul_of_nonneg_left (through_six ha p (k:=5) (by decide))
      (D_pos ha).le).trans_lt ((mul_le_mul_of_nonneg_right hd (by norm_num)).trans_lt (by norm_num))

theorem all_other (ha : a ∈ Ioo 0 1) (p : Polar a)
    (ht : TailCount a p.spec) (hf : FiniteCount a p.spec) (hk : 4 ≤ k) :
    D a * p.spec k < 4*((k:ℝ) - 7/10) := by
  by_cases hk9 : 9 ≤ k
  · have h₂ : 2 ≤ k := by omega
    by_cases hk41 : 41 ≤ k
    · have hk' : (41:ℝ) ≤ k := by exact_mod_cast hk41
      have hs := Real.sq_sqrt (show (0:ℝ) ≤ k by positivity)
      have hs' : 32/5 < Real.sqrt k := by nlinarith [Real.sqrt_nonneg (k:ℝ)]
      have he := all_higher ha (p.ordered ha) ht hf h₂
      unfold target at he
      linarith
    have hc := subcritical ha (p.ordered ha) ht hf h₂ (by omega)
    have hx : C k = 4*((k:ℝ)-1) := by
      unfold C
      rw [ite_eq_right (by omega), ite_eq_left (by omega)]
    rw [hx] at hc
    linarith
  have hh : k ≤ 8 := by omega
  interval_cases k
  · rw [fourth ha p]
    exact (mul_le_mul_of_nonneg_left (disk2_upper ha) (D_pos ha).le).trans_lt
      ((mul_le_of_le_one_left (sq_nonneg beta) (D_le_one a)).trans_lt
        (by norm_num; linarith [beta_bounds.2]))
  · exact (fifth ha p).trans_le (by norm_num)
  · exact (mul_le_mul_of_nonneg_left (through_six ha p (k:=6) (by decide)) (D_pos ha).le).trans_lt
      ((mul_le_of_le_one_left (by norm_num) (D_le_one a)).trans_lt (by norm_num))
  · exact (seven ha p).trans_le (by norm_num)
  · have hb := spec_bound ha p (k:=8) (m:=4) (by decide) (by decide) (by decide)
    exact (mul_le_mul_of_nonneg_left hb (D_pos ha).le).trans_lt
      ((mul_le_of_le_one_left (by norm_num [q]) (D_le_one a)).trans_lt (by norm_num [q]))

theorem post_count (ha : a ∈ Ioo 0 1) (p : Polar a) (he : p.spec 1 < E) :
    3 ≤ count p.spec E :=
  (lt_count_iff (p.ordered ha) (k:=2)).mpr ((polar_first_pair ha p).1.symm.trans_lt he)

theorem at_three (ha : a ∈ Ioo 0 1) (p : Polar a) (hn : count p.spec E = 3) :
    E ≤ beta^2 ∧ surplus a p.spec E = 3 - D a * E / 4 := by
  have hc := count_le_level (p.ordered ha) E
  rw [hn,third ha p] at hc
  exact ⟨hc.trans (disk2_upper ha),by simp [surplus,hn]⟩

theorem past_three (ha : a ∈ Ioo 0 1) (p : Polar a)
    (ht : TailCount a p.spec) (hf : FiniteCount a p.spec)
    (h : 4 ≤ count p.spec E) : 7/10 < surplus a p.spec E := by
  have hm := mul_le_mul_of_nonneg_left (count_le_level (p.ordered ha) E) (D_pos ha).le
  unfold surplus
  linarith only [hm,all_other ha p ht hf h]

theorem quantitative (ha : a ∈ Ioo 0 1) (p : Polar a)
    (hn : count p.spec E = 3) :
    floorValue + a^2*beta^2/4 + D a*(beta^2-E)/4 = surplus a p.spec E := by
  rw [(at_three ha p hn).2]
  unfold floorValue D
  ring

theorem strict (h : FamilyInputs s Λ) (hp : PolarFamily s) (ha : a ∈ Ioo 0 1)
    (he : s a 1 < E) : floorValue < surplus a (s a) E := by
  obtain ⟨p,heq⟩ := hp a ha
  have ht := h.tail a ha
  have hf := h.finite a ha
  rw [← heq] at ht hf he ⊢
  rcases (post_count ha p he).eq_or_lt with hn|hn
  · rw [← quantitative ha p hn.symm]
    have hh := mul_nonneg (D_pos ha).le (sub_nonneg.mpr (at_three ha p hn.symm).1)
    have ha0 := ha.1
    have hb := beta_pos
    linarith only [hh,show 0 < a^2*beta^2 by positivity]
  · exact floor_small.trans (past_three ha p ht hf hn)

theorem value_third (ha : a ∈ Ioo 0 1) (p : Polar a) :
    surplus a p.spec (p.spec 3) = 3-D a * ground a 2 / 4 := by
  rw [(at_three ha p (count_third ha p)).2,third ha p]

theorem third_limit (hp : PolarFamily s) :
    Tendsto (fun a => surplus a (s a) (s a 3)) (𝓝[>] (0:ℝ)) (𝓝 floorValue) := by
  have hc : Continuous D := by unfold D; fun_prop
  have hd : Tendsto D (𝓝[>] (0:ℝ)) (𝓝 1) := by
    simpa [D] using (hc.continuousWithinAt (x:=(0:ℝ)) (s:=Ioi 0)).tendsto
  have ht := (tendsto_const_nhds (x:=(3:ℝ))).sub ((hd.mul disk2_limit).div_const 4)
  rw [one_mul] at ht
  apply ht.congr'
  filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ) < 1 by norm_num)] with a ha
  obtain ⟨p,heq⟩ := hp a ha
  rw [← heq,value_third ha p]

theorem sharp (h : FamilyInputs s Λ) (hp : PolarFamily s) :
    IsGLB {x | ∃ a ∈ Ioo (0:ℝ) 1, ∃ E : ℝ, s a 1 < E ∧ x = surplus a (s a) E} floorValue := by
  constructor
  · rintro _ ⟨a,ha,E,he,rfl⟩
    exact (strict h hp ha he).le
  · intro x hx
    refine ge_of_tendsto (third_limit hp) ?_
    filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ) < 1 by norm_num)] with a ha
    obtain ⟨p,heq⟩ := hp a ha
    exact hx ⟨a,ha,s a 3,by rw [← heq]; exact first_lt_third ha p,rfl⟩



theorem approaching (h : FamilyInputs s Λ) (hp : PolarFamily s)
    {r E : ℕ → ℝ} (hr : ∀ n, r n ∈ Ioo 0 1) (hE : ∀ n, s (r n) 1 < E n) :
    Tendsto (fun n => surplus (r n) (s (r n)) (E n)) atTop (𝓝 floorValue) ↔
    (∀ᶠ n in atTop, count (s (r n)) (E n) = 3) ∧ Tendsto E atTop (𝓝 (beta^2)) ∧
      Tendsto r atTop (𝓝 0) := by
  have hpos : 0 < beta^2 := pow_pos beta_pos _
  have h₀ (n : ℕ) : 0 < E n := (zero_lt_one.trans_le (h.low _ (hr n)).first).trans (hE n)
  have hinfo (n : ℕ) (hc : count (s (r n)) (E n) = 3) :
      E n ≤ beta^2 ∧ surplus (r n) (s (r n)) (E n) = 3-D (r n)*E n/4 := by
    obtain ⟨p,heq⟩ := hp _ (hr n)
    rw [← heq] at hc ⊢
    exact at_three (hr n) p hc
  constructor
  · intro hl
    have he : ∀ᶠ n in atTop, count (s (r n)) (E n) = 3 := by
      filter_upwards [hl.eventually (gt_mem_nhds floor_small)] with n hn
      obtain ⟨p,heq⟩ := hp _ (hr n)
      have ht := h.tail _ (hr n)
      have hf := h.finite _ (hr n)
      have hE' := hE n
      rw [← heq] at ht hf hE' hn ⊢
      rcases (post_count (hr n) p hE').eq_or_lt with h₃|h₃
      · exact h₃.symm
      · exact (hn.not_ge (past_three (hr n) p ht hf h₃).le).elim
    have ht : Tendsto (fun n => D (r n)*E n) atTop (𝓝 (beta^2)) := by
      have hl' := ((tendsto_const_nhds (x:=(3:ℝ))).sub hl).mul_const 4
      rw [show (3-floorValue)*4 = beta^2 by unfold floorValue; ring] at hl'
      apply hl'.congr'
      filter_upwards [he] with n hn
      rw [(hinfo n hn).2]
      ring
    have hlim : Tendsto E atTop (𝓝 (beta^2)) := by
      apply tendsto_of_tendsto_of_tendsto_of_le_of_le' ht tendsto_const_nhds
      · exact Eventually.of_forall fun n => mul_le_of_le_one_left (h₀ n).le (D_le_one _)
      · filter_upwards [he] with n hn
        exact (hinfo n hn).1
    refine ⟨he,hlim,?_⟩
    have hs : Tendsto (fun n => r n ^ 2) atTop (𝓝 0) := by
      have hx := (tendsto_const_nhds (x:=(1:ℝ))).sub (ht.div hlim hpos.ne')
      rw [div_self hpos.ne', sub_self] at hx
      apply hx.congr'
      filter_upwards with n
      change 1 - D (r n) * E n / E n = r n ^ 2
      rw [mul_div_cancel_right₀ _ (h₀ n).ne']
      unfold D
      ring
    have hu := hs.sqrt
    rw [Real.sqrt_zero] at hu
    exact hu.congr' (Eventually.of_forall fun n => Real.sqrt_sq (hr n).1.le)
  · rintro ⟨he,hlim,h0⟩
    have hd : Tendsto (fun n => D (r n)) atTop (𝓝 1) := by
      simpa only [D, sq, zero_mul, sub_zero] using
        (tendsto_const_nhds (x:=(1:ℝ))).sub (h0.mul h0)
    have hx := (tendsto_const_nhds (x:=(3:ℝ))).sub ((hd.mul hlim).div_const 4)
    rw [one_mul] at hx
    apply hx.congr'
    filter_upwards [he] with n hn
    exact (hinfo n hn).2.symm

theorem rate_bounds (ha : a ∈ Ioo 0 1) (p : Polar a) :
    beta^2/4 ≤ (surplus a p.spec (p.spec 3) - floorValue)/a^2 ∧
      (surplus a p.spec (p.spec 3) - floorValue)/a^2 ≤ beta^2/4 + 62*a^2 := by
  rw [value_third ha p]
  have hh := mul_le_mul_of_nonneg_left (disk2_upper ha) (D_pos ha).le
  have hl := mul_le_mul_of_nonneg_left (disk2_lower ha) (D_pos ha).le
  have hpp := mul_le_of_le_one_left (show 0 ≤ 248*a^4 by positivity) (D_le_one a)
  have ha0 := pow_pos ha.1 2
  unfold D at hh hl hpp ⊢
  unfold floorValue
  rw [le_div_iff₀ ha0,div_le_iff₀ ha0]
  constructor <;> linarith only [hh,hl,hpp]

theorem quadratic (hp : PolarFamily s) :
    Tendsto (fun a => (surplus a (s a) (s a 3)-floorValue)/a^2)
      (𝓝[>] (0:ℝ)) (𝓝 (beta^2/4)) := by
  have hc : ContinuousAt (fun a : ℝ => beta^2/4 + 62*a^2) 0 := by fun_prop
  have hu : Tendsto (fun a => beta^2/4 + 62*a^2) (𝓝[>] (0:ℝ)) (𝓝 (beta^2/4)) := by
    simpa using (hc.continuousWithinAt (s:=Ioi (0:ℝ))).tendsto
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu
  · filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ) < 1 by norm_num)] with a ha
    obtain ⟨p,heq⟩ := hp a ha
    rw [← heq]
    exact (rate_bounds ha p).1
  · filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ) < 1 by norm_num)] with a ha
    obtain ⟨p,heq⟩ := hp a ha
    rw [← heq]
    exact (rate_bounds ha p).2


theorem small_value (ha : a ∈ Ioo 0 1) (p : Polar a) (hr : a ≤ 1/10) :
    surplus a p.spec (p.spec 3) < 7/10 := by
  have h₀ := pow_pos ha.1 2
  have h₁ : a^2 ≤ 1/100 := by nlinarith [ha.1]
  have h₂ := (div_le_iff₀ h₀).mp (rate_bounds ha p).2
  have h₃ : beta^2/4 + 62*a^2 ≤ 3 := by linarith [beta_bounds.2]
  linarith only [h₂,mul_le_mul h₃ h₁ h₀.le (by norm_num),floor_bounds.2]

theorem small_unique (h : FamilyInputs s Λ) (hp : PolarFamily s)
    (ha : a ∈ Ioo 0 1) (hr : a ≤ 1/10) (he : s a 1 < E) (hne : E ≠ s a 3) :
    surplus a (s a) (s a 3) < surplus a (s a) E := by
  obtain ⟨p,heq⟩ := hp a ha
  have ht := h.tail a ha
  have hf := h.finite a ha
  rw [← heq] at ht hf he hne ⊢
  rcases (post_count ha p he).eq_or_lt with hn|hn
  · have hh := count_le_level (p.ordered ha) E
    rw [← hn] at hh
    rw [(at_three ha p hn.symm).2,(at_three ha p (count_third ha p)).2]
    linarith only [mul_lt_mul_of_pos_left (lt_of_le_of_ne hh hne) (D_pos ha)]
  · exact (small_value ha p hr).trans (past_three ha p ht hf hn)

end PlanarAnnulus.SecondDisk

end
end

-- AfterAnnulus.lean
section



/-!
# Sharp post-first spectral surplus on circular annuli
Count eigenvalues strictly below E, including multiplicity and starting at
index zero. The variable a is the ratio of inner to outer radius.
-/
noncomputable section
namespace PlanarAnnulus.Annulus
open Set Filter Topology
open SecondDisk

theorem second_root :
    IsLeast {x : ℝ | 0 < x ∧ deriv (fun t : ℝ => (Complex.besselJ 2 (t:ℂ)).re) x = 0} beta :=
  SecondDisk.classical_root

theorem second_pair {a : ℝ} (ha : a ∈ Ioo 0 1) :
    ν a 1 = ν a 2 ∧ ν a 1 < ν a 3 ∧ ν a 3 = ν a 4 ∧
    beta^2-248*a^4 ≤ ν a 3 ∧ ν a 3 ≤ beta^2 := by
  obtain ⟨p,heq⟩ := Fourier.sobolev_family radial_estimate a ha
  unfold ν
  rw [← heq]
  refine ⟨(polar_first_pair ha p).1,first_lt_third ha p,(third ha p).trans (fourth ha p).symm,?_⟩
  rw [third ha p]
  exact ⟨disk2_lower ha,disk2_upper ha⟩

theorem after_first {a E : ℝ} (ha : a ∈ Ioo 0 1) (he : ν a 1 < E) :
    3-beta^2/4 < difference a E := by
  rw [difference_eq ha]
  exact SecondDisk.strict inputs (Fourier.sobolev_family radial_estimate) ha he

theorem sharp_after_first :
    IsGLB {x | ∃ a ∈ Ioo (0:ℝ) 1, ∃ E : ℝ, ν a 1 < E ∧ x = difference a E}
      (3-beta^2/4) := by
  have he : {x | ∃ a ∈ Ioo (0:ℝ) 1, ∃ E : ℝ, ν a 1 < E ∧ x = difference a E} =
      {x | ∃ a ∈ Ioo (0:ℝ) 1, ∃ E : ℝ, ν a 1 < E ∧ x = surplus a (ν a) E} := by
    ext x
    exact ⟨fun ⟨a,ha,E,hE,hx⟩ => ⟨a,ha,E,hE,hx.trans (difference_eq ha E)⟩,
      fun ⟨a,ha,E,hE,hx⟩ => ⟨a,ha,E,hE,hx.trans (difference_eq ha E).symm⟩⟩
  rw [he]
  exact SecondDisk.sharp inputs (Fourier.sobolev_family radial_estimate)

theorem after_first_iff {r E : ℕ → ℝ}
    (hr : ∀ n, r n ∈ Ioo 0 1) (hE : ∀ n, ν (r n) 1 < E n) :
    Tendsto (fun n => difference (r n) (E n)) atTop (𝓝 (3-beta^2/4)) ↔
      (∀ᶠ n in atTop, {k | ν (r n) k < E n}.ncard = 3) ∧
        Tendsto E atTop (𝓝 (beta^2)) ∧ Tendsto r atTop (𝓝 0) := by
  have he : (fun n => difference (r n) (E n)) =
      (fun n => surplus (r n) (ν (r n)) (E n)) := funext fun n => difference_eq (hr n) _
  have hcount (n : ℕ) : {k | ν (r n) k < E n}.ncard = count (ν (r n)) (E n) :=
    (count_eq_card (inputs.ordered _ (hr n)) _).symm
  rw [he]
  simp_rw [hcount]
  exact SecondDisk.approaching inputs (Fourier.sobolev_family radial_estimate) hr hE

theorem second_quadratic :
    Tendsto (fun a => (difference a (ν a 3) - (3-beta^2/4))/a^2)
      (𝓝[>] (0:ℝ)) (𝓝 (beta^2/4)) := by
  apply (SecondDisk.quadratic (Fourier.sobolev_family radial_estimate)).congr'
  filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ) < 1 by norm_num)] with a ha
  change (surplus a (ν a) (ν a 3) - (3-beta^2/4))/a^2 =
    (difference a (ν a 3) - (3-beta^2/4))/a^2
  rw [difference_eq ha]

theorem second_unique {a E : ℝ} (ha : a ∈ Ioo 0 1) (hr : a ≤ 1/10)
    (he : ν a 1 < E) (hne : E ≠ ν a 3) : difference a (ν a 3) < difference a E := by
  rw [difference_eq ha, difference_eq ha]
  exact SecondDisk.small_unique inputs (Fourier.sobolev_family radial_estimate) ha hr he hne

end PlanarAnnulus.Annulus

end
end

-- Check every theorem in this unit.
#print axioms PlanarAnnulus.SecondDisk.anti
#print axioms PlanarAnnulus.SecondDisk.T2positive
#print axioms PlanarAnnulus.SecondDisk.T3lower
#print axioms PlanarAnnulus.SecondDisk.T4upper
#print axioms PlanarAnnulus.SecondDisk.V_deriv
#print axioms PlanarAnnulus.SecondDisk.V_cont
#print axioms PlanarAnnulus.SecondDisk.V_strict
#print axioms PlanarAnnulus.SecondDisk.Vlo
#print axioms PlanarAnnulus.SecondDisk.Vhi
#print axioms PlanarAnnulus.SecondDisk.Vroot
#print axioms PlanarAnnulus.SecondDisk.root_mem
#print axioms PlanarAnnulus.SecondDisk.root_zero
#print axioms PlanarAnnulus.SecondDisk.root_pos
#print axioms PlanarAnnulus.SecondDisk.root_le
#print axioms PlanarAnnulus.SecondDisk.beta_pos
#print axioms PlanarAnnulus.SecondDisk.beta_sq
#print axioms PlanarAnnulus.SecondDisk.beta_bounds
#print axioms PlanarAnnulus.SecondDisk.D2
#print axioms PlanarAnnulus.SecondDisk.beta_zero
#print axioms PlanarAnnulus.SecondDisk.before
#print axioms PlanarAnnulus.SecondDisk.D2nonneg
#print axioms PlanarAnnulus.SecondDisk.scaled
#print axioms PlanarAnnulus.SecondDisk.J2pos
#print axioms PlanarAnnulus.SecondDisk.J3pos
#print axioms PlanarAnnulus.SecondDisk.first_critical
#print axioms PlanarAnnulus.SecondDisk.J2complex
#print axioms PlanarAnnulus.SecondDisk.classical_root
#print axioms PlanarAnnulus.SecondDisk.scale2
#print axioms PlanarAnnulus.SecondDisk.F2_pos
#print axioms PlanarAnnulus.SecondDisk.F2_deriv
#print axioms PlanarAnnulus.SecondDisk.G2_deriv
#print axioms PlanarAnnulus.SecondDisk.F2_test
#print axioms PlanarAnnulus.SecondDisk.Y2_range
#print axioms PlanarAnnulus.SecondDisk.Y2_one
#print axioms PlanarAnnulus.SecondDisk.Y2_deriv
#print axioms PlanarAnnulus.SecondDisk.Y2_test
#print axioms PlanarAnnulus.SecondDisk.riccati2
#print axioms PlanarAnnulus.SecondDisk.disk2_upper
#print axioms PlanarAnnulus.SecondDisk.H_pos
#print axioms PlanarAnnulus.SecondDisk.H_mono
#print axioms PlanarAnnulus.SecondDisk.H_deriv
#print axioms PlanarAnnulus.SecondDisk.cut_mem
#print axioms PlanarAnnulus.SecondDisk.cut_deriv
#print axioms PlanarAnnulus.SecondDisk.cut_test
#print axioms PlanarAnnulus.SecondDisk.cut_ratio
#print axioms PlanarAnnulus.SecondDisk.core_lower
#print axioms PlanarAnnulus.SecondDisk.control_loss
#print axioms PlanarAnnulus.SecondDisk.core_bound
#print axioms PlanarAnnulus.SecondDisk.adjusted2_test
#print axioms PlanarAnnulus.SecondDisk.flux_equation
#print axioms PlanarAnnulus.SecondDisk.disk2_lower
#print axioms PlanarAnnulus.SecondDisk.disk2_limit
#print axioms PlanarAnnulus.SecondDisk.left_barrier
#print axioms PlanarAnnulus.SecondDisk.P_pos
#print axioms PlanarAnnulus.SecondDisk.R_deriv
#print axioms PlanarAnnulus.SecondDisk.R_test
#print axioms PlanarAnnulus.SecondDisk.right_bound
#print axioms PlanarAnnulus.SecondDisk.right_barrier
#print axioms PlanarAnnulus.SecondDisk.excited
#print axioms PlanarAnnulus.SecondDisk.small_label
#print axioms PlanarAnnulus.SecondDisk.third
#print axioms PlanarAnnulus.SecondDisk.fourth
#print axioms PlanarAnnulus.SecondDisk.first_lt_third
#print axioms PlanarAnnulus.SecondDisk.count_third
#print axioms PlanarAnnulus.SecondDisk.floor_bounds
#print axioms PlanarAnnulus.SecondDisk.floor_small
#print axioms PlanarAnnulus.SecondDisk.radial_small
#print axioms PlanarAnnulus.SecondDisk.fifth
#print axioms PlanarAnnulus.SecondDisk.all_other
#print axioms PlanarAnnulus.SecondDisk.post_count
#print axioms PlanarAnnulus.SecondDisk.at_three
#print axioms PlanarAnnulus.SecondDisk.past_three
#print axioms PlanarAnnulus.SecondDisk.quantitative
#print axioms PlanarAnnulus.SecondDisk.strict
#print axioms PlanarAnnulus.SecondDisk.value_third
#print axioms PlanarAnnulus.SecondDisk.third_limit
#print axioms PlanarAnnulus.SecondDisk.sharp
#print axioms PlanarAnnulus.SecondDisk.approaching
#print axioms PlanarAnnulus.SecondDisk.rate_bounds
#print axioms PlanarAnnulus.SecondDisk.quadratic
#print axioms PlanarAnnulus.SecondDisk.small_value
#print axioms PlanarAnnulus.SecondDisk.small_unique
#print axioms PlanarAnnulus.Annulus.second_root
#print axioms PlanarAnnulus.Annulus.second_pair
#print axioms PlanarAnnulus.Annulus.after_first
#print axioms PlanarAnnulus.Annulus.sharp_after_first
#print axioms PlanarAnnulus.Annulus.after_first_iff
#print axioms PlanarAnnulus.Annulus.second_quadratic
#print axioms PlanarAnnulus.Annulus.second_unique
