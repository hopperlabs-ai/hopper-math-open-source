import Mathlib
import RadiusRegimes

set_option maxHeartbeats 1800000

-- CartesianIntegral.lean
section


/-!
# Cartesian annuli and the periodic polar rectangle
The angular shift places the seam on the negative real ray. The area
calculation uses the full polar change of variables with a radial indicator.
Consequently neither the ray nor a boundary circle needs a pointwise inverse
in the integral argument.
-/

noncomputable section
open Set Real MeasureTheory
namespace PlanarAnnulus.Cartesian

def point (p : ℝ × ℝ) : ℝ × ℝ :=
  (p.1 * Real.cos (p.2 - Real.pi), p.1 * Real.sin (p.2 - Real.pi))

def band (a : ℝ) : Set (ℝ × ℝ) :=
  {x | Real.sqrt (x.1^2 + x.2^2) ∈ Set.Icc a 1}

def interiorBand (a : ℝ) : Set (ℝ × ℝ) :=
  {x | Real.sqrt (x.1^2 + x.2^2) ∈ Set.Ioo a 1}

theorem polar_radius (r θ : ℝ) (hr : 0 ≤ r) :
    √((polarCoord.symm (r,θ)).1^2 + (polarCoord.symm (r,θ)).2^2) = r := by
  change √((r * cos θ)^2 + (r * sin θ)^2) = r
  rw [mul_pow, mul_pow, ← mul_add, Real.cos_sq_add_sin_sq, mul_one, Real.sqrt_sq hr]

theorem image_band {a : ℝ} (ha : a ∈ Set.Ioo (0:ℝ) 1) :
    point '' (Set.Icc a 1 ×ˢ Set.Icc 0 (2*Real.pi)) = band a := by
  apply Subset.antisymm
  · rintro _ ⟨⟨r,t⟩,⟨hr,_⟩,rfl⟩
    change √((polarCoord.symm (r,t-π)).1^2 + (polarCoord.symm (r,t-π)).2^2) ∈ Icc a 1
    rw [polar_radius r (t-π) (ha.1.le.trans hr.1)]
    exact hr
  · rintro ⟨x,y⟩ h
    let z : ℂ := x + y * Complex.I
    have hz : √(x^2 + y^2) = ‖z‖ := (Complex.norm_add_mul_I x y).symm
    change √(x^2 + y^2) ∈ Icc a 1 at h
    rw [hz] at h
    refine ⟨(‖z‖, z.arg + π), ⟨h, ?_⟩, ?_⟩
    · change z.arg + π ∈ Icc 0 (2*π)
      constructor
      · linarith [Complex.neg_pi_lt_arg z]
      · linarith [Complex.arg_le_pi z]
    · change (‖z‖ * cos (z.arg + π - π), ‖z‖ * sin (z.arg + π - π)) = (x,y)
      rw [add_sub_cancel_right, Complex.norm_mul_cos_arg, Complex.norm_mul_sin_arg]
      simp [z]

theorem area_formula {a : ℝ} (ha : a ∈ Set.Ioo (0:ℝ) 1)
    (g : ℝ × ℝ → ℝ) (hg : ContinuousOn g (band a)) :
    (∫ z in interiorBand a, g z) =
      ∫ s in a..1, ∫ t in (0:ℝ)..(2*Real.pi), s * g (point (s,t)) := by
  let S := Ioo a 1 ×ˢ Ioo (-π) π
  let K := Icc a 1 ×ˢ Icc (-π) π
  let F := fun p : ℝ × ℝ => p.1 * g (polarCoord.symm p)
  have hm : MeasurableSet (interiorBand a) := by
    exact measurableSet_Ioo.preimage
      (f := fun z : ℝ × ℝ => √(z.1^2 + z.2^2)) (by fun_prop)
  have hs : MeasurableSet S := measurableSet_Ioo.prod measurableSet_Ioo
  have hsub : S ⊆ polarCoord.target := by
    rintro ⟨s,t⟩ ⟨hs',ht⟩
    exact ⟨ha.1.trans hs'.1,ht⟩
  have hmap : MapsTo polarCoord.symm K (band a) := by
    rintro ⟨s,t⟩ ⟨hs',_⟩
    change √((polarCoord.symm (s,t)).1^2 + (polarCoord.symm (s,t)).2^2) ∈ Icc a 1
    rw [polar_radius s t (ha.1.le.trans hs'.1)]
    exact hs'
  have hF : ContinuousOn F K :=
    continuous_fst.continuousOn.mul (hg.comp' continuous_polarCoord_symm.continuousOn hmap)
  have hI : IntegrableOn F S ((volume : Measure ℝ).prod volume) := by
    apply (hF.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
    exact Set.prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self
  calc
    (∫ z in interiorBand a, g z) = ∫ p in polarCoord.target, S.indicator F p := by
      rw [← integral_indicator hm, ← integral_comp_polarCoord_symm]
      apply setIntegral_congr_fun polarCoord.open_target.measurableSet
      rintro ⟨s,t⟩ ⟨hs',ht⟩
      have he : polarCoord.symm (s,t) ∈ interiorBand a ↔ s ∈ Ioo a 1 := by
        change √((polarCoord.symm (s,t)).1^2 + (polarCoord.symm (s,t)).2^2) ∈ Ioo a 1 ↔ _
        rw [polar_radius s t (le_of_lt hs')]
      have he' : (s,t) ∈ S ↔ s ∈ Ioo a 1 := ⟨fun h => h.1, fun h => ⟨h,ht⟩⟩
      change s • (interiorBand a).indicator g (polarCoord.symm (s,t)) = S.indicator F (s,t)
      by_cases h : s ∈ Ioo a 1
      · rw [Set.indicator_of_mem (he.mpr h)]
        exact (Set.indicator_of_mem (he'.mpr h) F).symm
      · rw [Set.indicator_of_notMem (mt he.mp h), Set.indicator_of_notMem (mt he'.mp h),
          smul_zero]
    _ = ∫ p in S, F p := by rw [setIntegral_indicator hs, inter_eq_self_of_subset_right hsub]
    _ = ∫ s in Ioo a 1, ∫ t in Ioo (-π) π, F (s,t) := setIntegral_prod F hI
    _ = _ := by
      rw [intervalIntegral.integral_of_le ha.2.le, integral_Ioc_eq_integral_Ioo]
      apply setIntegral_congr_fun measurableSet_Ioo
      intro s _
      change (∫ t in Ioo (-π) π, F (s,t)) = (∫ t in (0:ℝ)..2*π, F (s,t-π))
      rw [intervalIntegral.integral_comp_sub_right (fun t => F (s,t)) π, zero_sub,
        show 2*π-π = π by ring, intervalIntegral.integral_of_le (by linarith [Real.pi_pos]),
        integral_Ioc_eq_integral_Ioo]

end PlanarAnnulus.Cartesian
end

end

-- CartesianFrame.lean
section


/-!
A global change of coordinates on the closed rectangle. Its derivative
is invertible everywhere, although the two angular endpoints coincide.
-/
noncomputable section
open Real Set Filter Topology
namespace PlanarAnnulus.Cartesian

abbrev Plane := ℝ × ℝ
abbrev Box (a : ℝ) := Icc a 1 ×ˢ Icc (0:ℝ) (2 * π)

def row (x y : ℝ) : Plane →L[ℝ] ℝ :=
  x • ContinuousLinearMap.fst ℝ ℝ ℝ + y • ContinuousLinearMap.snd ℝ ℝ ℝ

theorem row_at (x y : ℝ) (v : Plane) : row x y v = x * v.1 + y * v.2 := rfl

def jac (p : Plane) : Plane →L[ℝ] Plane :=
  (row (cos (p.2 - π)) (-p.1 * sin (p.2 - π))).prod
    (row (sin (p.2 - π)) (p.1 * cos (p.2 - π)))

theorem jac_at (p : Plane) : HasFDerivAt point (jac p) p := by
  have ht : HasFDerivAt (fun z : Plane => z.2 - π) (ContinuousLinearMap.snd ℝ ℝ ℝ) p :=
    (hasFDerivAt_snd (𝕜:=ℝ)).sub_const _
  have hr : HasFDerivAt (fun z : Plane => z.1) (ContinuousLinearMap.fst ℝ ℝ ℝ) p :=
    hasFDerivAt_fst
  have hd := (hr.mul ((hasDerivAt_cos _).comp_hasFDerivAt p ht)).prodMk
      (hr.mul ((hasDerivAt_sin _).comp_hasFDerivAt p ht))
  refine hd.congr_fderiv ?_
  ext <;> simp [jac,row]

theorem point_cont : Continuous point := continuous_iff_continuousAt.mpr fun p =>
  (jac_at p).continuousAt

theorem jac_injective (p : Plane) (hp : 0 < p.1) : Function.Injective (jac p) := by
  intro u v h
  have hx := congrArg Prod.fst h
  have hy := congrArg Prod.snd h
  change cos (p.2-π)*u.1 + (-p.1*sin (p.2-π))*u.2 =
    cos (p.2-π)*v.1 + (-p.1*sin (p.2-π))*v.2 at hx
  change sin (p.2-π)*u.1 + (p.1*cos (p.2-π))*u.2 =
    sin (p.2-π)*v.1 + (p.1*cos (p.2-π))*v.2 at hy
  have hc := cos_sq_add_sin_sq (p.2 - π)
  apply Prod.ext
  · linear_combination cos (p.2-π)*hx + sin (p.2-π)*hy - (u.1-v.1)*hc
  · apply mul_left_cancel₀ hp.ne'
    linear_combination cos (p.2-π)*hy - sin (p.2-π)*hx - p.1*(u.2-v.2)*hc

def dx (p : Plane) (A B : ℝ) := cos (p.2-π) * A - sin (p.2-π) * (B/p.1)
def dy (p : Plane) (A B : ℝ) := sin (p.2-π) * A + cos (p.2-π) * (B/p.1)

theorem recover_r (p : Plane) (A B : ℝ) :
    dx p A B * cos (p.2-π) + dy p A B * sin (p.2-π) = A := by
  unfold dx dy
  linear_combination A * cos_sq_add_sin_sq (p.2-π)

theorem recover_t (p : Plane) (hp : 0 < p.1) (A B : ℝ) :
    dx p A B * (-p.1 * sin (p.2-π)) + dy p A B * (p.1 * cos (p.2-π)) = B := by
  unfold dx dy
  have h := div_mul_cancel₀ B hp.ne'
  linear_combination p.1 * (B/p.1) * cos_sq_add_sin_sq (p.2-π) + h

theorem recover_row (p : Plane) (hp : 0 < p.1) (A B : ℝ) :
    (row (dx p A B) (dy p A B)).comp (jac p) = row A B := by
  apply ContinuousLinearMap.ext
  intro v
  rw [ContinuousLinearMap.comp_apply,row_at,row_at]
  change _ * (cos (p.2-π)*v.1+(-p.1*sin (p.2-π))*v.2) +
    _ * (sin (p.2-π)*v.1+(p.1*cos (p.2-π))*v.2) = _
  linear_combination v.1 * recover_r p A B + v.2 * recover_t p hp A B

theorem point_norm_sq (p : Plane) : (point p).1^2 + (point p).2^2 = p.1^2 := by
  change (p.1*cos (p.2-π))^2 + (p.1*sin (p.2-π))^2 = _
  linear_combination p.1^2 * cos_sq_add_sin_sq (p.2-π)

variable {a : ℝ}

theorem point_mem (ha : a ∈ Ioo (0:ℝ) 1) {p : Plane} (h : p ∈ Box a) : point p ∈ band a :=
  by rw [← image_band ha]; exact mem_image_of_mem point h

theorem point_seam (s : ℝ) : point (s,2*π) = point (s,0) := by
  simp [point,show 2*π-π = π by ring]

theorem along_fiber (ha : a ∈ Ioo (0:ℝ) 1) (F : Plane → ℝ)
    (seam : ∀ r ∈ Icc a 1, F (r,2*π) = F (r,0))
    (p : Plane) (hp : p ∈ Box a) (q : Plane) (hq : q ∈ Box a) (he : point p = point q) :
    F p = F q := by
  rcases p with ⟨r,t⟩
  rcases q with ⟨s,v⟩
  obtain ⟨hr,ht⟩ := hp
  obtain ⟨hs,hv⟩ := hq
  change r ∈ Icc a 1 at hr
  change s ∈ Icc a 1 at hs
  have hrp := ha.1.trans_le hr.1
  have hsp := ha.1.trans_le hs.1
  have e : r^2 = s^2 := calc
    r^2 = _ := (point_norm_sq (r,t)).symm
    _ = (point (s,v)).1^2 + (point (s,v)).2^2 := by rw [he]
    _ = s^2 := point_norm_sq (s,v)
  have hrs : r=s := by nlinarith
  subst s
  change t ∈ Icc (0:ℝ) (2*π) at ht
  change v ∈ Icc (0:ℝ) (2*π) at hv
  have hc : cos (t-π) = cos (v-π) := mul_left_cancel₀ hrp.ne' (congrArg Prod.fst he)
  have hj : sin (t-π) = sin (v-π) := mul_left_cancel₀ hrp.ne' (congrArg Prod.snd he)
  have hid : cos (t-v) = 1 := by
    rw [show t-v = (t-π)-(v-π) by ring,cos_sub,hc,hj]
    nlinarith [cos_sq_add_sin_sq (v-π)]
  rcases lt_or_ge (t-v) (2*π) with hu | hu
  · rcases lt_or_ge (-(2*π)) (t-v) with hl | hl
    · rw [sub_eq_zero.mp ((cos_eq_one_iff_of_lt_of_lt hl hu).mp hid)]
    · rw [show t=0 by linarith [ht.1,hv.2],show v=2*π by linarith [ht.1,hv.2]]
      exact (seam r hr).symm
  · rw [show v=0 by linarith [ht.2,hv.1],show t=2*π by linarith [ht.2,hv.1]]
    exact seam r hr

end PlanarAnnulus.Cartesian
end
end

-- CartesianCore.lean
section



/-!
The test functions have continuous Cartesian gradients on the closed annulus.
Their derivatives are taken relative to that set, including at the boundary.
The definition imposes no restriction on the normal component.
-/
noncomputable section
open Real Set Filter Topology
namespace PlanarAnnulus.Cartesian
open PlanarAnnulus.Fourier

abbrev Field := Plane → ℝ
abbrev Triple := Field × Field × Field

structure RegularOn (S : Set Plane) (u : Triple) : Prop where
  val : ContinuousOn u.1 S
  first : ContinuousOn u.2.1 S
  second : ContinuousOn u.2.2 S
  gradient : ∀ z ∈ S, HasFDerivWithinAt u.1 (row (u.2.1 z) (u.2.2 z)) S z

abbrev Regular (a : ℝ) := RegularOn (band a)

theorem row_sum (x y v w : ℝ) : row x y + row v w = row (x+v) (y+w) := by
  apply ContinuousLinearMap.ext
  intro p
  simp only [add_apply,row_at]
  ring

theorem row_scale (x y c : ℝ) : c • row x y = row (c*x) (c*y) := by
  apply ContinuousLinearMap.ext
  intro p
  simp only [smul_apply,smul_eq_mul,row_at]
  ring

def tests (a : ℝ) : Submodule ℝ Triple where
  carrier := {u | Regular a u}
  zero_mem' := by
    refine ⟨continuousOn_const,continuousOn_const,continuousOn_const,?_⟩
    intro z _
    change HasFDerivWithinAt (fun _ : Plane => (0:ℝ)) (row 0 0) _ _
    simp only [row,zero_smul,zero_add]
    exact (hasFDerivAt_const (𝕜:=ℝ) (0:ℝ) z).hasFDerivWithinAt
  add_mem' := by
    intro u v hu hv
    change Regular a u at hu
    change Regular a v at hv
    refine ⟨hu.val.add hv.val,hu.first.add hv.first,hu.second.add hv.second,?_⟩
    intro z hz
    exact ((hu.gradient z hz).add (hv.gradient z hz)).congr_fderiv (row_sum _ _ _ _)
  smul_mem' := by
    intro c u hu
    change Regular a u at hu
    refine ⟨continuousOn_const.mul hu.val,continuousOn_const.mul hu.first,
      continuousOn_const.mul hu.second,?_⟩
    intro z hz
    exact ((hu.gradient z hz).const_smul c).congr_fderiv (row_scale _ _ _)

variable {a : ℝ}

theorem regular (u : tests a) : Regular a u.val := u.property

def pullFields (u : Triple) : Jet :=
  (fun r t => u.1 (point (r,t)),
   fun r t => u.2.1 (point (r,t))*cos (t-π) + u.2.2 (point (r,t))*sin (t-π),
   fun r t => u.2.1 (point (r,t))*(-r*sin (t-π)) + u.2.2 (point (r,t))*(r*cos (t-π)))

theorem radial_velocity (r t : ℝ) :
    HasDerivAt (fun x => point (x,t)) (cos (t-π),sin (t-π)) r := by
  simpa [point] using ((hasDerivAt_id' r).mul_const (cos (t-π))).prodMk
    ((hasDerivAt_id' r).mul_const (sin (t-π)))

theorem angular_velocity (r t : ℝ) :
    HasDerivAt (fun x => point (r,x)) (-r*sin (t-π),r*cos (t-π)) t := by
  have h := (hasDerivAt_id' t).sub_const π
  simpa [point] using (h.cos.const_mul r).prodMk (h.sin.const_mul r)

theorem smooth_pull (ha : a ∈ Ioo (0:ℝ) 1) (u : tests a) :
    Smooth a (pullFields u.val) := by
  have hb : MapsTo point (domain a) (band a) := fun _ h => point_mem ha h
  have h := regular u
  have hx := h.first.comp' point_cont.continuousOn hb
  have hy := h.second.comp' point_cont.continuousOn hb
  have hc : ContinuousOn (fun z : Plane => cos (z.2-π)) (domain a) := by fun_prop
  have hs : ContinuousOn (fun z : Plane => sin (z.2-π)) (domain a) := by fun_prop
  have hr : ContinuousOn (fun z : Plane => z.1) (domain a) := continuous_fst.continuousOn
  refine ⟨h.val.comp' point_cont.continuousOn hb,(hx.mul hc).add (hy.mul hs),
    (hx.mul (hr.neg.mul hs)).add (hy.mul (hr.mul hc)),?_,?_,?_,?_,?_⟩
  · intro r hrr t htt
    refine (h.gradient _ (point_mem ha (p:=(r,t)) ⟨⟨hrr.1.le,hrr.2.le⟩,htt⟩)).comp_hasDerivAt
      r (radial_velocity r t) ?_
    filter_upwards [Ioo_mem_nhds hrr.1 hrr.2] with x hx'
    exact point_mem ha (p:=(x,t)) ⟨⟨hx'.1.le,hx'.2.le⟩,htt⟩
  · intro r hrr t htt
    refine (h.gradient _ (point_mem ha (p:=(r,t)) ⟨hrr,⟨htt.1.le,htt.2.le⟩⟩)).comp_hasDerivAt
      t (angular_velocity r t) ?_
    filter_upwards [Ioo_mem_nhds htt.1 htt.2] with x hx'
    exact point_mem ha (p:=(r,x)) ⟨hrr,⟨hx'.1.le,hx'.2.le⟩⟩
  · intro r _
    exact congrArg u.val.1 (point_seam r)
  · intro r _
    simp [pullFields,period,point_seam]
  · intro r _
    simp [pullFields,period,point_seam]

def pull (ha : a ∈ Ioo (0:ℝ) 1) : tests a →ₗ[ℝ] Sheets a where
  toFun u := ⟨pullFields u.val,smooth_pull ha u⟩
  map_add' u v := by
    apply Subtype.ext
    change pullFields (u.val+v.val) = pullFields u.val + pullFields v.val
    ext r t <;> simp [pullFields] <;> ring
  map_smul' c u := by
    apply Subtype.ext
    change pullFields (c • u.val) = c • pullFields u.val
    ext r t <;> simp [pullFields] <;> ring

end PlanarAnnulus.Cartesian
end
end

-- CartesianRect.lean
section


/-!
Closed rectangle calculus for the annulus chart.
The hypotheses only prescribe ordinary derivatives at the interior points
of each coordinate interval. The conclusion holds also on the four edges
and at the four corners, with the derivative taken within the rectangle.
-/
open Set Filter Topology

namespace PlanarAnnulus.Cartesian

/-- A coordinate increment is realized by a slope no farther from the
base point than the other endpoint. The zero increment needs no slope test. -/
theorem rectangle_increment {a b x y : ℝ} (f g : ℝ → ℝ)
    (hf : ContinuousOn f (Icc a b))
    (hd : ∀ z ∈ Ioo a b, HasDerivAt f (g z) z)
    (hx : x ∈ Icc a b) (hy : y ∈ Icc a b) :
    ∃ z ∈ Icc a b, dist z x ≤ dist y x ∧ f y - f x = g z * (y - x) := by
  rcases lt_trichotomy x y with hxy | hxy | hxy
  · obtain ⟨z, hz, h⟩ := exists_hasDerivAt_eq_slope f g hxy
      (hf.mono (Icc_subset_Icc hx.1 hy.2))
      (fun z hz => hd z ⟨hx.1.trans_lt hz.1, hz.2.trans_le hy.2⟩)
    refine ⟨z, ⟨hx.1.trans hz.1.le, hz.2.le.trans hy.2⟩, ?_, ?_⟩
    · rw [Real.dist_eq, Real.dist_eq, abs_of_pos (sub_pos.mpr hz.1),
        abs_of_pos (sub_pos.mpr hxy)]
      exact sub_le_sub_right hz.2.le x
    · exact ((eq_div_iff (sub_pos.mpr hxy).ne').mp h).symm
  · subst y
    exact ⟨x, hx, le_rfl, by simp⟩
  · obtain ⟨z, hz, h⟩ := exists_hasDerivAt_eq_slope f g hxy
      (hf.mono (Icc_subset_Icc hy.1 hx.2))
      (fun z hz => hd z ⟨hy.1.trans_lt hz.1, hz.2.trans_le hx.2⟩)
    refine ⟨z, ⟨hy.1.trans hz.1.le, hz.2.le.trans hx.2⟩, ?_, ?_⟩
    · rw [dist_comm z x, dist_comm y x, Real.dist_eq, Real.dist_eq,
        abs_of_pos (sub_pos.mpr hz.2),
        abs_of_pos (sub_pos.mpr hxy)]
      exact sub_le_sub_left hz.1.le x
    · have e := (eq_div_iff (sub_pos.mpr hxy).ne').mp h
      rw [← neg_sub (f x) (f y), ← e, ← neg_sub x y, mul_neg]

/-- Continuous coordinate derivatives on the closed rectangle give the
Fréchet derivative relative to the rectangle. -/
theorem rectangle_derivative {a b c d : ℝ} (_ha : a < b) (_hc : c < d) (f g h : ℝ → ℝ → ℝ)
    (hf : ContinuousOn (Function.uncurry f) (Icc a b ×ˢ Icc c d))
    (hg : ContinuousOn (Function.uncurry g) (Icc a b ×ˢ Icc c d))
    (hh : ContinuousOn (Function.uncurry h) (Icc a b ×ˢ Icc c d))
    (dx : ∀ x ∈ Ioo a b, ∀ y ∈ Icc c d, HasDerivAt (fun t => f t y) (g x y) x)
    (dy : ∀ x ∈ Icc a b, ∀ y ∈ Ioo c d, HasDerivAt (f x) (h x y) y)
    (p : ℝ × ℝ) (hp : p ∈ Icc a b ×ˢ Icc c d) :
    HasFDerivWithinAt (Function.uncurry f)
      (g p.1 p.2 • ContinuousLinearMap.fst ℝ ℝ ℝ +
       h p.1 p.2 • ContinuousLinearMap.snd ℝ ℝ ℝ) (Icc a b ×ˢ Icc c d) p := by
  -- The increment estimate works even when either interval degenerates.
  rw [hasFDerivWithinAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro ε hε
  have he := half_pos hε
  obtain ⟨δ, hd, eg⟩ := Metric.continuousWithinAt_iff.mp (hg p hp) _ he
  obtain ⟨η, hη, eh⟩ := Metric.continuousWithinAt_iff.mp (hh p hp) _ he
  filter_upwards [self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds p hd),
    mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds p hη)] with q hq hqδ hqη
  have fx : ContinuousOn (fun x => f x p.2) (Icc a b) :=
    ContinuousOn.comp' hf (f := fun x => (x, p.2)) (by fun_prop) (fun _ hx => ⟨hx, hp.2⟩)
  have fy : ContinuousOn (f q.1) (Icc c d) :=
    ContinuousOn.comp' hf (f := fun y => (q.1, y)) (by fun_prop) (fun _ hy => ⟨hq.1, hy⟩)
  obtain ⟨u, hu, du, eu⟩ := rectangle_increment _ (fun x => g x p.2) fx
    (fun x hx => dx x hx p.2 hp.2) hp.1 hq.1
  obtain ⟨v, hv, dv, ev⟩ := rectangle_increment _ (h q.1) fy (dy q.1 hq.1) hp.2 hq.2
  have pu : dist (u, p.2) p ≤ dist q p := by
    rw [Prod.dist_eq, Prod.dist_eq]
    exact max_le_max du (by simp)
  have pv : dist (q.1, v) p ≤ dist q p := by
    rw [Prod.dist_eq, Prod.dist_eq]
    exact max_le_max le_rfl dv
  have hu' : |g u p.2 - g p.1 p.2| ≤ ε / 2 :=
    (eg (x := (u, p.2)) ⟨hu, hp.2⟩ (pu.trans_lt (Metric.mem_ball.mp hqδ))).le
  have hv' : |h q.1 v - h p.1 p.2| ≤ ε / 2 :=
    (eh (x := (q.1, v)) ⟨hq.1, hv⟩ (pv.trans_lt (Metric.mem_ball.mp hqη))).le
  have hx : |q.1 - p.1| ≤ ‖q - p‖ := by
    rw [← dist_eq_norm, Prod.dist_eq]
    exact le_max_left _ _
  have hy : |q.2 - p.2| ≤ ‖q - p‖ := by
    rw [← dist_eq_norm, Prod.dist_eq]
    exact le_max_right _ _
  change |f q.1 q.2 - f p.1 p.2 -
    (g p.1 p.2 * (q.1 - p.1) + h p.1 p.2 * (q.2 - p.2))| ≤ ε * ‖q - p‖
  change f q.1 p.2 - f p.1 p.2 = g u p.2 * (q.1 - p.1) at eu
  have split : f q.1 q.2 - f p.1 p.2 -
      (g p.1 p.2 * (q.1 - p.1) + h p.1 p.2 * (q.2 - p.2)) =
      (g u p.2 - g p.1 p.2) * (q.1 - p.1) + (h q.1 v - h p.1 p.2) * (q.2 - p.2) := by
    rw [sub_mul, sub_mul, ← eu, ← ev]
    ring
  rw [split]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul]
  exact (add_le_add (mul_le_mul hu' hx (abs_nonneg _) he.le)
    (mul_le_mul hv' hy (abs_nonneg _) he.le)).trans (by rw [← add_mul, add_halves])

end PlanarAnnulus.Cartesian
end

-- CartesianTransfer.lean
section


/-!
A continuous parametrization of a compact set may meet a point more than once.
A proposed derivative descends when the differential of the parametrization
is injective and the pullback has the prescribed derivative at every preimage.
-/

open Set Filter Topology Asymptotics

namespace PlanarAnnulus.Cartesian

/-- A condition holding near every preimage holds near the point relative to the image. -/
theorem descend_eventually {K : Set (ℝ × ℝ)} (hK : IsCompact K)
    {p : ℝ × ℝ → ℝ × ℝ} (hp : ContinuousOn p K)
    {y : ℝ × ℝ} {P : ℝ × ℝ → Prop}
    (h : ∀ x ∈ K, p x = y → ∀ᶠ z in 𝓝[K] x, P (p z)) :
    ∀ᶠ v in 𝓝[p '' K] y, P v := by
  let B := {z | z ∈ K ∧ ¬ P (p z)}
  have hc : closure B ⊆ K := closure_minimal (fun _ hz => hz.1) hK.isClosed
  have closed := ((hK.of_isClosed_subset isClosed_closure hc).image_of_continuousOn
    (hp.mono hc)).isClosed
  have avoid : y ∉ p '' closure B := by
    rintro ⟨x,hx,rfl⟩
    apply (mem_closure_iff_frequently.mp hx)
    exact (eventually_nhdsWithin_iff.mp (h x (hc hx) rfl)).mono
      (fun z hz hb => hb.2 (hz hb.1))
  have good : (p '' closure B)ᶜ ∈ 𝓝[p '' K] y :=
    mem_nhdsWithin_of_mem_nhds (closed.isOpen_compl.mem_nhds avoid)
  filter_upwards [self_mem_nhdsWithin,good] with v hv hg
  obtain ⟨z,hz,rfl⟩ := hv
  by_contra bad
  exact hg ⟨z,subset_closure (show z ∈ B from ⟨hz,bad⟩),rfl⟩

theorem descend_cont {K : Set (ℝ × ℝ)} (hK : IsCompact K)
    {p : ℝ × ℝ → ℝ × ℝ} (hp : ContinuousOn p K)
    (f : ℝ × ℝ → ℝ) (h : ContinuousOn (f ∘ p) K) :
    ContinuousOn f (p '' K) := by
  intro y _
  change Tendsto f (𝓝[p '' K] y) (𝓝 (f y))
  rw [tendsto_def]
  intro s hs
  change ∀ᶠ z in 𝓝[p '' K] y, f z ∈ s
  apply descend_eventually hK hp
  rintro x hx rfl
  exact (h x hx).tendsto hs

/-- The derivative has a positive lower norm bound, so the parameter displacement
is of order at most the image displacement. -/
theorem parameter_displacement {p : ℝ × ℝ → ℝ × ℝ} {x : ℝ × ℝ}
    {L : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)} (inj : Function.Injective L)
    (hd : HasFDerivAt p L x) :
    (fun z => z - x) =O[𝓝 x] (fun z => p z - p x) := by
  obtain ⟨C,_,bound⟩ := L.toLinearMap.injective_iff_antilipschitz.mp inj
  have hL : (fun z => z - x) =O[𝓝 x] (fun z => L (z - x)) := by
    refine isBigO_iff.mpr ⟨C, Eventually.of_forall fun z => ?_⟩
    exact L.bound_of_antilipschitz bound (z - x)
  have he : (fun z => p z - p x) ~[𝓝 x] (fun z => L (z - x)) :=
    (hasFDerivAt_iff_isLittleO.mp hd).trans_isBigO hL
  exact hL.trans he.isBigO_symm

/-- Differentiability on the image follows from the chain rule formula on each fiber. -/
theorem descend_deriv {K : Set (ℝ × ℝ)} (hK : IsCompact K)
    {p : ℝ × ℝ → ℝ × ℝ} (hp : ContinuousOn p K)
    (f : ℝ × ℝ → ℝ) (D : ℝ × ℝ → ((ℝ × ℝ) →L[ℝ] ℝ))
    (h : ∀ x ∈ K, ∃ L : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ),
      Function.Injective L ∧ HasFDerivAt p L x ∧
      HasFDerivWithinAt (f ∘ p) ((D (p x)).comp L) K x) :
    ∀ y ∈ p '' K, HasFDerivWithinAt f (D y) (p '' K) y := by
  intro y _
  rw [hasFDerivWithinAt_iff_isLittleO,isLittleO_iff]
  intro ε hε
  apply descend_eventually hK hp
  rintro x hx rfl
  obtain ⟨L,inj,hp',hf'⟩ := h x hx
  have hlin := (D (p x)).hasFDerivAt.comp x hp'
  have hz := hf'.sub hlin.hasFDerivWithinAt
  rw [sub_self,hasFDerivWithinAt_iff_isLittleO] at hz
  have herr : (fun z => f (p z) - f (p x) - D (p x) (p z - p x))
      =o[𝓝[K] x] (fun z => z - x) := by
    simp only [Pi.sub_apply,Function.comp_apply,zero_apply,sub_zero] at hz
    apply hz.congr_left
    intro z
    rw [map_sub]
    ring
  exact (herr.trans_isBigO ((parameter_displacement inj hp').mono nhdsWithin_le_nhds)).bound hε

end PlanarAnnulus.Cartesian

end

-- CartesianReverse.lean
section




/-!
A polar representative only has prescribed values on the closed rectangle.
We descend all three fields there and identify the derivative on the image.
The argument includes both preimages of every point on the cut.
-/
noncomputable section
open Real Set Filter Topology
namespace PlanarAnnulus.Cartesian
open PlanarAnnulus.Fourier

variable {a : ℝ}

theorem lift_field (ha : a ∈ Ioo (0:ℝ) 1) (F : Field)
    (hc : ContinuousOn F (Box a))
    (ht : ∀ r ∈ Icc a 1, F (r,2*π) = F (r,0)) :
    ∃ f : Field, ContinuousOn f (band a) ∧ EqOn (f ∘ point) F (Box a) := by
  classical
  let f : Field := fun y =>
    if h : ∃ p ∈ Box a, point p = y then F h.choose else 0
  have he : EqOn (f ∘ point) F (Box a) := by
    intro p hp
    have h : ∃ q ∈ Box a, point q = point p := ⟨p,hp,rfl⟩
    simp only [Function.comp_apply,f,dite_eq_left h]
    exact along_fiber ha F ht _ h.choose_spec.1 p hp h.choose_spec.2
  refine ⟨f,?_,he⟩
  rw [← image_band ha]
  exact descend_cont (isCompact_Icc.prod isCompact_Icc) point_cont.continuousOn f (hc.congr he)

/-- The Cartesian fields of a polar function, with continuous values also at the seam. -/
def xfield (u : Sheets a) : Field := fun p => dx p (radial u p.1 p.2) (angular u p.1 p.2)
def yfield (u : Sheets a) : Field := fun p => dy p (radial u p.1 p.2) (angular u p.1 p.2)

theorem lift_gradients (ha : a ∈ Ioo (0:ℝ) 1) (u : Sheets a) :
    (∃ f : Field, ContinuousOn f (band a) ∧ EqOn (f ∘ point) (xfield u) (Box a)) ∧
    (∃ f : Field, ContinuousOn f (band a) ∧ EqOn (f ∘ point) (yfield u) (Box a)) := by
  have h := sheet u
  have hrc : ContinuousOn (fun p : Plane => radial u p.1 p.2) (Box a) := h.radial
  have htc : ContinuousOn (fun p : Plane => angular u p.1 p.2 / p.1) (Box a) :=
    ContinuousOn.div (show ContinuousOn (fun p : Plane => angular u p.1 p.2) (Box a) from h.angular)
      continuous_fst.continuousOn (fun _ hp => (ha.1.trans_le hp.1.1).ne')
  have hc : ContinuousOn (fun p : Plane => cos (p.2-π)) (Box a) := by fun_prop
  have hs : ContinuousOn (fun p : Plane => sin (p.2-π)) (Box a) := by fun_prop
  constructor
  · refine lift_field ha _ ((hc.mul hrc).sub (hs.mul htc)) ?_
    intro r hr
    have hr' : radial u r (2*π) = radial u r 0 := h.trace_r r hr
    have ht' : angular u r (2*π) = angular u r 0 := h.trace_t r hr
    simp [xfield,dx,hr',ht']
  · refine lift_field ha _ ((hs.mul hrc).add (hc.mul htc)) ?_
    intro r hr
    have hr' : radial u r (2*π) = radial u r 0 := h.trace_r r hr
    have ht' : angular u r (2*π) = angular u r 0 := h.trace_t r hr
    simp [yfield,dy,hr',ht']

theorem lifted_gradient (ha : a ∈ Ioo (0:ℝ) 1) (u : Sheets a) (f g h : Field)
    (hf : EqOn (f ∘ point) (Function.uncurry (value u)) (Box a))
    (hg : EqOn (g ∘ point) (xfield u) (Box a))
    (hh : EqOn (h ∘ point) (yfield u) (Box a)) :
    ∀ z ∈ band a, HasFDerivWithinAt f (row (g z) (h z)) (band a) z := by
  rw [← image_band ha]
  apply descend_deriv (isCompact_Icc.prod isCompact_Icc) point_cont.continuousOn f
    (fun z => row (g z) (h z))
  intro p hp
  have hpos := ha.1.trans_le hp.1.1
  refine ⟨jac p,jac_injective p hpos,jac_at p,?_⟩
  have hs := sheet u
  have hd := rectangle_derivative ha.2 period_pos (value u) (radial u) (angular u)
    hs.val hs.radial hs.angular hs.dr hs.dt p hp
  have eg : g (point p) = dx p (radial u p.1 p.2) (angular u p.1 p.2) := hg hp
  have eh : h (point p) = dy p (radial u p.1 p.2) (angular u p.1 p.2) := hh hp
  rw [eg,eh,recover_row p hpos]
  exact hd.congr' hf hp

/-- The reconstructed pullback agrees throughout the closed rectangle,
including every boundary trace. No values outside the rectangle are used. -/
theorem reconstruct (ha : a ∈ Ioo (0:ℝ) 1) (u : Sheets a) :
    ∃ v : tests a, ∀ r ∈ Icc a 1, ∀ t ∈ angles,
      value (pull ha v) r t = value u r t ∧
      radial (pull ha v) r t = radial u r t ∧ angular (pull ha v) r t = angular u r t := by
  obtain ⟨f,hf,ef⟩ := lift_field ha (Function.uncurry (value u)) (sheet u).val (sheet u).trace
  obtain ⟨⟨g,hg,eg⟩,⟨h,hh,eh⟩⟩ := lift_gradients ha u
  let v : tests a := ⟨(f,g,h),⟨hf,hg,hh,lifted_gradient ha u f g h ef eg eh⟩⟩
  refine ⟨v,?_⟩
  intro r hr t ht
  have hp : (r,t) ∈ Box a := ⟨hr,ht⟩
  have ex : g (point (r,t)) = dx (r,t) (radial u r t) (angular u r t) := eg hp
  have ey : h (point (r,t)) = dy (r,t) (radial u r t) (angular u r t) := eh hp
  refine ⟨ef hp,?_,?_⟩
  · change g (point (r,t))*cos (t-π) + h (point (r,t))*sin (t-π) = _
    rw [ex,ey]
    exact recover_r (r,t) _ _
  · change g (point (r,t))*(-r*sin (t-π)) + h (point (r,t))*(r*cos (t-π)) = _
    rw [ex,ey]
    exact recover_t (r,t) (ha.1.trans_le hr.1) _ _

end PlanarAnnulus.Cartesian
end
end

-- CartesianClosure.lean
section


/-!
A comparison of two completions. The two maps out of the test space need
only be seminorm preserving. Neither map is assumed injective on raw tests.
-/
noncomputable section
open Set Filter Topology
namespace PlanarAnnulus.Cartesian

variable {V X Y : Type} [AddCommGroup V] [Module ℝ V]
  [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]

/-- Use the closed graph of simultaneous limits to avoid choosing representatives
for the two possibly non-Hausdorff test spaces. -/
theorem identify (L : V →ₗ[ℝ] X) (M : V →ₗ[ℝ] Y)
    (hl : ∀ x, ∃ v : ℕ → V, Tendsto (fun n => L (v n)) atTop (𝓝 x))
    (hm : ∀ y, ∃ v : ℕ → V, Tendsto (fun n => M (v n)) atTop (𝓝 y))
    (he : ∀ v, ‖L v‖ = ‖M v‖) :
    ∃ T : X ≃ₗᵢ[ℝ] Y, ∀ v, T (L v) = M v := by
  let S := (LinearMap.range (L.prod M)).topologicalClosure
  have hS (p : S) : ‖p.val.1‖ = ‖p.val.2‖ := by
    have hin : (LinearMap.range (L.prod M) : Set (X × Y)) ⊆
        {q : X × Y | ‖q.1‖ = ‖q.2‖} := by
      rintro _ ⟨v,rfl⟩
      exact he v
    exact closure_minimal hin (isClosed_eq continuous_fst.norm continuous_snd.norm) p.property
  let P : S →ₗᵢ[ℝ] X := {
    toLinearMap := (LinearMap.fst ℝ X Y).comp S.subtype
    norm_map' := by
      intro p
      change ‖p.val.1‖ = ‖p.val‖
      rw [Prod.norm_def,hS,max_self] }
  let Q : S →ₗᵢ[ℝ] Y := {
    toLinearMap := (LinearMap.snd ℝ X Y).comp S.subtype
    norm_map' := by
      intro p
      change ‖p.val.2‖ = ‖p.val‖
      rw [Prod.norm_def,hS,max_self] }
  let j (v : V) : S := ⟨(L v,M v),subset_closure (show (L v,M v) ∈
    (LinearMap.range (L.prod M) : Set (X × Y)) from ⟨v,rfl⟩)⟩
  have hp : Function.Surjective P := by
    intro x
    obtain ⟨v,hv⟩ := hl x
    exact P.isometry.isClosedEmbedding.isClosed_range.mem_of_tendsto hv
      (Eventually.of_forall (fun n => ⟨j (v n),rfl⟩))
  have hq : Function.Surjective Q := by
    intro y
    obtain ⟨v,hv⟩ := hm y
    exact Q.isometry.isClosedEmbedding.isClosed_range.mem_of_tendsto hv
      (Eventually.of_forall (fun n => ⟨j (v n),rfl⟩))
  let p := LinearIsometryEquiv.ofSurjective P hp
  let q := LinearIsometryEquiv.ofSurjective Q hq
  refine ⟨p.symm.trans q,?_⟩
  intro v
  change q (p.symm (p (j v))) = q (j v)
  rw [p.symm_apply_apply]

end PlanarAnnulus.Cartesian
end
end

-- CartesianEnergy.lean
section



/-!
Cartesian energy on the open Euclidean annulus with Lebesgue area measure.
We use one common normalizing factor for the energy and the mass.
-/
noncomputable section
open Real Set Filter Topology MeasureTheory
namespace PlanarAnnulus.Cartesian
open PlanarAnnulus.Fourier

variable {a : ℝ}

def integrand (E : ℝ) (u v : tests a) (z : Plane) :=
  u.val.2.1 z * v.val.2.1 z + u.val.2.2 z * v.val.2.2 z - E * (u.val.1 z * v.val.1 z)

def integralForm (E : ℝ) (u v : tests a) :=
  (∫ z in interiorBand a, integrand E u v z) / (2*π)

theorem integrand_cont (E : ℝ) (u v : tests a) :
    ContinuousOn (integrand E u v) (band a) := by
  have hu := regular u
  have hv := regular v
  exact ((hu.first.mul hv.first).add (hu.second.mul hv.second)).sub
    (continuousOn_const.mul (hu.val.mul hv.val))

theorem rotated_dot (r t x y b c : ℝ) (hr : 0 < r) :
    r * (x*b + y*c) = r * ((x*cos t+y*sin t)*(b*cos t+c*sin t)) +
    1/r * ((x*(-r*sin t)+y*(r*cos t))*(b*(-r*sin t)+c*(r*cos t))) := by
  rw [show (x*(-r*sin t)+y*(r*cos t))*(b*(-r*sin t)+c*(r*cos t)) =
        r^2*((-x*sin t+y*cos t)*(-b*sin t+c*cos t)) by ring,
      ← mul_assoc (1/r),show 1/r*r^2 = r by field_simp]
  linear_combination -r*(x*b + y*c) * cos_sq_add_sin_sq t

theorem density_identity (ha : a ∈ Ioo (0:ℝ) 1) (E : ℝ) (u v : tests a)
    (r : ℝ) (hr : 0 < r) (t : ℝ) :
    r * integrand E u v (point (r,t)) = density E (pull ha u) (pull ha v) r t := by
  change r * (u.val.2.1 (point (r,t)) * v.val.2.1 (point (r,t)) +
    u.val.2.2 (point (r,t)) * v.val.2.2 (point (r,t)) -
    E * (u.val.1 (point (r,t)) * v.val.1 (point (r,t)))) = _
  rw [mul_sub,rotated_dot r (t-π) _ _ _ _ hr,mul_left_comm r E,← mul_assoc E r]
  rfl

theorem area_energy (ha : a ∈ Ioo (0:ℝ) 1) (E : ℝ) (u v : tests a) :
    integralForm E u v = neumannForm ha E (pull ha u) (pull ha v) := by
  change (∫ z in interiorBand a, integrand E u v z) / period =
    integral2 a (density E (pull ha u) (pull ha v))
  rw [area_formula ha _ (integrand_cont _ _ _),← intervalIntegral.integral_div]
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le ha.2.le]
  intro r hr
  unfold avg
  apply congrArg (· / period)
  exact intervalIntegral.integral_congr fun t _ =>
    density_identity ha E u v r (ha.1.trans_le hr.1) t

/-- The bilinear form is defined using the Cartesian integral itself. -/
def bilinear (ha : a ∈ Ioo (0:ℝ) 1) (E : ℝ) : tests a →ₗ[ℝ] tests a →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ (integralForm E)
    (fun u v w => by rw [area_energy ha,area_energy ha,area_energy ha,map_add,map_add]; rfl)
    (fun c u v => by rw [area_energy ha,area_energy ha,map_smul,map_smul]; rfl)
    (fun u v w => by rw [area_energy ha,area_energy ha,area_energy ha,map_add,map_add])
    (fun c u v => by rw [area_energy ha,area_energy ha,map_smul,map_smul])

theorem bilinear_eq (ha : a ∈ Ioo (0:ℝ) 1) (E : ℝ) (u v : tests a) :
    bilinear ha E u v = neumannForm ha E (pull ha u) (pull ha v) := area_energy ha E u v

def formAt (ha : a ∈ Ioo (0:ℝ) 1) (E : ℝ) (hE : E ≤ 0) : PositiveForm (tests a) where
  B := bilinear ha E
  symm := by
    intro u v
    rw [bilinear_eq,bilinear_eq]
    exact form_symm _ _ _
  nonneg := by
    intro u
    rw [bilinear_eq]
    exact form_nonneg ha hE _

def grad (ha : a ∈ Ioo (0:ℝ) 1) := formAt ha 0 le_rfl
def total (ha : a ∈ Ioo (0:ℝ) 1) := formAt ha (-1) (by norm_num)

/-- Energy completion of the space of Cartesian differentiable tests. -/
abbrev CartesianH1 (ha : a ∈ Ioo (0:ℝ) 1) := (grad ha).closedSpace (total ha)

def embed (ha : a ∈ Ioo (0:ℝ) 1) := (grad ha).lift (total ha)
def closedForm (ha : a ∈ Ioo (0:ℝ) 1) := (grad ha).form (total ha)

theorem restrict_closed (ha : a ∈ Ioo (0:ℝ) 1) (E : ℝ) (u v : tests a) :
    closedForm ha E (embed ha u) (embed ha v) = integralForm E u v := by
  unfold closedForm embed
  rw [PositiveForm.form_restrict]
  change (1+E)*integralForm 0 u v - E*integralForm (-1) u v = _
  rw [area_energy ha,area_energy ha,area_energy ha,form_affine]

theorem norm_embed (ha : a ∈ Ioo (0:ℝ) 1) (u : tests a) :
    ‖embed ha u‖^2 = integralForm (-1) u u := by
  refine (grad ha).lift_norm (total ha) ?_ u
  intro v
  change integralForm 0 v v ≤ integralForm (-1) v v
  rw [area_energy ha,area_energy ha]
  exact form_grad_le ha _

end PlanarAnnulus.Cartesian
end
end

-- CartesianMatch.lean
section


/-!
The two completions are canonically linearly isometric. Agreement holds
for both forms on arbitrary pairs, including nonsmooth limits.
-/
noncomputable section
open Real Set Filter Topology
namespace PlanarAnnulus.Cartesian
open PlanarAnnulus.Fourier

variable {a : ℝ}

/-- The map is onto after inclusion of smooth data into the completion.
Two representatives need not agree outside the physical rectangle. -/
theorem pull_on_core (ha : a ∈ Ioo (0:ℝ) 1) (u : Sheets a) :
    ∃ v : tests a, (smoothCore ha).incl (pull ha v) = (smoothCore ha).incl u := by
  obtain ⟨v,hv⟩ := reconstruct ha u
  refine ⟨v,?_⟩
  rw [← sub_eq_zero,← map_sub]
  by_contra bad
  have hm := massL2_pos bad
  rw [mass_smooth] at hm
  have he : integral2 a (fun r t => r * value (pull ha v-u) r t ^ 2) =
      ∫ _r in a..1, (0:ℝ) := by
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le ha.2.le]
    intro r hr
    have hi : (∫ t in (0:ℝ)..period, r * value (pull ha v-u) r t ^ 2) =
        ∫ _t in (0:ℝ)..period, (0:ℝ) := by
      apply intervalIntegral.integral_congr
      rw [uIcc_of_le period_pos.le]
      intro t ht
      change r * (value (pull ha v) r t - value u r t) ^ 2 = 0
      rw [(hv r hr t ht).1]
      ring
    change (∫ t in (0:ℝ)..period, r * value (pull ha v-u) r t ^ 2) / period = 0
    rw [hi]
    simp
  rw [he] at hm
  simp at hm

def image (ha : a ∈ Ioo (0:ℝ) 1) := (smoothCore ha).incl.comp (pull ha)

theorem image_dense (ha : a ∈ Ioo (0:ℝ) 1) (x : H1 ha) :
    ∃ u : ℕ → tests a, Tendsto (fun n => image ha (u n)) atTop (𝓝 x) := by
  obtain ⟨v,hv⟩ := (smoothCore ha).approx x
  choose f hf using fun n => pull_on_core ha (v n)
  have he : (fun n => image ha (f n)) = fun n => (smoothCore ha).incl (v n) := funext hf
  exact ⟨f,he.symm ▸ hv⟩

theorem image_norm (ha : a ∈ Ioo (0:ℝ) 1) (u : tests a) :
    ‖embed ha u‖ = ‖image ha u‖ := by
  have hs : ‖embed ha u‖^2 = ‖image ha u‖^2 := by
    change _ = ‖(smoothCore ha).incl (pull ha u)‖^2
    rw [norm_embed,h1_norm,area_energy ha]
  exact le_antisymm (le_of_sq_le_sq hs.le (norm_nonneg _)) (le_of_sq_le_sq hs.ge (norm_nonneg _))

theorem isometry_exists (ha : a ∈ Ioo (0:ℝ) 1) :
    ∃ T : CartesianH1 ha ≃ₗᵢ[ℝ] H1 ha, ∀ u : tests a, T (embed ha u) = image ha u := by
  let : CompleteSpace (CartesianH1 ha) := by
    unfold CartesianH1 PositiveForm.closedSpace
    infer_instance
  let : CompleteSpace (H1 ha) := by
    unfold H1 PositiveForm.closedSpace
    infer_instance
  exact identify (embed ha) (image ha) ((grad ha).dense (total ha)) (image_dense ha) (image_norm ha)

def coordinates (ha : a ∈ Ioo (0:ℝ) 1) : CartesianH1 ha ≃ₗᵢ[ℝ] H1 ha :=
  (isometry_exists ha).choose

theorem coordinates_embed (ha : a ∈ Ioo (0:ℝ) 1) (u : tests a) :
    coordinates ha (embed ha u) = (smoothCore ha).incl (pull ha u) :=
  (isometry_exists ha).choose_spec u

theorem forms_match (ha : a ∈ Ioo (0:ℝ) 1) (E : ℝ) (x y : CartesianH1 ha) :
    closedForm ha E x y = h1Form ha E (coordinates ha x) (coordinates ha y) := by
  obtain ⟨u,hu⟩ := (grad ha).dense (total ha) x
  obtain ⟨v,hv⟩ := (grad ha).dense (total ha) y
  change Tendsto (fun n => embed ha (u n)) atTop (𝓝 x) at hu
  change Tendsto (fun n => embed ha (v n)) atTop (𝓝 y) at hv
  have hc := (((grad ha).form_cont (total ha) E).tendsto (x,y)).comp (hu.prodMk_nhds hv)
  have hp := (((smoothCore ha).cont E).tendsto (coordinates ha x,coordinates ha y)).comp
    (((coordinates ha).continuous.continuousAt.tendsto.comp hu).prodMk_nhds
      ((coordinates ha).continuous.continuousAt.tendsto.comp hv))
  have he : ∀ n, closedForm ha E (embed ha (u n)) (embed ha (v n)) =
      h1Form ha E (coordinates ha (embed ha (u n))) (coordinates ha (embed ha (v n))) := by
    intro n
    rw [restrict_closed,coordinates_embed,coordinates_embed,(smoothCore ha).restrict,area_energy ha]
  exact tendsto_nhds_unique hc (hp.congr' (Eventually.of_forall fun n => (he n).symm))

end PlanarAnnulus.Cartesian
end
end

-- CartesianSpectrum.lean
section


/-!
Cartesian Courant–Fischer values. The energy and mass use Lebesgue
integration on the Euclidean annulus and extend to its energy completion.
There is no extra constraint on a trial plane.
-/
noncomputable section
open Set Filter Topology Real MeasureTheory
open scoped RealInnerProductSpace
namespace PlanarAnnulus.Cartesian
open PlanarAnnulus.Fourier

variable {a : ℝ} {ha : a ∈ Ioo (0:ℝ) 1}

def energy (x : CartesianH1 ha) := ‖x.val.1‖^2
def mass (x : CartesianH1 ha) := ‖x.val.2‖^2 - energy x
def quotient (x : CartesianH1 ha) := energy x / mass x

theorem diagonal_value (x : CartesianH1 ha) (E : ℝ) :
    closedForm ha E x x = energy x - E * mass x := by
  change (1+E)*⟪x.val.1,x.val.1⟫ - E*⟪x.val.2,x.val.2⟫ = _
  rw [real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq]
  unfold mass energy
  ring

theorem energy_match (x : CartesianH1 ha) :
    energy x = dirichletEnergy (coordinates ha x) := by
  have h := forms_match ha 0 x x
  rwa [diagonal_value,h1_self,zero_mul,zero_mul,sub_zero,sub_zero] at h

theorem mass_match (x : CartesianH1 ha) :
    mass x = massL2 (coordinates ha x) := by
  have h := forms_match ha (-1) x x
  rw [diagonal_value,h1_self,energy_match] at h
  linarith only [h]

theorem mass_pos {x : CartesianH1 ha} (hx : x ≠ 0) : 0 < mass x := by
  rw [mass_match]
  apply massL2_pos
  exact fun h => hx ((coordinates ha).injective (h.trans (map_zero (coordinates ha)).symm))

theorem quotient_match (x : CartesianH1 ha) : quotient x = rayleigh (coordinates ha x) := by
  rw [quotient,energy_match,mass_match]
  rfl

theorem cartesian_energy (ha : a ∈ Ioo (0:ℝ) 1) (u : tests a) :
    energy (embed ha u) =
    (∫ z in interiorBand a, (u.val.2.1 z)^2 + (u.val.2.2 z)^2) / (2*π) := by
  have h := restrict_closed ha 0 u u
  rw [diagonal_value,zero_mul,sub_zero] at h
  simpa only [integralForm,integrand,zero_mul,sub_zero,pow_two] using h

theorem cartesian_mass (ha : a ∈ Ioo (0:ℝ) 1) (u : tests a) :
    mass (embed ha u) = (∫ z in interiorBand a, (u.val.1 z)^2) / (2*π) := by
  rw [mass_match,coordinates_embed,mass_smooth]
  have hg : ContinuousOn (fun z => (u.val.1 z)^2) (band a) := (regular u).val.pow 2
  rw [area_formula ha _ hg,← intervalIntegral.integral_div]
  rfl

section
variable {X Y : Type} [AddCommGroup X] [Module ℝ X] [AddCommGroup Y] [Module ℝ Y]

def planes (F : X → ℝ) (k : ℕ) : Set ℝ :=
  {E | ∃ u : Fin (k+1) → X, LinearIndependent ℝ u ∧
      ∀ x ∈ Submodule.span ℝ (Set.range u), x ≠ 0 → F x ≤ E}

theorem planes_map (F : X → ℝ) (G : Y → ℝ) (L : X →ₗ[ℝ] Y)
    (hi : Function.Injective L) (hq : ∀ x, F x = G (L x)) (k : ℕ) :
    planes F k ⊆ planes G k := by
  rintro E ⟨u,hu,h⟩
  refine ⟨L ∘ u,hu.map' L (LinearMap.ker_eq_bot.mpr hi),?_⟩
  intro y hy hn
  rw [Set.range_comp,← Submodule.map_span] at hy
  obtain ⟨x,hx,rfl⟩ := hy
  rw [← hq]
  exact h x hx (fun hz => hn (by rw [hz,map_zero]))

end

theorem planes_eq (ha : a ∈ Ioo (0:ℝ) 1) (k : ℕ) :
    planes (@quotient a ha) k = planes (@rayleigh a ha) k := by
  let T := coordinates ha
  have he (y : H1 ha) : rayleigh y = quotient (T.symm y) := by
    rw [quotient_match]
    change rayleigh y = rayleigh (T (T.symm y))
    rw [T.apply_symm_apply]
  exact Subset.antisymm
    (planes_map _ _ T.toLinearEquiv.toLinearMap T.injective quotient_match k)
    (planes_map _ _ T.symm.toLinearEquiv.toLinearMap T.symm.injective he k)

/-- All dimensions are counted from the zero mode and include multiplicities. -/
def levels (a : ℝ) : ℕ → ℝ :=
  if ha : a ∈ Ioo 0 1 then fun k => sInf (planes (@quotient a ha) k) else 0

theorem cartesian_minmax (ha : a ∈ Ioo (0:ℝ) 1) (k : ℕ) :
    IsGLB {E | ∃ u : Fin (k+1) → CartesianH1 ha, LinearIndependent ℝ u ∧
      ∀ x ∈ Submodule.span ℝ (Set.range u), x ≠ 0 → energy x / mass x ≤ E}
      (Annulus.ν a k) := by
  change IsGLB (planes (@quotient a ha) k) _
  rw [planes_eq]
  exact Annulus.full_rayleigh ha k

/-- Equality of two independently defined variational spectra. -/
theorem levels_eq : levels = Annulus.ν := by
  funext r k
  by_cases h : r ∈ Ioo (0:ℝ) 1
  · rw [levels,dite_eq_left h]
    have he : IsGLB (planes (@quotient r h) k) (Annulus.ν r k) := cartesian_minmax h k
    exact he.csInf_eq he.nonempty
  · rw [levels,dite_eq_right h,Annulus.ν,sobolev,dite_eq_right h]

end PlanarAnnulus.Cartesian
end
end

-- CartesianConsequences.lean
section


/-!
Sharp inequalities for the Courant–Fischer sequence of the Cartesian form.
Only the positive levels are used for the correction. For the counting
function the level at zero is included and the threshold is strict.
-/
noncomputable section
open Set Filter Topology
namespace PlanarAnnulus.Cartesian
open Disk SecondDisk

theorem higher {a : ℝ} (ha : a ∈ Ioo 0 1) {k : ℕ} (hk : 2 ≤ k) :
    (1-a^2) * levels a k < 4*(k:ℝ) - (17/20)*Real.sqrt k := by
  rw [levels_eq]
  exact Annulus.higher ha hk

theorem first_eight {a : ℝ} (ha : a ∈ Ioo 0 1) {k : ℕ} (hk : 2 ≤ k) (he : k ≤ 8) :
    (1-a^2) * levels a k < 4*(k:ℝ) - (21/20)*Real.sqrt k := by
  rw [levels_eq]
  exact Annulus.first_eight ha hk he

theorem sharp :
    IsGLB {x | ∃ a ∈ Ioo (0:ℝ) 1, ∃ k : ℕ, 1 ≤ k ∧
      x = (4*(k:ℝ)-(1-a^2)*levels a k)/Real.sqrt k} (4-alpha^2) := by
  rw [levels_eq]
  exact Annulus.sharp

theorem strict {a : ℝ} (ha : a ∈ Ioo 0 1) {k : ℕ} (hk : 1 ≤ k) :
    4-alpha^2 < (4*(k:ℝ)-(1-a^2)*levels a k)/Real.sqrt k := by
  rw [levels_eq]
  exact Annulus.strict ha hk

theorem iff_approach {r : ℕ → ℝ} {k : ℕ → ℕ}
    (hr : ∀ n, r n ∈ Ioo 0 1) (hk : ∀ n, 1 ≤ k n) :
    Tendsto (fun n => (4*(k n:ℝ)-(1-(r n)^2)*levels (r n) (k n))/Real.sqrt (k n))
      atTop (𝓝 (4-alpha^2)) ↔ (∀ᶠ n in atTop, k n = 1) ∧ Tendsto r atTop (𝓝 0) := by
  rw [levels_eq]
  exact Annulus.iff_approach hr hk

def excess (a E : ℝ) : ℝ := ({k | levels a k < E}.ncard : ℝ) - (1-a^2)*E/4

theorem excess_eq : excess = Annulus.difference := by
  unfold excess Annulus.difference
  rw [levels_eq]

theorem unique_minimum {a : ℝ} (ha : a ∈ Ioo 0 1) :
    0 < levels a 1 ∧ excess a (levels a 1) = 1-(1-a^2)*levels a 1/4 ∧
    ∀ E : ℝ, 0 < E → E ≠ levels a 1 → excess a (levels a 1) < excess a E := by
  rw [levels_eq,excess_eq]
  exact Annulus.unique_minimum ha

theorem optimal_additive :
    IsGLB {x | ∃ a ∈ Ioo (0:ℝ) 1, ∃ E : ℝ, 0 < E ∧ x = excess a E}
      (1-alpha^2/4) := by
  rw [excess_eq]
  exact Annulus.optimal_additive

theorem additive_iff {r E : ℕ → ℝ} (hr : ∀ n, r n ∈ Ioo 0 1) (hE : ∀ n, 0 < E n) :
    Tendsto (fun n => excess (r n) (E n)) atTop (𝓝 (1-alpha^2/4)) ↔
      (∀ᶠ n in atTop, E n ≤ levels (r n) 1) ∧ Tendsto E atTop (𝓝 (alpha^2)) ∧
        Tendsto r atTop (𝓝 0) := by
  rw [levels_eq,excess_eq]
  exact Annulus.additive_iff hr hE

theorem second_pair {a : ℝ} (ha : a ∈ Ioo 0 1) :
    levels a 1 = levels a 2 ∧ levels a 1 < levels a 3 ∧ levels a 3 = levels a 4 ∧
    beta^2-248*a^4 ≤ levels a 3 ∧ levels a 3 ≤ beta^2 := by
  rw [levels_eq]
  exact Annulus.second_pair ha

theorem after_first {a E : ℝ} (ha : a ∈ Ioo 0 1) (he : levels a 1 < E) :
    3-beta^2/4 < excess a E := by
  rw [levels_eq] at he
  rw [excess_eq]
  exact Annulus.after_first ha he

theorem sharp_after_first :
    IsGLB {x | ∃ a ∈ Ioo (0:ℝ) 1, ∃ E : ℝ, levels a 1 < E ∧ x = excess a E}
      (3-beta^2/4) := by
  rw [levels_eq,excess_eq]
  exact Annulus.sharp_after_first

theorem after_first_iff {r E : ℕ → ℝ}
    (hr : ∀ n, r n ∈ Ioo 0 1) (hE : ∀ n, levels (r n) 1 < E n) :
    Tendsto (fun n => excess (r n) (E n)) atTop (𝓝 (3-beta^2/4)) ↔
      (∀ᶠ n in atTop, {k | levels (r n) k < E n}.ncard = 3) ∧
        Tendsto E atTop (𝓝 (beta^2)) ∧ Tendsto r atTop (𝓝 0) := by
  rw [levels_eq] at hE
  rw [levels_eq,excess_eq]
  exact Annulus.after_first_iff hr hE

theorem second_quadratic :
    Tendsto (fun a => (excess a (levels a 3) - (3-beta^2/4))/a^2)
      (𝓝[>] (0:ℝ)) (𝓝 (beta^2/4)) := by
  rw [levels_eq,excess_eq]
  exact Annulus.second_quadratic

theorem half_competitor :
    levels (1/2) 1 < levels (1/2) 3 ∧ levels (1/2) 3 < 79/2 ∧
    excess (1/2) (79/2) + 1/32 < excess (1/2) (levels (1/2) 3) := by
  rw [levels_eq,excess_eq]
  exact Annulus.half_competitor

def secondRadii : Set ℝ :=
  {a | a ∈ Ioo 0 1 ∧ ∀ E : ℝ, levels a 1 < E → E ≠ levels a 3 →
    excess a (levels a 3) < excess a E}

theorem secondRadii_eq : secondRadii = Annulus.secondRadii := by
  unfold secondRadii Annulus.secondRadii
  rw [levels_eq,excess_eq]

theorem outer_ranges {a : ℝ} (ha : a ∈ Ioo 0 1) (hr : a ≤ 1/10 ∨ 25/26 ≤ a) :
    a ∈ secondRadii := by
  rw [secondRadii_eq]
  exact Annulus.outer_ranges ha hr

theorem disconnected : ¬ IsPreconnected secondRadii := by
  rw [secondRadii_eq]
  exact fun h => Annulus.secondRadii_not_interval h.ordConnected

end PlanarAnnulus.Cartesian
end
end

-- CartesianTrials.lean
section


/-!
A characterization by ordinary Lebesgue integrals alone. Compactness is
needed only on the unit sphere of the finite coefficient space. Thus strict
cutoffs, including at repeated levels, require no attainment hypothesis in
the infinite-dimensional space.
-/
noncomputable section
open Real Set Filter Topology MeasureTheory
namespace PlanarAnnulus.Cartesian
open PlanarAnnulus.Fourier

variable {a : ℝ} {ha : a ∈ Ioo (0:ℝ) 1} {E : ℝ} {k : ℕ}

def gradIntegral (u : tests a) :=
  ∫ z in interiorBand a, (u.val.2.1 z)^2 + (u.val.2.2 z)^2

def squareIntegral (u : tests a) := ∫ z in interiorBand a, (u.val.1 z)^2

theorem norm_identity (x : CartesianH1 ha) : energy x + mass x = ‖x‖^2 := by
  rw [energy_match,mass_match,energy_mass_norm,(coordinates ha).norm_map]

theorem integral_quotient (ha : a ∈ Ioo (0:ℝ) 1) (u : tests a) :
    quotient (embed ha u) = gradIntegral u / squareIntegral u := by
  rw [quotient,cartesian_energy,cartesian_mass,div_div_eq_mul_div,
    div_mul_cancel₀ _ (by positivity : (2:ℝ)*π ≠ 0)]
  rfl

theorem integral_lt (ha : a ∈ Ioo (0:ℝ) 1) (u : tests a) :
    gradIntegral u < E * squareIntegral u ↔ closedForm ha E (embed ha u) (embed ha u) < 0 := by
  rw [diagonal_value,sub_neg,cartesian_energy,cartesian_mass,← mul_div_assoc,
    div_lt_div_iff_of_pos_right (by positivity : (0:ℝ) < 2*π)]
  rfl

theorem quotient_scale (c : ℝ) (hc : c ≠ 0) (x : CartesianH1 ha) :
    quotient (c • x) = quotient x := by
  have h1 : energy (c • x) = ‖c‖^2 * energy x := by
    change ‖c • x.val.1‖^2 = _
    rw [norm_smul,mul_pow]
    rfl
  have h2 : mass (c • x) = ‖c‖^2 * mass x := by
    rw [mass,h1,mass,mul_sub]
    change ‖c • x.val.2‖^2 - _ = _
    rw [norm_smul,mul_pow]
  rw [quotient,h1,h2,mul_div_mul_left _ _ (pow_ne_zero 2 (norm_ne_zero_iff.mpr hc))]
  rfl

theorem strict_subspace (ha : a ∈ Ioo (0:ℝ) 1) (v : Fin (k+1) → CartesianH1 ha)
    (h : ∀ c : Fin (k+1) → ℝ, c ≠ 0 →
      closedForm ha E (∑ i, c i • v i) (∑ i, c i • v i) < 0) : levels a k < E := by
  let L (c : Fin (k+1) → ℝ) := ∑ i, c i • v i
  have hn (c : Fin (k+1) → ℝ) (hc : c ≠ 0) : L c ≠ 0 := by
    intro hz
    have ht : closedForm ha E (L c) (L c) < 0 := h c hc
    rw [hz,map_zero] at ht
    exact lt_irrefl _ ht
  have hi : LinearIndependent ℝ v := by
    refine Fintype.linearIndependent_iff.mpr ?_
    intro c hc i
    have hz : c = 0 := by_contra fun hne => hn _ hne hc
    exact congrFun hz i
  let S := Metric.sphere (0 : Fin (k+1) → ℝ) 1
  have hS {c} (hc : c ∈ S) : c ≠ (0 : Fin (k+1) → ℝ) := by
    rintro rfl
    exact zero_ne_one (by simpa only [S,Metric.mem_sphere,dist_self] using hc)
  have hs : S.Nonempty := by
    refine ⟨1,?_⟩
    rw [show S = Metric.sphere 0 1 from rfl,Metric.mem_sphere,dist_zero_right,norm_one]
  have hL : Continuous L := by
    unfold L
    exact continuous_finsetSum _ fun i _ => (continuous_apply i).smul continuous_const
  have he : Continuous (fun x : CartesianH1 ha => energy x) :=
    continuous_subtype_val.fst.norm.pow 2
  have hm : Continuous (fun x : CartesianH1 ha => mass x) :=
    (continuous_subtype_val.snd.norm.pow 2).sub he
  have hQ : ContinuousOn (fun c => quotient (L c)) S :=
    (he.comp hL).continuousOn.div (hm.comp hL).continuousOn fun c hc =>
      (mass_pos (hn c (hS hc))).ne'
  obtain ⟨c,hc,hmax⟩ := (isCompact_sphere _ _).exists_isMaxOn hs hQ
  have hu : quotient (L c) < E := by
    have ht : closedForm ha E (L c) (L c) < 0 := h _ (hS hc)
    rw [diagonal_value,sub_neg] at ht
    exact (div_lt_iff₀ (mass_pos (hn c (hS hc)))).mpr ht
  rw [levels_eq]
  refine lt_of_le_of_lt ((cartesian_minmax ha k).1 ⟨v,hi,?_⟩) hu
  intro x hx hx0
  obtain ⟨b,hb⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp hx
  have hb0 : b ≠ 0 := by
    rintro rfl
    exact hx0 (by simpa using hb.symm)
  have hbn := norm_ne_zero_iff.mpr hb0
  have hbs : ‖b‖⁻¹ • b ∈ S := by
    rw [show S = Metric.sphere 0 1 from rfl,Metric.mem_sphere,dist_zero_right,norm_smul,
      Real.norm_eq_abs,abs_inv,abs_norm,inv_mul_cancel₀ hbn]
  have hm' : quotient (L (‖b‖⁻¹ • b)) ≤ quotient (L c) := hmax hbs
  have hh : L (‖b‖⁻¹ • b) = ‖b‖⁻¹ • x := by
    rw [← hb,Finset.smul_sum]
    simp only [L,Pi.smul_apply,smul_assoc]
  rw [hh,quotient_scale _ (inv_ne_zero hbn)] at hm'
  exact hm'

/-- A plane of Cartesian tests with a strictly negative shifted energy.
Independence is forced by the strict inequality for every nonzero coefficient
vector, so zero-mass combinations cannot witness this predicate. -/
def below (a : ℝ) (k : ℕ) (E : ℝ) : Prop :=
  ∃ u : Fin (k+1) → tests a, ∀ c : Fin (k+1) → ℝ, c ≠ 0 →
    gradIntegral (∑ i, c i • u i) < E * squareIntegral (∑ i, c i • u i)

theorem below_iff (ha : a ∈ Ioo (0:ℝ) 1) : below a k E ↔ levels a k < E := by
  constructor
  · rintro ⟨u,hu⟩
    apply strict_subspace ha (fun i => embed ha (u i))
    intro c hc
    simpa only [map_sum,map_smul] using (integral_lt ha _).mp (hu c hc)
  · intro h
    rw [levels_eq] at h
    have hn : E ∉ fullLower (h1Form ha) k :=
      fun he => h.not_ge ((sobolev_lub radial_estimate ha k).1 he)
    obtain ⟨v,hv⟩ := (smoothCore ha).negative hn (le_refl (k+1))
    choose u hu using fun i => pull_on_core ha (v i)
    have hid (i j) : closedForm ha E (embed ha (u i)) (embed ha (u j)) =
        neumannForm ha E (v i) (v j) := by
      rw [forms_match,coordinates_embed,coordinates_embed,hu,hu,(smoothCore ha).restrict]
    have hb : Negative (closedForm ha E) (fun i => embed ha (u i)) :=
      ⟨fun i => (hid i i).trans_lt (hv.1 i), fun i j hij => (hid i j).trans (hv.2 i j hij)⟩
    refine ⟨u,?_⟩
    intro c hc
    obtain ⟨i,hi⟩ := Function.ne_iff.mp hc
    rw [integral_lt ha,map_sum]
    simp only [map_smul]
    exact negative_sum hb c hi

theorem test_threshold (ha : a ∈ Ioo (0:ℝ) 1) (k : ℕ) :
    IsGLB {E | below a k E} (levels a k) := by
  rw [show {E | below a k E} = Ioi (levels a k) from Set.ext fun _ => below_iff ha]
  exact isGLB_Ioi

theorem count_test_planes (ha : a ∈ Ioo (0:ℝ) 1) (E : ℝ) :
    excess a E = ({k | below a k E}.ncard : ℝ) - (1-a^2)*E/4 := by
  rw [excess,show {k | below a k E} = {k | levels a k < E} from Set.ext fun _ => below_iff ha]

end PlanarAnnulus.Cartesian
end
end

-- CartesianScale.lean
section


/-!
The Euclidean annulus with outer radius R. The pullback rescales both
Cartesian derivatives. Their squared integral is unchanged in dimension two,
whereas the mass integral on the physical annulus acquires a factor R².
-/
noncomputable section
open Set Real MeasureTheory
open scoped Pointwise
namespace PlanarAnnulus.Cartesian
open PlanarAnnulus.Fourier

variable {r R : ℝ}

def shell (r R : ℝ) : Set Plane := {p | √(p.1^2+p.2^2) ∈ Ioo r R}
def closedShell (r R : ℝ) : Set Plane := {p | √(p.1^2+p.2^2) ∈ Icc r R}

def rescale (t : ℝ) : Triple →ₗ[ℝ] Triple where
  toFun := fun u => (fun p => u.1 (t • p),fun p => t * u.2.1 (t • p),
    fun p => t * u.2.2 (t • p))
  map_add' := by
    intro u v
    ext p <;> simp [mul_add]
  map_smul' := by
    intro c u
    ext p <;> simp [smul_eq_mul,mul_left_comm]

theorem rescale_inverse (hR : 0 < R) (u : Triple) : rescale R (rescale R⁻¹ u) = u := by
  ext p <;> simp [rescale,inv_smul_smul₀ hR.ne',hR.ne']

theorem regular_rescale {S T : Set Plane} {u : Triple} {t : ℝ} (hu : RegularOn T u)
    (h : MapsTo (fun p => t • p) S T) : RegularOn S (rescale t u) := by
  let L : Plane →L[ℝ] Plane := t • ContinuousLinearMap.id ℝ Plane
  have hl : ContinuousOn (fun p : Plane => t • p) S := L.continuous.continuousOn
  refine ⟨hu.val.comp hl h,continuousOn_const.mul (hu.first.comp hl h),
    continuousOn_const.mul (hu.second.comp hl h),?_⟩
  intro p hp
  have hd := (hu.gradient _ (h hp)).comp p (L.hasFDerivAt.hasFDerivWithinAt) h
  refine hd.congr_fderiv ?_
  apply ContinuousLinearMap.ext
  intro q
  change row _ _ (t • q) = row (t * u.2.1 (t • p)) (t * u.2.2 (t • p)) q
  simp only [row_at,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
  ring

theorem radius_scale (hR : 0 < R) (p : Plane) :
    √((R • p).1^2 + (R • p).2^2) = R * √(p.1^2+p.2^2) := by
  simp only [Prod.smul_fst,Prod.smul_snd,smul_eq_mul,mul_pow,← mul_add]
  rw [Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq hR.le]

theorem membership (hR : 0 < R) (p : Plane) :
    R • p ∈ closedShell r R ↔ p ∈ band (r/R) := by
  change √((R • p).1^2 + (R • p).2^2) ∈ Icc r R ↔ _
  rw [radius_scale hR]
  change r ≤ R * _ ∧ R * _ ≤ R ↔ r/R ≤ √(p.1^2+p.2^2) ∧ √(p.1^2+p.2^2) ≤ 1
  rw [div_le_iff₀ hR,mul_comm _ R,mul_le_iff_le_one_right hR]

theorem shell_scale (hR : 0 < R) : R • interiorBand (r/R) = shell r R := by
  ext p
  rw [mem_smul_set_iff_inv_smul_mem₀ hR.ne']
  have hm (q : Plane) : q ∈ interiorBand (r/R) ↔ R • q ∈ shell r R := by
    change _ ↔ √((R • q).1^2 + (R • q).2^2) ∈ Ioo r R
    rw [radius_scale hR]
    change r/R < √(q.1^2+q.2^2) ∧ √(q.1^2+q.2^2) < 1 ↔ r < R * _ ∧ R * _ < R
    rw [div_lt_iff₀ hR,mul_comm _ R,mul_lt_iff_lt_one_right hR]
  rw [hm,smul_inv_smul₀ hR.ne']

theorem scale_integral (hR : 0 < R) (f : Plane → ℝ) :
    R^2 * (∫ p in interiorBand (r/R), f (R • p)) = ∫ p in shell r R, f p := by
  have hrk : Module.finrank ℝ Plane = 2 := by
    rw [Module.finrank_prod,Module.finrank_self]
  rw [Measure.setIntegral_comp_smul_of_pos volume f _ hR,hrk,shell_scale hR,
    smul_eq_mul,mul_inv_cancel_left₀ (pow_ne_zero 2 hR.ne')]

def gradientArea (r R : ℝ) (u : Triple) :=
  ∫ p in shell r R, (u.2.1 p)^2 + (u.2.2 p)^2
def massArea (r R : ℝ) (u : Triple) := ∫ p in shell r R, (u.1 p)^2

theorem scale_both (hR : 0 < R) (u : Triple) :
    gradientArea (r/R) 1 (rescale R u) = gradientArea r R u ∧
    R^2 * massArea (r/R) 1 (rescale R u) = massArea r R u := by
  constructor
  · refine Eq.trans ?_ (scale_integral hR (r:=r) (fun p => (u.2.1 p)^2 + (u.2.2 p)^2))
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with p
    change (R * u.2.1 (R • p))^2 + (R * u.2.2 (R • p))^2 = _
    ring
  · exact scale_integral hR (fun p => (u.1 p)^2)

end PlanarAnnulus.Cartesian
end
end

-- CartesianPhysical.lean
section


/-!
A strict test on an arbitrary annulus stated entirely in Cartesian variables.
The cutoffs are exact. The conclusion uses the radius ratio only after the
independent definition by actual integrals on the physical domain.
-/
noncomputable section
open Set Real
namespace PlanarAnnulus.Cartesian
open PlanarAnnulus.Fourier

variable {r R E : ℝ} {k : ℕ}

def trial (r R : ℝ) (k : ℕ) (E : ℝ) : Prop :=
  ∃ u : Fin (k+1) → Triple, (∀ i, RegularOn (closedShell r R) (u i)) ∧
    ∀ c : Fin (k+1) → ℝ, c ≠ 0 →
      gradientArea r R (∑ i, c i • u i) < E * massArea r R (∑ i, c i • u i)

theorem linear_test (hR : 0 < R) (u : Fin (k+1) → Triple)
    (v : Fin (k+1) → tests (r/R)) (hv : ∀ i, rescale R (u i) = (v i).val)
    (c : Fin (k+1) → ℝ) :
    gradientArea r R (∑ i, c i • u i) < E * massArea r R (∑ i, c i • u i) ↔
    gradIntegral (∑ i, c i • v i) < E * R^2 * squareIntegral (∑ i, c i • v i) := by
  have he : rescale R (∑ i, c i • u i) = (∑ i, c i • v i).val := by
    change _ = (tests (r/R)).subtype (∑ i, c i • v i)
    rw [map_sum,map_sum]
    simp only [map_smul,hv]
    rfl
  obtain ⟨hx,hy⟩ := scale_both (r:=r) hR (∑ i, c i • u i)
  rw [he] at hx hy
  rw [← hx,← hy,mul_assoc]
  rfl

theorem trial_iff (hR : 0 < R) : trial r R k E ↔ below (r/R) k (E * R^2) := by
  constructor
  · rintro ⟨u,hu,hn⟩
    have hp : MapsTo (fun z => R • z) (band (r/R)) (closedShell r R) :=
      fun z hz => (membership hR z).mpr hz
    let v : Fin (k+1) → tests (r/R) := fun i => ⟨rescale R (u i),regular_rescale (hu i) hp⟩
    exact ⟨v,fun c hc => (linear_test hR u v (fun _ => rfl) c).mp (hn c hc)⟩
  · rintro ⟨v,hv⟩
    have hp : MapsTo (fun z => R⁻¹ • z) (closedShell r R) (band (r/R)) := by
      intro z hz
      rw [← membership hR,smul_inv_smul₀ hR.ne']
      exact hz
    let u (i : Fin (k+1)) := rescale R⁻¹ (v i).val
    have he : ∀ i, rescale R (u i) = (v i).val := fun i => rescale_inverse hR _
    exact ⟨u, fun i => regular_rescale (regular (v i)) hp,
      fun c hc => (linear_test hR u v he c).mpr (hv c hc)⟩

def physical (r R : ℝ) (k : ℕ) := sInf {E | trial r R k E}

theorem trial_cutoff (hr : 0 < r) (hrR : r < R) :
    trial r R k E ↔ levels (r/R) k / R^2 < E := by
  rw [trial_iff (hr.trans hrR),below_iff (ratio_valid hr hrR),
    div_lt_iff₀ (sq_pos_of_pos (hr.trans hrR))]

theorem physical_eq (hr : 0 < r) (hrR : r < R) (k : ℕ) :
    physical r R k = levels (r/R) k / R^2 := by
  rw [physical,show {E | trial r R k E} = Ioi (levels (r/R) k / R^2)
    from Set.ext fun _ => trial_cutoff hr hrR,csInf_Ioi]

theorem physical_cutoff (hr : 0 < r) (hrR : r < R) : trial r R k E ↔ physical r R k < E := by
  rw [physical_eq hr hrR,trial_cutoff hr hrR]

theorem physical_index (hr : 0 < r) (hrR : r < R) (k : ℕ) :
    (R^2-r^2)*physical r R k = (1-(r/R)^2)*levels (r/R) k := by
  rw [physical_eq hr hrR]
  have hR := hr.trans hrR
  field_simp

theorem physical_higher (hr : 0 < r) (hrR : r < R) (hk : 2 ≤ k) :
    (R^2-r^2)*physical r R k < 4*(k:ℝ)-(17/20)*Real.sqrt k := by
  rw [physical_index hr hrR]
  exact higher (ratio_valid hr hrR) hk

theorem physical_first_eight (hr : 0 < r) (hrR : r < R) (hk : 2 ≤ k) (he : k ≤ 8) :
    (R^2-r^2)*physical r R k < 4*(k:ℝ)-(21/20)*Real.sqrt k := by
  rw [physical_index hr hrR]
  exact first_eight (ratio_valid hr hrR) hk he

theorem physical_excess (hr : 0 < r) (hrR : r < R) (E : ℝ) :
    ({k | physical r R k < E}.ncard : ℝ) - (R^2-r^2)*E/4 = excess (r/R) (E*R^2) := by
  have hR := hr.trans hrR
  have he : {k | physical r R k < E} = {k | levels (r/R) k < E*R^2} := by
    ext k
    simp only [Set.mem_ofPred_eq,physical_eq hr hrR,div_lt_iff₀ (sq_pos_of_pos hR)]
  rw [he,excess]
  congr 1
  field_simp

end PlanarAnnulus.Cartesian
end
end

-- Check every theorem in this unit.
#print axioms PlanarAnnulus.Cartesian.polar_radius
#print axioms PlanarAnnulus.Cartesian.image_band
#print axioms PlanarAnnulus.Cartesian.area_formula
#print axioms PlanarAnnulus.Cartesian.row_at
#print axioms PlanarAnnulus.Cartesian.jac_at
#print axioms PlanarAnnulus.Cartesian.point_cont
#print axioms PlanarAnnulus.Cartesian.jac_injective
#print axioms PlanarAnnulus.Cartesian.recover_r
#print axioms PlanarAnnulus.Cartesian.recover_t
#print axioms PlanarAnnulus.Cartesian.recover_row
#print axioms PlanarAnnulus.Cartesian.point_norm_sq
#print axioms PlanarAnnulus.Cartesian.point_mem
#print axioms PlanarAnnulus.Cartesian.point_seam
#print axioms PlanarAnnulus.Cartesian.along_fiber
#print axioms PlanarAnnulus.Cartesian.row_sum
#print axioms PlanarAnnulus.Cartesian.row_scale
#print axioms PlanarAnnulus.Cartesian.regular
#print axioms PlanarAnnulus.Cartesian.radial_velocity
#print axioms PlanarAnnulus.Cartesian.angular_velocity
#print axioms PlanarAnnulus.Cartesian.smooth_pull
#print axioms PlanarAnnulus.Cartesian.rectangle_increment
#print axioms PlanarAnnulus.Cartesian.rectangle_derivative
#print axioms PlanarAnnulus.Cartesian.descend_eventually
#print axioms PlanarAnnulus.Cartesian.descend_cont
#print axioms PlanarAnnulus.Cartesian.parameter_displacement
#print axioms PlanarAnnulus.Cartesian.descend_deriv
#print axioms PlanarAnnulus.Cartesian.lift_field
#print axioms PlanarAnnulus.Cartesian.lift_gradients
#print axioms PlanarAnnulus.Cartesian.lifted_gradient
#print axioms PlanarAnnulus.Cartesian.reconstruct
#print axioms PlanarAnnulus.Cartesian.identify
#print axioms PlanarAnnulus.Cartesian.integrand_cont
#print axioms PlanarAnnulus.Cartesian.rotated_dot
#print axioms PlanarAnnulus.Cartesian.density_identity
#print axioms PlanarAnnulus.Cartesian.area_energy
#print axioms PlanarAnnulus.Cartesian.bilinear_eq
#print axioms PlanarAnnulus.Cartesian.restrict_closed
#print axioms PlanarAnnulus.Cartesian.norm_embed
#print axioms PlanarAnnulus.Cartesian.pull_on_core
#print axioms PlanarAnnulus.Cartesian.image_dense
#print axioms PlanarAnnulus.Cartesian.image_norm
#print axioms PlanarAnnulus.Cartesian.isometry_exists
#print axioms PlanarAnnulus.Cartesian.coordinates_embed
#print axioms PlanarAnnulus.Cartesian.forms_match
#print axioms PlanarAnnulus.Cartesian.diagonal_value
#print axioms PlanarAnnulus.Cartesian.energy_match
#print axioms PlanarAnnulus.Cartesian.mass_match
#print axioms PlanarAnnulus.Cartesian.mass_pos
#print axioms PlanarAnnulus.Cartesian.quotient_match
#print axioms PlanarAnnulus.Cartesian.cartesian_energy
#print axioms PlanarAnnulus.Cartesian.cartesian_mass
#print axioms PlanarAnnulus.Cartesian.planes_map
#print axioms PlanarAnnulus.Cartesian.planes_eq
#print axioms PlanarAnnulus.Cartesian.cartesian_minmax
#print axioms PlanarAnnulus.Cartesian.levels_eq
#print axioms PlanarAnnulus.Cartesian.higher
#print axioms PlanarAnnulus.Cartesian.first_eight
#print axioms PlanarAnnulus.Cartesian.sharp
#print axioms PlanarAnnulus.Cartesian.strict
#print axioms PlanarAnnulus.Cartesian.iff_approach
#print axioms PlanarAnnulus.Cartesian.excess_eq
#print axioms PlanarAnnulus.Cartesian.unique_minimum
#print axioms PlanarAnnulus.Cartesian.optimal_additive
#print axioms PlanarAnnulus.Cartesian.additive_iff
#print axioms PlanarAnnulus.Cartesian.second_pair
#print axioms PlanarAnnulus.Cartesian.after_first
#print axioms PlanarAnnulus.Cartesian.sharp_after_first
#print axioms PlanarAnnulus.Cartesian.after_first_iff
#print axioms PlanarAnnulus.Cartesian.second_quadratic
#print axioms PlanarAnnulus.Cartesian.half_competitor
#print axioms PlanarAnnulus.Cartesian.secondRadii_eq
#print axioms PlanarAnnulus.Cartesian.outer_ranges
#print axioms PlanarAnnulus.Cartesian.disconnected
#print axioms PlanarAnnulus.Cartesian.norm_identity
#print axioms PlanarAnnulus.Cartesian.integral_quotient
#print axioms PlanarAnnulus.Cartesian.integral_lt
#print axioms PlanarAnnulus.Cartesian.quotient_scale
#print axioms PlanarAnnulus.Cartesian.strict_subspace
#print axioms PlanarAnnulus.Cartesian.below_iff
#print axioms PlanarAnnulus.Cartesian.test_threshold
#print axioms PlanarAnnulus.Cartesian.count_test_planes
#print axioms PlanarAnnulus.Cartesian.rescale_inverse
#print axioms PlanarAnnulus.Cartesian.regular_rescale
#print axioms PlanarAnnulus.Cartesian.radius_scale
#print axioms PlanarAnnulus.Cartesian.membership
#print axioms PlanarAnnulus.Cartesian.shell_scale
#print axioms PlanarAnnulus.Cartesian.scale_integral
#print axioms PlanarAnnulus.Cartesian.scale_both
#print axioms PlanarAnnulus.Cartesian.linear_test
#print axioms PlanarAnnulus.Cartesian.trial_iff
#print axioms PlanarAnnulus.Cartesian.trial_cutoff
#print axioms PlanarAnnulus.Cartesian.physical_eq
#print axioms PlanarAnnulus.Cartesian.physical_cutoff
#print axioms PlanarAnnulus.Cartesian.physical_index
#print axioms PlanarAnnulus.Cartesian.physical_higher
#print axioms PlanarAnnulus.Cartesian.physical_first_eight
#print axioms PlanarAnnulus.Cartesian.physical_excess
