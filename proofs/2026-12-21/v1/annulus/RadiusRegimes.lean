import AfterAnnulus

set_option maxHeartbeats 1800000

-- ThinReturn.lean
section


/-!
# Return of the second positive level for thin annuli
When a ≥ 25/26 the angular family suffices through rank 198. From rank 200
the 17/20 high-index estimate suffices everywhere. At rank 199 we use the
first of these arguments if D is very small and the second otherwise.
-/
noncomputable section
open Set
namespace PlanarAnnulus.SecondDisk
open Radial

variable {a l E : ℝ} {k : ℕ}

theorem angular_ceiling (ha : a ∈ Ioo 0 1) (p : Polar a) (hl : 0 < l) (hla : l ≤ a)
    (k : ℕ) : D a * p.spec k ≤ (((k:ℝ)+1)/2)^2 * (1/l-l) := by
  let m := (k+1)/2
  have hm : k ≤ 2*m := by unfold m; omega
  have hm' : (m:ℝ) ≤ ((k:ℝ)+1)/2 := by
    rw [le_div_iff₀ (by norm_num)]
    exact_mod_cast (show m*2 ≤ k+1 by unfold m; omega)
  have hh := ((p.ordered ha).mono hm).trans ((p.ground_rank ha m).trans (const_upper ha m))
  have ha0 := ha.1
  have hc : 0 ≤ 1/l-l := by
    rw [sub_nonneg, le_div_iff₀ hl]
    nlinarith [ha.2]
  calc
    _ ≤ D a * ((m:ℝ)^2/a) := mul_le_mul_of_nonneg_left hh (D_pos ha).le
    _ = (m:ℝ)^2 * (1/a-a) := by unfold D; field_simp
    _ ≤ (m:ℝ)^2 * (1/l-l) := mul_le_mul_of_nonneg_left
      (sub_le_sub (one_div_le_one_div_of_le hl hla) hla) (sq_nonneg _)
    _ ≤ _ := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hm' 2) hc

theorem thin_rank (ha : a ∈ Ioo 0 1) (p : Polar a) (hl : 25/26 ≤ a)
    (hu : ∀ i : ℕ, 2 ≤ i → D a*p.spec i < 4*(i:ℝ)-(17/20)*Real.sqrt i)
    (hk : 4 ≤ k) : D a * p.spec k < 4*((k:ℝ)-3) + D a * p.spec 3 := by
  have hp : 4*D a ≤ D a * p.spec 3 := by
    rw [mul_comm,third ha p]
    have hx := square_le_ground ha 2
    norm_num at hx
    exact mul_le_mul_of_nonneg_left hx (D_pos ha).le
  have hpos := mul_pos (by norm_num : (0:ℝ) < 4) (D_pos ha)
  by_cases h199 : 199 ≤ k
  · have hm := hu k (by omega)
    have hs := Real.sq_sqrt (show (0:ℝ) ≤ k by positivity)
    by_cases h200 : 200 ≤ k
    · have hu' : (200:ℝ) ≤ k := by exact_mod_cast h200
      have ht : 240/17 < Real.sqrt k := by nlinarith [Real.sqrt_nonneg (k:ℝ)]
      linarith only [hm,ht,hpos,hp]
    rcases le_total (1/40) (D a) with hd|hd
    · have hu' : (199:ℝ) ≤ k := by exact_mod_cast h199
      have ht : 14 < Real.sqrt k := by nlinarith [Real.sqrt_nonneg (k:ℝ)]
      linarith only [hm,ht,hd,hp]
    · have hk' : k = 199 := by omega
      subst k
      have hhi : 39/40 ≤ a := by unfold D at hd; nlinarith [ha.1,ha.2]
      have hb := angular_ceiling ha p (by norm_num) hhi 199
      norm_num at hb ⊢
      linarith only [hb,hpos,hp]
  · have hk' : (4:ℝ) ≤ k := by exact_mod_cast hk
    have h₈ : (k:ℝ) ≤ 198 := by exact_mod_cast (show k ≤ 198 by omega)
    have hq := mul_nonneg (sub_nonneg.mpr hk') (sub_nonneg.mpr h₈)
    have hb := angular_ceiling ha p (by norm_num) hl k
    linarith only [hq,hb,hk',h₈,hp,hpos]

theorem thin_unique (ha : a ∈ Ioo 0 1) (p : Polar a) (hl : 25/26 ≤ a)
    (hu : ∀ i : ℕ, 2 ≤ i → D a*p.spec i < 4*(i:ℝ)-(17/20)*Real.sqrt i)
    (he : p.spec 1 < E) (hne : E ≠ p.spec 3) :
    surplus a p.spec (p.spec 3) < surplus a p.spec E := by
  rw [(at_three ha p (count_third ha p)).2]
  have hh := count_le_level (p.ordered ha) E
  rcases (post_count ha p he).eq_or_lt with hn|hn
  · rw [← hn] at hh
    rw [(at_three ha p hn.symm).2]
    linarith only [mul_lt_mul_of_pos_left (lt_of_le_of_ne hh hne) (D_pos ha)]
  · have hb := thin_rank ha p hl hu hn
    unfold surplus
    linarith only [hb,mul_le_mul_of_nonneg_left hh (D_pos ha).le]

end PlanarAnnulus.SecondDisk

end
end

-- HalfPolynomials.lean
section


/-!
# Explicit certificates at radius ratio 1/2
The degree-six positive angular trial controls the fifth angular mode.
The two quintics control the first radial excitation by an interior evaluation.
Every polynomial sign is an exact Bernstein identity checked below.
-/
noncomputable section
open Set
namespace PlanarAnnulus.HalfExample
open Radial
variable {a b : ℝ}

def U (s : ℝ) := -70 + 710*s - 4012*s^2 + 9824*s^3 - 9872*s^4 + 3424*s^5
def U' (s : ℝ) := 710 - 8024*s + 29472*s^2 - 39488*s^3 + 17120*s^4
def U'' (s : ℝ) := -8024 + 58944*s - 118464*s^2 + 68480*s^3

theorem U_test : Test a b U U' := by
  constructor
  · unfold U; fun_prop
  · unfold U'; fun_prop
  · intro s _
    unfold U U'
    convert! ((((((hasDerivAt_const s (-70:ℝ)).add ((hasDerivAt_id' s).const_mul (710:ℝ))).sub ((hasDerivAt_pow 2 s).const_mul (4012:ℝ))).add ((hasDerivAt_pow 3 s).const_mul (9824:ℝ))).sub ((hasDerivAt_pow 4 s).const_mul (9872:ℝ))).add ((hasDerivAt_pow 5 s).const_mul (3424:ℝ))) using 1
    norm_num
    ring

theorem U'_test : Test a b U' U'' := by
  constructor
  · unfold U'; fun_prop
  · unfold U''; fun_prop
  · intro s _
    unfold U' U''
    convert! (((((hasDerivAt_const s (710:ℝ)).sub ((hasDerivAt_id' s).const_mul (8024:ℝ))).add ((hasDerivAt_pow 2 s).const_mul (29472:ℝ))).sub ((hasDerivAt_pow 3 s).const_mul (39488:ℝ))).add ((hasDerivAt_pow 4 s).const_mul (17120:ℝ))) using 1
    norm_num
    ring

def V (s : ℝ) := 980 - 6064*s + 13964*s^2 - 14608*s^3 + 6880*s^4 - 1152*s^5
def V' (s : ℝ) := -6064 + 27928*s - 43824*s^2 + 27520*s^3 - 5760*s^4
def V'' (s : ℝ) := 27928 - 87648*s + 82560*s^2 - 23040*s^3

theorem V_test : Test a b V V' := by
  constructor
  · unfold V; fun_prop
  · unfold V'; fun_prop
  · intro s _
    unfold V V'
    convert! ((((((hasDerivAt_const s (980:ℝ)).sub ((hasDerivAt_id' s).const_mul (6064:ℝ))).add ((hasDerivAt_pow 2 s).const_mul (13964:ℝ))).sub ((hasDerivAt_pow 3 s).const_mul (14608:ℝ))).add ((hasDerivAt_pow 4 s).const_mul (6880:ℝ))).sub ((hasDerivAt_pow 5 s).const_mul (1152:ℝ))) using 1
    norm_num
    ring

theorem V'_test : Test a b V' V'' := by
  constructor
  · unfold V'; fun_prop
  · unfold V''; fun_prop
  · intro s _
    unfold V' V''
    convert! (((((hasDerivAt_const s (-6064:ℝ)).add ((hasDerivAt_id' s).const_mul (27928:ℝ))).sub ((hasDerivAt_pow 2 s).const_mul (43824:ℝ))).add ((hasDerivAt_pow 3 s).const_mul (27520:ℝ))).sub ((hasDerivAt_pow 4 s).const_mul (5760:ℝ))) using 1
    norm_num
    ring

def W (s : ℝ) := 50 - 336*s + 988*s^2 - 1624*s^3 + 1600*s^4 - 864*s^5 + 192*s^6
def W' (s : ℝ) := -336 + 1976*s - 4872*s^2 + 6400*s^3 - 4320*s^4 + 1152*s^5
def W'' (s : ℝ) := 1976 - 9744*s + 19200*s^2 - 17280*s^3 + 5760*s^4

theorem W_test : Test a b W W' := by
  constructor
  · unfold W; fun_prop
  · unfold W'; fun_prop
  · intro s _
    unfold W W'
    convert! (((((((hasDerivAt_const s (50:ℝ)).sub ((hasDerivAt_id' s).const_mul (336:ℝ))).add ((hasDerivAt_pow 2 s).const_mul (988:ℝ))).sub ((hasDerivAt_pow 3 s).const_mul (1624:ℝ))).add ((hasDerivAt_pow 4 s).const_mul (1600:ℝ))).sub ((hasDerivAt_pow 5 s).const_mul (864:ℝ))).add ((hasDerivAt_pow 6 s).const_mul (192:ℝ))) using 1
    norm_num
    ring

theorem W'_test : Test a b W' W'' := by
  constructor
  · unfold W'; fun_prop
  · unfold W''; fun_prop
  · intro s _
    unfold W' W''
    convert! ((((((hasDerivAt_const s (-336:ℝ)).add ((hasDerivAt_id' s).const_mul (1976:ℝ))).sub ((hasDerivAt_pow 2 s).const_mul (4872:ℝ))).add ((hasDerivAt_pow 3 s).const_mul (6400:ℝ))).sub ((hasDerivAt_pow 4 s).const_mul (4320:ℝ))).add ((hasDerivAt_pow 5 s).const_mul (1152:ℝ))) using 1
    norm_num
    ring

def F (s : ℝ) := 13*s - 6*s^2
def F' (s : ℝ) := 13 - 12*s

theorem F_test : Test a b F F' := by
  constructor
  · unfold F; fun_prop
  · unfold F'; fun_prop
  · intro s _
    unfold F F'
    convert! (((hasDerivAt_id' s).const_mul (13:ℝ)).sub ((hasDerivAt_pow 2 s).const_mul (6:ℝ))) using 1
    norm_num
    ring

set_option maxHeartbeats 1800000 in
theorem U_nonneg {s : ℝ} (hs : s ∈ Icc (1/2:ℝ) (307/400:ℝ)) :
    0 ≤ U s := by
  have hl := sub_nonneg.mpr hs.1
  have hr := sub_nonneg.mpr hs.2
  have he : U s =
      5120000000000/131079601*(s-1/2)*(307/400-s)^4 +
      21822208000000/131079601*(s-1/2)^2*(307/400-s)^3 +
      32255321600000/131079601*(s-1/2)^3*(307/400-s)^2 +
      18881116633600/131079601*(s-1/2)^4*(307/400-s) +
      3776819587424/131079601*(s-1/2)^5 := by
    unfold U
    ring
  rw [he]
  positivity

set_option maxHeartbeats 1800000 in
theorem U_strict {s : ℝ} (hs : s ∈ Icc (1/2:ℝ) (307/400:ℝ)) :
    0 < U' s := by
  have hl := sub_nonneg.mpr hs.1
  have hr := sub_nonneg.mpr hs.2
  have he : U' s =
      1/100 + 5119744000000/131079601*(307/400-s)^4 +
      23163392000000/131079601*(s-1/2)*(307/400-s)^3 +
      31297804800000/131079601*(s-1/2)^2*(307/400-s)^2 +
      11012799334400/131079601*(s-1/2)^3*(307/400-s) +
      2725303520/131079601*(s-1/2)^4 := by
    unfold U'
    ring
  rw [he]
  positivity

set_option maxHeartbeats 1800000 in
theorem U_control {s : ℝ} (hs : s ∈ Icc (1/2:ℝ) (307/400:ℝ)) :
    0 ≤ U' s-s*U'' s-(79/2)*s*U s := by
  have hl := sub_nonneg.mpr hs.1
  have hr := sub_nonneg.mpr hs.2
  have he : U' s-s*U'' s-(79/2)*s*U s =
      16384000000000000/1500730351849*(307/400-s)^6 +
      240742400000000000/1500730351849*(s-1/2)*(307/400-s)^5 +
      1011002086400000000/1500730351849*(s-1/2)^2*(307/400-s)^4 +
      1601573214848000000/1500730351849*(s-1/2)^3*(307/400-s)^3 +
      1493312322859520000/1500730351849*(s-1/2)^4*(307/400-s)^2 +
      1031864077394800000/1500730351849*(s-1/2)^5*(307/400-s) +
      150510504356406448/1500730351849*(s-1/2)^6 := by
    unfold U U' U''
    ring
  rw [he]
  positivity

set_option maxHeartbeats 1800000 in
theorem V_nonneg {s : ℝ} (hs : s ∈ Icc (307/400:ℝ) (1:ℝ)) :
    0 ≤ V s := by
  have hl := sub_nonneg.mpr hs.1
  have hr := sub_nonneg.mpr hs.2
  have he : V s =
      3045022247552/74805201*(1-s)^5 +
      15202141376000/74805201*(s-307/400)*(1-s)^4 +
      9002698240000/24935067*(s-307/400)^2*(1-s)^3 +
      19884800000000/74805201*(s-307/400)^3*(1-s)^2 +
      5120000000000/74805201*(s-307/400)^4*(1-s) := by
    unfold V
    ring
  rw [he]
  positivity

set_option maxHeartbeats 1800000 in
theorem V_strict {s : ℝ} (hs : s ∈ Icc (307/400:ℝ) (1:ℝ)) :
    0 < -V' s := by
  have hl := sub_nonneg.mpr hs.1
  have hr := sub_nonneg.mpr hs.2
  have he : -V' s =
      1/100 + 22713861760/74805201*(1-s)^4 +
      6791352064000/74805201*(s-307/400)*(1-s)^3 +
      7122782720000/24935067*(s-307/400)^2*(1-s)^2 +
      19288576000000/74805201*(s-307/400)^3*(1-s) +
      5119744000000/74805201*(s-307/400)^4 := by
    unfold V'
    ring
  rw [he]
  positivity

set_option maxHeartbeats 1800000 in
theorem V_control {s : ℝ} (hs : s ∈ Icc (307/400:ℝ) (1:ℝ)) :
    0 ≤ V' s-s*V'' s-(79/2)*s*V s := by
  have hl := sub_nonneg.mpr hs.1
  have hr := sub_nonneg.mpr hs.2
  have he : V' s-s*V'' s-(79/2)*s*V s =
      1088944268660672/6956883693*(1-s)^6 +
      8468001719814400/6956883693*(s-307/400)*(1-s)^5 +
      14738794430720000/6956883693*(s-307/400)^2*(1-s)^4 +
      11829398144000000/6956883693*(s-307/400)^3*(1-s)^3 +
      9414707200000000/6956883693*(s-307/400)^4*(1-s)^2 +
      4628480000000000/6956883693*(s-307/400)^5*(1-s) := by
    unfold V V' V''
    ring
  rw [he]
  positivity

set_option maxHeartbeats 1800000 in
theorem W_positive {s : ℝ} (hs : s ∈ Icc (1/2:ℝ) (1:ℝ)) :
    0 < W s := by
  have hl := sub_nonneg.mpr hs.1
  have hr := sub_nonneg.mpr hs.2
  have he : W s =
      1/100 + 3184/25*(1-s)^6 +
      19104/25*(s-1/2)*(1-s)^5 +
      13712/5*(s-1/2)^2*(1-s)^4 +
      25216/5*(s-1/2)^3*(1-s)^3 +
      25232/5*(s-1/2)^4*(1-s)^2 +
      57504/25*(s-1/2)^5*(1-s) +
      9584/25*(s-1/2)^6 := by
    unfold W
    ring
  rw [he]
  positivity

set_option maxHeartbeats 1800000 in
theorem W_control {s : ℝ} (hs : s ∈ Icc (1/2:ℝ) (1:ℝ)) :
    0 ≤ (25-(79/2)*s^2)*W s-s*W' s-s^2*W'' s := by
  have hl := sub_nonneg.mpr hs.1
  have hr := sub_nonneg.mpr hs.2
  have he : (25-(79/2)*s^2)*W s-s*W' s-s^2*W'' s =
      4352*(1-s)^10 +
      3072*(s-1/2)*(1-s)^9 +
      36480*(s-1/2)^2*(1-s)^8 +
      256640*(s-1/2)^3*(1-s)^7 +
      564224*(s-1/2)^4*(1-s)^6 +
      565888*(s-1/2)^5*(1-s)^5 +
      284800*(s-1/2)^6*(1-s)^4 +
      119808*(s-1/2)^7*(1-s)^3 +
      98560*(s-1/2)^8*(1-s)^2 +
      44032*(s-1/2)^9*(1-s) +
      1024*(s-1/2)^10 := by
    unfold W W' W''
    ring
  rw [he]
  positivity

def primitive (s : ℝ) := 845/2*s^2 - 312*s^3 - 9457/40*s^4 + 5694/25*s^5 - 219/5*s^6

theorem primitive_deriv {s : ℝ} (hs : 0 < s) :
    HasDerivAt primitive (defect 2 (73/10) F F' s) s := by
  unfold primitive
  convert! ((((((hasDerivAt_pow 2 s).const_mul (845/2:ℝ)).sub ((hasDerivAt_pow 3 s).const_mul (312:ℝ))).sub ((hasDerivAt_pow 4 s).const_mul (9457/40:ℝ))).add ((hasDerivAt_pow 5 s).const_mul (5694/25:ℝ))).sub ((hasDerivAt_pow 6 s).const_mul (219/5:ℝ))) using 1
  norm_num [defect,form,dens,F,F']
  field_simp
  ring

end PlanarAnnulus.HalfExample
end
end

-- HalfExample.lean
section



/-!
# The second positive level need not minimize the surplus past the first
For inner radius 1/2 and outer radius 1, a competing energy 79/2 has
strictly smaller surplus than the second positive eigenvalue. This is a
fixed-annulus statement and is compatible with sharpness in the disk limit.
-/
noncomputable section
open Set
namespace PlanarAnnulus.HalfExample
open Radial

variable {a b : ℝ} {f g u v w : Fn}

theorem half : (1/2:ℝ) ∈ Ioo 0 1 := by norm_num

def flux (u f : Fn) (s : ℝ) := s*u s/f s
def slope (u v f g : Fn) (s : ℝ) :=
  ((u s+s*v s)*f s-s*u s*g s)/f s^2

theorem flux_test (hu : Test a b u v) (hf : Test a b f g)
    (hn : ∀ s ∈ Icc a b, f s ≠ 0) : Test a b (flux u f) (slope u v f g) := by
  refine ⟨(continuousOn_id.mul hu.value).div hf.value hn,?_,?_⟩
  · exact (((hu.value.add (continuousOn_id.mul hu.slope)).mul hf.value).sub
      ((continuousOn_id.mul hu.value).mul hf.slope)).div (hf.value.pow 2)
        (fun x hx => pow_ne_zero _ (hn x hx))
  · intro s hs
    have hv := hn s ⟨hs.1.le,hs.2.le⟩
    convert! ((hasDerivAt_id' s).mul (hu.deriv s hs)).div (hf.deriv s hs) hv using 1
    simp [slope,Pi.mul_apply]

theorem third_upper : ground (1/2) 2 ≤ 73/10 := by
  have ht : Test (1/2) 1 F F' := F_test
  have hm : 0 < mass (1/2) 1 F := by
    apply mass_pos half.1 half.2 ht
    intro s hs
    have he : F s = s*(13-6*s) := by unfold F; ring
    rw [he]
    exact (mul_pos (half.1.trans hs.1) (by linarith [hs.2])).ne'
  apply ground_le_of_residual half ht hm
  unfold Radial.residual
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (f:=primitive) half.2.le
    (by unfold primitive;fun_prop) (fun _ h => primitive_deriv (half.1.trans h.1))
    ((ht.defect half.1 _ _).intervalIntegrable_of_Icc half.2.le)]
  norm_num [primitive]

theorem angular : 79/2 ≤ ground (1/2) 5 := by
  refine le_ground half fun f g hf _ => ?_
  have ht : Test (1/2) 1 (flux W' W) (slope W' W'' W W') :=
    flux_test W'_test W_test (fun _ h => (W_positive h).ne')
  have hc : ∀ s ∈ Icc (1/2:ℝ) 1, 0 ≤ ((5:ℕ):ℝ)^2 - (79/2)*s^2 -
      flux W' W s ^ 2 - s*slope W' W'' W W' s := by
    intro s hs
    have hp := W_positive hs
    have he : ((5:ℕ):ℝ)^2 - (79/2)*s^2 - flux W' W s ^ 2 - s*slope W' W'' W W' s =
        ((25-(79/2)*s^2)*W s-s*W' s-s^2*W'' s)/W s := by
      unfold flux slope
      push_cast
      field_simp; ring
    rw [he]
    exact div_nonneg (W_control hs) hp.le
  have hh := lower_flux half.1 half.2.le hf ht hc
  have hl : flux W' W (1/2) = 0 := by norm_num [flux,W']
  have hr : flux W' W 1 = 0 := by norm_num [flux,W']
  rw [hl,hr,zero_mul,zero_mul,sub_zero] at hh
  exact hh

def scaleU (u : Fn) (s : ℝ) := (-79/2)*u s

theorem radial_part (ha : 0 < a) (hb : a ≤ b) (hf : Test a b f g)
    (hu : Test a b u v) (hv : Test a b v w)
    (hn : ∀ s ∈ Icc a b, v s ≠ 0)
    (hx : ∀ s ∈ Icc a b, 0 ≤ u s)
    (hy : ∀ s ∈ Icc a b, 0 ≤ v s-s*w s-(79/2)*s*u s) :
    flux (scaleU u) v b * f b ^ 2 - flux (scaleU u) v a * f a ^ 2 ≤
      Radial.residual a b 0 (79/2) f g := by
  have hs : Test a b (scaleU u) (scaleU v) :=
    ⟨continuousOn_const.mul hu.value, continuousOn_const.mul hu.slope,
      fun x h => (hu.deriv x h).const_mul (-79/2)⟩
  apply lower_flux ha hb hf (flux_test hs hv hn)
  intro s h
  have hp := ha.trans_le h.1
  have hn' := hn s h
  have he : ((0:ℕ):ℝ)^2 - (79/2)*s^2 - flux (scaleU u) v s ^ 2 -
      s*slope (scaleU u) (scaleU v) v w s =
      (79/2)*s*u s*(v s-s*w s-(79/2)*s*u s)/v s^2 := by
    unfold flux slope scaleU
    push_cast
    field_simp; ring
  rw [he]
  exact div_nonneg (mul_nonneg (mul_nonneg (by positivity) (hx s h)) (hy s h)) (sq_nonneg _)

theorem split (hf : Test (1/2) 1 f g) (hz : f (307/400) = 0) :
    0 ≤ Radial.residual (1/2) 1 0 (79/2) f g := by
  have hl : (1/2:ℝ) ≤ 307/400 := by norm_num
  have hr : (307/400:ℝ) ≤ 1 := by norm_num
  have hp := half.1.trans_le hl
  have h₁ := hf.restrict le_rfl hr
  have h₂ := hf.restrict hl le_rfl
  have hu := radial_part half.1 hl h₁ U_test U'_test
    (fun _ h => (U_strict h).ne') (fun _ h => U_nonneg h) (fun _ h => U_control h)
  have hv := radial_part hp hr h₂ V_test V'_test
    (fun _ h => (neg_pos.mp (V_strict h)).ne) (fun _ h => V_nonneg h) (fun _ h => V_control h)
  have hu₀ : flux (scaleU U) U' (1/2) = 0 := by norm_num [flux,scaleU,U]
  have hv₁ : flux (scaleU V) V' 1 = 0 := by norm_num [flux,scaleU,V]
  simp only [hu₀, hz, ne_eq, OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,mul_zero,
    zero_mul,sub_zero] at hu
  simp only [hv₁, hz, ne_eq, OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,mul_zero,
    zero_mul,sub_zero] at hv
  unfold Radial.residual
  rw [← intervalIntegral.integral_add_adjacent_intervals
    ((h₁.defect half.1 0 (79/2)).intervalIntegrable_of_Icc hl)
    ((h₂.defect hp 0 (79/2)).intervalIntegrable_of_Icc hr)]
  exact add_nonneg hu hv

theorem excited (p : Polar (1/2)) {j : ℕ} (hj : 1 ≤ j) :
    79/2 ≤ p.row 0 j := by
  apply (p.minmax 0 j).1
  refine ⟨fun _ => LinearMap.proj (307/400:ℝ), ?_⟩
  intro f g hf hz
  exact split hf (hz ⟨0,hj⟩)

theorem small_label (p : Polar (1/2)) {m j : ℕ} (h : p.row m j < 79/2) :
    m ≤ 4 ∧ j = 0 := by
  constructor
  · by_contra! hm
    have hle : ground (1/2) 5 ≤ p.row m j := by
      rw [← p.bottom half]
      exact (p.row_angular_mono half 0 hm).trans (p.row_radial_mono m (Nat.zero_le _))
    exact h.not_ge (angular.trans hle)
  · by_contra hj
    exact h.not_ge ((excited p (j:=j) (by omega)).trans
      (p.row_angular_mono half j (Nat.zero_le _)))

theorem ninth (p : Polar (1/2)) : 79/2 ≤ p.spec 9 := by
  by_contra! hh
  have hlabel : ∀ i ∈ Finset.range 10, (p.label i).1.natAbs ≤ 4 ∧ (p.label i).2 = 0 := by
    intro i hi
    have hn := Finset.mem_range.mp hi
    exact small_label p (((p.ordered half).mono (show i ≤ 9 by omega)).trans_lt hh)
  let idx := fun i : ℕ => (p.label i).1
  have maps : Set.MapsTo idx (↑(Finset.range 10) : Set ℕ) (↑(Finset.Icc (-4:ℤ) 4) : Set ℤ) := by
    intro i hi
    have h := (hlabel i hi).1
    exact Finset.mem_Icc.mpr (by unfold idx; omega)
  have hinj : Set.InjOn idx (↑(Finset.range 10) : Set ℕ) := by
    intro x hx y hy he
    exact p.label.injective (Prod.ext he ((hlabel x hx).2.trans (hlabel y hy).2.symm))
  have hc := Finset.card_le_card_of_injOn idx maps hinj
  rw [Finset.card_range,Int.card_Icc] at hc
  omega

theorem counterexample (p : Polar (1/2)) :
    p.spec 1 < p.spec 3 ∧ p.spec 3 < 79/2 ∧
    surplus (1/2) p.spec (79/2) + 1/32 < surplus (1/2) p.spec (p.spec 3) := by
  have h₃ := (SecondDisk.third half p).le.trans third_upper
  refine ⟨SecondDisk.first_lt_third half p,by linarith,?_⟩
  have hh : count p.spec (79/2) ≤ 9 := le_of_not_gt fun hn =>
    (ninth p).not_gt ((lt_count_iff (p.ordered half)).mp hn)
  have hh' : (count p.spec (79/2) : ℝ) ≤ 9 := by exact_mod_cast hh
  unfold surplus D
  rw [SecondDisk.count_third half p]
  push_cast
  linarith

end PlanarAnnulus.HalfExample

end
end

-- RadiusRegimes.lean
section




/-!
# Radius dependence of the minimizing level above the first
For small holes and for very thin annuli the unique minimizer is ν₃.
For radius ratio 1/2 the same assertion is false by an explicit comparison.
-/
noncomputable section
namespace PlanarAnnulus.Annulus
open Set

theorem second_unique_thin {a E : ℝ} (ha : a ∈ Ioo 0 1) (hr : 25/26 ≤ a)
    (he : ν a 1 < E) (hne : E ≠ ν a 3) : difference a (ν a 3) < difference a E := by
  obtain ⟨p,heq⟩ := Fourier.sobolev_family radial_estimate a ha
  rw [difference_eq ha,difference_eq ha]
  unfold ν at he hne ⊢
  rw [← heq] at he hne ⊢
  exact SecondDisk.thin_unique ha p hr (fun _ hi => radial_higher ha p hi) he hne

theorem half_competitor :
    ν (1/2) 1 < ν (1/2) 3 ∧ ν (1/2) 3 < 79/2 ∧
    difference (1/2) (79/2) + 1/32 < difference (1/2) (ν (1/2) 3) := by
  have ha := HalfExample.half
  obtain ⟨p,heq⟩ := Fourier.sobolev_family radial_estimate _ ha
  rw [difference_eq ha,difference_eq ha]
  unfold ν
  rw [← heq]
  exact HalfExample.counterexample p

/-- Radius ratios for which the second positive level is the unique minimizer. -/
def secondRadii : Set ℝ :=
  {a | a ∈ Ioo 0 1 ∧ ∀ E : ℝ, ν a 1 < E → E ≠ ν a 3 → difference a (ν a 3) < difference a E}

theorem outer_ranges {a : ℝ} (ha : a ∈ Ioo 0 1) (hr : a ≤ 1/10 ∨ 25/26 ≤ a) :
    a ∈ secondRadii := by
  refine ⟨ha,?_⟩
  intro E he hne
  rcases hr with hl|hu
  · exact second_unique ha hl he hne
  · exact second_unique_thin ha hu he hne

theorem half_excluded : (1/2:ℝ) ∉ secondRadii := by
  intro h
  obtain ⟨h₁,h₃,hgap⟩ := half_competitor
  have he := h.2 _ (h₁.trans h₃) h₃.ne'
  linarith only [he,hgap]

theorem secondRadii_not_interval : ¬ Set.OrdConnected secondRadii := by
  intro h
  have hl : (1/10:ℝ) ∈ secondRadii := outer_ranges (by norm_num) (Or.inl le_rfl)
  have hr : (25/26:ℝ) ∈ secondRadii := outer_ranges (by norm_num) (Or.inr le_rfl)
  exact half_excluded (h.out hl hr (by norm_num))

end PlanarAnnulus.Annulus

end
end

-- Check every theorem in this unit.
#print axioms PlanarAnnulus.SecondDisk.angular_ceiling
#print axioms PlanarAnnulus.SecondDisk.thin_rank
#print axioms PlanarAnnulus.SecondDisk.thin_unique
#print axioms PlanarAnnulus.HalfExample.U_test
#print axioms PlanarAnnulus.HalfExample.U'_test
#print axioms PlanarAnnulus.HalfExample.V_test
#print axioms PlanarAnnulus.HalfExample.V'_test
#print axioms PlanarAnnulus.HalfExample.W_test
#print axioms PlanarAnnulus.HalfExample.W'_test
#print axioms PlanarAnnulus.HalfExample.F_test
#print axioms PlanarAnnulus.HalfExample.U_nonneg
#print axioms PlanarAnnulus.HalfExample.U_strict
#print axioms PlanarAnnulus.HalfExample.U_control
#print axioms PlanarAnnulus.HalfExample.V_nonneg
#print axioms PlanarAnnulus.HalfExample.V_strict
#print axioms PlanarAnnulus.HalfExample.V_control
#print axioms PlanarAnnulus.HalfExample.W_positive
#print axioms PlanarAnnulus.HalfExample.W_control
#print axioms PlanarAnnulus.HalfExample.primitive_deriv
#print axioms PlanarAnnulus.HalfExample.half
#print axioms PlanarAnnulus.HalfExample.flux_test
#print axioms PlanarAnnulus.HalfExample.third_upper
#print axioms PlanarAnnulus.HalfExample.angular
#print axioms PlanarAnnulus.HalfExample.radial_part
#print axioms PlanarAnnulus.HalfExample.split
#print axioms PlanarAnnulus.HalfExample.excited
#print axioms PlanarAnnulus.HalfExample.small_label
#print axioms PlanarAnnulus.HalfExample.ninth
#print axioms PlanarAnnulus.HalfExample.counterexample
#print axioms PlanarAnnulus.Annulus.second_unique_thin
#print axioms PlanarAnnulus.Annulus.half_competitor
#print axioms PlanarAnnulus.Annulus.outer_ranges
#print axioms PlanarAnnulus.Annulus.half_excluded
#print axioms PlanarAnnulus.Annulus.secondRadii_not_interval
