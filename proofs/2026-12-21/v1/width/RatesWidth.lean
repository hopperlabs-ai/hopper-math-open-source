import Width

set_option maxHeartbeats 1800000

-- WidthAddendum.lean
section

set_option linter.unusedSimpArgs false

-- Additional module Envelope

/-!
Quantitative corollaries of the exact minimization theorem. The single
record at offset 13 controls both sequences on each whole 16-point block.
This also improves the elementary lower constant and removes its exceptional
first block.
-/
namespace WidthTwo.Rate
open Filter Topology Function
noncomputable section
set_option maxHeartbeats 3200000

def alpha : ℝ := 64723/100000
def cutoff : ℝ := 34884237264000/100000000000000
def gamma : ℝ := 647/1000

theorem gamma_pos : 0 ≤ gamma := by norm_num [gamma]
theorem gamma_lt : gamma < xStar := by unfold gamma; linarith [xStar_window.1]
theorem alpha_pos : 0 ≤ alpha := by norm_num [alpha]

theorem K_fine : (1:ℝ)/10^7 < K ∧ K < 152/10^9 := by
  have hx := xStar_pos
  have hd : 0 < (1998180+1449492*xStar)^2 := by positivity
  obtain ⟨hl,hu⟩ := sqrt433_window
  unfold K
  rw [lt_div_iff₀ hd,div_lt_iff₀ hd]
  unfold xStar yStar
  constructor <;> linarith only [hl,hu,Real.sq_sqrt (show (0:ℝ)≤433 by norm_num)]

theorem cross_gamma : (1:ℝ)/10000 < cross gamma := by
  have hd : 0 < gamma-yStar := by linarith [gamma_pos,y_window.2]
  unfold cross
  rw [lt_div_iff₀ hd]
  unfold xStar yStar gamma
  linarith only [sqrt433_window.1,sqrt433_window.2]

theorem cross_beta : cross beta < (4407:ℝ)/100000 := by
  have hd : 0 < beta-yStar := by linarith [beta_nonneg,y_window.2]
  unfold cross
  rw [div_lt_iff₀ hd]
  unfold xStar yStar beta
  linarith only [sqrt433_window.1,sqrt433_window.2]

theorem lower_coefficient : (5:ℝ)/10^12*2 < K * cross gamma := by
  have hc : 0 < cross gamma := lt_trans (by norm_num) cross_gamma
  calc
    _ = (1:ℝ)/10^7*(1/10000) := by norm_num
    _ < (1:ℝ)/10^7*cross gamma := mul_lt_mul_of_pos_left cross_gamma (by norm_num)
    _ < _ := mul_lt_mul_of_pos_right K_fine.1 hc

theorem upper_coefficient : K * cross beta < (67:ℝ)/10^10 := by
  calc
    _ < K * (4407/100000) := mul_lt_mul_of_pos_left cross_beta K_window.1
    _ < (152:ℝ)/10^9 * (4407/100000) := mul_lt_mul_of_pos_right K_fine.2 (by norm_num)
    _ < _ := by norm_num

theorem lower_numeric (m : ℕ) :
    (5:ℝ)/10^12 * decay^m < h ((f^[m]) gamma)-D := by
  rw [exact_formula gamma_pos gamma_lt.le]
  obtain ⟨hc,hc'⟩ := cross_range gamma_pos gamma_lt.le
  obtain ⟨hh,hh'⟩ := H_window
  have hp := pow_pos decay_window.1 m
  have hp' : decay^m ≤ 1 := pow_le_one₀ decay_window.1.le decay_window.2.le
  have he : H*decay^m*cross gamma ≤ 1 :=
    (mul_le_of_le_one_right (by positivity) hc').trans
      ((mul_le_of_le_one_right hh.le hp').trans hh')
  apply (lt_div_iff₀ (by positivity)).mpr
  calc
    _ ≤ (5:ℝ)/10^12*decay^m*2 := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    _ = (5:ℝ)/10^12*2*decay^m := by ring
    _ < K*cross gamma*decay^m := mul_lt_mul_of_pos_right lower_coefficient hp
    _ = _ := by ring

theorem upper_numeric (m : ℕ) :
    h ((f^[m]) beta)-D < (67:ℝ)/10^10*decay^m := by
  rw [exact_formula beta_nonneg beta_strict.le]
  have hp := pow_pos decay_window.1 m
  have hh := H_window.1
  have hk := K_window.1
  have hc := (cross_range beta_nonneg beta_strict.le).1
  calc
    _ ≤ K*decay^m*cross beta := div_le_self (by positivity)
      (le_add_of_nonneg_right (by positivity))
    _ = K*cross beta*decay^m := by ring
    _ < _ := mul_lt_mul_of_pos_right upper_coefficient hp

theorem alpha_step (m : ℕ) : (f^[m]) alpha < (f^[m+1]) alpha := by
  rw [iterate_succ_apply]
  exact iter_strict m alpha_pos (f_nonneg alpha_pos) (by norm_num [f,alpha])

theorem cutoff_selection (m : ℕ) :
    min cutoff (h ((f^[m]) alpha)) =
      if m=0 then cutoff else h ((f^[m]) alpha) := by
  cases m with
  | zero => norm_num [cutoff,h,alpha]
  | succ m =>
    rw [ite_eq_right (Nat.succ_ne_zero _),min_eq_right]
    have hs : StrictMono (fun j : ℕ => (f^[j]) alpha) := strictMono_nat_of_lt_succ alpha_step
    have he : f alpha ≤ (f^[m+1]) alpha :=
      hs.monotone (show 1 ≤ m+1 by omega)
    exact (h_strict.antitoneOn (f_nonneg alpha_pos) (iter_nonneg _ alpha_pos) he).trans
      (by norm_num [f,h,alpha,cutoff])

theorem record_thirteen (m : ℕ) : Record (56+16*m+16) (56+16*m+13) :=
  record_block m (k:=16) (by decide) (by decide)

theorem record_bound (m : ℕ) {n : ℕ} (h₂ : 2 ≤ n) (h₃ : n ≠ 3) (hn : n ≤ 56+16*m+16) :
    h ((f^[m]) gamma) < mu n := by
  have hq := q_nonneg m
  have hs : (template 13).mat.score (q m) < gamma := by
    norm_num only [template,T13,Block.score,gamma,Nat.cast_ofNat]
    rw [div_lt_iff₀ (by positivity)]
    linarith
  have ht : h ((f^[m]) gamma) < mu (56+16*m+13) := by
    rw [mu_formula m 13 (by decide) (by decide)]
    exact stem_monotone m (score_nn (k:=13) m (by decide) (by decide)) gamma_pos hs
  by_cases he : n = 56+16*m+13
  · rwa [he]
  exact ht.trans ((record_thirteen m).beats _ h₂ hn h₃ he)

theorem preliminary_range {n : ℕ} (hl : 4≤n) (hu : n≤72) :
    cutoff < nu n ∧ cutoff < mu n := by
  have hr := record_all (show 2≤n by omega)
  have h₀ : cutoff < h ((f^[0]) gamma) := by norm_num [cutoff,h,gamma]
  exact ⟨h₀.trans (record_bound 0 hr.lo hr.ne (hr.hi.trans hu)),
    h₀.trans (record_bound 0 (by omega) (by omega) hu)⟩

theorem envelope {m k : ℕ} (hl : 1≤k) (hu : k≤16) :
    h ((f^[m]) gamma) < nu (56+16*m+k) ∧
    nu (56+16*m+k) ≤ mu (56+16*m+k) ∧
    mu (56+16*m+k) < h ((f^[m]) beta) := by
  have hr := record_all (show 2≤56+16*m+k by omega)
  refine ⟨record_bound m hr.lo hr.ne (hr.hi.trans (by omega)),?_,?_⟩
  · unfold nu
    by_cases he : 56+16*m+k=recordOrder (56+16*m+k)
    · exact (congrArg mu he).symm.le
    exact (hr.beats _ (by omega) le_rfl (by omega) he).le
  rw [mu_formula m k hl hu]
  exact (block_bounds m hl hu).2

theorem finite_size_bounds {m k : ℕ} (hl : 1≤k) (hu : k≤16) :
    min cutoff (h ((f^[m]) alpha)) < nu (56+16*m+k) ∧
    nu (56+16*m+k) ≤ mu (56+16*m+k) ∧
    mu (56+16*m+k) < h ((f^[m]) beta) := by
  obtain ⟨h₁,h₂,h₃⟩ := envelope (m:=m) hl hu
  have ht := stem_monotone m gamma_pos alpha_pos (by norm_num [gamma,alpha])
  exact ⟨lt_of_le_of_lt (min_le_right _ _) (ht.trans h₁),h₂,h₃⟩

/-- The lower coefficient 5 · 10⁻¹² works even in the initial block. -/
theorem exponential_bounds {m k : ℕ} (hl : 1≤k) (hu : k≤16) :
    (5:ℝ)/10^12*decay^m < nu (56+16*m+k)-D ∧
    nu (56+16*m+k)-D ≤ mu (56+16*m+k)-D ∧
    mu (56+16*m+k)-D < (67:ℝ)/10^10*decay^m := by
  obtain ⟨h₁,h₂,h₃⟩ := envelope (m:=m) hl hu
  refine ⟨(lower_numeric m).trans ?_,?_,lt_trans ?_ (upper_numeric m)⟩ <;> linarith









end
end WidthTwo.Rate

-- Additional module Ratio

/-! A ratio limit along the entire sequence, including the transitions
between consecutive periods. -/
namespace WidthTwo.Rate
open Filter Topology Function
noncomputable section
set_option maxHeartbeats 3200000
variable {k : ℕ}

def relative (k m : ℕ) : ℝ := (mu (56+16*m+k)-D)/decay^m

theorem relative_error (hl : 1≤k) (hu : k≤16) (m : ℕ) :
    |relative k m-leading k| ≤ error k * decay^m := by
  have hp := pow_pos decay_window.1 m
  have he : relative k m - leading k =
      (mu (56+16*m+k)-D-leading k*decay^m)/decay^m := by
    unfold relative
    conv_rhs => rw [sub_div,mul_div_cancel_right₀ _ hp.ne']
  rw [he,abs_div,abs_of_pos hp,div_le_iff₀ hp]
  apply (mu_error hl hu m).trans_eq
  rw [Nat.mul_comm 2 m,pow_mul]
  ring

theorem relative_limit (hl : 1≤k) (hu : k≤16) :
    Tendsto (relative k) atTop (𝓝 (leading k)) := by
  have ht : Tendsto (fun m : ℕ => decay^m) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one decay_window.1.le decay_window.2
  have ht' : Tendsto (fun m : ℕ => error k*decay^m) atTop (𝓝 0) := by
    simpa using ht.const_mul (error k)
  apply Metric.tendsto_nhds.mpr
  intro ε he
  filter_upwards [ht'.eventually (gt_mem_nhds he)] with m hm
  rw [Real.dist_eq]
  exact lt_of_le_of_lt (relative_error hl hu m) hm

theorem shift_eq (m k : ℕ) :
    56+16*m+k+16 = 56+16*(m+1)+k := by omega

theorem relative_spec (k m : ℕ) :
    mu (56+16*m+k)-D = relative k m*decay^m :=
  (div_mul_cancel₀ _ (pow_pos decay_window.1 m).ne').symm

theorem mu_ratio_at (hl : 1≤k) (hu : k≤16) :
    Tendsto (fun m : ℕ => (mu (56+16*m+k+16)-D)/(mu (56+16*m+k)-D))
      atTop (𝓝 decay) := by
  have ht := relative_limit hl hu
  have hs : Tendsto (fun m : ℕ => m+1) atTop atTop := by
    apply tendsto_atTop.2
    intro n
    filter_upwards [eventually_ge_atTop n] with m hm
    exact le_trans hm (Nat.le_succ _)
  have ht' : Tendsto (fun m => relative k (m+1)) atTop (𝓝 (leading k)) := ht.comp hs
  have hp := (leading_pos hl hu).ne'
  have hc : Tendsto (fun m => relative k (m+1)/relative k m * decay)
      atTop (𝓝 decay) := by
    simpa only [Pi.div_apply,div_self hp,one_mul] using (ht'.div ht hp).mul_const decay
  apply hc.congr'
  apply Eventually.of_forall
  intro m
  change relative k (m+1)/relative k m * decay =
    (mu (56+16*m+k+16)-D)/(mu (56+16*m+k)-D)
  rw [shift_eq,relative_spec k (m+1),relative_spec k m,pow_succ,
    mul_comm (decay^m) decay,←mul_assoc,mul_div_mul_right _ _ (pow_pos decay_window.1 m).ne',
    div_mul_eq_mul_div]

theorem nu_ratio_at (hl : 1≤k) (hu : k≤16) :
    Tendsto (fun m : ℕ => (nu (56+16*m+k+16)-D)/(nu (56+16*m+k)-D))
      atTop (𝓝 decay) := by
  obtain ⟨hj,hj'⟩ := late_bounds hl hu
  apply (mu_ratio_at hj hj').congr'
  filter_upwards [eventually_gt_atTop (0:ℕ)] with m hm
  rw [shift_eq m k,shift_eq m (blockLeader false k),nu_at hl hu,nu_at hl hu,
    decide_eq_false (show m+1≠0 by omega),decide_eq_false (show m≠0 by omega)]

theorem all_residues {F : ℕ → ℝ}
    (h : ∀ j, 1≤j → j≤16 →
      Tendsto (fun m : ℕ => F (56+16*m+j)) atTop (𝓝 decay)) :
    Tendsto F atTop (𝓝 decay) := by
  apply Metric.tendsto_nhds.mpr
  intro ε he
  have bounds (j : ℕ) :
      ∃ M : ℕ, ∀ m ≥ M, 1≤j → j≤16 → dist (F (56+16*m+j)) decay < ε := by
    by_cases hj : 1≤j ∧ j≤16
    · obtain ⟨M,hM⟩ := eventually_atTop.1
        (Metric.tendsto_nhds.mp (h j hj.1 hj.2) ε he)
      exact ⟨M,fun m hm _ _ => hM m hm⟩
    exact ⟨0,fun _ _ h₁ h₂ => (hj ⟨h₁,h₂⟩).elim⟩
  choose b hb using bounds
  let M := (Finset.range 17).sup b
  filter_upwards [eventually_ge_atTop (57+16*M)] with n hn
  obtain ⟨hs,hl,hu⟩ := large_split (show 57≤n by omega)
  have hM : b (residue n) ≤ M := Finset.le_sup (f:=b) (Finset.mem_range.mpr (by omega))
  have hm : M ≤ cycleNo n := by unfold cycleNo;omega
  rw [hs]
  exact hb _ _ (hM.trans hm) hl hu

theorem mu_ratio :
    Tendsto (fun n : ℕ => (mu (n+16)-D)/(mu n-D)) atTop (𝓝 decay) :=
  all_residues (fun _ hl hu => mu_ratio_at hl hu)

theorem nu_ratio :
    Tendsto (fun n : ℕ => (nu (n+16)-D)/(nu n-D)) atTop (𝓝 decay) :=
  all_residues (fun _ hl hu => nu_ratio_at hl hu)





end
end WidthTwo.Rate

-- Additional module Quadratic

/-! Every residue sequence is a single quotient of two quadratic polynomials
in decay^m. Coefficients belong to every real subfield containing √433.
The denominator has positive constant term and is positive at every use. -/
namespace WidthTwo.Rate
noncomputable section
set_option maxHeartbeats 4600000
variable {k : ℕ}

def qSlope : ℝ := (32/27)*yStar*cross seed
def linear0 (a b : ℕ) : ℝ := a+b*qStar
def linear1 (a b : ℕ) : ℝ := a*cross seed+b*qSlope
def u0 (M : Block) : ℝ := linear0 M.c M.d - yStar*linear0 M.a M.b
def u1 (M : Block) : ℝ := linear1 M.c M.d - yStar*linear1 M.a M.b
def v0 (M : Block) : ℝ := xStar*linear0 M.a M.b - linear0 M.c M.d
def v1 (M : Block) : ℝ := xStar*linear1 M.a M.b - linear1 M.c M.d

theorem q_scaled (m : ℕ) :
    q m*(1+cross seed*decay^m)=qStar+qSlope*decay^m := by
  let z := (f^[m]) seed
  have hz : 0 ≤ z := iter_nonneg m seed_range.1
  have hp : 0 < z-yStar := by linarith [y_window.2]
  have hc : xStar-z = decay^m*cross seed*(z-yStar) :=
    (div_eq_iff hp.ne').mp (cross_iter seed_range.1 m)
  rw [q_conjugate]
  change (32/27)*z*(1+cross seed*decay^m)=qStar+qSlope*decay^m
  unfold qStar qSlope
  linarith only [hc]

theorem linear_scaled (a b m : ℕ) :
    ((a:ℝ)+b*q m)*(1+cross seed*decay^m) = linear0 a b+linear1 a b*decay^m := by
  rw [add_mul,mul_assoc (b:ℝ),q_scaled]
  unfold linear0 linear1
  ring

theorem u0_pos {M : Block} (ha : 0<M.a) : 0 < u0 M := by
  have ha' : 0 < (M.a:ℝ) := by exact_mod_cast ha
  have hq := qStar_pos
  have hd : 0 < linear0 M.a M.b := by unfold linear0;positivity
  have hc : 0 ≤ linear0 M.c M.d := by unfold linear0;positivity
  exact sub_pos.mpr (lt_of_lt_of_le (mul_neg_of_neg_of_pos
    (lt_trans y_window.2 (by norm_num)) hd) hc)

theorem cross_scaled {M : Block} (ha : 0<M.a) (m : ℕ) :
    0 < u0 M + u1 M*decay^m ∧
    cross (M.score (q m)) * (u0 M + u1 M*decay^m) = v0 M + v1 M*decay^m := by
  let a := (M.a:ℝ)+M.b*q m
  let b := (M.c:ℝ)+M.d*q m
  let w := 1+cross seed*decay^m
  have hp := pow_pos decay_window.1 m
  have hs := (cross_range seed_range.1 seed_range.2).1
  have hq := q_nonneg m
  have ha' : 0 < (M.a:ℝ) := by exact_mod_cast ha
  have hw : 0 < w := by unfold w;positivity
  have hn : 0 < a := by unfold a;positivity
  have hb : 0 ≤ b := by unfold b;positivity
  have hy : 0 < b/a-yStar := by linarith [y_window.2,div_nonneg hb hn.le]
  have h₁ : a*w = linear0 M.a M.b+linear1 M.a M.b*decay^m := linear_scaled _ _ m
  have h₂ : b*w = linear0 M.c M.d+linear1 M.c M.d*decay^m := linear_scaled _ _ m
  have hd : u0 M+u1 M*decay^m = (b/a-yStar)*(a*w) := by
    rw [sub_mul,←mul_assoc (b/a),div_mul_cancel₀ _ hn.ne',h₁,h₂]
    unfold u0 u1
    ring
  have ht : v0 M+v1 M*decay^m = (xStar-b/a)*(a*w) := by
    rw [sub_mul,←mul_assoc (b/a),div_mul_cancel₀ _ hn.ne',h₁,h₂]
    unfold v0 v1
    ring
  rw [hd,ht]
  refine ⟨by positivity,?_⟩
  change ((xStar-b/a)/(b/a-yStar))*((b/a-yStar)*(a*w)) = _
  rw [←mul_assoc,div_mul_cancel₀ _ hy.ne']

def RationalPeriod (S : ℕ → ℝ) (start : ℕ) : Prop :=
  ∃ u v w a b c : ℝ, 0 < u ∧
    (∀ L : Subfield ℝ, Real.sqrt 433 ∈ L →
      u∈L ∧ v∈L ∧ w∈L ∧ a∈L ∧ b∈L ∧ c∈L) ∧
    ∀ m : ℕ, start ≤ m → 0 < u+v*decay^m+w*(decay^m)^2 ∧
      S m = (a+b*decay^m+c*(decay^m)^2)/(u+v*decay^m+w*(decay^m)^2)

theorem coefficient_field (L : Subfield ℝ) (hs : Real.sqrt 433 ∈ L) (M : Block) :
    D∈L ∧ K∈L ∧ H∈L ∧ u0 M∈L ∧ u1 M∈L ∧ v0 M∈L ∧ v1 M∈L := by
  have nat (n : ℕ) : (n:ℝ)∈L := by
    induction n with
    | zero => rw [Nat.cast_zero];exact L.zero_mem
    | succ n ih => rw [Nat.cast_succ];exact L.add_mem ih L.one_mem
  have n3 : (3:ℝ)∈L := by simpa only [Nat.cast_ofNat] using nat 3
  have n21 : (21:ℝ)∈L := by simpa only [Nat.cast_ofNat] using nat 21
  have n27 : (27:ℝ)∈L := by simpa only [Nat.cast_ofNat] using nat 27
  have n32 : (32:ℝ)∈L := by simpa only [Nat.cast_ofNat] using nat 32
  have n64 : (64:ℝ)∈L := by simpa only [Nat.cast_ofNat] using nat 64
  have nA : (1998180:ℝ)∈L := by simpa only [Nat.cast_ofNat] using nat 1998180
  have nB : (1449492:ℝ)∈L := by simpa only [Nat.cast_ofNat] using nat 1449492
  have nC : (670680:ℝ)∈L := by simpa only [Nat.cast_ofNat] using nat 670680
  have nD : (10999528681:ℝ)∈L := by simpa only [Nat.cast_ofNat] using nat 10999528681
  have nE : (3105:ℝ)∈L := by simpa only [Nat.cast_ofNat] using nat 3105
  have nF : (31531330288:ℝ)∈L := by simpa only [Nat.cast_ofNat] using nat 31531330288
  have hx : xStar∈L := L.div_mem (L.sub_mem (L.mul_mem n3 hs) n21) n64
  have hy : yStar∈L := L.div_mem (L.sub_mem (L.mul_mem (L.neg_mem n3) hs) n21) n64
  have hdx := L.add_mem nA (L.mul_mem nB hx)
  have hdy := L.add_mem nA (L.mul_mem nB hy)
  have hd : D∈L := L.div_mem (L.sub_mem nD (L.mul_mem nE hs)) nF
  have hk : K∈L := by
    unfold K
    rw [pow_two]
    exact L.div_mem (L.mul_mem nC (L.sub_mem hx hy)) (L.mul_mem hdx hdx)
  have hH : H∈L := L.div_mem hdy hdx
  have hq : qStar∈L := L.mul_mem (L.div_mem n32 n27) hx
  have hz : seed∈L := L.mul_mem (L.div_mem n27 n32) (L.div_mem nB nA)
  have hc : cross seed∈L := L.div_mem (L.sub_mem hx hz) (L.sub_mem hz hy)
  have ht : qSlope∈L := L.mul_mem (L.mul_mem (L.div_mem n32 n27) hy) hc
  have l₀ (a b : ℕ) : linear0 a b∈L := L.add_mem (nat a) (L.mul_mem (nat b) hq)
  have l₁ (a b : ℕ) : linear1 a b∈L :=
    L.add_mem (L.mul_mem (nat a) hc) (L.mul_mem (nat b) ht)
  exact ⟨hd,hk,hH,L.sub_mem (l₀ _ _) (L.mul_mem hy (l₀ _ _)),
    L.sub_mem (l₁ _ _) (L.mul_mem hy (l₁ _ _)),
    L.sub_mem (L.mul_mem hx (l₀ _ _)) (l₀ _ _),
    L.sub_mem (L.mul_mem hx (l₁ _ _)) (l₁ _ _)⟩

theorem quadratic_combine {z r t u v s w : ℝ}
    (hp : 0<1+H*z*t) (hd : 0<u+v*z) (ht : t*(u+v*z)=s+w*z)
    (hr : r-D = K*z*t/(1+H*z*t)) :
    0 < u+(v+H*s)*z+(H*w)*z^2 ∧
    r = (D*u+(D*(v+H*s)+K*s)*z+(D*(H*w)+K*w)*z^2) /
      (u+(v+H*s)*z+(H*w)*z^2) := by
  have he : u+(v+H*s)*z+(H*w)*z^2 = (1+H*z*t)*(u+v*z) := by
    calc
      _ = u+v*z+H*z*(s+w*z) := by ring
      _ = _ := by rw [←ht];ring
  have hm := (eq_div_iff hp.ne').mp hr
  rw [he]
  have hy := mul_pos hp hd
  refine ⟨hy,(eq_div_iff hy.ne').mpr ?_⟩
  calc
    _ = D*(u+(v+H*s)*z+(H*w)*z^2)+((r-D)*(1+H*z*t))*(u+v*z) := by rw [he];ring
    _ = _ := by rw [hm,mul_assoc (K*z) t,ht];ring

theorem mu_quadratic (hl : 1≤k) (hu : k≤16) :
    RationalPeriod (fun m => mu (56+16*m+k)) 0 := by
  let M := (template k).mat
  have ha : 0<M.a := score_positive hl hu
  refine ⟨u0 M,u1 M+H*v0 M,H*v1 M,D*u0 M,
    D*(u1 M+H*v0 M)+K*v0 M,D*(H*v1 M)+K*v1 M,u0_pos ha,?_,?_⟩
  · intro L hs
    obtain ⟨hd,hk,hH,hu₀,hu₁,hv₀,hv₁⟩ := coefficient_field L hs M
    have h₀ := L.add_mem hu₁ (L.mul_mem hH hv₀)
    have h₁ := L.mul_mem hH hv₁
    exact ⟨hu₀,h₀,h₁,L.mul_mem hd hu₀,L.add_mem (L.mul_mem hd h₀) (L.mul_mem hk hv₀),
      L.add_mem (L.mul_mem hd h₁) (L.mul_mem hk hv₁)⟩
  intro m _
  obtain ⟨hd,ht⟩ := cross_scaled ha m
  have hz := score_range hl hu m
  have hc : 0 ≤ cross (M.score (q m)) :=
    (cross_range hz.1 (hz.2.trans f_beta_bound.le)).1
  have hh := H_window.1
  have hp := pow_pos decay_window.1 m
  exact quadratic_combine (by positivity) hd ht (exact_minimum hl hu m)

theorem nu_quadratic (hl : 1≤k) (hu : k≤16) :
    RationalPeriod (fun m => nu (56+16*m+k)) 1 := by
  obtain ⟨hj,hj'⟩ := late_bounds hl hu
  obtain ⟨u,v,w,a,b,c,hp,hf,he⟩ := mu_quadratic hj hj'
  refine ⟨u,v,w,a,b,c,hp,hf,?_⟩
  intro m hm
  change 0 < u+v*decay^m+w*(decay^m)^2 ∧
    nu (56+16*m+k) = (a+b*decay^m+c*(decay^m)^2)/(u+v*decay^m+w*(decay^m)^2)
  rw [nu_at hl hu,decide_eq_false (show m≠0 by omega)]
  exact he m (Nat.zero_le _)





end
end WidthTwo.Rate
end

-- Check every theorem in this unit.
#print axioms WidthTwo.Rate.gamma_pos
#print axioms WidthTwo.Rate.gamma_lt
#print axioms WidthTwo.Rate.alpha_pos
#print axioms WidthTwo.Rate.K_fine
#print axioms WidthTwo.Rate.cross_gamma
#print axioms WidthTwo.Rate.cross_beta
#print axioms WidthTwo.Rate.lower_coefficient
#print axioms WidthTwo.Rate.upper_coefficient
#print axioms WidthTwo.Rate.lower_numeric
#print axioms WidthTwo.Rate.upper_numeric
#print axioms WidthTwo.Rate.alpha_step
#print axioms WidthTwo.Rate.cutoff_selection
#print axioms WidthTwo.Rate.record_thirteen
#print axioms WidthTwo.Rate.record_bound
#print axioms WidthTwo.Rate.preliminary_range
#print axioms WidthTwo.Rate.envelope
#print axioms WidthTwo.Rate.finite_size_bounds
#print axioms WidthTwo.Rate.exponential_bounds
#print axioms WidthTwo.Rate.relative_error
#print axioms WidthTwo.Rate.relative_limit
#print axioms WidthTwo.Rate.shift_eq
#print axioms WidthTwo.Rate.relative_spec
#print axioms WidthTwo.Rate.mu_ratio_at
#print axioms WidthTwo.Rate.nu_ratio_at
#print axioms WidthTwo.Rate.all_residues
#print axioms WidthTwo.Rate.mu_ratio
#print axioms WidthTwo.Rate.nu_ratio
#print axioms WidthTwo.Rate.q_scaled
#print axioms WidthTwo.Rate.linear_scaled
#print axioms WidthTwo.Rate.u0_pos
#print axioms WidthTwo.Rate.cross_scaled
#print axioms WidthTwo.Rate.coefficient_field
#print axioms WidthTwo.Rate.quadratic_combine
#print axioms WidthTwo.Rate.mu_quadratic
#print axioms WidthTwo.Rate.nu_quadratic
