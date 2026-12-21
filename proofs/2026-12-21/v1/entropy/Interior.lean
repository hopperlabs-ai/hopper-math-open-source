import Entropy

set_option maxHeartbeats 1800000

-- Interior.lean
section


/-! # A strict moment gap at every positive interior cap

The counterexample uses actual two-point laws. Even optimizing the tilted
cubic bound over the exact feasible moment set can give a strict underestimate.
The first coordinate of the tilted mean below uses E[X²]/p and the second
uses E[XY]/p. The trial law saturates the covariance envelope.
-/
noncomputable section
namespace CellGame.Bit.Interior
set_option maxHeartbeats 2400000

def cubic (x y : ℝ) : ℝ := x^2 + 3*x*y + 3*y^2

theorem cubic_formula {a : ℝ} (ha : 0 < a) (b : ℝ) :
    secant 3 a b = cubic a b := by
  unfold secant cubic
  field_simp
  ring

/-- The true game value over the whole closed interval of caps at these means. -/
theorem exact_cubic {r : ℝ} (hr : 0 ≤ r) (hu : r ≤ 1) :
    game (3/4) (1/8) r 3 = (3/4)*cubic (3/4+3*r/28) ((1-r)/8) ∧
    ∀ μ : Law, Admissible μ (3/4) (1/8) r → game (3/4) (1/8) r 3 ≤ μ.ev (gain 3) := by
  have h : Params (3/4) (1/8) r := ⟨by norm_num,by norm_num,by norm_num,hr,hu⟩
  let K := Kernel.power 1
  let a : ℝ := 3/4+3*r/28
  let b : ℝ := (1-r)/8
  have ha : 0 < a := by unfold a; positivity
  have he : a = ax (3/4) (lowVar (3/4) (1/8) r) := by unfold a ax lowVar; ring
  have hf : b = (1/8)*(1-r) := by unfold b; ring
  have ec : K.F a b = cubic a b := cubic_formula ha b
  have hA : K.A a b = 2*a+3*b := by
    rw [Kernel.A,ec]
    have hd (x : ℝ) : K.d x = 3*x^2 := by norm_num [K,Kernel.power]
    rw [hd]
    unfold cubic
    field_simp
    ring
  have hB : K.B a b = 3*a+6*b := by
    have hd (x : ℝ) : K.d x = 3*x^2 := by norm_num [K,Kernel.power]
    rw [Kernel.B,hd,hd]
    field_simp
    ring
  have hs : limitSlope (3/4) (1/8)*K.B a b ≤ 2*K.A a b := by
    rw [hA,hB]
    unfold limitSlope a b
    linarith only [hr]
  have hmin (μ : Law) (hm : Admissible μ (3/4) (1/8) r) :
      (3/4)*cubic a b ≤ μ.ev (gain 3) := by
    have hsup := K.complementary h hm he hf hs
    rw [ec] at hsup
    exact hsup
  obtain ⟨μ,_,hm,hmax⟩ := K.witness h ⟨le_rfl,h.low_le⟩
  rw [Kernel.cost,← he,h.low_b,← hf,ec] at hmax
  have eq : μ.ev (gain 3) = (3/4)*cubic a b := le_antisymm hmax (hmin μ hm)
  have val := (saddle hm (k:=3) (fun ν hν => eq.trans_le (hmin ν hν))).1.trans eq
  exact ⟨val,fun ν hν => val.trans_le (hmin ν hν)⟩

/-- A general two-atom realization of a centered, negatively sloped line. -/
theorem centered {p q r t x y : ℝ} (hx : 0 < x) (hy : 0 < y)
    (h₁ : (p+x,q-t*x) ∈ simplex) (h₂ : (p-y,q+t*y) ∈ simplex)
    (hb : ∀ u z, x*y*(u-t*z)^2 ≤ r*base p q u z) :
    ∃ μ : Law, TwoAtom μ ∧ Admissible μ p q r ∧
      μ.vx p = x*y ∧ μ.cov p q = -t*(x*y) := by
  let o : Pt := ⟨_,h₁⟩
  let e : Pt := ⟨_,h₂⟩
  have hp := add_pos hx hy
  have hw : 0 ≤ y/(x+y) := by positivity
  have hw' : y/(x+y) ≤ 1 := (div_le_one hp).mpr (by linarith)
  let μ := Law.mix o e (y/(x+y)) hw hw'
  have mx : μ.ev X = p := by
    change y/(x+y)*(p+x)+(1-y/(x+y))*(p-y) = p
    field_simp
    ring
  have my : μ.ev Y = q := by
    change y/(x+y)*(q-t*x)+(1-y/(x+y))*(q+t*y) = q
    field_simp
    ring
  have hv : μ.vx p = x*y := by
    change y/(x+y)*(p+x)^2+(1-y/(x+y))*(p-y)^2-p^2 = x*y
    field_simp
    ring
  have hc : μ.cov p q = -t*(x*y) := by
    change y/(x+y)*((p+x)*(q-t*x))+(1-y/(x+y))*((p-y)*(q+t*y))-p*q = _
    field_simp
    ring
  have hz : μ.vy q = t^2*(x*y) := by
    change y/(x+y)*(q-t*x)^2+(1-y/(x+y))*(q+t*y)^2-q^2 = _
    field_simp
    ring
  refine ⟨μ,⟨o,e,_,hw,hw',rfl⟩,⟨mx,my,?_⟩,hv,hc⟩
  intro u z
  rw [actual,hv,hc,hz]
  unfold form
  linarith only [hb u z]

theorem strict_drop {a b x y : ℝ} (hx : 0 < x) (hy : 0 ≤ y)
    (hxy : 3*y < x) (ha : x < a) (hb : 5*(y-b) ≤ 3*(a-x)) :
    cubic x y < cubic a b := by
  have h₁ := mul_le_mul_of_nonneg_right hb (show 0 ≤ 3*x+6*y by positivity)
  have h₂ := mul_pos (sub_pos.mpr ha) (sub_pos.mpr hxy)
  unfold cubic
  linarith only [h₁,h₂,sq_nonneg (2*(a-x)-3*(y-b)),sq_nonneg (y-b)]

def tilted (μ : Law) (p : ℝ) : ℝ :=
  p * secant 3 (μ.ev (X^2)/p) (μ.ev (X*Y)/p)

/-- At every interior cap the tilted lower bound on an actual law can
be strictly smaller than the game value. The search restriction is essential. -/
theorem feasible_moment_gap {r : ℝ} (hr : 0 < r) (hu : r < 1) :
    ∃ μ : Law, TwoAtom μ ∧ Admissible μ (3/4) (1/8) r ∧ HGR μ (3/4) (1/8) r ∧
      μ.vx (3/4) < lowVar (3/4) (1/8) r ∧
      tilted μ (3/4) = (Kernel.power 1).cost (3/4) (1/8) r (μ.vx (3/4)) ∧
      tilted μ (3/4) < game (3/4) (1/8) r 3 ∧
      game (3/4) (1/8) r 3 ≤ μ.ev (gain 3) := by
  have h : Params (3/4) (1/8) r := ⟨by norm_num,by norm_num,by norm_num,hr.le,hu.le⟩
  let d := (1-r)/30
  let t := 7/6+d
  let G := 28/3 + 16*d + 12*d^2
  let x := 1/(8*t)
  let y := 6*r*t/G
  let v := 3*r/(4*G)
  have hd : 0 < d := by unfold d; linarith only [hu]
  have hd' : d < 1/30 := by unfold d; linarith only [hr]
  have ht : 0 < t := by unfold t; positivity
  have hg : 0 < G := by unfold G; positivity
  have hx : 0 < x := by unfold x; positivity
  have hy : 0 < y := by unfold y; positivity
  have hv : 0 < v := by unfold v; positivity
  have he : x*y = v := by unfold x y v; field_simp; ring
  have h₁ : ((3:ℝ)/4+x,1/8-t*x) ∈ simplex := by
    have e : t*x=1/8 := by unfold x; field_simp
    have f : x < 1/8 := by nlinarith only [e,show t > 1 by unfold t; linarith only [hd],hx]
    exact ⟨by change 0 ≤ 3/4+x; positivity, by change 0 ≤ 1/8-t*x; linarith only [e],
      by change 3/4+x+(1/8-t*x) ≤ 1; linarith only [e,f]⟩
  have h₂ : ((3:ℝ)/4-y,1/8+t*y) ∈ simplex := by
    have e : G-48*r*t*(t-1) = 232*d+1884*d^2+1440*d^3 := by
      unfold G t d
      ring
    have e' : 48*r*t*(t-1) ≤ G := by
      have hpos : 0 < 232*d+1884*d^2+1440*d^3 := by positivity
      linarith only [e,hpos]
    have f : 8*y*(t-1) ≤ 1 := by
      unfold y
      field_simp
      linarith only [e']
    have g : y < 3/4 := by unfold t at f; nlinarith only [f,mul_pos hd hy]
    exact ⟨by change 0 ≤ 3/4-y; linarith only [g], by change 0 ≤ 1/8+t*y; positivity,
      by change 3/4-y+(1/8+t*y) ≤ 1; linarith only [f]⟩
  have htv : v*(t-alpha (3/4) (1/8))^2 = gamma (3/4) (1/8)*(topVar (3/4) r-v) := by
    unfold v alpha gamma limitSlope topVar
    unfold alpha
    field_simp
    unfold G t
    ring
  have hb (u z : ℝ) : x*y*(u-t*z)^2 ≤ r*base (3/4) (1/8) u z := by
    rw [he]
    exact tight_budget h hv.le htv u z
  obtain ⟨μ,hbin,had,hv',hc⟩ := centered hx hy h₁ h₂ hb
  rw [he] at hv' hc
  have hlo : v < lowVar (3/4) (1/8) r := by
    have hf : 28/3 < G := by unfold G; linarith only [hd,sq_nonneg d]
    unfold v lowVar
    field_simp
    linarith only [mul_lt_mul_of_pos_left hf hr,hf]
  let a := 3/4+r/G
  let b := 1/8-t*r/G
  have ha : 0 < a := by unfold a; positivity
  have hb0 : 0 ≤ b := by
    have hf : 8*t < G := by unfold G t; linarith only [hd,sq_nonneg d]
    unfold b
    field_simp
    linarith only [hf,mul_lt_mul_of_pos_left hu ht]
  have hm : μ.ev (X^2)/(3/4) = a := by
    unfold Law.vx at hv'
    unfold a
    unfold v at hv'
    field_simp at hv' ⊢
    linarith only [hv']
  have hn : μ.ev (X*Y)/(3/4) = b := by
    unfold Law.cov at hc
    unfold b
    unfold v at hc
    field_simp at hc ⊢
    linarith only [hc]
  have hdrop : dropAt (3/4) (1/8) r v = t*v := by
    have ht' : 0 < t-alpha (3/4) (1/8) := by unfold t alpha; linarith only [hd]
    have es : gamma (3/4) (1/8)*v*(topVar (3/4) r-v) = ((t-alpha (3/4) (1/8))*v)^2 := by
      linear_combination -v*htv
    rw [dropAt,es,Real.sqrt_sq (mul_pos ht' hv).le]
    ring
  have ga : ax (3/4) v = a := by unfold ax v a; ring
  have gb : byCell (3/4) (1/8) r v = b := by
    rw [byCell,hdrop,show (1:ℝ)/8-t*v/(3/4)=b by unfold v b;ring,max_eq_right hb0]
  have eq : tilted μ (3/4) = (3/4)*cubic a b := by rw [tilted,hm,hn,cubic_formula ha]
  have hh : a < 3/4+3*r/28 := by
    unfold a
    field_simp
    have hg' : (28:ℝ) < 3*G := by unfold G; linarith only [hd,sq_nonneg d]
    linarith only [mul_lt_mul_of_pos_left hg' hr,hg']
  have hi : 5*(b-(1-r)/8) ≤ 3*(3/4+3*r/28-a) := by
    have eqs : 3*(3/28*G-1) - 5*(G/8-t) = d*(1- (51/2)*d)/7 := by
      unfold G t
      ring
    have hp : 0 < 1-(51/2)*d := by linarith only [hd']
    have hj : 5*(G/8-t) ≤ 3*(3/28*G-1) := by linarith only [eqs,mul_pos hd hp]
    unfold a b
    field_simp
    linarith only [mul_le_mul_of_nonneg_left hj hr.le,hj]
  have hsep : 3*b < a := by
    have j₁ : 0 < r/G := by positivity
    have j₂ : 0 < t*r/G := by positivity
    unfold a b
    linarith only [j₁,j₂]
  have hl := strict_drop ha hb0 hsep hh hi
  refine ⟨μ,hbin,had,(hgr_iff h had.mx had.my).mpr had,hv'.trans_lt hlo,?_,?_,?_⟩
  · rw [tilted,hm,hn,Kernel.cost,hv',ga,gb]
    rfl
  · rw [eq,(exact_cubic hr.le hu.le).1]
    exact mul_lt_mul_of_pos_left hl (by norm_num)
  · exact (exact_cubic hr.le hu.le).2 μ had

end CellGame.Bit.Interior
end
end

-- Check every theorem in this unit.
#print axioms CellGame.Bit.Interior.cubic_formula
#print axioms CellGame.Bit.Interior.exact_cubic
#print axioms CellGame.Bit.Interior.centered
#print axioms CellGame.Bit.Interior.strict_drop
#print axioms CellGame.Bit.Interior.feasible_moment_gap
