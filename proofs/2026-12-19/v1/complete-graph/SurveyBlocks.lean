import SurveyAffine
import SurveyCircuitMatrix

/-! Realize the signed solution as a block of Boolean coordinates. All
columns and coordinates are listed exactly once, with the input and output
at the first and last x columns. -/
namespace SurveyCircuit

open SurveyAffine

inductive Col (d : Nat) where
  | x (i : Fin (d-2))
  | y (j : Fin d)
  | w
  | u
  deriving DecidableEq

inductive Key (d : Nat) where
  | point (j : Fin d)
  | star
  | step (i : Fin (d-3))
  deriving DecidableEq

variable {d : Nat}

def cols (d : Nat) : List (Col d) :=
  (List.finRange (d-2)).map Col.x ++ (List.finRange d).map Col.y ++ [.w, .u]

def keys (d : Nat) : List (Key d) :=
  (List.finRange d).map Key.point ++ .star :: (List.finRange (d-3)).map Key.step

theorem cols_all (c : Col d) : c ∈ cols d := by
  cases c <;> simp [cols]

theorem keys_all (k : Key d) : k ∈ keys d := by
  cases k <;> simp [keys]

theorem cols_nd (d : Nat) : (cols d).Nodup := by
  have hx : ((List.finRange (d-2)).map (Col.x (d:=d))).Nodup :=
    List.Pairwise.map _ (fun _ _ h e => h (Col.x.inj e)) (List.nodup_finRange _)
  have hy : ((List.finRange d).map Col.y).Nodup :=
    List.Pairwise.map _ (fun _ _ h e => h (Col.y.inj e)) (List.nodup_finRange _)
  simp [cols,List.nodup_append,hx,hy]
  rintro a b (⟨i,rfl⟩ | rfl | rfl) <;> simp

theorem keys_nd (d : Nat) : (keys d).Nodup := by
  have hp : ((List.finRange d).map Key.point).Nodup :=
    List.Pairwise.map _ (fun _ _ h e => h (Key.point.inj e)) (List.nodup_finRange _)
  have hs : ((List.finRange (d-3)).map (Key.step (d:=d))).Nodup :=
    List.Pairwise.map _ (fun _ _ h e => h (Key.step.inj e)) (List.nodup_finRange _)
  simp [keys,List.nodup_append,hp,hs]

def unpack (f : Col d → Int) : Weights d :=
  ⟨fun i => f (.x i), fun j => f (.y j), f .w, f .u⟩

def pack (v : Weights d) : Col d → Int
  | .x i => v.x i
  | .y j => v.y j
  | .w => v.w
  | .u => v.u

theorem sum_cols (f : Col d → Int) :
    sumOn (cols d) f =
      sumF (fun i => f (.x i)) + sumF (fun j => f (.y j)) + f .w + f .u := by
  simp [sumOn,cols,List.sum_append,sumF,sumL,Function.comp_def,Int.add_assoc]

private theorem singleton (j : Fin d) (f : Fin d → Int) :
    sumF (fun i => if i == j then f i else 0) = f j := by
  have e (i : Fin d) : (if i == j then f i else 0) = (if i = j then f j else 0) := by
    by_cases h : i = j <;> simp [h]
  simp only [e,sumF,sumDelta]

namespace Design

variable (D : Design d)

/-- Each row of equations is represented by its set of nonzero columns. -/
def bit : Key d → Col d → Bool
  | .point j, .x i => D.A i j
  | .point j, .y k => k == j
  | .star, .y j => D.star j
  | .star, .w => true
  | .step i, .x r => r == after i
  | .step i, .y j => D.A (before i) j
  | .step _, .w => true
  | _, _ => false

def evalAt (f : Col d → Int) (k : Key d) :=
  sumOn (cols d) (fun c => if D.bit k c then f c else 0)

theorem eval_point (f : Col d → Int) (j : Fin d) :
    D.evalAt f (.point j) = (unpack f).y j + D.load (unpack f).x j := by
  unfold evalAt
  rw [sum_cols]
  change D.load (unpack f).x j +
    sumF (fun k => if k == j then (unpack f).y k else 0) + 0 + 0 = _
  rw [singleton j (unpack f).y]
  omega

theorem eval_star (f : Col d → Int) :
    D.evalAt f .star = (unpack f).w + selected D.star (unpack f).y := by
  unfold evalAt
  rw [sum_cols]
  change sumL (List.finRange (d-2)) (fun _ => 0) +
    selected D.star (unpack f).y + (unpack f).w + 0 = _
  rw [sumL_zero]
  omega

theorem eval_step (f : Col d → Int) (i : Fin (d-3)) :
    D.evalAt f (.step i) =
      (unpack f).x (after i) + (unpack f).w + selected (D.A (before i)) (unpack f).y := by
  unfold evalAt
  rw [sum_cols]
  change sumF (fun r => if r == after i then (unpack f).x r else 0) +
    selected (D.A (before i)) (unpack f).y + (unpack f).w + 0 = _
  rw [singleton (after i) (unpack f).x]
  omega

theorem vanish_iff (f : Col d → Int) :
    Vanish (cols d) D.bit f ↔ D.Balanced (unpack f) := by
  change sumOn (cols d) f = 0 ∧ (∀ k, D.evalAt f k = 0) ↔ _
  rw [sum_cols]
  constructor
  · rintro ⟨t,h⟩
    refine ⟨fun j => ?_, ?_, fun i => ?_, t⟩
    · rw [← D.eval_point]; exact h _
    · rw [← D.eval_star]; exact h _
    · rw [← D.eval_step]; exact h _
  · intro h
    refine ⟨h.total,fun k => ?_⟩
    cases k with
    | point j => rw [D.eval_point]; exact h.point j
    | star => rw [D.eval_star]; exact h.special
    | step i => rw [D.eval_step]; exact h.step i

theorem base : Vanish (cols d) D.bit (pack (D.solution 1)) :=
  (D.vanish_iff _).2 D.unit.1

/-- Equality at the source determines all coefficients. -/
theorem same (f g : Col d → Int) (hf : Vanish (cols d) D.bit f)
    (hg : Vanish (cols d) D.bit g) (e : f (.x D.first) = g (.x D.first)) : f = g := by
  have h : unpack f = unpack g := by
    rw [unique ((D.vanish_iff f).mp hf), unique ((D.vanish_iff g).mp hg)]
    exact congrArg D.solution e
  funext c
  have eq := congrArg (fun v => pack v c) h
  cases c <;> exact eq

private theorem scale (f : Col d → Int) (a : Int) (hf : Vanish (cols d) D.bit f) :
    Vanish (cols d) D.bit (fun c => a * f c) := by
  have mul (g : Col d → Int) (h : sumOn (cols d) g = 0) :
      sumOn (cols d) (fun c => a * g c) = 0 := by
    change sumL _ _ = 0
    rw [sumL_scale]
    change a * sumOn _ _ = 0
    rw [h,Int.mul_zero]
  refine ⟨mul f hf.1,fun k => ?_⟩
  have step (c) : (if D.bit k c then a * f c else 0) =
      a * (if D.bit k c then f c else 0) := by
    cases D.bit k c <;> simp
  simp only [step]
  exact mul _ (hf.2 k)

theorem coefficient (f : Col d → Int) (hf : Vanish (cols d) D.bit f) (c : Col d) :
    f c = f (.x D.first) * pack (D.solution 1) c := by
  have h := D.same _ _ hf (D.scale _ (f (.x D.first)) D.base) (by
    change f (.x D.first) = f (.x D.first) * (D.solution 1).x D.first
    rw [D.unit.2.1, Int.mul_one])
  exact congrFun h c

def toBlock : Block (Col d) (Key d) where
  cols := cols d
  keys := keys d
  colNd := cols_nd d
  keyNd := keys_nd d
  colAll := cols_all
  keyAll := keys_all
  src := .x D.first
  dst := .x D.last
  apart := by
    intro e
    have h : 0 = d-3 := congrArg Fin.val (Col.x.inj e)
    have := D.large
    omega
  bit := D.bit
  amp := (d/4)^(d-3)
  v := pack (D.solution 1)
  source := D.unit.2.1
  target := D.unit.2.2
  base := D.base
  unique := D.coefficient

theorem colSize : D.toBlock.cols.length = 2*d := by
  change (cols d).length = _
  have := D.large
  simp [cols]
  omega

theorem keySize : D.toBlock.keys.length = 2*d-2 := by
  change (keys d).length = _
  have := D.large
  simp [keys]
  omega

end Design

def block (k : Nat) : Block (Col (2^(k+3))) (Key (2^(k+3))) :=
  (binaryDesign k).toBlock

theorem block_cols (k : Nat) : (block k).cols.length = 2 * 2^(k+3) :=
  (binaryDesign k).colSize

theorem block_keys (k : Nat) : (block k).keys.length = 2 * 2^(k+3) - 2 :=
  (binaryDesign k).keySize

theorem block_amp (k : Nat) : (block k).amp = (2^(k+3)/4)^(2^(k+3)-3) := rfl

theorem block_amp_power (k : Nat) :
    (block k).amp = 2^((k+1) * (2^(k+3)-3)) := by
  have h : 2^(k+3) / 4 = 2^(k+1) := by
    have eq : 2^(k+3) = 2^(k+1) * 4 := Nat.pow_add 2 (k+1) 2
    omega
  rw [block_amp, h, Nat.pow_mul]

theorem exists_block (k : Nat) :
    ∃ (C K : Type) (M : Block C K),
      M.cols.length = 2 * 2^(k+3) ∧ M.keys.length = 2 * 2^(k+3) - 2 ∧
      M.amp = (2^(k+3)/4)^(2^(k+3)-3) :=
  ⟨_,_,block k, block_cols k, block_keys k, block_amp k⟩

theorem exists_block_at (d : Nat) (large : 8 ≤ d) (pow : ∃ t : Nat, d = 2^t) :
    ∃ (C K : Type) (M : Block C K),
      M.cols.length = 2*d ∧ M.keys.length = 2*d-2 ∧ M.amp = (d/4)^(d-3) := by
  obtain ⟨t,rfl⟩ := pow
  have ht : 3 ≤ t := by
    by_cases h : 3 ≤ t
    · exact h
    have h4 : 2^t ≤ 2^2 := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  have ht' : t-3+3 = t := by omega
  simpa only [ht'] using exists_block (t-3)

end SurveyCircuit

#print axioms SurveyCircuit.Design.vanish_iff
#print axioms SurveyCircuit.Design.base
#print axioms SurveyCircuit.Design.coefficient
#print axioms SurveyCircuit.Design.toBlock
#print axioms SurveyCircuit.block_cols
#print axioms SurveyCircuit.block_keys
#print axioms SurveyCircuit.block_amp
#print axioms SurveyCircuit.block_amp_power
#print axioms SurveyCircuit.exists_block
#print axioms SurveyCircuit.exists_block_at

/-! A finite lower bound with explicit rounding. For m ≥ 72 choose the largest
power of two d ≤ m/9. The product of d−3 and the number of stages has limiting
lower coefficient 1/54, including the gaps between consecutive binary orders. -/
namespace SurveyCircuit

namespace Budget

def level (m : Nat) := (m/9).log2 - 3

def order (m : Nat) := 2^(level m+3)

def stages (m : Nat) := (m - 6 * order m + 3) / 2

theorem interval (m : Nat) (hm : 72 ≤ m) :
    9 * order m ≤ m ∧ m < 18 * order m := by
  have hz : m/9 ≠ 0 := by omega
  have h := (Nat.le_log2 (k:=3) hz).2 (by omega)
  have eq : level m + 3 = (m/9).log2 := by unfold level; omega
  have hlo := Nat.log2_self_le hz
  have hhi := Nat.lt_log2_self (n:=m/9)
  rw [Nat.pow_succ] at hhi
  unfold order
  rw [eq]
  omega

theorem logarithm (m : Nat) (hm : 72 ≤ m) :
    m.log2 - 6 ≤ level m + 1 := by
  have h := (interval m hm).2
  have hm' : m < 2^((level m+3)+5) := by
    rw [Nat.pow_add]
    unfold order at h
    omega
  have := (Nat.log2_lt (by omega : m ≠ 0)).2 hm'
  omega

theorem fits (m : Nat) (hm : 72 ≤ m) :
    0 < stages m ∧ 2 * stages m + 6 * order m - 3 ≤ m ∧
    m ≤ 2 * stages m + 6 * order m - 3 + 1 := by
  have := (interval m hm).1
  unfold stages
  omega

/-- The first product on the right measures the rounding of d, the last
factor the rounding of L. Every term on the right is nonnegative. -/
theorem certificate (m d L : Nat) (hm : 72 ≤ m) (lo : 9*d ≤ m) (hi : m < 18*d)
    (hl : m+2 ≤ 2*L+6*d) :
    54 * ((d-3)*L) + 51*m + 162 =
      m*m + (m-9*d)*(18*d-m) + 30*(18*d-m) + 27*((2*L+6*d)-(m+2))*(d-3) := by
  have ha : m-9*d + 9*d = m := by omega
  have hb : 18*d-m + m = 18*d := by omega
  have hc : (2*L+6*d)-(m+2) + (m+2) = 2*L+6*d := by omega
  have hd : d-3 + 3 = d := by omega
  grind

theorem product (m : Nat) (hm : 72 ≤ m) :
    m * (m-54) ≤ 54 * ((order m-3)*stages m) := by
  obtain ⟨lo,hi⟩ := interval m hm
  have := (fits m hm).2.2
  have := certificate m (order m) (stages m) hm lo hi (by omega)
  rw [Nat.mul_sub]
  omega

theorem exponent (m : Nat) (hm : 72 ≤ m) :
    m * (m-54) * (m.log2-6) / 54 ≤ ((level m+1)*(order m-3))*stages m := by
  apply Nat.div_le_of_le_mul
  have h := Nat.mul_le_mul (product m hm) (logarithm m hm)
  rw [Nat.mul_assoc 54, Nat.mul_comm ((order m-3)*stages m), ← Nat.mul_assoc (level m+1)] at h
  exact h

end Budget

theorem parameters (m : Nat) (hm : 72 ≤ m) :
    ∃ k L : Nat, 0 < L ∧ 2*L + 6*2^(k+3)-3 ≤ m ∧
      2^(m*(m-54)*(m.log2-6)/54) ≤ (block k).amp ^ L := by
  obtain ⟨hL,fit,_⟩ := Budget.fits m hm
  refine ⟨Budget.level m, Budget.stages m, hL, fit, ?_⟩
  rw [block_amp_power, ← Nat.pow_mul]
  exact Nat.pow_le_pow_right (by decide) (Budget.exponent m hm)

end SurveyCircuit

#print axioms SurveyCircuit.Budget.interval
#print axioms SurveyCircuit.Budget.logarithm
#print axioms SurveyCircuit.Budget.fits
#print axioms SurveyCircuit.Budget.certificate
#print axioms SurveyCircuit.Budget.product
#print axioms SurveyCircuit.Budget.exponent
#print axioms SurveyCircuit.parameters
