import Mathlib

set_option maxHeartbeats 1800000

-- WidthModel.lean
section


/-! Public definitions for the width-two classification proof. -/
namespace WidthTwo

inductive Ch where
  | P | L | R | M
  deriving DecidableEq, Repr, Inhabited

open Ch
abbrev Word := List Ch
abbrev V := List ℕ

/-- The lower endpoint moves, or the upper endpoint stays put, respectively. -/
def Ch.left : Ch → ℕ
  | L | M => 1
  | _ => 0

def Ch.right : Ch → ℕ
  | R | M => 1
  | _ => 0

def Ch.star (swap : Bool) : Ch → Ch
  | P => M
  | M => P
  | L => if swap then R else L
  | R => if swap then L else R

/-- Read from the other end. Swapping chain names keeps local row order unchanged. -/
def dual (swap : Bool) (w : Word) := w.reverse.map (Ch.star swap)

def rise (x : ℕ) : V → V
  | [] => [x]
  | y :: ys => (x + y) :: rise y ys

/-- Prefix counts are advanced by Pascal addition, with the stated trims. -/
def step (c : Ch) (v : V) : V :=
  match c with
  | P => rise 0 v
  | L => (rise 0 v).tail
  | R => (rise 0 v).dropLast
  | M => (rise 0 v).tail.dropLast

def run (w : Word) (v : V) : V := w.foldl (fun x c => step c x) v

def total (w : Word) : ℕ := (run w [1]).headD 0

/-- A legal strip, including the degenerate empty strip. -/
def Valid (w : Word) : Prop :=
  (run w [1]).length = 1 ∧
  ∀ a b : Word, w = a ++ b → 0 < (run a [1]).length

/-- Nontrivial and without an internal singleton layer. -/
def Indecomp (w : Word) : Prop :=
  2 ≤ w.length ∧ (run w [1]).length = 1 ∧
  ∀ a b : Word, w = a ++ b → a ≠ [] → b ≠ [] → 2 ≤ (run a [1]).length

def dot (v u : V) : ℕ := (List.zipWith (· * ·) v u).sum
def mass (v u : V) (i : ℕ) : ℕ := ((List.zipWith (· * ·) v u).take i).sum

/-- Number of paths in local states strictly below i at the seam. -/
def cut (a b : Word) (i : ℕ) : ℕ := mass (run a [1]) (run (dual true b) [1]) i

noncomputable def minority (n t : ℕ) : ℝ := (min t (n - t) : ℕ) / (n : ℝ)

noncomputable def balances (w : Word) : Set ℝ :=
  {x | ∃ (a b : Word) (i : ℕ), w = a ++ b ∧ x = minority (total w) (cut a b i)}

noncomputable def balance (w : Word) : ℝ := sSup (balances w)

noncomputable section

def f (z : ℝ) : ℝ := (27 + 21*z) / (42 + 32*z)
def g (v : ℝ) : ℝ := (32 + 21*v) / (42 + 27*v)
def h (z : ℝ) : ℝ := (697050 + 505644*z) / (1998180 + 1449492*z)
def beta : ℝ := 565 / 1000
def xStar : ℝ := (3 * Real.sqrt 433 - 21) / 64
def D : ℝ := (10999528681 - 3105 * Real.sqrt 433) / 31531330288
def q (m : ℕ) : ℝ := g^[m] (1449492 / 1998180)

end
end WidthTwo
end

-- Strip.lean
section

namespace WidthTwo

open Ch
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1200000

@[simp] theorem run_nil (v : V) : run [] v = v := rfl
@[simp] theorem run_cons (a : Ch) (w : Word) (v : V) : run (a :: w) v = run w (step a v) := rfl
@[simp] theorem run_append (a b : Word) (v : V) : run (a ++ b) v = run b (run a v) :=
  List.foldl_append
@[simp] theorem dual_nil (s : Bool) : dual s [] = [] := rfl
@[simp] theorem dual_cons (s : Bool) (c : Ch) (w : Word) :
    dual s (c :: w) = dual s w ++ [c.star s] := by simp [dual]
@[simp] theorem dual_append (s : Bool) (a b : Word) :
    dual s (a ++ b) = dual s b ++ dual s a := by simp [dual]
@[simp] theorem length_dual (s : Bool) (w : Word) : (dual s w).length = w.length := by simp [dual]
@[simp] theorem star_star (s : Bool) (c : Ch) : (c.star s).star s = c := by
  cases c <;> cases s <;> rfl
@[simp] theorem dual_dual (s : Bool) (w : Word) : dual s (dual s w) = w := by
  induction w with
  | nil => rfl
  | cons c w h => simp [h]

@[simp] theorem length_rise (x : ℕ) (v : V) : (rise x v).length = v.length + 1 := by
  induction v generalizing x with
  | nil => rfl
  | cons y v ih => simp [rise, ih]

theorem dims (c : Ch) (v : V) :
    (step c v).length = v.length + 1 - c.left - c.right := by
  cases c <;> simp [step, Ch.left, Ch.right]

theorem dim_eq (c : Ch) {v u : V} (h : v.length = u.length) :
    (step c v).length = (step c u).length := by rw [dims, dims, h]

theorem run_dim (w : Word) {v u : V} (h : v.length = u.length) :
    (run w v).length = (run w u).length := by
  induction w generalizing v u with
  | nil => exact h
  | cons c w ih => exact ih (dim_eq c h)

theorem dim_back {c : Ch} {v u : V} (hv : 0 < v.length)
    (h : (step c v).length = u.length) :
    (step (c.star true) u).length = v.length := by
  rw [dims] at h ⊢
  cases c <;> simp only [Ch.star, Ch.left, Ch.right, ↓reduceIte] at * <;> omega

theorem dim_rev {w : Word} {v u : V}
    (hv : ∀ a b : Word, w = a ++ b → 0 < (run a v).length)
    (hu : (run w v).length = u.length) : (run (dual true w) u).length = v.length := by
  induction w generalizing v with
  | nil => exact hu.symm
  | cons c w ih =>
    have h₀ := hv [] (c::w) rfl
    have hr := ih (v := step c v) (fun a b he => hv (c::a) b (by simp [he])) hu
    simpa only [dual_cons, run_append, run_cons, run_nil] using
      dim_back (c:=c) (v:=v) h₀ hr.symm

theorem Indecomp.valid {w : Word} (hi : Indecomp w) : Valid w := by
  refine ⟨hi.2.1, ?_⟩
  intro a b hw
  by_cases ha : a = []
  · simp [ha]
  by_cases hb : b = []
  · subst b
    simp only [List.append_nil] at hw
    rw [← hw, hi.2.1]
    decide
  have hl := hi.2.2 a b hw ha hb
  omega

theorem Valid.seam {a b : Word} (hw : Valid (a ++ b)) :
    (run (dual true b) [1]).length = (run a [1]).length := by
  apply dim_rev
  · intro x y he
    simpa only [run_append] using hw.2 (a ++ x) y (by simp [he])
  · simpa only [run_append, List.length_cons, List.length_nil] using hw.1

theorem Indecomp.dualTrue {w : Word} (hi : Indecomp w) : Indecomp (dual true w) := by
  have hs (a b : Word) (h : dual true w = a ++ b) :
      w = dual true b ++ dual true a := by
    simpa only [dual_dual, dual_append] using congrArg (dual true) h
  refine ⟨by rw [length_dual]; exact hi.1, ?_, ?_⟩
  · simpa using Valid.seam (a:=[]) (b:=w) (by simpa using hi.valid)
  · intro a b hw ha hb
    have he := hs a b hw
    have h := hi.2.2 _ _ he (by simpa [← List.length_pos_iff] using hb)
      (by simpa [← List.length_pos_iff] using ha)
    have hl := Valid.seam (a:=dual true b) (b:=dual true a) (he ▸ hi.valid)
    rw [dual_dual] at hl
    rwa [hl]

/-- Integer indices simplify the boundary cases in the Pascal identities. -/
def val (v : V) (i : ℤ) : ℕ :=
  if 0 ≤ i then v[i.toNat]?.getD 0 else 0

@[simp] theorem val_neg {i : ℤ} (v : V) (hi : i < 0) : val v i = 0 := by
  simp [val, not_le_of_gt hi]
@[simp] theorem val_nat (v : V) (i : ℕ) : val v i = v[i]?.getD 0 := by simp [val]
theorem val_ge {v : V} {i : ℤ} (hi : (v.length : ℤ) ≤ i) : val v i = 0 := by
  have ht : v.length ≤ i.toNat := by omega
  simp [val, List.getElem?_eq_none ht]
theorem val_out {v : V} {i : ℤ} (hi : ¬ (0 ≤ i ∧ i < (v.length : ℤ))) :
    val v i = 0 := by
  rcases lt_or_ge i 0 with hi'|hi'
  · exact val_neg v hi'
  exact val_ge (by omega)
@[simp] theorem val_nil (i : ℤ) : val [] i = 0 := val_out (by simp)
@[simp] theorem val_cons_zero (x : ℕ) (v : V) : val (x::v) 0 = x := by simp [val]
theorem val_cons (x : ℕ) (v : V) {i : ℤ} (hi : 0 ≤ i) :
    val (x::v) (i+1) = val v i := by
  have hs : (i+1).toNat = i.toNat + 1 := by omega
  simp [val, hi, show 0 ≤ i+1 by omega, hs]

theorem val_rise_aux (v : V) (x : ℕ) (i : ℕ) :
    val (rise x v) i = val (x::v) i + val v i := by
  induction v generalizing i x with
  | nil =>
    cases i <;> simp [rise, val]
  | cons y ys ih =>
    cases i with
    | zero => simp [rise]
    | succ i =>
      simp only [rise, Nat.cast_succ, val_cons _ _ (Int.natCast_nonneg i), ih]

theorem val_rise (v : V) (i : ℤ) : val (rise 0 v) i = val v (i - 1) + val v i := by
  by_cases hi : i < 0
  · simp only [val_neg _ hi, val_neg _ (show i-1 < 0 by omega), Nat.zero_add]
  obtain ⟨j, rfl⟩ : ∃ j : ℕ, i = j := ⟨i.toNat, by omega⟩
  rw [val_rise_aux]
  congr 1
  cases j with
  | zero => simp [val]
  | succ j => rw [Nat.cast_succ, val_cons _ _ (by omega), add_sub_cancel_right]

theorem val_tail (v : V) (i : ℤ) (hi : 0 ≤ i) : val v.tail i = val v (i+1) := by
  cases v with
  | nil => simp
  | cons x v => simp [val_cons x v hi]

theorem val_dropLast (v : V) (i : ℤ) (hi : i < (v.dropLast.length : ℤ)) :
    val v.dropLast i = val v i := by
  by_cases h : i < 0
  · simp [val_neg _ h]
  have ha : i.toNat < v.dropLast.length := by omega
  have hb : i.toNat < v.length := by simp only [List.length_dropLast] at ha; omega
  simp [val, List.getElem?_eq_getElem ha, List.getElem?_eq_getElem hb]

theorem val_step (c : Ch) (v : V) (i : ℤ) (hl : 0 ≤ i)
    (hr : i < ((step c v).length : ℤ)) :
    val (step c v) i = val v (i + c.left - 1) + val v (i + c.left) := by
  cases c <;> simp only [step, Ch.left, Nat.cast_zero, Nat.cast_one, add_zero] at *
  · exact val_rise v i
  · rw [val_tail _ _ hl, val_rise]
  · rw [val_dropLast _ _ hr, val_rise]
  · rw [val_dropLast _ _ hr, val_tail _ _ hl, val_rise]

def Positive (v : V) : Prop := ∀ i : ℤ, 0 ≤ i → i < (v.length : ℤ) → 0 < val v i

theorem step_pos {c : Ch} {v : V} (hv : Positive v) (hn : 0 < v.length) :
    Positive (step c v) := by
  intro i hl hr
  rw [val_step c v i hl hr]
  rw [dims] at hr
  by_cases h : i + c.left < (v.length : ℤ)
  · have hp := hv (i+c.left) (by omega) h
    omega
  have hh : i + c.left ≤ (v.length : ℤ) := by omega
  have hp := hv (i+c.left-1) (by omega) (by omega)
  omega

theorem positive_run {w : Word} (h : ∀ a b : Word, w = a ++ b → 0 < (run a [1]).length) :
    Positive (run w [1]) := by
  induction w using List.reverseRecOn with
  | nil =>
    intro i hl hi
    simp only [run_nil, List.length_cons, List.length_nil] at hi
    have : i = 0 := by omega
    simp [this]
  | append_singleton w c ih =>
    have hh := h w [c] rfl
    rw [run_append,run_cons,run_nil]
    exact step_pos (c:=c) (ih fun a b he => h a (b++[c]) (by simp [he])) hh

theorem Valid.positive {a b : Word} (h : Valid (a ++ b)) : Positive (run a [1]) :=
  positive_run fun x y he => h.2 x (y++b) (by simp [he])

theorem Valid.total_pos {w : Word} (hw : Valid w) : 0 < total w := by
  have hp := positive_run (w := w) hw.2 0 le_rfl (by rw [hw.1]; decide)
  unfold total
  cases he : run w [1] with
  | nil => rw [he, val_nil] at hp; omega
  | cons x v => simpa [he] using hp
end WidthTwo
end

-- Flux.lean
section


namespace WidthTwo
open Ch
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1000000

def below (v u : V) (i : ℤ) : ℕ := mass v u i.toNat

@[simp] theorem below_nat (v u : V) (i : ℕ) : below v u i = mass v u i := by simp [below]
theorem below_low (v u : V) {i : ℤ} (hi : i ≤ 0) : below v u i = 0 := by
  simp [below, mass, Int.toNat_eq_zero.mpr hi]
@[simp] theorem below_zero (v u : V) : below v u 0 = 0 := rfl

theorem below_high (v u : V) {i : ℤ} (hi : (v.length : ℤ) ≤ i) : below v u i = dot v u := by
  have hh : (List.zipWith (· * ·) v u).length ≤ i.toNat := by
    rw [List.length_zipWith]; omega
  simp only [below, mass, dot, List.take_of_length_le hh]

theorem mass_succ (v u : V) (i : ℕ) :
    mass v u (i + 1) = mass v u i + val v i * val u i := by
  induction i generalizing v u with
  | zero => cases v <;> cases u <;> simp [mass, val]
  | succ i ih =>
    cases v with
    | nil => simp [mass, val]
    | cons x v =>
      cases u with
      | nil => simp [mass, val]
      | cons y u =>
        have hu := ih v u
        simp only [mass, List.zipWith_cons_cons, List.take_succ_cons, List.sum_cons,
          Nat.cast_succ, val_cons _ _ (Int.natCast_nonneg i)] at hu ⊢
        rw [hu,add_assoc]

theorem below_succ (v u : V) (i : ℤ) :
    below v u (i+1) = below v u i + val v i * val u i := by
  rcases lt_or_ge i 0 with hi|hi
  · rw [below_low _ _ (by omega), below_low _ _ (by omega), val_neg _ hi,
        Nat.zero_mul, Nat.zero_add]
  obtain ⟨j,rfl⟩ : ∃ j : ℕ, i = j := ⟨i.toNat, by omega⟩
  rw [← Nat.cast_succ, below_nat, below_nat, mass_succ]

theorem below_mono (v u : V) {i j : ℤ} (h : i ≤ j) : below v u i ≤ below v u j := by
  have hm : Monotone (mass v u) := monotone_nat_of_le_succ fun n => by
    rw [mass_succ]; omega
  exact hm (show i.toNat ≤ j.toNat by omega)

theorem below_le_dot (v u : V) (i : ℤ) : below v u i ≤ dot v u := by
  have h := below_mono v u (show i ≤ max i (v.length : ℤ) by omega)
  rwa [below_high v u (show (v.length : ℤ) ≤ max i v.length by omega)] at h

theorem dot_comm (v u : V) : dot v u = dot u v := by
  induction v generalizing u with
  | nil => cases u <;> rfl
  | cons x v ih =>
    cases u with
    | nil => rfl
    | cons y u =>
      change x*y + dot v u = y*x + dot u v
      rw [ih, Nat.mul_comm x y]

theorem mass_comm (v u : V) (i : ℕ) : mass v u i = mass u v i := by
  induction i with
  | zero => rfl
  | succ i ih => rw [mass_succ, mass_succ, ih, Nat.mul_comm]

theorem val_frontier {c : Ch} {v u : V} (hd : (step c v).length = u.length) (j : ℤ) :
    val (step c v) (j-c.left) * val u (j-c.left) =
      (val v (j-1) + val v j) * val u (j-c.left) := by
  by_cases hi : 0 ≤ j-c.left ∧ j-c.left < (u.length : ℤ)
  · rw [val_step c v _ hi.1 (by rw [hd]; exact hi.2), sub_add_cancel]
  simp only [val_out hi, Nat.mul_zero]

theorem val_backward {c : Ch} {v u : V} (hv : 0 < v.length)
    (hd : (step c v).length = u.length) (j : ℤ) :
    val v j * val (step (c.star true) u) j =
      val v j * (val u (j-c.left) + val u (j-c.left+1)) := by
  by_cases hi : 0 ≤ j ∧ j < (v.length : ℤ)
  · rw [val_step _ _ _ hi.1 (by rw [dim_back hv hd]; exact hi.2)]
    have he : j + (c.star true).left = j - c.left + 1 := by
      cases c <;> simp [Ch.left, Ch.star]
    rw [he, add_sub_cancel_right]
  simp only [val_out hi, Nat.zero_mul]

/-- Cutting just after the new j-th state admits exactly the old lower states
plus paths entering on the horizontal edge. -/
theorem edgeL {c : Ch} {v u : V} (hv : 0 < v.length)
    (hd : (step c v).length = u.length) (j : ℤ) :
    below (step c v) u (j-c.left+1) =
      below v (step (c.star true) u) j + val v j * val u (j-c.left) := by
  let Q := fun j : ℤ =>
    below (step c v) u (j-c.left+1) =
      below v (step (c.star true) u) j + val v j * val u (j-c.left)
  have neg : ∀ i : ℤ, i < 0 → Q i := by
    intro i hi
    unfold Q
    rw [below_low _ _ (by omega), below_low _ _ (by omega), val_neg _ hi,
      Nat.zero_mul, Nat.zero_add]
  have advance (i : ℤ) (ih : Q i) : Q (i+1) := by
    unfold Q at ih ⊢
    rw [below_succ, val_frontier hd, show i + 1 - (c.left : ℤ) = i - c.left + 1 by omega,
      ih, below_succ v, val_backward hv hd, add_sub_cancel_right]
    ring
  rcases lt_or_ge j 0 with hj|hj
  · exact neg j hj
  obtain ⟨i,rfl⟩ : ∃ i : ℕ, j = i := ⟨j.toNat, by omega⟩
  change Q i
  induction i with
  | zero => exact advance (-1) (neg (-1) (by omega))
  | succ i ih => simpa only [Nat.cast_succ] using advance i (ih (by omega))

theorem edgeR {c : Ch} {v u : V} (hv : 0 < v.length)
    (hd : (step c v).length = u.length) (j : ℤ) :
    below v (step (c.star true) u) (j+1) =
      below (step c v) u (j-c.left+1) + val v j * val u (j-c.left+1) := by
  rw [below_succ, val_backward hv hd, edgeL hv hd]; ring

theorem dot_step {c : Ch} {v u : V} (hv : 0 < v.length)
    (hd : (step c v).length = u.length) :
    dot (step c v) u = dot v (step (c.star true) u) := by
  have hs := edgeL hv hd v.length
  have he : ((step c v).length : ℤ) ≤ v.length - (c.left : ℤ) + 1 := by
    rw [dims]; cases c <;> simp [Ch.left, Ch.right]
  rwa [below_high _ _ he, below_high _ _ le_rfl, val_ge le_rfl, Nat.zero_mul, add_zero] at hs

theorem dot_run {w : Word} {v u : V}
    (hv : ∀ a b : Word, w = a ++ b → 0 < (run a v).length)
    (hu : (run w v).length = u.length) :
    dot (run w v) u = dot v (run (dual true w) u) := by
  induction w generalizing v with
  | nil => rfl
  | cons c w ih =>
    have h₀ : 0 < v.length := hv [] (c::w) rfl
    have hp : ∀ a b : Word, w = a ++ b → 0 < (run a (step c v)).length :=
      fun a b he => hv (c::a) b (by simp [he])
    have h₁ := dim_rev (w:=w) (u:=u) hp hu
    rw [run_cons, ih hp hu, dot_step h₀ h₁.symm, dual_cons, run_append, run_cons, run_nil]

theorem seam_total {a b : Word} (hw : Valid (a ++ b)) :
    dot (run a [1]) (run (dual true b) [1]) = total (a ++ b) := by
  have he : (run b (run a [1])).length = [1].length := by
    simpa [run_append] using hw.1
  have hp : ∀ x y : Word, b = x ++ y → 0 < (run x (run a [1])).length :=
    fun x y he => by simpa only [run_append] using hw.2 (a++x) y (by simp [he])
  unfold total
  rw [← dot_run hp he, run_append]
  cases run b (run a [1]) with
  | nil => rfl
  | cons x v => simp [dot]

theorem Valid.rev {w : Word} (hw : Valid w) : Valid (dual true w) := by
  refine ⟨by simpa using Valid.seam (a:=[]) (b:=w) (by simpa using hw), ?_⟩
  intro a b hab
  have he : w = dual true b ++ dual true a := by
    simpa only [dual_dual, dual_append] using congrArg (dual true) hab
  have hl := Valid.seam (a:=dual true b) (b:=dual true a) (he ▸ hw)
  rw [dual_dual] at hl
  rw [hl]; exact hw.2 _ _ he

theorem total_dual_true {w : Word} (hw : Valid w) : total (dual true w) = total w := by
  have h₁ := seam_total (a:=[]) (b:=w) (by simpa using hw)
  have h₂ := seam_total (a:=dual true w) (b:=[]) (by simpa using hw.rev)
  simpa [dot_comm [1]] using h₂.symm.trans (by simpa [dot_comm [1]] using h₁)

theorem balances_nonempty (w : Word) : (balances w).Nonempty :=
  ⟨_, [], w, 0, rfl, rfl⟩

theorem balances_bounded (w : Word) : BddAbove (balances w) := by
  refine ⟨1, ?_⟩
  rintro x ⟨a, b, i, rfl, rfl⟩
  unfold minority
  by_cases h : total (a++b) = 0
  · simp [h]
  have ht : 0 < (total (a++b) : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero h
  rw [div_le_iff₀ ht, one_mul]; exact_mod_cast Nat.le_trans (min_le_right _ _) (Nat.sub_le _ _)

theorem minority_le (a b : Word) (i : ℕ) :
    minority (total (a++b)) (cut a b i) ≤ balance (a++b) :=
  le_csSup (balances_bounded _) ⟨a,b,i,rfl,rfl⟩

theorem balance_le {w : Word} {d : ℝ}
    (h : ∀ a b : Word, w = a ++ b → ∀ i, minority (total w) (cut a b i) ≤ d) :
    balance w ≤ d := by
  apply csSup_le (balances_nonempty _)
  rintro x ⟨a,b,i,he,rfl⟩; exact h a b he i

theorem balance_dual_true {w : Word} (hw : Valid w) : balance (dual true w) = balance w := by
  have hb : ∀ v : Word, Valid v → balance (dual true v) ≤ balance v := by
    intro v hv
    apply balance_le
    intro a b he i
    have hw' : v = dual true b ++ dual true a := by
      simpa only [dual_dual, dual_append] using congrArg (dual true) he
    rw [total_dual_true hv, hw']
    have hc : cut a b i = cut (dual true b) (dual true a) i := by
      simp [cut, mass_comm (run a [1])]
    rw [hc]
    exact minority_le _ _ _
  exact le_antisymm (hb w hw) (by simpa using hb _ hw.rev)

end WidthTwo
end

-- Concave.lean
section


namespace WidthTwo
open Ch
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1200000

def Concave (v : V) : Prop := ∀ i : ℤ, val v (i-1) * val v (i+1) ≤ val v i * val v i

theorem separated (a b c d : ℕ) (hb : 0 < b) (hc : 0 < c)
    (hl : a*c ≤ b*b) (hr : b*d ≤ c*c) : a*d ≤ b*c := by
  have h : a*d * (b*c) ≤ b*c * (b*c) := calc
    _ = (a*c)*(b*d) := by ac_rfl
    _ ≤ (b*b)*(c*c) := Nat.mul_le_mul hl hr
    _ = b*c * (b*c) := by ac_rfl
  exact Nat.le_of_mul_le_mul_right h (Nat.mul_pos hb hc)

theorem pascal (a b c d : ℕ) (hb : 0 < b) (hc : 0 < c)
    (hl : a*c ≤ b*b) (hr : b*d ≤ c*c) :
    (a+b)*(c+d) ≤ (b+c)*(b+c) := by
  have h := separated a b c d hb hc hl hr
  nlinarith

theorem concave_step {v : V} (c : Ch) (hp : Positive v) (hc : Concave v) :
    Concave (step c v) := by
  intro i
  by_cases h₁ : 0 ≤ i-1 ∧ i-1 < ((step c v).length : ℤ)
  case neg => rw [val_out h₁, zero_mul]; exact Nat.zero_le _
  by_cases h₂ : 0 ≤ i+1 ∧ i+1 < ((step c v).length : ℤ)
  case neg => rw [val_out h₂, mul_zero]; exact Nat.zero_le _
  rw [val_step c v _ h₁.1 h₁.2, val_step c v _ h₂.1 h₂.2, val_step c v _ (by omega) (by omega)]
  let j : ℤ := i + c.left
  have hj : 1 ≤ j ∧ j < (v.length : ℤ) := by
    dsimp [j]
    rw [dims] at h₂
    omega
  have h₃ : i - 1 + c.left = j - 1 := by dsimp [j]; omega
  have h₄ : i + 1 + c.left = j + 1 := by dsimp [j]; omega
  rw [h₃, h₄, add_sub_cancel_right]
  exact pascal _ _ _ _ (hp (j-1) (by omega) (by omega)) (hp j (by omega) hj.2)
    (by simpa only [sub_add_cancel] using hc (j-1)) (hc j)

theorem concave_run {w : Word} (h : ∀ a b : Word, w = a ++ b → 0 < (run a [1]).length) :
    Concave (run w [1]) := by
  induction w using List.reverseRecOn with
  | nil =>
    intro i
    rw [run_nil]
    by_cases hi : i ≤ 0
    · rw [val_neg _ (show i-1 < 0 by omega), zero_mul]; exact Nat.zero_le _
    rw [val_ge (v:=[1]) (i:=i+1) (by simp; omega), mul_zero]; exact Nat.zero_le _
  | append_singleton w c ih =>
    have hw : ∀ a b : Word, w = a ++ b → 0 < (run a [1]).length :=
      fun a b he => h a (b++[c]) (by simp [he])
    rw [run_append,run_cons,run_nil]
    exact concave_step c (positive_run hw) (ih hw)

theorem Valid.concave {a b : Word} (h : Valid (a ++ b)) : Concave (run a [1]) :=
  concave_run fun x y he => h.2 x (y++b) (by simp [he])

/-- If the next center has a small neighbor, log-concavity transports
that restriction backwards across a median step that points away. -/
theorem inheritRatio {B A a b c : ℕ} (hb : 0 < b)
    (hc : a*c ≤ b*b) (hh : B*(a+b) < A*(b+c)) : B*a < A*b := by
  have h : B*a*(b+c) < A*b*(b+c) := calc
    _ = B*(a*(b+c)) := by ring
    _ ≤ B*((a+b)*b) := Nat.mul_le_mul_left B (by nlinarith)
    _ = B*(a+b)*b := by ring
    _ < A*(b+c)*b := Nat.mul_lt_mul_of_pos_right hh hb
    _ = _ := by ring
  exact Nat.lt_of_mul_lt_mul_right h

/-- At a turn, the two incoming edges share the suffix count u. -/
theorem turnRatio {H A N a b u : ℕ} (hA : 0 < A) (h : 2*A < H)
    (ht : H*(a*u) < A*N) (hm : (H-2*A)*N < H*(b*u)) :
    (H-2*A)*a < A*b := by
  have hs : (H-2*A)*a*(H*u) < A*b*(H*u) := calc
    _ = (H-2*A)*(H*(a*u)) := by ac_rfl
    _ < (H-2*A)*(A*N) := Nat.mul_lt_mul_of_pos_left ht (Nat.sub_pos_of_lt h)
    _ = A*((H-2*A)*N) := by ac_rfl
    _ < A*(H*(b*u)) := Nat.mul_lt_mul_of_pos_left hm hA
    _ = A*b*(H*u) := by ac_rfl
  exact Nat.lt_of_mul_lt_mul_right hs

end WidthTwo
end

-- Median.lean
section

namespace WidthTwo
open Ch
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1800000

structure Low (A H : ℕ) (w : Word) : Prop where
  pos : 0 < A
  gap : 2*A < H
  ind : Indecomp w
  lt : balance w < (A : ℝ) / H

structure Median (A H : ℕ) (v u : V) (i : ℤ) : Prop where
  low : 0 ≤ i
  high : i < (v.length : ℤ)
  lo : H * below v u i < A * dot v u
  hi : H * dot v u < H * below v u (i+1) + A * dot v u

structure Adjacent (A H : ℕ) (v : V) (i : ℤ) : Prop where
  left : (H-2*A) * val v (i-1) < A * val v i
  right : (H-2*A) * val v (i+1) < A * val v i

variable {A H : ℕ} {w a b : Word} {v u : V} {i j : ℤ}

theorem Low.cut_lt (hw : Low A H (a ++ b)) (i : ℕ) :
    H * min (cut a b i) (total (a ++ b) - cut a b i) < A * total (a ++ b) := by
  have he := lt_of_le_of_lt (minority_le a b i) hw.lt
  have ht : 0 < (total (a++b) : ℝ) := by exact_mod_cast hw.ind.valid.total_pos
  have hh : 0 < (H : ℝ) := by
    have hg := hw.gap
    exact_mod_cast show 0 < H by omega
  unfold minority at he
  rw [div_lt_div_iff₀ ht hh] at he
  rw [Nat.mul_comm H]; exact_mod_cast he

theorem Low.median (hw : Low A H (a ++ b)) :
    ∃ i : ℤ, Median A H (run a [1]) (run (dual true b) [1]) i := by
  let v := run a [1]
  let u := run (dual true b) [1]
  let N := dot v u
  have he : N = total (a++b) := seam_total hw.ind.valid
  have hn : 0 < N := by rw [he]; exact hw.ind.valid.total_pos
  have hA := hw.pos
  have ha : 0 < A*N := Nat.mul_pos hA hn
  have hg : 2*(A*N) < H*N := by
    rw [← Nat.mul_assoc]; exact Nat.mul_lt_mul_of_pos_right hw.gap hn
  have hb (k : ℕ) :
      H * below v u k < A*N ∨ H*N < H * below v u k + A*N := by
    have hh := hw.cut_lt k
    rw [← he] at hh
    change H * min (mass v u k) (N - mass v u k) < A*N at hh
    rw [below_nat]
    rcases le_total (mass v u k) (N - mass v u k) with hk|hk
    · left; rwa [min_eq_left hk] at hh
    right
    rw [min_eq_right hk, Nat.mul_sub] at hh
    omega
  let p := fun k : ℕ => H*N < H * below v u k + A*N
  have hex : ∃ k, p k := by
    refine ⟨v.length, ?_⟩
    dsimp only [p]
    rw [below_high _ _ le_rfl]
    change H*N < H*N + A*N
    omega
  have hfind : Nat.find hex ≤ v.length := by
    apply Nat.find_min'
    dsimp only [p]
    rw [below_high _ _ le_rfl]
    change H*N < H*N + A*N
    omega
  have hm := Nat.find_spec hex
  have hp : Nat.find hex ≠ 0 := by
    intro h0
    unfold p at hm
    rw [h0, Nat.cast_zero, below_zero, Nat.mul_zero] at hm
    omega
  obtain ⟨k,hk⟩ : ∃ k : ℕ, Nat.find hex = k+1 := ⟨Nat.find hex - 1, by omega⟩
  have hs : ¬ p k := Nat.find_min hex (by omega)
  rw [hk] at hm
  refine ⟨k, Int.natCast_nonneg _, show (k : ℤ) < v.length by omega, ?_, ?_⟩
  · exact (hb k).resolve_right hs
  · simpa only [p, Nat.cast_succ] using hm

theorem Median.unique (hg : 2*A < H) (hm : Median A H v u i)
    (hn : Median A H v u j) : i = j := by
  have hp : 0 < dot v u := Nat.pos_of_mul_pos_left (Nat.zero_lt_of_lt hm.lo)
  have hgap : 2*(A*dot v u) < H*dot v u := by
    rw [← Nat.mul_assoc]; exact Nat.mul_lt_mul_of_pos_right hg hp
  have hlo := hm.lo
  have hhi := hm.hi
  have klo := hn.lo
  have khi := hn.hi
  rcases lt_trichotomy i j with h|h|h
  · have := Nat.mul_le_mul_left H (below_mono v u (show i+1 ≤ j by omega)); omega
  · exact h
  · have := Nat.mul_le_mul_left H (below_mono v u (show j+1 ≤ i by omega)); omega

theorem Median.swap (hm : Median A H v u i) (he : v.length = u.length) :
    Median A H u v i := by
  refine ⟨hm.low, by rw [← he]; exact hm.high, ?_, ?_⟩
  · simpa only [below, mass_comm u v, dot_comm u v] using hm.lo
  · simpa only [below, mass_comm u v, dot_comm u v] using hm.hi

theorem Median.move {c : Ch} (hv : 0 < v.length) (hd : (step c v).length = u.length)
    (hg : 2*A < H) (hm : Median A H v (step (c.star true) u) i)
    (hn : Median A H (step c v) u j) :
    j = i - c.left ∨ j = i - c.left + 1 := by
  have hp : 0 < dot v (step (c.star true) u) :=
    Nat.pos_of_mul_pos_left (Nat.zero_lt_of_lt hm.lo)
  have hgap := Nat.mul_lt_mul_of_pos_right hg hp
  rw [Nat.mul_assoc 2] at hgap
  have hlo := hm.lo
  have hhi := hm.hi
  have klo := hn.lo
  have khi := hn.hi
  rw [dot_step hv hd] at klo khi
  by_cases hl : j < i - c.left
  · have he := edgeR hv hd (i-1)
    rw [sub_add_cancel, show i - 1 - c.left + 1 = i - c.left by omega] at he
    have hx := Nat.mul_le_mul_left H (show below (step c v) u (j+1) ≤
        below v (step (c.star true) u) i by
      rw [he]; exact le_trans (below_mono _ _ (by omega)) (Nat.le_add_right _ _))
    omega
  by_cases hr : i - c.left + 1 < j
  · have he := edgeL hv hd (i+1)
    have hx := Nat.mul_le_mul_left H (show below v (step (c.star true) u) (i+1) ≤
        below (step c v) u j by
      apply le_trans _ (below_mono _ _ (show i + 1 - c.left + 1 ≤ j by omega))
      rw [he]; exact Nat.le_add_right _ _)
    omega
  omega

theorem adjacent_prev {c : Ch} (hp : Positive v) (hc : Concave v)
    (hd : (step c v).length = u.length)
    (hA : 0 < A) (hg : 2*A < H) (hm : Median A H v (step (c.star true) u) i)
    (hn : Median A H (step c v) u j) (ha : Adjacent A H (step c v) j) :
    Adjacent A H v i := by
  have il := hm.low
  have ir := hm.high
  have jl := hn.low
  have jr := hn.high
  have hv : 0 < v.length := by omega
  have pi := hp i il ir
  have pa := Nat.mul_pos hA pi
  have hlo := hm.lo
  have hhi := hm.hi
  have klo := hn.lo
  have khi := hn.hi
  rw [dot_step hv hd] at klo khi
  have hgap := Nat.mul_lt_mul_of_pos_right hg (Nat.pos_of_mul_pos_left (Nat.zero_lt_of_lt hm.lo))
  rw [Nat.mul_assoc 2] at hgap
  have hh : (H-2*A)*dot v (step (c.star true) u) =
      H*dot v (step (c.star true) u) - 2*(A*dot v (step (c.star true) u)) := by
    rw [Nat.sub_mul, Nat.mul_assoc]
  rcases hm.move hv hd hg hn with h|h
  · subst j
    constructor
    · apply turnRatio (u:=val u (i-c.left)) (N:=dot v (step (c.star true) u)) hA hg
      · have he := edgeR hv hd (i-1)
        rw [sub_add_cancel, show i - 1 - c.left + 1 = i - c.left by omega] at he
        rw [he, Nat.mul_add] at hlo
        omega
      · rw [edgeL hv hd, Nat.mul_add] at khi
        rw [hh]
        omega
    · by_cases hr : i+1 < (v.length : ℤ)
      · have hsj : i-c.left+1 < ((step c v).length : ℤ) := by
          rw [dims]; cases c <;> simp [Ch.left, Ch.right] at * <;> omega
        have hu := ha.right
        rw [val_step _ _ _ (by omega) hsj, val_step _ _ _ jl jr, sub_add_cancel,
          show i - c.left + 1 + c.left = i+1 by omega, add_sub_cancel_right] at hu
        apply inheritRatio (c:=val v (i-1)) pi
        · rw [Nat.mul_comm]; exact hc i
        · simpa only [Nat.add_comm (val v i) (val v (i+1)), Nat.add_comm (val v (i-1)) (val v i)] using hu
      rw [val_ge (by omega), Nat.mul_zero]; exact pa
  · subst j
    constructor
    · by_cases hl : 0 ≤ i-1
      · have hsj : 0 ≤ i-c.left := by cases c <;> simp [Ch.left] <;> omega
        have hu := ha.left
        rw [add_sub_cancel_right, val_step _ _ _ hsj (by omega), val_step _ _ _ jl jr,
          sub_add_cancel, show i - c.left + 1 + c.left = i+1 by omega, add_sub_cancel_right] at hu
        exact inheritRatio pi (hc i) hu
      rw [val_neg _ (by omega), Nat.mul_zero]; exact pa
    · apply turnRatio (u:=val u (i-c.left+1)) (N:=dot v (step (c.star true) u)) hA hg
      · have he := edgeL hv hd (i+1)
        rw [show i+1-c.left = i-c.left+1 by omega] at he
        have hb := below_le_dot (step c v) u (i-c.left+1+1)
        rw [he, dot_step hv hd] at hb
        have hb' := Nat.mul_le_mul_left H hb
        rw [Nat.mul_add] at hb'
        omega
      · rw [edgeR hv hd, Nat.mul_add] at hhi
        rw [hh]
        omega

/-- This proves the actual prefix neighbor test at every rank of a whole strip.
It needs no assumption about a future turn. -/
theorem Low.adjacent (hw : Low A H (a ++ b))
    (hm : Median A H (run a [1]) (run (dual true b) [1]) i) :
    Adjacent A H (run a [1]) i := by
  induction b generalizing a i with
  | nil =>
    have hh := hw.ind.2.1
    rw [List.append_nil] at hh
    have hl := hm.low
    have hr := hm.high
    have hp := Nat.mul_pos hw.pos (hw.ind.valid.positive i hl hr)
    constructor
    · rw [val_neg _ (show i-1 < 0 by omega), Nat.mul_zero]; exact hp
    · rw [val_ge (show ((run a [1]).length : ℤ) ≤ i+1 by omega), Nat.mul_zero]; exact hp
  | cons c b ih =>
    have hn : Low A H ((a ++ [c]) ++ b) := by simpa only [List.append_assoc, List.singleton_append] using hw
    obtain ⟨j,hj⟩ := hn.median
    have hh := ih hn hj
    have hd := hn.ind.valid.seam.symm
    rw [dual_cons, run_append, run_cons, run_nil] at hm
    simp only [run_append, run_cons, run_nil] at hj hh hd
    exact adjacent_prev hw.ind.valid.positive hw.ind.valid.concave hd hw.pos hw.gap hm hj hh

end WidthTwo
end

-- Mixing.lean
section

namespace WidthTwo
open Ch
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1800000

/-- An affine family with coordinates retained at *both* extremal inputs. -/
structure Span where
  lo : V
  hi : V
  deriving Repr, Inhabited, DecidableEq

def Span.atSide (x : Span) (e : Bool) : V := if e then x.hi else x.lo
def Span.same (v : V) : Span := ⟨v,v⟩
def Span.move (x : Span) (c : Ch) : Span := ⟨step c x.lo, step c x.hi⟩
def Span.dims (x : Span) (d : ℕ) := x.lo.length = d ∧ x.hi.length = d

def Span.cost (x : Span) (l r : ℕ) (u : V) : ℕ := l*dot x.lo u + r*dot x.hi u

structure Mix (l r t : ℕ) (x : Span) (v : V) : Prop where
  pos : 0 < t
  size : x.dims v.length
  eqn : ∀ i : ℤ, l*val x.lo i + r*val x.hi i = t * val v i

variable {l r t : ℕ} {x : Span} {v u : V} {c : Ch}

theorem Mix.one (v : V) : Mix 1 0 1 (Span.same v) v :=
  ⟨by decide, ⟨rfl,rfl⟩, by intro i; simp [Span.same]⟩

theorem Mix.segment {a b p d : ℕ} (hab : a < b) (hd : 0 < d) (_hp : 0 < p)
    {q : ℕ} (hlo : a*p ≤ d*q) (hhi : d*q ≤ b*p) :
    Mix (b*p-d*q) (d*q-a*p) (d*(b-a)) ⟨[d,a],[d,b]⟩ [p,q] := by
  have h₁ := Nat.sub_add_cancel hlo
  have h₂ := Nat.sub_add_cancel hhi
  have h₃ := Nat.sub_add_cancel hab.le
  refine ⟨Nat.mul_pos hd (Nat.sub_pos_of_lt hab), ⟨rfl,rfl⟩, ?_⟩
  intro i
  rcases lt_trichotomy i 0 with hi|hi|hi
  · simp only [val_neg _ hi, mul_zero, add_zero]
  · subst i
    simp only [val_cons_zero]
    nlinarith [congrArg (d * ·) h₁, congrArg (d * ·) h₂, congrArg (fun z => p*d*z) h₃]
  by_cases hi1 : i = 1
  · subst i
    simp only [val, show (0 : ℤ) ≤ 1 by decide, ↓reduceIte, Int.toNat_one,
      List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD_some]
    nlinarith [congrArg (a * ·) h₂, congrArg (b * ·) h₁, congrArg (fun z => q*d*z) h₃]
  have hh (s z : ℕ) : val [s,z] i = 0 := val_ge (by simp; omega)
  simp [hh]

theorem Span.dims.move (h : x.dims v.length) (c : Ch) : (x.move c).dims (step c v).length :=
  ⟨dim_eq c h.1, dim_eq c h.2⟩

theorem Mix.move (h : Mix l r t x v) (c : Ch) : Mix l r t (x.move c) (step c v) := by
  have hs := h.size.move c
  refine ⟨h.pos, hs, ?_⟩
  intro i
  by_cases hi : 0 ≤ i ∧ i < ((step c v).length : ℤ)
  · have hl : i < ((step c x.lo).length : ℤ) := by rw [dim_eq c h.size.1]; exact hi.2
    have hr : i < ((step c x.hi).length : ℤ) := by rw [dim_eq c h.size.2]; exact hi.2
    simp only [Span.move, val_step _ _ _ hi.1 hl, val_step _ _ _ hi.1 hr,
      val_step _ _ _ hi.1 hi.2, Nat.mul_add]
    have hl' := h.eqn (i+c.left-1)
    have hr' := h.eqn (i+c.left)
    omega
  · have hl : ¬(0 ≤ i ∧ i < ((x.move c).lo.length : ℤ)) := by rw [hs.1]; exact hi
    have hr : ¬(0 ≤ i ∧ i < ((x.move c).hi.length : ℤ)) := by rw [hs.2]; exact hi
    rw [val_out hl, val_out hr, val_out hi]; simp

theorem Mix.mass (h : Mix l r t x v) (u : V) (i : ℕ) :
    l * WidthTwo.mass x.lo u i + r * WidthTwo.mass x.hi u i = t * WidthTwo.mass v u i := by
  induction i with
  | zero => simp [WidthTwo.mass]
  | succ i ih =>
    simp only [mass_succ, Nat.mul_add]
    have he := congrArg (· * val u i) (h.eqn i)
    simp only [Nat.add_mul, Nat.mul_assoc] at he
    nlinarith

theorem Mix.dot (h : Mix l r t x v) (u : V) :
    x.cost l r u = t * WidthTwo.dot v u := by
  have he := h.mass u v.length
  have hh (a : V) (ha : a.length = v.length) :
      WidthTwo.mass a u v.length = WidthTwo.dot a u := by
    rw [← below_nat, below_high]
    rw [ha]
  unfold Span.cost
  rwa [hh _ h.size.1, hh _ h.size.2, hh _ rfl] at he

theorem Span.cost_move (hx : x.dims v.length) (hv : 0 < v.length)
    (hd : (step c v).length = u.length) :
    (x.move c).cost l r u = x.cost l r (step (c.star true) u) := by
  have h₁ : 0 < x.lo.length := by rw [hx.1]; exact hv
  have h₂ : 0 < x.hi.length := by rw [hx.2]; exact hv
  simp only [Span.cost, Span.move, dot_step h₁ ((dim_eq c hx.1).trans hd),
    dot_step h₂ ((dim_eq c hx.2).trans hd)]

/-- Left and right masks. Their length is preserved so they move as true columns. -/
def leftMask : ℕ → V → V
  | _, [] => []
  | 0, _ :: xs => 0 :: leftMask 0 xs
  | k+1, x :: xs => x :: leftMask k xs

def rightMask : ℕ → V → V
  | _, [] => []
  | 0, x :: xs => x :: xs
  | k+1, _ :: xs => 0 :: rightMask k xs

@[simp] theorem length_leftMask (i : ℕ) (w : V) : (leftMask i w).length = w.length := by
  induction w generalizing i with
  | nil => simp [leftMask]
  | cons x w ih => cases i <;> simp [leftMask, ih]

@[simp] theorem length_rightMask (i : ℕ) (w : V) : (rightMask i w).length = w.length := by
  induction w generalizing i with
  | nil => simp [rightMask]
  | cons x w ih => cases i <;> simp [rightMask, ih]

theorem dot_leftMask (i : ℕ) (v u : V) : dot (leftMask i v) u = mass v u i := by
  induction v generalizing i u with
  | nil => simp [leftMask, dot, mass]
  | cons x xs ih =>
    cases u with
    | nil => simp [dot, mass]
    | cons y ys =>
      cases i with
      | zero =>
        change 0*y + dot (leftMask 0 xs) ys = 0
        simp [ih, mass]
      | succ i =>
        change x*y + dot (leftMask i xs) ys = x*y + mass xs ys i
        rw [ih]

theorem dot_rightMask (i : ℕ) (v u : V) :
    mass v u i + dot (rightMask i v) u = dot v u := by
  induction v generalizing i u with
  | nil => simp [rightMask, dot, mass]
  | cons x xs ih =>
    cases u with
    | nil => simp [dot, mass]
    | cons y ys =>
      cases i with
      | zero => simp [mass, rightMask]
      | succ i =>
        change x*y + mass xs ys i + (0*y + dot (rightMask i xs) ys) = x*y + dot xs ys
        rw [zero_mul, zero_add, add_assoc, ih]

def Span.Lmask (x : Span) (k : ℕ) := Span.mk (leftMask k x.lo) (leftMask k x.hi)
def Span.Rmask (x : Span) (k : ℕ) := Span.mk (rightMask k x.lo) (rightMask k x.hi)

theorem Mix.maskL (h : Mix l r t x v) (u : V) (k : ℕ) :
    (x.Lmask k).cost l r u = t * WidthTwo.mass v u k := by
  simpa only [Span.Lmask, Span.cost, dot_leftMask] using h.mass u k

theorem Mix.maskR (h : Mix l r t x v) (u : V) (k : ℕ) :
    t * WidthTwo.mass v u k + (x.Rmask k).cost l r u = t * WidthTwo.dot v u := by
  rw [← h.mass, ← h.dot]
  simp only [Span.Rmask,Span.cost]
  have hl := congrArg (l * ·) (dot_rightMask k x.lo u)
  have hr := congrArg (r * ·) (dot_rightMask k x.hi u)
  simp only [Nat.mul_add] at hl hr
  omega

structure Row where
  pos : Span
  neg : Span
  a : ℕ
  b : ℕ
  deriving Repr, Inhabited, DecidableEq

def Row.move (z : Row) (c : Ch) : Row := ⟨z.pos.move c, z.neg.move c, z.a, z.b⟩
def Row.holds (z : Row) (l r : ℕ) (u : V) : Prop :=
  z.pos.dims u.length ∧ z.neg.dims u.length ∧ z.b * z.neg.cost l r u < z.a * z.pos.cost l r u

theorem Row.holds.move {z : Row} (hv : 0 < v.length) (hd : (step c v).length = u.length)
    (h : z.holds l r (step (c.star true) u)) : (z.move c).holds l r u := by
  obtain ⟨hp,hn,hs⟩ := h
  rw [dim_back hv hd] at hp hn
  exact ⟨hd ▸ hp.move c, hd ▸ hn.move c, by
    simpa only [Row.move, Span.cost_move hp hv hd, Span.cost_move hn hv hd] using hs⟩

theorem Row.left {m : ℕ} (h : Mix l r t x v) (he : v.length = u.length)
    {A H : ℕ} (hm : Median A H v u m) :
    (Row.mk x (x.Lmask m) A H).holds l r u := by
  refine ⟨he ▸ h.size, ?_, ?_⟩
  · simp only [Span.Lmask, Span.dims, length_leftMask, ← he]; exact h.size
  simp only [h.maskL, h.dot]
  have hh := Nat.mul_lt_mul_of_pos_left hm.lo h.pos
  rw [below_nat] at hh
  nlinarith

theorem Row.right {m : ℕ} (h : Mix l r t x v) (he : v.length = u.length)
    {A H : ℕ} (hm : Median A H v u m) :
    (Row.mk x (x.Rmask (m+1)) A H).holds l r u := by
  refine ⟨he ▸ h.size, ?_, ?_⟩
  · simp only [Span.Rmask, Span.dims, length_rightMask, ← he]; exact h.size
  simp only [h.dot]
  have hh := Nat.mul_lt_mul_of_pos_left hm.hi h.pos
  rw [← Nat.cast_succ, below_nat] at hh
  have hk := congrArg (H * ·) (h.maskR u (m+1))
  nlinarith

end WidthTwo
end

-- DualCheck.lean
section


/-!
An untrusted program supplies an ordered list of certificates.
Each candidate row has a positive side and a negative side. A nonempty
positive linear combination with no positive coordinate at either endpoint
excludes the branch. This works even if the actual endpoint weights are not
known, and requires neither LP optimality nor floating point arithmetic.
-/
namespace WidthTwo
open Ch
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1000000

abbrev Cert := List (ℕ × ℕ)
abbrev Weighted := List (ℕ × Row)

/-- The certificate stores a zero-based row number and a weight minus one.
Out-of-range numbers simply contribute no row. -/
def selectRows (rows : List Row) : Cert → Weighted
  | [] => []
  | (i,k)::t =>
    match rows[i]? with
    | some z => (k+1,z) :: selectRows rows t
    | none => selectRows rows t

def Row.part (z : Row) (p : Bool) : Span := if p then z.pos else z.neg
def Row.factor (z : Row) (p : Bool) : ℕ := if p then z.a else z.b

def coord (p e : Bool) (i : ℕ) : Weighted → ℕ
  | [] => 0
  | (k,z)::t =>
    k * z.factor p * (((z.part p).atSide e)[i]?.getD 0) + coord p e i t

def bill (p : Bool) (l r : ℕ) (u : V) (i : ℕ) : Weighted → ℕ
  | [] => 0
  | (k,z)::t =>
    k * z.factor p * (l * mass (z.part p).lo u i + r * mass (z.part p).hi u i) +
    bill p l r u i t

def payment (p : Bool) (l r : ℕ) (u : V) : Weighted → ℕ
  | [] => 0
  | (k,z)::t => k * z.factor p * (z.part p).cost l r u + payment p l r u t

def covered (d : ℕ) (w : Weighted) : Bool :=
  !w.isEmpty && (List.range d).all (fun i =>
    decide (coord true false i w ≤ coord false false i w) &&
    decide (coord true true i w ≤ coord false true i w))

def loses (d : ℕ) (rows : List Row) (s : Cert) : Bool := covered d (selectRows rows s)

variable {l r : ℕ} {u : V} {rows : List Row} {w : Weighted}

theorem selected (h : ∀ z ∈ rows, Row.holds z l r u) (s : Cert) :
    ∀ t ∈ selectRows rows s, 0 < t.1 ∧ t.2.holds l r u := by
  induction s with
  | nil => simp [selectRows]
  | cons a s ih =>
    obtain ⟨i,k⟩ := a
    simp only [selectRows]
    split
    next z he =>
      have hz : z ∈ rows := List.mem_of_getElem? he
      intro t ht
      rcases List.mem_cons.mp ht with rfl|ht
      · exact ⟨Nat.succ_pos _, h z hz⟩
      exact ih _ ht
    next => exact ih

theorem bill_succ (p : Bool) (l r : ℕ) (u : V) (i : ℕ) (w : Weighted) :
    bill p l r u (i+1) w = bill p l r u i w +
      (l * coord p false i w + r * coord p true i w) * val u i := by
  induction w with
  | nil => simp [bill,coord]
  | cons a w ih =>
    obtain ⟨k,z⟩ := a
    simp only [bill, coord, ih, Span.atSide, Bool.false_eq_true, ↓reduceIte, mass_succ, val_nat]
    ring

theorem bill_zero (p : Bool) (l r : ℕ) (u : V) (w : Weighted) :
    bill p l r u 0 w = 0 := by
  induction w with
  | nil => rfl
  | cons a w ih => cases a; simp [bill, mass, ih]

theorem bill_total (p : Bool) (h : ∀ t ∈ w, 0 < t.1 ∧ t.2.holds l r u) :
    bill p l r u u.length w = payment p l r u w := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    obtain ⟨k,z⟩ := a
    obtain ⟨hp,hn,_⟩ := (h _ List.mem_cons_self).2
    have he : (z.part p).dims u.length := by cases p; exact hn; exact hp
    have hm (v : V) (hv : v.length = u.length) : mass v u u.length = dot v u := by
      rw [← below_nat, below_high]
      rw [hv]
    rw [bill, payment, hm _ he.1, hm _ he.2, ih (fun t ht => h t (List.mem_cons_of_mem _ ht))]
    rfl

theorem payment_positive (h : ∀ t ∈ w, 0 < t.1 ∧ t.2.holds l r u) (hn : w ≠ []) :
    payment false l r u w < payment true l r u w := by
  induction w with
  | nil => exact False.elim (hn rfl)
  | cons a w ih =>
    obtain ⟨k,z⟩ := a
    obtain ⟨hk,_,_,hz⟩ := h (k,z) List.mem_cons_self
    have hs : payment false l r u w ≤ payment true l r u w := by
      by_cases hh : w = []
      · subst w; exact le_rfl
      exact le_of_lt (ih (fun t ht => h t (List.mem_cons_of_mem _ ht)) hh)
    simp only [payment, Row.part, Row.factor, Bool.false_eq_true, ↓reduceIte, Nat.mul_assoc]
    exact Nat.add_lt_add_of_lt_of_le (Nat.mul_lt_mul_of_pos_left hz hk) hs

theorem covered_false (h : ∀ t ∈ w, 0 < t.1 ∧ t.2.holds l r u) :
    covered u.length w = false := by
  by_contra hh
  have h₀ : covered u.length w = true := by simpa using hh
  simp only [covered, Bool.and_eq_true, Bool.not_eq_true', List.all_eq_true,
    decide_eq_true_eq, List.mem_range] at h₀
  have hp : w ≠ [] := by intro he; subst w; simp at h₀
  have hi : ∀ i : ℕ, i ≤ u.length → bill true l r u i w ≤ bill false l r u i w := by
    intro i
    induction i with
    | zero => intro _; simp [bill_zero]
    | succ i ih =>
      intro hlen
      obtain ⟨hl,hr⟩ := h₀.2 i hlen
      rw [bill_succ, bill_succ]
      exact Nat.add_le_add (ih (by omega)) (Nat.mul_le_mul_right _
        (Nat.add_le_add (Nat.mul_le_mul_left l hl) (Nat.mul_le_mul_left r hr)))
  have he := hi u.length le_rfl
  rw [bill_total true h, bill_total false h] at he
  exact not_lt_of_ge he (payment_positive h hp)

theorem loses_false (h : ∀ z ∈ rows, Row.holds z l r u) (s : Cert) :
    loses u.length rows s = false := covered_false (selected h s)

end WidthTwo
end

-- Frontier.lean
section


/-! A sound, exhaustive traversal of all extensions of an internal prefix.
The oracle can propose zeros or invalid multipliers, in which case more states
survive. It cannot choose the transitions or the set of surviving words. -/
namespace WidthTwo
open Ch
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1800000

structure Cell where
  w : Word
  v : Span
  m : ℕ
  rows : List Row
  deriving Repr, Inhabited, DecidableEq

def Cell.start (A H : ℕ) (w : Word) (x : Span) (m : ℕ) (old : List Row) : Cell :=
  ⟨w,x,m, ⟨x,x.Lmask m,A,H⟩ :: ⟨x,x.Rmask (m+1),A,H⟩ :: old⟩

def Cell.child (A H : ℕ) (s : Cell) (c : Ch) (e : ℕ) : Cell :=
  Cell.start A H (s.w ++ [c]) (s.v.move c) (s.m+e-c.left) (s.rows.map (·.move c))

def Cell.matchesAt (A H : ℕ) (s : Cell) (v u : V) : Prop :=
  Median A H v u s.m ∧
  ∃ l r t, Mix l r t s.v v ∧ ∀ z ∈ s.rows, Row.holds z l r u

def Cell.atSeam (A H : ℕ) (s : Cell) (a b : Word) :=
  s.matchesAt A H (run a [1]) (run (dual true b) [1])

def tooLarge (A H : ℕ) (x : V) (m : ℕ) (j : ℤ) : Bool :=
  decide (A * (x[m]?.getD 0) ≤ (H-2*A) * val x j)

def forbidden (A H : ℕ) (s : Cell) (j : ℤ) :=
  tooLarge A H s.v.lo s.m j && tooLarge A H s.v.hi s.m j

def Cell.allowed (A H : ℕ) (s : Cell) (cert : Cert) :=
  decide (2 ≤ s.v.lo.length) &&
  decide (s.m < s.v.lo.length) &&
  !forbidden A H s ((s.m:ℤ)-1) &&
  !forbidden A H s ((s.m:ℤ)+1) &&
  !loses s.v.lo.length s.rows cert

def moves : List (Ch × ℕ) := [(P,0),(P,1),(L,0),(L,1),(R,0),(R,1),(M,0),(M,1)]
def Ch.number : Ch → ℕ | P => 0 | L => 1 | R => 2 | M => 3

def Cell.test (A H : ℕ) (s : Cell) (cs : List Cert) (tag : Ch × ℕ) : Option Cell :=
  let (c,e) := tag
  let k := 2*c.number + e
  let d := s.child A H c e
  if decide (c.left ≤ s.m+e) && d.allowed A H (cs[k]?.getD []) then some d else none

def Cell.children (A H : ℕ) (s : Cell) (cs : List Cert) :=
  moves.filterMap (s.test A H cs)

abbrev Sheet := List (List Cert)

def grow (A H : ℕ) : List Cell → Sheet → List Cell
  | [], _ => []
  | s :: ss, o => s.children A H (o.headD []) ++ grow A H ss o.tail

def search (A H : ℕ) : List Cell → List Sheet → List Cell
  | ss, [] => ss
  | ss, o :: os => search A H (grow A H ss o) os

variable {A H l r t : ℕ} {s : Cell} {v u : V} {a b : Word} {c : Ch} {x : Span} {m : ℕ}

theorem start_matches (w : Word) (hm : Median A H v u m) (he : v.length = u.length)
    (hx : Mix l r t x v) {old : List Row} (hold : ∀ z ∈ old, Row.holds z l r u) :
    (Cell.start A H w x m old).matchesAt A H v u := by
  refine ⟨hm,l,r,t,hx,?_⟩
  intro z hz
  simp only [Cell.start, List.mem_cons] at hz
  rcases hz with rfl|rfl|hz
  · exact Row.left hx he hm
  · exact Row.right hx he hm
  exact hold z hz

theorem Cell.matchesAt.move (hs : s.matchesAt A H v (step (c.star true) u))
    (hv : 0 < v.length) (hd : (step c v).length = u.length) {e : ℕ}
    (hm : Median A H (step c v) u ((s.m+e-c.left : ℕ) : ℤ)) :
    (s.child A H c e).matchesAt A H (step c v) u := by
  obtain ⟨_,l,r,t,hx,hr⟩ := hs
  apply start_matches _ hm hd (hx.move c)
  intro z hz
  obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hz
  exact Row.holds.move hv hd (hr _ hy)

theorem Mix.passes (hx : Mix l r t s.v v) {i : ℤ}
    (hb : (H-2*A) * val v i < A * val v s.m) : forbidden A H s i = false := by
  by_contra hh
  have ht : forbidden A H s i = true := by simpa using hh
  simp only [forbidden, tooLarge, Bool.and_eq_true, decide_eq_true_eq] at ht
  have hn := Nat.add_le_add (Nat.mul_le_mul_left l ht.1) (Nat.mul_le_mul_left r ht.2)
  have hv := Nat.mul_lt_mul_of_pos_left hb hx.pos
  rw [mul_left_comm, mul_left_comm t A, ← hx.eqn, ← hx.eqn] at hv
  rw [val_nat, val_nat] at hv
  nlinarith

theorem Cell.matchesAt.allowed (hs : s.matchesAt A H v u) (hd : v.length = u.length)
    (hv : 2 ≤ v.length) (ha : Adjacent A H v s.m) (cert : Cert) :
    s.allowed A H cert = true := by
  obtain ⟨hm,l,r,t,hx,hr⟩ := hs
  have hh : s.m < v.length := by exact_mod_cast hm.high
  have hfalse : loses s.v.lo.length s.rows cert = false := by
    rw [hx.size.1, hd]
    exact loses_false hr cert
  have ha₁ := hx.passes ha.left
  have ha₂ := hx.passes ha.right
  simp only [Cell.allowed, hx.size.1, hv, hh, decide_true, ha₁, ha₂]
  rw [hx.size.1] at hfalse
  simp [hfalse, hv, hh]

theorem moves_mem (c : Ch) (e : ℕ) (he : e = 0 ∨ e = 1) : (c,e) ∈ moves := by
  rcases he with rfl|rfl <;> cases c <;> simp [moves]

theorem child_exists (hw : Low A H (a ++ c :: b)) (hb : b ≠ [])
    (hs : s.atSeam A H a (c::b)) (cs : List Cert) :
    ∃ d ∈ s.children A H cs, d.w = s.w ++ [c] ∧ d.atSeam A H (a++[c]) b := by
  have hn : Low A H ((a++[c])++b) := by simpa [List.append_assoc] using hw
  have hd := hn.ind.valid.seam.symm
  have hv := hw.ind.valid.2 a (c::b) rfl
  have hd₀ := hn.ind.2.2 (a++[c]) b rfl (by simp) hb
  obtain ⟨j,hj⟩ := hn.median
  have ha := hn.adjacent hj
  unfold Cell.atSeam at hs
  rw [dual_cons, run_append, run_cons, run_nil] at hs
  simp only [run_append, run_cons, run_nil] at hj ha hd hd₀
  have hm := Median.move hv hd hw.gap hs.1 hj
  have hl := hj.low
  have hex : ∃ e : ℕ, (e = 0 ∨ e = 1) ∧ c.left ≤ s.m + e ∧
      j = ((s.m+e-c.left : ℕ) : ℤ) := by
    rcases hm with h|h
    · exact ⟨0,Or.inl rfl,by omega,by omega⟩
    exact ⟨1,Or.inr rfl,by omega,by omega⟩
  obtain ⟨e,he,he₁,rfl⟩ := hex
  have hnew := hs.move hv hd (e:=e) hj
  refine ⟨s.child A H c e, ?_, rfl, ?_⟩
  · apply List.mem_filterMap.mpr
    refine ⟨(c,e), moves_mem c e he, ?_⟩
    simp only [Cell.test, he₁, decide_true, Bool.true_and]
    rw [hnew.allowed hd hd₀ ha, ite_eq_left rfl]
  · simpa only [Cell.atSeam, run_append, run_cons, run_nil] using hnew

theorem grow_contains {ss : List Cell} (hs : s ∈ ss) (A H : ℕ) (o : Sheet) :
    ∃ cs, ∀ d ∈ s.children A H cs, d ∈ grow A H ss o := by
  induction ss generalizing o with
  | nil => simp at hs
  | cons x xs ih =>
    rw [grow]
    rcases List.mem_cons.mp hs with h|h
    · subst x; exact ⟨_, fun _ hd => List.mem_append_left _ hd⟩
    obtain ⟨cs,hc⟩ := ih h o.tail
    exact ⟨cs,fun d hd => List.mem_append_right _ (hc d hd)⟩

/-- Every genuine low-balance strip of the indicated length survives the
whole search, whatever certificates an untrusted supplier provides. -/
theorem search_complete {ss : List Cell} {x : Word} (hw : Low A H (a++x++b)) (hb : b ≠ [])
    (hs : s ∈ ss) (hm : s.atSeam A H a (x++b)) (os : List Sheet) (hl : x.length = os.length) :
    ∃ d ∈ search A H ss os, d.w = s.w ++ x ∧ d.atSeam A H (a++x) b := by
  induction os generalizing a x s ss with
  | nil =>
    simp only [List.length_nil, List.length_eq_zero_iff] at hl
    subst x
    exact ⟨s,hs,by simp,by simpa using hm⟩
  | cons o os ih =>
    cases x with
    | nil => simp at hl
    | cons c x =>
      have hx : Low A H (a ++ c :: (x++b)) := by simpa [List.append_assoc] using hw
      obtain ⟨cs,hc⟩ := grow_contains hs A H o
      obtain ⟨d,hd,h₁,h₂⟩ := child_exists hx (by simp [hb]) hm cs
      have hn : Low A H ((a++[c])++x++b) := by simpa [List.append_assoc] using hw
      obtain ⟨z,hz,h₃,h₄⟩ := ih hn (hc d hd) h₂ (by simpa using hl)
      exact ⟨z,hz,by simp [h₃,h₁],by simpa [List.append_assoc] using h₄⟩

end WidthTwo
end

-- Reflection.lean
section


/-! Exchanging the names of the two chains reverses each local column. -/
namespace WidthTwo
open Ch
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1000000

def Ch.reflect : Ch → Ch | P => P | L => R | R => L | M => M
def reflect (w : Word) := w.map Ch.reflect

@[simp] theorem ch_reflect_reflect (c : Ch) : c.reflect.reflect = c := by cases c <;> rfl
@[simp] theorem reflect_nil : reflect [] = [] := rfl
@[simp] theorem reflect_cons (c : Ch) (x : Word) :
    reflect (c::x) = c.reflect :: reflect x := rfl
@[simp] theorem reflect_append (a b : Word) :
    reflect (a++b) = reflect a ++ reflect b := by simp [reflect]
@[simp] theorem reflect_length (w : Word) : (reflect w).length = w.length := List.length_map _
@[simp] theorem reflect_reflect (w : Word) : reflect (reflect w) = w := by
  induction w <;> simp_all
@[simp] theorem reflect_dual (s : Bool) (w : Word) :
    reflect (dual s w) = dual (!s) w := by
  induction w with
  | nil => rfl
  | cons c w ih =>
    have hh : (c.star s).reflect = c.star (!s) := by cases c <;> cases s <;> rfl
    simp [ih,hh]
@[simp] theorem dual_reflect (s : Bool) (w : Word) :
    dual s (reflect w) = dual (!s) w := by
  induction w with
  | nil => rfl
  | cons c w ih =>
    have hh : c.reflect.star s = c.star (!s) := by cases c <;> cases s <;> rfl
    simp [ih,hh]

theorem from_end {w a b : Word} (hw : reflect w = a++b) : w = reflect a ++ reflect b := by
  simpa only [reflect_reflect, reflect_append] using congrArg reflect hw

theorem val_rev (v : V) (i : ℤ) :
    val v.reverse i = val v (v.length - 1 - i) := by
  by_cases hi : 0 ≤ i ∧ i < (v.length : ℤ)
  · have h₁ : i.toNat < v.reverse.length := by rw [List.length_reverse]; omega
    have h₂ : ((v.length : ℤ)-1-i).toNat < v.length := by omega
    have h₃ : ((v.length : ℤ)-1-i).toNat = v.length - 1 - i.toNat := by omega
    simp only [val, ite_eq_left hi.1, ite_eq_left (show (0:ℤ) ≤ v.length-1-i by omega),
      List.getElem?_eq_getElem h₁, List.getElem?_eq_getElem h₂, Option.getD_some, List.getElem_reverse]
    congr 1;exact h₃.symm
  rw [val_out (v:=v.reverse) (i:=i) (by rw [List.length_reverse]; exact hi),
    val_out (v:=v) (by omega)]

theorem step_reflect (c : Ch) (v : V) :
    step c.reflect v.reverse = (step c v).reverse := by
  have hd : (step c.reflect v.reverse).length = (step c v).length := by
    rw [dims, dims, List.length_reverse]
    cases c <;> simp [Ch.reflect, Ch.left, Ch.right]
  apply List.ext_getElem (by simpa using hd)
  intro n hl hr
  have he : val (step c.reflect v.reverse) n = val (step c v).reverse n := by
    have hj : 0 ≤ ((step c v).length : ℤ) - 1 - n ∧
        ((step c v).length : ℤ) - 1 - n < (step c v).length := by omega
    rw [val_step _ _ _ (by omega) (by omega), val_rev, val_rev, val_rev, val_step _ _ _ hj.1 hj.2]
    have h₁ : (v.length : ℤ) - 1 - (n + (c.reflect.left : ℤ) - 1) =
        (step c v).length - (1:ℤ) - n + c.left := by
      rw [dims] at *
      cases c <;> simp [Ch.reflect,Ch.left,Ch.right] at * <;> omega
    have h₂ : (v.length : ℤ) - 1 - (n + (c.reflect.left : ℤ)) =
        (step c v).length - (1:ℤ) - n + c.left - 1 := by omega
    rw [h₁,h₂,Nat.add_comm]
  simpa only [val_nat, List.getElem?_eq_getElem hl, List.getElem?_eq_getElem hr,
    Option.getD_some] using he

theorem run_reflect (w : Word) (v : V) : run (reflect w) v.reverse = (run w v).reverse := by
  induction w generalizing v with
  | nil => rfl
  | cons c w ih => simp only [reflect_cons,run_cons,step_reflect,ih]

@[simp] theorem run_reflect_one (w : Word) : run (reflect w) [1] = (run w [1]).reverse :=
  run_reflect w [1]

theorem Indecomp.reflectWord {w : Word} (hi : Indecomp w) : Indecomp (reflect w) := by
  refine ⟨by simpa using hi.1,by simpa using hi.2.1,?_⟩
  intro a b hw ha hb
  have he := hi.2.2 _ _ (from_end hw) (by simpa [← List.length_pos_iff] using ha)
    (by simpa [← List.length_pos_iff] using hb)
  simpa using he

theorem dot_reverse (v u : V) (h : v.length = u.length) :
    dot v.reverse u.reverse = dot v u := by
  have he : ∀ n : ℕ, n ≤ v.length →
      mass v.reverse u.reverse n + mass v u (v.length-n) = dot v u := by
    intro n
    induction n with
    | zero =>
      intro _
      have hh := below_high v u (i:=v.length) le_rfl
      rw [below_nat] at hh
      simp [hh, show mass v.reverse u.reverse 0 = 0 by rfl]
    | succ n ih =>
      intro hn
      have hh := ih (by omega)
      rw [show v.length-n = (v.length-(n+1))+1 by omega, mass_succ v u] at hh
      rw [mass_succ, val_rev, val_rev, ← h,
        show (v.length : ℤ) - 1 - n = ((v.length-(n+1) : ℕ) : ℤ) by omega]
      omega
  have ht := he v.length le_rfl
  rw [← below_nat, below_high _ _ (by simp), Nat.sub_self, show mass v u 0 = 0 by rfl, add_zero] at ht
  exact ht

theorem mass_reverse (v u : V) (h : v.length = u.length) (n : ℕ) :
    mass v.reverse u.reverse n + mass v u (v.length-n) = dot v u := by
  induction n with
  | zero =>
    have hh := below_high v u (i:=v.length) le_rfl
    rw [below_nat] at hh
    simp [hh, show mass v.reverse u.reverse 0 = 0 by rfl]
  | succ n ih =>
    by_cases hn : n < v.length
    · rw [show v.length-n = (v.length-(n+1))+1 by omega, mass_succ v u] at ih
      rw [mass_succ, val_rev, val_rev, ← h,
        show (v.length : ℤ) - 1 - n = ((v.length-(n+1) : ℕ) : ℤ) by omega]
      omega
    rw [mass_succ, val_ge (v:=v.reverse) (i:=n) (by rw [List.length_reverse]; omega),
      show v.length-(n+1) = v.length-n by omega, zero_mul, add_zero]
    exact ih

theorem total_reflect {w : Word} (hi : Indecomp w) : total (reflect w) = total w := by
  have h := hi.2.1
  unfold total
  rw [run_reflect_one]
  obtain ⟨x,hx⟩ := List.length_eq_one_iff.mp h
  simp [hx]

theorem balance_reflect_le {w : Word} (hi : Indecomp w) : balance (reflect w) ≤ balance w := by
  apply balance_le
  intro a b he n
  have hw := from_end he
  rw [total_reflect hi,hw]
  let i := (run (reflect a) [1]).length - n
  have hh := minority_le (reflect a) (reflect b) i
  have hval : Valid (reflect a ++ reflect b) := hw ▸ hi.valid
  have hm : cut a b n + cut (reflect a) (reflect b) i = total (reflect a ++ reflect b) := by
    rw [← seam_total hval]
    have hr := mass_reverse _ _ hval.seam.symm n
    have hs : (run (dual true (reflect b)) [1]).reverse = run (dual true b) [1] := by
      rw [← run_reflect_one, dual_reflect, reflect_dual]; rfl
    rw [hs, ← run_reflect_one, reflect_reflect] at hr
    exact hr
  convert hh using 1
  unfold minority
  congr 2
  omega

theorem balance_reflect {w : Word} (hi : Indecomp w) : balance (reflect w) = balance w :=
  le_antisymm (balance_reflect_le hi) (by simpa using balance_reflect_le hi.reflectWord)

theorem Indecomp.dualWord {w : Word} (hi : Indecomp w) (s : Bool) : Indecomp (dual s w) := by
  cases s
  · simpa using hi.dualTrue.reflectWord
  exact hi.dualTrue

theorem balance_dual {w : Word} (hi : Indecomp w) (s : Bool) : balance (dual s w) = balance w := by
  cases s
  · simpa using (balance_reflect hi.dualTrue).trans (balance_dual_true hi.valid)
  exact balance_dual_true hi.valid

end WidthTwo
end

-- Caps.lean
section

namespace WidthTwo
open Ch

def C : Word := [L,P,M,R,L,P,M,R,P,L,M,R,P,L,M,P,R,R,L,L,L,R,R,M,P,L,M]
def B : Word := [R,L,P,M,R,P,L,M]

def initial (A H : ℕ) := Cell.start A H [] (Span.same [1,1]) 1 []

def guardZ (a d : ℕ) : Row := ⟨Span.same [0,1],Span.same [1,0],d,a⟩

def midStart (a : ℕ) := Cell.start 348843 1000000 []
    ⟨[100000,76695],[100000,76715]⟩ 0 [guardZ a 100000]

def forced (target : Word) (ss : List Cell) : Bool :=
  ss.all (fun s => decide (s.w.take target.length = target))

def cap0 := initial 34884238 100000000
def cap1 := initial 34884237267 100000000000
def repeat0 := midStart 64688
def ceiling0 := midStart 64899

end WidthTwo
end

-- Normal.lean
section



namespace WidthTwo
open Ch
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1300000

/-- Rank one is named so the path using the first X-element has a strict
majority. This definition has no dependence on the chosen pruning cutoff. -/
def Named (w : Word) : Prop :=
  ∃ b, w = P::b ∧ 2 * cut [P] b 1 < total w

theorem two_iff {v : V} : v.length = 2 ↔ ∃ x y : ℕ, v = [x,y] := by
  cases v with
  | nil => simp
  | cons x xs =>
    cases xs with
    | nil => simp
    | cons y ys => simp

theorem Positive.two {v : V} (hp : Positive v) (he : v.length = 2) :
    ∃ x y : ℕ, v = [x,y] ∧ 0 < x ∧ 0 < y := by
  obtain ⟨x,y,rfl⟩ := two_iff.mp he
  exact ⟨x,y,rfl,hp 0 le_rfl (by simp),hp 1 (by decide) (by simp)⟩

theorem Valid.suffix_pos {a b : Word} (hv : Valid (a++b)) : Positive (run (dual true b) [1]) :=
  Valid.positive (a:=dual true b) (b:=dual true a) (by simpa only [dual_append] using hv.rev)

theorem Indecomp.first {w : Word} (hi : Indecomp w) : ∃ b, w = P::b ∧ b ≠ [] := by
  have hlen := hi.1
  cases w with
  | nil => simp at hlen
  | cons c b =>
    have hb : b ≠ [] := by intro hh; subst b; simp at hlen
    have hn := hi.2.2 [c] b rfl (by simp) hb
    cases c with
    | P => exact ⟨b,rfl,hb⟩
    | L | R | M => contradiction

theorem Low.dualWord {A H : ℕ} {w : Word} (h : Low A H w) (s : Bool) : Low A H (dual s w) :=
  ⟨h.pos,h.gap,h.ind.dualWord s,by rw [balance_dual h.ind]; exact h.lt⟩

theorem Low.exchange {A H : ℕ} {w : Word} (h : Low A H w) : Low A H (reflect w) :=
  ⟨h.pos,h.gap,h.ind.reflectWord,by rw [balance_reflect h.ind]; exact h.lt⟩

theorem Low.normal {A H : ℕ} {w : Word} (h : Low A H w) : Named w ∨ Named (reflect w) := by
  obtain ⟨b,rfl,_⟩ := h.ind.first
  have hw : Valid ([P]++b) := h.ind.valid
  have he := hw.seam
  change (run (dual true b) [1]).length = 2 at he
  obtain ⟨x,y,hv⟩ := two_iff.mp he
  have ht := seam_total hw
  have hk := (show Low A H ([P]++b) from h).cut_lt 1
  have ha := h.gap
  have hh : total (P::b) = x + y := by
    rw [← List.singleton_append, ← ht, hv]
    simp [run,step,rise,dot]
  have hc : cut [P] b 1 = x := by simp [cut,hv, mass, show run [P] [1] = [1,1] by rfl]
  have hr : cut [P] (reflect b) 1 = y := by
    have hz : run (dual true (reflect b)) [1] = (run (dual true b) [1]).reverse := by
      rw [← run_reflect_one, dual_reflect, reflect_dual]
    unfold cut
    rw [hz,hv]
    simp [mass,step,rise]
  rcases lt_trichotomy x y with ho|ho|ho
  · exact Or.inl ⟨b,rfl,by rw [hc,hh]; omega⟩
  · rw [← ho] at hh
    change H * min (cut [P] b 1) (total (P::b)-cut [P] b 1) < A * total (P::b) at hk
    rw [hh,hc,show x+x-x=x by omega,min_self,mul_add] at hk
    nlinarith
  exact Or.inr ⟨reflect b,rfl,by rw [hr,total_reflect h.ind,hh]; omega⟩

theorem Low.normalDual {A H : ℕ} {w : Word} (h : Low A H w) : ∃ s, Named (dual s w) := by
  rcases (h.dualWord true).normal with hh|hh
  · exact ⟨true,hh⟩
  exact ⟨false,by simpa using hh⟩

theorem Low.initial {A H : ℕ} {b : Word} (h : Low A H (P::b)) (hn : Named (P::b)) :
    (initial A H).atSeam A H [P] b := by
  obtain ⟨c,hc,hmajor⟩ := hn
  cases hc
  have hw : Valid ([P]++b) := h.ind.valid
  have he := hw.seam
  change (run (dual true b) [1]).length = 2 at he
  obtain ⟨x,y,hv⟩ := two_iff.mp he
  have ht := seam_total hw
  have hk := (show Low A H ([P]++b) from h).cut_lt 1
  have hh : total (P::b) = x + y := by
    rw [← List.singleton_append, ← ht, hv]
    simp [run,step,rise,dot]
  have hp := h.ind.valid.total_pos
  have hz := Nat.mul_pos h.pos hp
  have hcut : cut [P] b 1 = x := by simp [cut,hv,mass,show run [P] [1] = [1,1] by rfl]
  rw [hcut,hh] at hmajor
  change H * min (cut [P] b 1) (total (P::b)-cut [P] b 1) < A * total (P::b) at hk
  rw [hh,hcut,min_eq_left (by omega)] at hk
  rw [hh] at hz
  have hm : Median A H [1,1] (run (dual true b) [1]) 1 := by
    rw [hv]
    refine ⟨by decide,by decide,?_,?_⟩
    · simpa [below,mass,dot] using hk
    · change H * dot [1,1] [x,y] < H * mass [1,1] [x,y] 2 + A * dot [1,1] [x,y]
      simp [mass,dot,hz]
  exact start_matches [] hm he.symm (Mix.one [1,1]) (old:=[]) (by simp)

theorem Low.middle_median {a b : Word} (hw : Low 348843 1000000 (a++b))
    {p q : ℕ} (hv : run a [1] = [p,q]) (hq : 100000*q ≤ 76715*p) :
    Median 348843 1000000 [p,q] (run (dual true b) [1]) 0 := by
  obtain ⟨i,hi⟩ := hw.median
  have ha := hw.adjacent hi
  rw [hv] at hi ha
  have hl := hi.low
  have hr := hi.high
  have he : i = 0 ∨ i = 1 := by simp only [List.length_cons,List.length_nil] at hr; omega
  rcases he with rfl|rfl
  · exact hi
  have hx := ha.left
  change (1000000-2*348843)*p < 348843*q at hx
  omega

theorem Mix.weight_positive {l r t : ℕ} {v : Span} {p q : ℕ} (hm : Mix l r t v [p,q])
    (hp : 0 < p) : 0 < l+r := by
  by_contra hx
  have h := hm.eqn 0
  rw [show l=0 by omega, show r=0 by omega, val_cons_zero, zero_mul, zero_mul, zero_add] at h
  exact (Nat.mul_pos hm.pos hp).ne h

theorem guardZ_holds {a d x y l r : ℕ} (h : a*x < d*y) (hv : 0 < l+r) :
    (guardZ a d).holds l r [x,y] := by
  refine ⟨⟨rfl,rfl⟩,⟨rfl,rfl⟩,?_⟩
  simp [guardZ,Span.same,Span.cost,dot]
  nlinarith [Nat.mul_lt_mul_of_pos_left h hv]

theorem guardZrev_holds {a d x y l r : ℕ} (h : d*y < a*x) (hv : 0 < l+r) :
    (Row.mk (Span.same [1,0]) (Span.same [0,1]) a d).holds l r [x,y] := by
  refine ⟨⟨rfl,rfl⟩,⟨rfl,rfl⟩,?_⟩
  simp [Span.same,Span.cost,dot]
  nlinarith [Nat.mul_lt_mul_of_pos_left h hv]

theorem Low.midStart {a b : Word} (hw : Low 348843 1000000 (a++b))
    {p q x y z : ℕ} (hv : run a [1] = [p,q]) (hu : run (dual true b) [1] = [x,y])
    (hp : 0 < p) (hlo : 76695*p ≤ 100000*q) (hhi : 100000*q ≤ 76715*p)
    (hz : z*x < 100000*y) : (WidthTwo.midStart z).atSeam 348843 1000000 a b := by
  have hm := hw.middle_median hv hhi
  rw [hu] at hm
  unfold Cell.atSeam
  rw [hv,hu]
  have h := Mix.segment (by decide : 76695 < 76715) (by decide : 0 < 100000) hp hlo hhi
  apply start_matches [] hm rfl h
  simpa only [List.mem_singleton,forall_eq] using guardZ_holds hz (h.weight_positive hp)

end WidthTwo
end

-- Join.lean
section

namespace WidthTwo
open Ch
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1800000

def orient (s : Bool) (v : V) : V := if s then v else v.reverse
def Span.orientBy (v : Span) (s : Bool) := Span.mk (orient s v.lo) (orient s v.hi)

theorem dual_twice (s : Bool) (w : Word) :
    run (dual true (dual s w)) [1] = orient s (run w [1]) := by
  cases s
  · change run (dual true (dual false w)) [1] = (run w [1]).reverse
    have he : dual false w = reflect (dual true w) := by simp
    rw [he,dual_reflect]
    have hh : dual false (dual true w) = reflect w := by
      exact (reflect_dual true (dual true w)).symm.trans (congrArg reflect (dual_dual true w))
    simp only [Bool.not_true]
    rw [hh,run_reflect_one]
  simp [orient]

theorem Mix.orientBy {l r t : ℕ} {x : Span} {v : V} (h : Mix l r t x v) (s : Bool) :
    Mix l r t (x.orientBy s) (orient s v) := by
  cases s
  · refine ⟨h.pos,?_,?_⟩
    · simpa [Span.orientBy,orient,Span.dims] using h.size
    intro i
    simp only [Span.orientBy,orient, Bool.false_eq_true,↓reduceIte,val_rev,h.size.1,h.size.2]
    exact h.eqn _
  exact h

theorem Mix.pay {l r t : ℕ} {x : Span} {v : V} (h : Mix l r t x v) (z : V) :
    l * WidthTwo.dot z x.lo + r * WidthTwo.dot z x.hi = t * WidthTwo.dot z v := by
  rw [dot_comm z x.lo, dot_comm z x.hi, dot_comm z v]
  exact h.dot z

theorem Mix.endpoint_nonpos {l r t a b : ℕ} {z : Span} {v x y : V}
    (h : Mix l r t z v) (hl : a * WidthTwo.dot x z.lo ≤ b * WidthTwo.dot y z.lo)
    (hr : a * WidthTwo.dot x z.hi ≤ b * WidthTwo.dot y z.hi) : a * WidthTwo.dot x v ≤ b * WidthTwo.dot y v := by
  apply Nat.le_of_mul_le_mul_left _ h.pos
  rw [mul_left_comm t a, mul_left_comm t b,← h.pay,← h.pay]
  nlinarith [Nat.mul_le_mul_left l hl, Nat.mul_le_mul_left r hr]

def Row.canMeet (z : Row) (v : Span) : Bool :=
  decide (z.b * WidthTwo.dot z.neg.lo v.lo < z.a * WidthTwo.dot z.pos.lo v.lo) ||
  decide (z.b * WidthTwo.dot z.neg.lo v.hi < z.a * WidthTwo.dot z.pos.lo v.hi) ||
  decide (z.b * WidthTwo.dot z.neg.hi v.lo < z.a * WidthTwo.dot z.pos.hi v.lo) ||
  decide (z.b * WidthTwo.dot z.neg.hi v.hi < z.a * WidthTwo.dot z.pos.hi v.hi)

theorem Row.holds.canMeet {l r x y t : ℕ} {z : Row} {u : V} {v : Span}
    (h : z.holds l r u) (hu : Mix x y t v u) : z.canMeet v = true := by
  by_contra hh
  simp [Row.canMeet] at hh
  have hl := hu.endpoint_nonpos hh.1.1.1 hh.1.1.2
  have hr := hu.endpoint_nonpos hh.1.2 hh.2
  have hz := h.2.2
  unfold Span.cost at hz
  nlinarith [Nat.mul_le_mul_left l hl, Nat.mul_le_mul_left r hr]

/-- A reflected distribution has the reflected median. This lets the
finite checker avoid considering incompatible indices in a joined pair. -/
theorem Median.reverse {A H : ℕ} {v u : V} {i : ℕ} (h : Median A H v u (i:ℤ))
    (e : v.length=u.length) :
    Median A H v.reverse u.reverse ((v.length:ℤ)-1-i) := by
  have hi := h.high
  have hl := h.lo
  have hu := h.hi
  have row (k : ℕ) (hk : k≤v.length) :
      H * below v.reverse u.reverse ((v.length:ℤ)-k) + H * below v u k = H * dot v u := by
    rw [show (v.length:ℤ)-k=((v.length-k:ℕ):ℤ) by omega,below_nat,below_nat,←Nat.mul_add]
    have hh := mass_reverse v u e (v.length-k)
    rw [show v.length-(v.length-k)=k by omega] at hh
    rw [hh]
  have a := row i (by omega)
  have b := row (i+1) (by omega)
  rw [Nat.cast_succ] at b
  refine ⟨by omega,by rw [List.length_reverse];omega,?_,?_⟩
  · rw [dot_reverse _ _ e,show (v.length:ℤ)-1-i=v.length-((i:ℤ)+1) by omega]
    omega
  rw [dot_reverse _ _ e,show (v.length:ℤ)-1-i+1=v.length-(i:ℤ) by omega]
  omega

def medianFits (s : Bool) (i j d : ℕ) :=
  if s then decide (i=j) else decide (i+j+1=d)

theorem medianFits_true {s : Bool} {A H i j : ℕ} {v u : V} (hg : 2*A<H)
    (he : v.length = u.length) (hx : Median A H v (orient s u) i)
    (hy : Median A H u (orient s v) j) :
    medianFits s i j v.length = true := by
  cases s
  · change Median A H v u.reverse i at hx
    change Median A H u v.reverse j at hy
    have hp := hy.reverse (by rw [List.length_reverse,he])
    rw [List.reverse_reverse] at hp
    have hh := Median.unique hg (hx.swap (by rw [List.length_reverse,he])) hp
    simp only [medianFits,Bool.false_eq_true,↓reduceIte,decide_eq_true_eq]
    omega
  change Median A H v u i at hx
  change Median A H u v j at hy
  have hh := Median.unique hg (hx.swap he) hy
  simp only [medianFits,↓reduceIte,decide_eq_true_eq]
  omega

def Cell.possible (x y : Cell) (s : Bool) : Bool :=
  decide (x.v.lo.length = y.v.lo.length) &&
  medianFits s x.m y.m x.v.lo.length &&
  x.rows.all (·.canMeet (y.v.orientBy s)) && y.rows.all (·.canMeet (x.v.orientBy s))

theorem possible_true {x y : Cell} {s : Bool} {A H : ℕ} {a b : Word}
    (hg : 2*A < H) (hw : Valid (a ++ dual s b))
    (hx : x.atSeam A H a (dual s b)) (hy : y.atSeam A H b (dual s a)) :
    x.possible y s = true := by
  obtain ⟨hm,l,r,t,hv,hr⟩ := hx
  obtain ⟨hn,i,j,k,hu,hs⟩ := hy
  have hd := hw.seam
  rw [dual_twice] at hm hn hr hs hd
  have h₁ : (run b [1]).length = (run a [1]).length := by
    cases s <;> simpa [orient] using hd
  simp only [Cell.possible, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
  refine ⟨⟨⟨?_,?_⟩,fun z hz => (hr z hz).canMeet (hu.orientBy s)⟩,
    fun z hz => (hs z hz).canMeet (hv.orientBy s)⟩
  · rw [hv.size.1,hu.size.1,h₁]
  rw [hv.size.1]
  exact medianFits_true hg h₁.symm hm hn

def pairsPass (L R : List Cell) (p : Word → Word → Bool → Bool) : Bool :=
  L.all fun x => R.all fun y =>
    (!x.possible y false || p x.w y.w false) && (!x.possible y true || p x.w y.w true)

theorem pairsPass_sound {L R : List Cell} {p : Word → Word → Bool → Bool}
    {s : Bool} {x y : Cell} (hh : pairsPass L R p = true) (hx : x ∈ L) (hy : y ∈ R)
    (hm : x.possible y s = true) : p x.w y.w s = true := by
  simp only [pairsPass, List.all_eq_true, Bool.and_eq_true] at hh
  cases s
  · simpa [hm] using (hh x hx y hy).1
  simpa [hm] using (hh x hx y hy).2

theorem align {a b c d : Word} (he : a++b = c++d) (hl : a.length ≤ c.length) :
    ∃ x : Word, c = a++x ∧ b=x++d := by
  induction a generalizing c with
  | nil => exact ⟨c,rfl,he⟩
  | cons y a ih =>
    cases c with
    | nil => simp at hl
    | cons z c =>
      simp only [List.cons_append, List.cons.injEq] at he
      obtain ⟨x,h₁,h₂⟩ := ih he.2 (by simpa using hl)
      exact ⟨x,by simp [h₁,he.1],h₂⟩

theorem centerExists {w a b : Word} {s : Bool}
    (ha : ∃ r, w = a++r) (hb : ∃ t, dual s w = b++t)
    (hl : a.length+b.length ≤ w.length) :
    ∃ z, w = a++z++dual s b := by
  obtain ⟨r,hr⟩ := ha
  obtain ⟨t,ht⟩ := hb
  have he : w = dual s t ++ dual s b := by
    simpa only [dual_dual,dual_append] using congrArg (dual s) ht
  rw [he,List.length_append,length_dual,length_dual] at hl
  obtain ⟨z,hz,_⟩ := align (hr.symm.trans he) (by rw [length_dual]; omega)
  exact ⟨z, by rw [he,hz]⟩

/-- The same general seam lemma drives the small orders and the sixteen
central searches. No assumptions are made on the oracle's choices. -/
theorem joined_pass {A H : ℕ} {w a b : Word} {x y : Cell} {s : Bool}
    {lo ro : List Sheet} {p : Word → Word → Bool → Bool}
    (hw : Low A H w) (ha : a ≠ []) (hb : b ≠ [])
    (hx : ∃ r, w = a++r ∧ x.atSeam A H a r)
    (hy : ∃ t, dual s w = b++t ∧ y.atSeam A H b t)
    (h₁ : x.w = []) (h₂ : y.w = [])
    (hl : w.length = a.length + lo.length + ro.length + b.length)
    (hh : pairsPass (search A H [x] lo) (search A H [y] ro) p = true) :
    ∃ i j : Word, w = (a++i) ++ dual s (b++j) ∧ p i j s = true := by
  obtain ⟨r,hr,hx⟩ := hx
  obtain ⟨t,ht,hy⟩ := hy
  obtain ⟨z,hz⟩ := centerExists (s:=s) ⟨r,hr⟩ ⟨t,ht⟩ (by omega)
  have hzlen : z.length = lo.length + ro.length := by
    rw [hz,List.length_append,List.length_append,length_dual] at hl
    omega
  let i := z.take lo.length
  let j := dual s (z.drop lo.length)
  have hil : i.length = lo.length := by simp [i,hzlen]
  have hjl : j.length = ro.length := by simp [j,hzlen]
  have he : w = (a++i) ++ dual s (b++j) := by
    simp only [j,i,dual_append,dual_dual,List.append_assoc]
    simpa only [List.append_assoc] using
      (show w = a ++ (z.take lo.length ++ z.drop lo.length) ++ dual s b by rw [List.take_append_drop,hz])
  have he' : dual s w = (b++j) ++ dual s (a++i) := by rw [he,dual_append,dual_dual]
  have hr' : r = i ++ dual s (b++j) :=
    List.append_cancel_left (hr.symm.trans (he.trans (List.append_assoc _ _ _)))
  have ht' : t = j ++ dual s (a++i) :=
    List.append_cancel_left (ht.symm.trans (he'.trans (List.append_assoc _ _ _)))
  rw [hr'] at hx
  rw [ht'] at hy
  have hleft : Low A H ((a++i) ++ dual s (b++j)) := he ▸ hw
  have hright : Low A H ((b++j) ++ dual s (a++i)) := he' ▸ hw.dualWord s
  obtain ⟨X,hX,eX,mX⟩ := search_complete hleft
    (by intro eq; have h := congrArg List.length eq; simp [hb] at h)
    (show x ∈ [x] by simp) hx lo hil
  obtain ⟨Y,hY,eY,mY⟩ := search_complete hright
    (by intro eq; have h := congrArg List.length eq; simp [ha] at h)
    (show y ∈ [y] by simp) hy ro hjl
  have hpass := pairsPass_sound hh hX hY (possible_true hleft.gap hleft.ind.valid mX mY)
  exact ⟨i,j,he,by simpa [eX,eY,h₁,h₂] using hpass⟩

end WidthTwo
end

-- Finite.lean
section

namespace WidthTwo
open Ch
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1800000

/-- A classification includes existence and realization of all named winners
as well as the converse implication for every possible word. -/
structure Classified (n : ℕ) (z : ℝ) (ws : List Word) : Prop where
  existsWinner : ws ≠ []
  wins : ∀ w ∈ ws, w.length = n ∧ Indecomp w ∧ balance w = z
  only : ∀ w, w.length = n → Indecomp w → balance w ≤ z → w ∈ ws ∨ reflect w ∈ ws

theorem Classified.minimum {n : ℕ} {z : ℝ} {ws : List Word} (h : Classified n z ws) :
    IsLeast {r : ℝ | ∃ w, w.length = n ∧ Indecomp w ∧ balance w = r} z := by
  obtain ⟨w,hw⟩ := List.exists_mem_of_ne_nil ws h.existsWinner
  refine ⟨⟨w,h.wins w hw⟩, ?_⟩
  rintro r ⟨x,hx,hi,rfl⟩
  rcases le_total z (balance x) with hle|hle
  · exact hle
  rcases h.only x hx hi hle with hm|hm
  · exact (h.wins x hm).2.2.symm.le
  rw [← balance_reflect hi]; exact (h.wins _ hm).2.2.symm.le

theorem Classified.iff {n : ℕ} {z : ℝ} {ws : List Word} (h : Classified n z ws)
    {x : Word} (hx : x.length = n) (hi : Indecomp x) :
    balance x = z ↔ x ∈ ws ∨ reflect x ∈ ws := by
  refine ⟨fun he => h.only x hx hi he.le, ?_⟩
  rintro (hm|hm)
  · exact (h.wins x hm).2.2
  rw [← balance_reflect hi]; exact (h.wins _ hm).2.2

def proper (w : Word) : Bool :=
  decide (2 ≤ w.length) && decide ((run w [1]).length = 1) &&
  (List.range w.length).all (fun i => decide (i = 0 ∨ 2 ≤ (run (w.take i) [1]).length))

theorem proper_sound {w : Word} (h : proper w = true) : Indecomp w := by
  simp only [proper,Bool.and_eq_true, decide_eq_true_eq,List.all_eq_true,List.mem_range] at h
  refine ⟨h.1.1,h.1.2,?_⟩
  rintro a b rfl ha hb
  have hlen : a.length < (a++b).length := by simpa using List.length_pos_iff.mpr hb
  have hh := (h.2 a.length hlen).resolve_left (by simpa using ha)
  simpa using hh

def lowAt (n A H : ℕ) (v u : V) (i : ℕ) : Bool :=
  let t := mass v u i
  decide (H * min t (n-t) ≤ A*n)

def within (A H : ℕ) (w : Word) : Bool :=
  (List.range (w.length+1)).all fun t =>
    let v := run (w.take t) [1]
    let u := run (dual true (w.drop t)) [1]
    (List.range v.length).all (lowAt (total w) A H v u)

theorem minority_bound {t n A H : ℕ} (hn : 0 < n) (hh : 0 < H) :
    minority n t ≤ (A : ℝ)/H ↔ H * min t (n-t) ≤ A*n := by
  unfold minority
  rw [div_le_div_iff₀ (by exact_mod_cast hn) (by exact_mod_cast hh), mul_comm _ (H : ℝ)]
  norm_cast

theorem within_iff {A H : ℕ} {w : Word} (hw : Valid w) (hh : 0 < H) :
    within A H w = true ↔ balance w ≤ (A : ℝ)/H := by
  simp only [within, List.all_eq_true, List.mem_range, lowAt, decide_eq_true_eq]
  constructor
  · intro h
    apply balance_le
    intro a b he i
    rw [minority_bound hw.total_pos hh]
    by_cases hi : i < (run a [1]).length
    · have hlen : a.length < w.length+1 := by rw [he,List.length_append]; omega
      have ht : w.take a.length = a := by rw [he]; simp
      have hd : w.drop a.length = b := by rw [he]; simp
      have hz := h a.length hlen
      rw [ht,hd] at hz
      exact hz i hi
    have hm : cut a b i = total w := by
      unfold cut
      rw [← below_nat, below_high _ _ (by omega),he]
      exact seam_total (he ▸ hw)
    rw [hm,Nat.sub_self,min_zero,mul_zero]; omega
  intro h t _ i _
  have he := (minority_bound (A:=A) (t:=cut (w.take t) (w.drop t) i)
    hw.total_pos hh).mp (by
      have hm := minority_le (w.take t) (w.drop t) i
      rw [List.take_append_drop] at hm
      exact le_trans hm h)
  exact he

def onePeak (A H : ℕ) (w : Word) (t : ℕ) : Bool :=
  let n := total w
  let c := cut (w.take t) (w.drop t) 1
  decide (A*n ≤ H * min c (n-c))

theorem onePeak_lower {A H : ℕ} {w : Word} (hw : Valid w) (hh : 0 < H)
    {t : ℕ} (hp : onePeak A H w t = true) : (A : ℝ)/H ≤ balance w := by
  simp only [onePeak,decide_eq_true_eq] at hp
  have hm := minority_le (w.take t) (w.drop t) 1
  rw [List.take_append_drop] at hm
  apply le_trans _ hm
  unfold minority
  rw [div_le_div_iff₀ (by exact_mod_cast hh) (by exact_mod_cast hw.total_pos), mul_comm _ (H:ℝ)]
  exact_mod_cast hp

structure Entry where
  n : ℕ
  a : ℕ
  b : ℕ
  winners : List Word
  deriving Repr, DecidableEq, Inhabited

noncomputable def Entry.value (e : Entry) : ℝ := (e.a : ℝ) / e.b

def Entry.realized (e : Entry) : Bool :=
  decide (0 < e.b) && !e.winners.isEmpty &&
  e.winners.all fun w => decide (w.length = e.n) && proper w && within e.a e.b w &&
    (onePeak e.a e.b w 1 || onePeak e.a e.b w (w.length-1))

theorem Entry.realized_spec {e : Entry} (hr : e.realized = true) :
    0 < e.b ∧ e.winners ≠ [] ∧
    ∀ w ∈ e.winners, w.length = e.n ∧ Indecomp w ∧ balance w = e.value := by
  simp only [Entry.realized,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,
    Bool.or_eq_true] at hr
  have hh := hr.1.1
  refine ⟨hh, ?_, ?_⟩
  · intro he; have := hr.1.2; simp [he] at this
  intro w hw
  obtain ⟨⟨⟨he,hp⟩,hb⟩,hl⟩ := hr.2 w hw
  have hi := proper_sound hp
  refine ⟨he,hi, le_antisymm ((within_iff hi.valid hh).mp hb) ?_⟩
  rcases hl with hl|hl <;> exact onePeak_lower hi.valid hh hl

def smallVerdict (e : Entry) (i j : Word) (s : Bool) :=
  let w : Word := (P::i) ++ dual s (P::j)
  decide (w ∈ e.winners) || !within e.a e.b w

noncomputable def decimal : ℝ := 348843/1000000

/-- Check the larger of the proposed minimum and the decimal cutoff.
This also certifies uniqueness throughout the full decimal window. -/
def margin (e : Entry) : Entry :=
  if e.a * 1000000 < 348843 * e.b then ⟨e.n,348843,1000000,e.winners⟩ else e

theorem margin_eq {e : Entry} (hb : 0<e.b) :
    0<(margin e).b ∧ (margin e).winners=e.winners ∧
    (margin e).value=max e.value decimal := by
  have h : e.value<decimal ↔ e.a * 1000000 < 348843 * e.b := by
    rw [Entry.value,decimal,div_lt_div_iff₀ (by exact_mod_cast hb) (by norm_num)]
    norm_cast
  unfold margin
  split
  next ht => exact ⟨show (0:ℕ)<1000000 by decide,rfl,(max_eq_right (h.mpr ht).le).symm⟩
  next ht => exact ⟨hb,rfl,(max_eq_left (le_of_not_gt (mt h.mp ht))).symm⟩

def smallOK (A H : ℕ) (e : Entry) (lo ro : List Sheet) : Bool :=
  e.realized && decide (0 < A ∧ 2*A < H ∧ (margin e).a*H < A*(margin e).b) &&
  decide (e.n = 1 + lo.length + ro.length + 1) &&
  pairsPass (search A H [initial A H] lo) (search A H [initial A H] ro) (smallVerdict (margin e))

theorem smallOK_covered {A H : ℕ} {e : Entry} {lo ro : List Sheet} (he : smallOK A H e lo ro = true) :
    Classified e.n e.value e.winners ∧
    ∀ w : Word, w.length=e.n → Indecomp w → balance w ≤ decimal → balance w=e.value := by
  simp only [smallOK,Bool.and_eq_true,decide_eq_true_eq] at he
  obtain ⟨⟨⟨hr,hA,hgap,hlt⟩,hlen⟩,hh⟩ := he
  obtain ⟨hb,hn,hwin⟩ := Entry.realized_spec hr
  obtain ⟨hb',hn',hm⟩ := margin_eq hb
  have hz : (margin e).value < (A:ℝ)/H := by
    have hH : 0 < H := by omega
    unfold Entry.value
    rw [div_lt_div_iff₀ (by exact_mod_cast hb') (by exact_mod_cast hH)]
    exact_mod_cast hlt
  have reduced : ∀ w : Word, w.length=e.n → Low A H w → Named w →
      balance w ≤ (margin e).value → w ∈ e.winners := by
    intro w hw hg hname hbest
    obtain ⟨s,hs⟩ := hg.normalDual
    have hstart : ∀ z : Word, Low A H z → Named z →
        ∃ t, z = [P]++t ∧ (initial A H).atSeam A H [P] t := by
      intro z hz' h
      obtain ⟨t,rfl,hx⟩ := h
      exact ⟨t,rfl,hz'.initial ⟨t,rfl,hx⟩⟩
    obtain ⟨i,j,hw',hp⟩ := joined_pass (s:=s) hg (by simp) (by simp)
      (hstart _ hg hname) (hstart _ (hg.dualWord s) hs) rfl rfl
      (by simpa [hw] using hlen) hh
    have hq : within (margin e).a (margin e).b w = true := (within_iff hg.ind.valid hb').mpr hbest
    change w = (P::i) ++ dual s (P::j) at hw'
    simpa only [smallVerdict,← hw',hq,hn',Bool.not_true,Bool.or_false,decide_eq_true_eq] using hp
  have cover : ∀ w : Word, w.length=e.n → Indecomp w → balance w ≤ max e.value decimal →
      w ∈ e.winners ∨ reflect w ∈ e.winners := by
    intro w hw hi hx
    rw [←hm] at hx
    have hg : Low A H w := ⟨hA,hgap,hi,lt_of_le_of_lt hx hz⟩
    rcases hg.normal with hname|hname
    · exact Or.inl (reduced w hw hg hname hx)
    exact Or.inr (reduced _ (by simpa using hw) hg.exchange hname (by rwa [balance_reflect hi]))
  have hc : Classified e.n e.value e.winners :=
    ⟨hn,hwin,fun w hw hi hx => cover w hw hi (hx.trans (le_max_left _ _))⟩
  exact ⟨hc,fun w hw hi hx => (hc.iff hw hi).mpr (cover w hw hi (hx.trans (le_max_right _ _)))⟩

theorem smallOK_sound {A H : ℕ} {e : Entry} {lo ro : List Sheet} (he : smallOK A H e lo ro = true) :
    Classified e.n e.value e.winners := (smallOK_covered he).1

theorem two_unique {w : Word} (hw : w.length = 2) (hi : Indecomp w) : w = [P,M] := by
  obtain ⟨b,rfl,_⟩ := hi.first
  have he : b.length = 1 := by simpa using hw
  obtain ⟨c,rfl⟩ := List.length_eq_one_iff.mp he
  have hh := hi.2.1
  cases c <;> first | rfl | contradiction

theorem two_classified : Classified 2 (1/2) [[P,M]] := by
  let e : Entry := ⟨2,1,2,[[P,M]]⟩
  have h : e.realized = true := by decide +kernel
  obtain ⟨_,hn,hw⟩ := Entry.realized_spec h
  refine ⟨hn,?_,fun w hl hi _ => Or.inl (by simp [two_unique hl hi])⟩
  simpa [e,Entry.value] using hw

end WidthTwo
end

-- SmallTable.lean
section

namespace WidthTwo
open Ch
set_option maxHeartbeats 200000000
set_option maxRecDepth 100000
def E2 : Entry := ⟨2,1,2,[[P,M]]⟩
def E3 : Entry := ⟨3,1,3,[[P,L,M]]⟩
def E4 : Entry := ⟨4,2,5,[[P,L,R,M]]⟩
def E5 : Entry := ⟨5,3,8,[[P,L,R,L,M]]⟩
def E6 : Entry := ⟨6,5,14,[[P,L,P,M,R,M]]⟩
def E7 : Entry := ⟨7,9,25,[[P,L,P,R,M,L,M]]⟩
def E8 : Entry := ⟨8,16,45,[[P,L,P,R,L,M,R,M]]⟩
def E9 : Entry := ⟨9,6,17,[[P,L,P,P,R,M,M,L,M]]⟩
def E10 : Entry := ⟨10,37,106,[[P,L,P,M,R,L,P,M,R,M]]⟩
def E11 : Entry := ⟨11,20,57,[[P,L,P,M,R,L,R,P,M,L,M]]⟩
def E12 : Entry := ⟨12,97,277,[[P,L,P,M,R,L,R,L,P,M,R,M]]⟩
def E13 : Entry := ⟨13,157,448,[[P,L,P,M,R,L,R,L,R,P,M,L,M]]⟩
def E14 : Entry := ⟨14,254,725,[[P,L,P,M,R,L,R,L,R,L,P,M,R,M]]⟩
def E15 : Entry := ⟨15,166,475,[[P,L,P,M,R,L,P,R,M,L,R,P,M,L,M]]⟩
def E16 : Entry := ⟨16,665,1898,[[P,L,P,M,R,L,R,L,R,L,R,L,P,M,R,M]]⟩
def E17 : Entry := ⟨17,1304,3737,[[P,L,P,M,R,L,P,M,R,P,M,L,R,P,M,L,M]]⟩
def E18 : Entry := ⟨18,387,1108,[[P,L,P,M,R,L,P,M,R,P,L,M,R,L,P,M,R,M],[P,L,P,M,R,L,P,R,M,L,P,M,R,L,P,M,R,M]]⟩
def E19 : Entry := ⟨19,458,1311,[[P,L,P,M,R,L,P,R,M,L,P,R,M,L,R,P,M,L,M]]⟩
def E20 : Entry := ⟨20,6059,17366,[[P,L,P,M,R,L,P,M,R,P,M,L,P,M,R,L,P,M,R,M]]⟩
def E21 : Entry := ⟨21,5402,15485,[[P,L,P,M,R,L,P,M,R,P,L,M,R,P,M,L,R,P,M,L,M]]⟩
def E22 : Entry := ⟨22,1065,3049,[[P,L,P,M,R,L,P,R,M,L,P,M,R,P,L,M,R,L,P,M,R,M]]⟩
def E23 : Entry := ⟨23,1130,3239,[[P,L,P,M,R,L,P,M,R,P,L,R,L,M,R,P,M,L,R,P,M,L,M]]⟩
def E24 : Entry := ⟨24,25091,71912,[[P,L,P,M,R,L,P,M,R,P,M,L,P,R,M,L,P,M,R,L,P,M,R,M],[P,L,P,M,R,L,P,M,R,P,L,M,R,P,M,L,P,M,R,L,P,M,R,M]]⟩
def E25 : Entry := ⟨25,7451,21359,[[P,L,P,M,R,L,P,M,R,P,L,M,R,P,L,M,R,P,M,L,R,P,M,L,M]]⟩
def E26 : Entry := ⟨26,130769,374798,[[P,L,P,M,R,L,P,M,R,P,M,L,P,M,R,P,M,L,P,M,R,L,P,M,R,M]]⟩
def E27 : Entry := ⟨27,116570,334103,[[P,L,P,M,R,L,P,M,R,P,M,L,P,M,R,P,L,M,R,P,M,L,R,P,M,L,M],[P,L,P,M,R,L,P,M,R,P,L,M,R,P,M,L,P,M,R,P,M,L,R,P,M,L,M]]⟩
def E28 : Entry := ⟨28,207805,595684,[[P,L,P,M,R,L,P,M,R,P,L,M,R,P,M,L,P,R,M,L,P,M,R,L,P,M,R,M]]⟩
def E29 : Entry := ⟨29,61657,176746,[[P,L,P,M,R,L,P,M,R,P,L,M,R,P,L,M,R,P,L,M,R,P,M,L,R,P,M,L,M]]⟩
def E30 : Entry := ⟨30,992677,2845162,[[P,L,P,M,R,L,P,M,R,P,M,L,P,M,R,L,P,M,R,P,M,L,P,M,R,L,P,M,R,M]]⟩
def E31 : Entry := ⟨31,482669,1383599,[[P,L,P,M,R,L,P,M,R,P,L,M,R,P,M,L,P,M,R,P,L,M,R,P,M,L,R,P,M,L,M]]⟩
def E32 : Entry := ⟨32,286621,821614,[[P,L,P,M,R,L,P,M,R,P,L,M,R,P,M,L,P,R,M,L,P,R,M,L,P,M,R,L,P,M,R,M],[P,L,P,M,R,L,P,M,R,P,L,M,R,P,L,M,R,P,M,L,P,R,M,L,P,M,R,L,P,M,R,M]]⟩
def E33 : Entry := ⟨33,170069,487520,[[P,L,P,M,R,L,P,M,R,P,L,M,R,P,L,M,R,P,L,M,R,P,L,M,R,P,M,L,R,P,M,L,M]]⟩
def E34 : Entry := ⟨34,69130,198169,[[P,L,P,M,R,L,P,M,R,P,L,M,R,P,L,M,R,L,P,R,M,L,P,R,M,L,P,M,R,L,P,M,R,M]]⟩
def E35 : Entry := ⟨35,49621,142244,[[P,L,P,M,R,L,P,M,R,P,L,M,R,P,L,M,R,L,R,P,L,M,R,P,L,M,R,P,M,L,R,P,M,L,M]]⟩
def E36 : Entry := ⟨36,723109,2072872,[[P,L,P,M,R,L,P,M,R,P,L,M,R,P,L,M,R,L,R,L,P,R,M,L,P,R,M,L,P,M,R,L,P,M,R,M]]⟩
def E37 : Entry := ⟨37,584849,1676534,[[P,L,P,M,R,L,P,M,R,P,L,M,R,P,L,M,R,L,R,L,R,P,L,M,R,P,L,M,R,P,M,L,R,P,M,L,M]]⟩
def E38 : Entry := ⟨38,1892807,5425940,[[P,L,P,M,R,L,P,M,R,P,L,M,R,P,L,M,R,L,R,L,R,L,P,R,M,L,P,R,M,L,P,M,R,L,P,M,R,M]]⟩
def E39 : Entry := ⟨39,619679,1776380,[[P,L,P,M,R,L,P,M,R,P,L,M,R,P,L,M,R,L,P,R,M,L,R,P,L,M,R,P,L,M,R,P,M,L,R,P,M,L,M]]⟩
def E40 : Entry := ⟨40,1238828,3551237,[[P,L,P,M,R,L,P,M,R,P,L,M,R,P,L,M,R,L,R,L,R,L,R,L,P,R,M,L,P,R,M,L,P,M,R,L,P,M,R,M]]⟩
def E41 : Entry := ⟨41,15348247,43997656,[[P,L,P,M,R,L,P,M,R,P,L,M,R,P,L,M,P,R,R,L,L,L,R,R,M,P,L,M,R,P,L,M,R,P,M,L,R,P,M,L,M]]⟩
def E42 : Entry := ⟨42,5780261,16569776,[[P,L,P,M,R,L,P,M,R,P,L,M,R,P,L,M,R,L,P,M,R,P,L,M,R,L,P,R,M,L,P,R,M,L,P,M,R,L,P,M,R,M],[P,L,P,M,R,L,P,M,R,P,L,M,R,P,L,M,R,L,P,R,M,L,P,M,R,L,P,R,M,L,P,R,M,L,P,M,R,L,P,M,R,M]]⟩
def E43 : Entry := ⟨43,285029,817068,[[P,L,P,M,R,L,P,M,R,P,L,M,R,P,L,M,R,L,P,R,M,L,P,R,M,L,R,P,L,M,R,P,L,M,R,P,M,L,R,P,M,L,M]]⟩
def E44 : Entry := ⟨44,20290724,58165877,[[P,L,P,M,R,L,P,M,R,P,L,M,R,P,L,M,P,R,R,L,L,L,R,R,R,L,L,M,P,R,M,L,P,R,M,L,P,M,R,L,P,M,R,M]]⟩
def E45 : Entry := ⟨45,80771587,231541060,[[P,L,P,M,R,L,P,M,R,P,L,M,R,P,L,M,R,L,P,M,R,P,L,M,R,P,M,L,R,P,L,M,R,P,L,M,R,P,M,L,R,P,M,L,M]]⟩
def E46 : Entry := ⟨46,7954411,22802224,[[P,L,P,M,R,L,P,M,R,P,L,M,R,P,L,M,R,L,P,R,M,L,P,M,R,P,L,M,R,L,P,R,M,L,P,R,M,L,P,M,R,L,P,M,R,M]]⟩
def E47 : Entry := ⟨47,429186595,1230316624,[[P,L,P,M,R,L,P,M,R,P,L,M,R,P,L,M,P,R,R,L,L,L,R,R,R,L,L,L,R,R,M,P,L,M,R,P,L,M,R,P,M,L,R,P,M,L,M]]⟩
def E48 : Entry := ⟨48,375108697,1075292224,[[P,L,P,M,R,L,P,M,R,P,L,M,R,P,L,M,R,L,P,M,R,P,M,L,P,R,M,L,P,M,R,L,P,R,M,L,P,R,M,L,P,M,R,L,P,M,R,M],[P,L,P,M,R,L,P,M,R,P,L,M,R,P,L,M,R,L,P,M,R,P,L,M,R,P,M,L,P,M,R,L,P,R,M,L,P,R,M,L,P,M,R,L,P,M,R,M]]⟩
def E49 : Entry := ⟨49,222820931,638741876,[[P,L,P,M,R,L,P,M,R,P,L,M,R,P,L,M,R,L,P,M,R,P,L,M,R,P,L,M,R,P,M,L,R,P,L,M,R,P,L,M,R,P,M,L,R,P,M,L,M]]⟩
def E50 : Entry := ⟨50,2269538405,6505913396,[[P,L,P,M,R,L,P,M,R,P,L,M,R,P,L,M,P,R,R,L,L,L,R,R,R,L,L,L,R,R,R,L,L,M,P,R,M,L,P,R,M,L,P,M,R,L,P,M,R,M]]⟩
def E51 : Entry := ⟨51,877960175,2516774048,[[P,L,P,M,R,L,P,M,R,P,L,M,R,P,L,M,R,L,P,M,R,P,L,M,R,L,R,P,L,M,R,P,M,L,R,P,L,M,R,P,L,M,R,P,M,L,R,P,M,L,M]]⟩
def E52 : Entry := ⟨52,2843377907,8150870564,[[P,L,P,M,R,L,P,M,R,P,L,M,R,P,L,M,R,L,P,M,R,P,L,M,R,L,R,L,P,R,M,L,P,M,R,L,P,R,M,L,P,R,M,L,P,M,R,L,P,M,R,M]]⟩
def E53 : Entry := ⟨53,12001296889,34403206444,[[P,L,P,M,R,L,P,M,R,P,L,M,R,P,L,M,P,R,R,L,L,L,R,R,R,L,L,L,R,R,R,L,L,L,R,R,M,P,L,M,R,P,L,M,R,P,M,L,R,P,M,L,M]]⟩
def E54 : Entry := ⟨54,12934838287,37079205244,[[P,L,P,M,R,L,P,M,R,P,L,M,R,P,L,M,P,R,R,L,L,L,R,R,M,P,L,M,R,L,P,R,M,L,P,M,R,L,P,R,M,L,P,R,M,L,P,M,R,L,P,M,R,M],[P,L,P,M,R,L,P,M,R,P,L,M,R,P,L,M,R,L,P,M,R,P,L,M,R,L,P,R,M,P,L,L,R,R,R,L,L,M,P,R,M,L,P,R,M,L,P,M,R,L,P,M,R,M]]⟩
def E55 : Entry := ⟨55,14621577763,41914438444,[[P,L,P,M,R,L,P,M,R,P,L,M,R,P,L,M,R,L,P,M,R,P,L,M,R,L,P,R,M,L,R,P,L,M,R,P,M,L,R,P,L,M,R,P,L,M,R,P,M,L,R,P,M,L,M]]⟩
def E56 : Entry := ⟨56,15865692449,45480975731,[[P,L,P,M,R,L,P,M,R,P,L,M,R,P,L,M,P,R,R,L,L,L,R,R,R,L,L,L,R,R,R,L,L,L,R,R,R,L,L,M,P,R,M,L,P,R,M,L,P,M,R,L,P,M,R,M]]⟩
def smallEntry : ℕ → Entry
  | 2 => E2
  | 3 => E3
  | 4 => E4
  | 5 => E5
  | 6 => E6
  | 7 => E7
  | 8 => E8
  | 9 => E9
  | 10 => E10
  | 11 => E11
  | 12 => E12
  | 13 => E13
  | 14 => E14
  | 15 => E15
  | 16 => E16
  | 17 => E17
  | 18 => E18
  | 19 => E19
  | 20 => E20
  | 21 => E21
  | 22 => E22
  | 23 => E23
  | 24 => E24
  | 25 => E25
  | 26 => E26
  | 27 => E27
  | 28 => E28
  | 29 => E29
  | 30 => E30
  | 31 => E31
  | 32 => E32
  | 33 => E33
  | 34 => E34
  | 35 => E35
  | 36 => E36
  | 37 => E37
  | 38 => E38
  | 39 => E39
  | 40 => E40
  | 41 => E41
  | 42 => E42
  | 43 => E43
  | 44 => E44
  | 45 => E45
  | 46 => E46
  | 47 => E47
  | 48 => E48
  | 49 => E49
  | 50 => E50
  | 51 => E51
  | 52 => E52
  | 53 => E53
  | 54 => E54
  | 55 => E55
  | 56 => E56
  | _ => E2
end WidthTwo
end

-- Partition.lean
section


/-! A short width-two partition argument. Delete a maximal point x.
The elements incomparable with x form a chain. If its least element is y,
every surviving neighbour of that chain is also incomparable with y.
The entire chain can therefore be given the colour of y. -/
namespace WidthTwo.Orders
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1500000
open Finset
variable {α : Type} [PartialOrder α]

def Inc (x y : α) : Prop := ¬ x ≤ y ∧ ¬ y ≤ x

theorem Inc.flip {x y : α} (h : Inc x y) : Inc y x := ⟨h.2,h.1⟩
theorem Inc.ne {x y : α} (h : Inc x y) : x ≠ y := fun he => h.1 he.le

def AtMostTwo (α : Type) [PartialOrder α] :=
  ∀ x y z : α, Inc x y → Inc y z → Inc z x → False

def WidthExactlyTwo (α : Type) [PartialOrder α] :=
  AtMostTwo α ∧ ∃ x y : α, Inc x y

def ProperOn (s : Finset α) (f : α → Bool) :=
  ∀ x ∈ s, ∀ y ∈ s, Inc x y → f x ≠ f y

theorem finite_min (s : Finset α) (hs : s.Nonempty) :
    ∃ a ∈ s, ∀ b ∈ s, b ≤ a → a ≤ b := by
  classical
  let D := fun a : α => s.filter (· ≤ a)
  obtain ⟨a,ha,h⟩ := s.exists_min_image (fun x => (D x).card) hs
  refine ⟨a,ha,?_⟩
  intro b hb hba
  by_contra hab
  have hd : D b ⊂ D a := by
    constructor
    · intro u hu
      obtain ⟨hu,h₁⟩ := mem_filter.mp hu
      exact mem_filter.mpr ⟨hu,le_trans h₁ hba⟩
    intro he
    exact hab (mem_filter.mp (he (show a ∈ D a from mem_filter.mpr ⟨ha,le_rfl⟩))).2
  exact not_lt_of_ge (h b hb) (card_lt_card hd)

theorem finite_max (s : Finset α) (hs : s.Nonempty) :
    ∃ a ∈ s, ∀ b ∈ s, a ≤ b → b ≤ a :=
  finite_min (α:=αᵒᵈ) s hs

theorem two_color_finset (h : AtMostTwo α) (s : Finset α) (n : ℕ) (hs : s.card ≤ n) :
    ∃ f : α → Bool, ProperOn s f := by
  classical
  induction n generalizing s with
  | zero =>
    have he : s = ∅ := card_eq_zero.mp (by omega)
    exact ⟨fun _ => false, by simp [ProperOn,he]⟩
  | succ n ih =>
    by_cases he : s.Nonempty
    case neg =>
      have ht := not_nonempty_iff_eq_empty.mp he
      exact ⟨fun _ => false, by simp [ProperOn,ht]⟩
    obtain ⟨x,hx,hmax⟩ := finite_max s he
    obtain ⟨f,hf⟩ := ih (s.erase x) (by rw [card_erase_of_mem hx];omega)
    let I := s.filter (Inc x)
    by_cases hI : I.Nonempty
    case neg =>
      have hall (u : α) (hu : u ∈ s) (v : α) (hv : v ∈ s) (h₁ : Inc u v) : u ≠ x := by
        intro eq
        subst u
        exact hI ⟨v,mem_filter.mpr ⟨hv,h₁⟩⟩
      exact ⟨f,fun u hu v hv hvu => hf u (mem_erase.mpr ⟨hall u hu v hv hvu,hu⟩)
        v (mem_erase.mpr ⟨hall v hv u hu hvu.flip,hv⟩) hvu⟩
    obtain ⟨y,hy,hmin⟩ := finite_min I hI
    obtain ⟨hyS,hyX⟩ := mem_filter.mp hy
    have hchain (u : α) (hu : u ∈ I) : y ≤ u := by
      by_contra hn
      have h₁ := (mem_filter.mp hu).2
      have hyu : Inc y u := ⟨hn,fun hle => hn (hmin u hu hle)⟩
      exact h x y u hyX hyu h₁.flip
    have hsub (u : α) (hu : u ∈ s) (hne : u ∉ I) : u ≤ x := by
      by_contra hn
      exact hne (mem_filter.mpr ⟨hu,fun hle => hn (hmax u hu hle),hn⟩)
    have hext (u : α) (hu : u ∈ I) (v : α) (hv : v ∈ s) (hvI : v ∉ I)
        (hvx : v ≠ x) (huv : Inc u v) : f y ≠ f v := by
      apply hf y (mem_erase.mpr ⟨hyX.ne.symm,hyS⟩) v (mem_erase.mpr ⟨hvx,hv⟩)
      exact ⟨fun he => hyX.2 (le_trans he (hsub v hv hvI)),
        fun he => huv.2 (le_trans he (hchain u hu))⟩
    let g := fun u : α => if u=x then !(f y) else if u ∈ I then f y else f u
    have huEq (u : α) (hu : u ∈ s) (hxu : Inc x u) : g x ≠ g u := by
      have hh : u ∈ I := mem_filter.mpr ⟨hu,hxu⟩
      simp [g,hxu.ne.symm,hh]
    refine ⟨g,?_⟩
    intro u hu v hv huv
    by_cases hu₀ : u=x
    · subst u; exact huEq v hv huv
    by_cases hv₀ : v=x
    · subst v; exact (huEq u hu huv.flip).symm
    simp only [g,ite_eq_right hu₀,ite_eq_right hv₀]
    by_cases huI : u ∈ I
    · rw [ite_eq_left huI]
      by_cases hvI : v ∈ I
      · exact False.elim (h x u v (mem_filter.mp huI).2 huv (mem_filter.mp hvI).2.flip)
      rw [ite_eq_right hvI]; exact hext u huI v hv hvI hv₀ huv
    rw [ite_eq_right huI]
    by_cases hvI : v ∈ I
    · rw [ite_eq_left hvI]; exact (hext v hvI u hu huI hu₀ huv.flip).symm
    rw [ite_eq_right hvI]
    exact hf u (mem_erase.mpr ⟨hu₀,hu⟩) v (mem_erase.mpr ⟨hv₀,hv⟩) huv

def Coloring (f : α → Bool) := ∀ x y : α, Inc x y → f x ≠ f y

theorem partition [Fintype α] (h : AtMostTwo α) : ∃ f : α → Bool, Coloring f := by
  obtain ⟨f,hf⟩ := two_color_finset h univ _ le_rfl
  exact ⟨f,fun x y => hf x (mem_univ _) y (mem_univ _)⟩

theorem Coloring.total {f : α → Bool} (h : Coloring f) {x y : α} (hf : f x = f y) :
    x ≤ y ∨ y ≤ x := by
  by_contra! hk
  exact h x y hk hf

theorem Coloring.width {f : α → Bool} (h : Coloring f) : AtMostTwo α := by
  intro x y z hxy hyz hzx
  have h₁ := h _ _ hxy
  have h₂ := h _ _ hyz
  have h₃ := h _ _ hzx
  cases h₄ : f x <;> cases h₅ : f y <;> cases h₆ : f z <;> simp_all

/-- An ordinal cut, stated without choosing labels. -/
def Separated (α : Type) [PartialOrder α] : Prop :=
  ∃ I : Set α, I.Nonempty ∧ Iᶜ.Nonempty ∧ ∀ x ∈ I, ∀ y ∉ I, x ≤ y

theorem separation_of_two_classes [Fintype α] (s : α → Prop)
    (h₁ : ∃ x, s x) (h₂ : ∃ y, ¬ s y)
    (h₃ : ∀ x y, s x → ¬ s y → x ≤ y ∨ y ≤ x) : Separated α := by
  classical
  have aux (p : α → Prop) (x y : α) (hx : p x) (hy : ¬ p y)
      (hmin : ∀ z, ¬ p z → z ≤ y → y ≤ z) (hle : x ≤ y)
      (hc : ∀ a b, p a → ¬ p b → a ≤ b ∨ b ≤ a) : Separated α := by
    let I := {v | p v ∧ v ≤ y}
    refine ⟨I,⟨x,hx,hle⟩,⟨y,fun h => hy h.1⟩,?_⟩
    intro u hu v hv
    by_cases hp : p v
    · rcases hc v y hp hy with h|h
      · exact (hv ⟨hp,h⟩).elim
      exact le_trans hu.2 h
    rcases hc u v hu.1 hp with h|h
    · exact h
    exact le_trans hu.2 (hmin v hp (le_trans h hu.2))
  obtain ⟨x,hx⟩ := h₁
  obtain ⟨y,hy⟩ := h₂
  obtain ⟨u,hu,humin⟩ := finite_min (univ.filter s) ⟨x,mem_filter.mpr ⟨mem_univ _,hx⟩⟩
  obtain ⟨v,hv,hvmin⟩ := finite_min (univ.filter fun z => ¬s z) ⟨y,mem_filter.mpr ⟨mem_univ _,hy⟩⟩
  have hup := (mem_filter.mp hu).2
  have hvp := (mem_filter.mp hv).2
  rcases h₃ _ _ hup hvp with h|h
  · exact aux s u v hup hvp (fun z hz => hvmin z (mem_filter.mpr ⟨mem_univ _,hz⟩)) h h₃
  exact aux (fun z => ¬s z) v u hvp (not_not.mpr hup)
    (fun z hz => humin z (mem_filter.mpr ⟨mem_univ _,not_not.mp hz⟩)) h
    (fun a b ha hb => (h₃ b a (not_not.mp hb) ha).symm)

theorem unique_coloring [Fintype α] (hn : ¬ Separated α)
    {f g : α → Bool} (hf : Coloring f) (hg : Coloring g) :
    f = g ∨ f = (fun x => !(g x)) := by
  by_cases h : ∃ x, f x = g x
  case neg =>
    right
    funext x
    have he : f x ≠ g x := fun hh => h ⟨x,hh⟩
    cases h₁ : f x <;> cases h₂ : g x <;> simp_all
  left
  by_contra hne
  have hd : ∃ x, ¬f x = g x := by
    by_contra! hh; exact hne (funext hh)
  apply hn
  apply separation_of_two_classes (fun x => f x = g x) h hd
  intro x y hx hy
  by_contra! hxy
  have h₁ := hf x y hxy
  have h₂ := hg x y hxy
  cases h₃ : f x <;> cases h₄ : g x <;> cases h₅ : f y <;> cases h₆ : g y <;> simp_all

end WidthTwo.Orders
end

-- Frame.lean
section

namespace WidthTwo.Orders
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1600000

/-- The two cross-chain relations of a poset on two labelled chains.
Within-chain comparisons are the ordinary orders on Fin p and Fin q. -/
def Closed {p q : ℕ} (R : Fin p → Fin q → Prop) :=
  ∀ {i i' : Fin p} {j j' : Fin q}, i' ≤ i → j ≤ j' → R i j → R i' j'

@[ext] structure Frame (p q : ℕ) where
  xy : Fin p → Fin q → Prop
  yx : Fin q → Fin p → Prop
  left : Closed xy
  right : Closed yx
  apart : ∀ i j, xy i j → ¬yx j i

abbrev Label (p q : ℕ) := Fin p ⊕ Fin q

namespace Frame
variable {p q : ℕ}

/-- The full binary relation represented by a frame. -/
def rel (P : Frame p q) : Label p q → Label p q → Prop
  | .inl i,.inl j => i ≤ j
  | .inr i,.inr j => i ≤ j
  | .inl i,.inr j => P.xy i j
  | .inr i,.inl j => P.yx i j

theorem reflexive (P : Frame p q) (x : Label p q) : P.rel x x := by
  cases x <;> exact le_rfl

theorem antisymmetric (P : Frame p q) {x y : Label p q} (h : P.rel x y) (h' : P.rel y x) :
    x=y := by
  cases x with
  | inl i =>
    cases y with
    | inl j => exact congrArg Sum.inl (le_antisymm h h')
    | inr j => exact (P.apart i j h h').elim
  | inr i =>
    cases y with
    | inl j => exact (P.apart j i h' h).elim
    | inr j => exact congrArg Sum.inr (le_antisymm h h')

theorem transitive (P : Frame p q) {x y z : Label p q}
    (h : P.rel x y) (k : P.rel y z) : P.rel x z := by
  cases x <;> cases y <;> cases z <;> simp only [rel] at *
  · exact le_trans h k
  · exact P.left h le_rfl k
  · by_contra! hn
    exact P.apart _ _ h (P.right le_rfl hn.le k)
  · exact P.left le_rfl k h
  · exact P.right le_rfl k h
  · by_contra! hn
    exact P.apart _ _ (P.left le_rfl hn.le k) h
  · exact P.right h le_rfl k
  · exact le_trans h k

def Complete (P : Frame p q) := ∀ i j, P.xy i j ∨ P.yx j i
def Sub (P Q : Frame p q) := (∀ i j, P.xy i j → Q.xy i j) ∧ (∀ j i, P.yx j i → Q.yx j i)

theorem complete_iff (P : Frame p q) :
    P.Complete ↔ ∀ x y, P.rel x y ∨ P.rel y x := by
  constructor
  · intro h x y
    cases x <;> cases y <;> simp only [rel]
    · exact le_total _ _
    · exact h _ _
    · exact (h _ _).symm
    exact le_total _ _
  exact fun h i j => h (.inl i) (.inr j)

theorem sub_iff (P Q : Frame p q) :
    P.Sub Q ↔ ∀ x y, P.rel x y → Q.rel x y := by
  constructor
  · rintro ⟨h,k⟩ x y
    cases x <;> cases y <;> simp only [rel]
    · exact id
    · exact h _ _
    · exact k _ _
    exact id
  exact fun h => ⟨fun i j => h (.inl i) (.inr j),fun i j => h (.inr i) (.inl j)⟩

theorem ext_rel {P Q : Frame p q} (h : ∀ x y, P.rel x y ↔ Q.rel x y) : P=Q := by
  apply Frame.ext
  · exact funext fun i => funext fun j => propext (h (.inl i) (.inr j))
  exact funext fun j => funext fun i => propext (h (.inr j) (.inl i))

instance : Finite (Frame p q) := Finite.of_injective (fun P : Frame p q => P.rel)
  (by intro P Q h; change P.rel=Q.rel at h; exact ext_rel (by rw [h];simp))

noncomputable instance : Fintype (Frame p q) := Fintype.ofFinite _

def Extends (P Q : Frame p q) := Q.Complete ∧ P.Sub Q

theorem extends_iff (P Q : Frame p q) :
    P.Extends Q ↔ (∀ x y, Q.rel x y ∨ Q.rel y x) ∧ (∀ x y, P.rel x y → Q.rel x y) := by
  rw [Extends, complete_iff, sub_iff]

open scoped Classical
noncomputable def extensions (P : Frame p q) := Finset.univ.filter P.Extends

theorem extension_mem {P Q : Frame p q} : Q ∈ P.extensions ↔ P.Extends Q := by
  simp [extensions]

end Frame

section Gate
open scoped Classical
variable {p q t k : ℕ} {R S : Fin p → Fin q → Prop}

/-- If k X-elements are present at time t, then all predecessors of
the t-k Y-elements are present on X. This condition is upward closed in k. -/
def Gate {p q : ℕ} (R : Fin p → Fin q → Prop) (t k : ℕ) :=
  t ≤ k+q ∧ ∀ i j, R i j → k ≤ i.val → t ≤ k+j.val

theorem gate_exists (R : Fin p → Fin q → Prop) (t : ℕ) : ∃ k, Gate R t k :=
  ⟨t,by unfold Gate; constructor <;> intros <;> omega⟩

noncomputable def floorAt (R : Fin p → Fin q → Prop) (t : ℕ) :=
  Nat.find (gate_exists R t)

theorem gate_floor (R : Fin p → Fin q → Prop) (t : ℕ) : Gate R t (floorAt R t) :=
  Nat.find_spec (gate_exists R t)

theorem floor_le : floorAt R t ≤ k ↔ Gate R t k := by
  constructor
  · intro h
    obtain ⟨h₁,h₂⟩ := gate_floor R t
    refine ⟨by omega,?_⟩
    intro i j hxy hi
    have := h₂ i j hxy (le_trans h hi)
    omega
  exact Nat.find_min' (gate_exists R t)

theorem floor_bounds (R : Fin p → Fin q → Prop) {t : ℕ} (ht : t ≤ p+q) :
    floorAt R t ≤ t ∧ floorAt R t ≤ p ∧ t ≤ floorAt R t+q := by
  refine ⟨floor_le.mpr ?_,floor_le.mpr ?_,(gate_floor R t).1⟩
  · unfold Gate; constructor <;> intros <;> omega
  unfold Gate; constructor <;> intros <;> omega

theorem floor_step (R : Fin p → Fin q → Prop) (t : ℕ) :
    floorAt R t ≤ floorAt R (t+1) ∧ floorAt R (t+1) ≤ floorAt R t+1 := by
  constructor
  · apply floor_le.mpr
    obtain ⟨h₁,h₂⟩ := gate_floor R (t+1)
    refine ⟨by omega,?_⟩
    intro i j hij hi
    have := h₂ i j hij hi;omega
  apply floor_le.mpr
  obtain ⟨h₁,h₂⟩ := gate_floor R t
  refine ⟨by omega,?_⟩
  intro i j hij hi
  have := h₂ i j hij (by omega)
  omega

theorem floor_sub (h : ∀ i j, R i j → S i j) (t : ℕ) :
    floorAt R t ≤ floorAt S t := by
  apply floor_le.mpr
  obtain ⟨h₁,h₂⟩ := gate_floor S t
  exact ⟨h₁,fun i j hxy => h₂ i j (h i j hxy)⟩

theorem crosses (h : Closed R) (i : Fin p) (j : Fin q) :
    R i j ↔ i.val < floorAt R (i.val+j.val+1) := by
  constructor
  · intro hi
    by_contra! hn
    have := (floor_le.mp hn).2 i j hi le_rfl
    omega
  intro hi
  by_contra hn
  apply not_le_of_gt hi
  apply floor_le.mpr
  refine ⟨by omega,?_⟩
  intro a b hab ha
  by_contra! hbad
  exact hn (h (show i≤a from ha) (show b≤j by omega) hab)

end Gate

structure Corridor (p q : ℕ) where
  x : ℕ → ℕ
  y : ℕ → ℕ
  dx : ∀ t, t < p+q → x t ≤ x (t+1) ∧ x (t+1) ≤ x t+1
  dy : ∀ t, t < p+q → y t ≤ y (t+1) ∧ y (t+1) ≤ y t+1
  fits : ∀ t, t ≤ p+q → x t + y t ≤ t
  finalX : x (p+q) = p
  finalY : y (p+q) = q

namespace Frame
variable {p q : ℕ}

theorem slack (P : Frame p q) {t : ℕ} (ht : t ≤ p+q) :
    floorAt P.xy t + floorAt P.yx t ≤ t := by
  obtain ⟨h₁,h₂,h₃⟩ := floor_bounds P.xy ht
  obtain ⟨k₁,k₂,k₃⟩ := floor_bounds P.yx (t:=t) (by omega)
  by_contra! hh
  let i : Fin p := ⟨floorAt P.xy t-1,by omega⟩
  let j : Fin q := ⟨t-floorAt P.xy t,by omega⟩
  have he : i.val+j.val+1=t := by simp only [i,j];omega
  apply P.apart i j
  · rw [crosses P.left,he];simp only [i];omega
  rw [crosses P.right,Nat.add_comm j.val i.val,he];simp only [j];omega

noncomputable def corridor (P : Frame p q) : Corridor p q where
  x := floorAt P.xy
  y := floorAt P.yx
  dx t _ := floor_step _ t
  dy t _ := floor_step _ t
  fits _ ht := P.slack ht
  finalX := by have := floor_bounds P.xy (t:=p+q) le_rfl; omega
  finalY := by have := floor_bounds P.yx (t:=p+q) (by omega); omega

theorem full_sum {P : Frame p q} (h : P.Complete) {t : ℕ} (ht : t ≤ p+q) :
    P.corridor.x t + P.corridor.y t = t := by
  change floorAt P.xy t + floorAt P.yx t = t
  apply Nat.le_antisymm (P.slack ht)
  by_contra! hh
  obtain ⟨h₁,h₂,h₃⟩ := floor_bounds P.xy ht
  obtain ⟨k₁,k₂,k₃⟩ := floor_bounds P.yx (t:=t) (by omega)
  let i : Fin p := ⟨floorAt P.xy t,by omega⟩
  let j : Fin q := ⟨t-floorAt P.xy t-1,by omega⟩
  have he : i.val+j.val+1=t := by simp only [i,j];omega
  rcases h i j with hxy|hyx
  · rw [crosses P.left,he] at hxy
    exact Nat.lt_irrefl _ hxy
  rw [crosses P.right,Nat.add_comm j.val i.val,he] at hyx
  dsimp [j] at hyx;omega

end Frame
end WidthTwo.Orders
end

-- Paths.lean
section

namespace WidthTwo.Paths
open Ch Finset
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1500000

abbrev Trace := List Bool
def nx (x : Trace) : ℕ := (x.filter id).length
def bot (w : Word) := (w.map Ch.left).sum
def states (w : Word) := (run w [1]).length

theorem nx_nil : nx [] = 0 := rfl
@[simp] theorem nx_append (x y : Trace) : nx (x++y) = nx x + nx y := by simp [nx]
@[simp] theorem bot_append (x y : Word) : bot (x++y) = bot x + bot y := by simp [bot]
@[simp] theorem bot_singleton (c : Ch) : bot [c] = c.left := by simp [bot]
@[simp] theorem nx_yes : nx [true] = 1 := rfl
@[simp] theorem nx_no : nx [false] = 0 := rfl

def stateAt (w : Word) (x : Trace) : Prop :=
  bot w ≤ nx x ∧ nx x < bot w + states w

def TraceOK (w : Word) (x : Trace) : Prop :=
  x.length = w.length ∧ ∀ a b, w=a++b → stateAt a (x.take a.length)

theorem TraceOK.last {w : Word} {x : Trace} (h : TraceOK w x) : stateAt w x := by
  simpa only [← h.1,List.take_length] using h.2 w [] (by simp)

theorem snoc_iff (w : Word) (x : Trace) (c : Ch) (e : Bool) :
    TraceOK (w++[c]) (x++[e]) ↔ TraceOK w x ∧ stateAt (w++[c]) (x++[e]) := by
  constructor
  · intro h
    have hl : x.length=w.length := by simpa using h.1
    refine ⟨⟨hl,?_⟩,h.last⟩
    intro a b he
    have hh := h.2 a (b++[c]) (by rw [he,List.append_assoc])
    rw [List.take_append_of_le_length (by rw [hl,he,List.length_append];omega)] at hh
    exact hh
  rintro ⟨h,hf⟩
  refine ⟨by simp [h.1],?_⟩
  intro a b he
  by_cases hb : b=[]
  · subst b
    rw [List.append_nil] at he
    subst a
    rw [show (w++[c]).length=(x++[e]).length by simp [h.1],List.take_length]
    exact hf
  have hbl := List.length_pos_iff.mpr hb
  have hlen := congrArg List.length he
  simp only [List.length_append,List.length_singleton] at hlen
  have ha : a.length ≤ w.length := by omega
  have hh : w.take a.length = a := by
    have ht := congrArg (List.take a.length) he
    rw [List.take_append_of_le_length ha] at ht
    simpa using ht
  rw [List.take_append_of_le_length (by rwa [h.1])]
  have hp := List.take_append_drop a.length w
  rw [hh] at hp
  exact h.2 a (w.drop a.length) hp.symm

noncomputable section
open scoped Classical

/-- All complete binary paths through the specified layers. -/
def traces (w : Word) : Finset Trace :=
  (univ.image (fun z : Fin w.length → Bool => List.ofFn z)).filter (TraceOK w)

theorem mem_traces {w : Word} {x : Trace} : x ∈ traces w ↔ TraceOK w x := by
  unfold traces
  rw [mem_filter]
  refine and_iff_right_of_imp ?_
  intro h
  refine mem_image.mpr ⟨fun i => x[ i.val ]'(by rw [h.1];exact i.isLt),mem_univ _,?_⟩
  apply List.ext_getElem (by simp [h.1])
  intro i hi hj
  simp

def selected (w : Word) (G : Trace → Prop) (j : ℤ) :=
  (traces w).filter (fun x => G x ∧ (nx x : ℤ) = bot w + j)

theorem mem_selected {w : Word} {x : Trace} {G : Trace → Prop} {j : ℤ} :
    x ∈ selected w G j ↔ TraceOK w x ∧ G x ∧ (nx x : ℤ) = bot w + j := by
  simp [selected,mem_traces]

theorem selected_off {w : Word} {G : Trace → Prop} {i : ℤ}
    (h : ¬ (0 ≤ i ∧ i < (states w : ℤ))) : selected w G i = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  intro x hx
  obtain ⟨hx,_,he⟩ := mem_selected.mp hx
  have hh := hx.last
  unfold stateAt at hh
  omega

def extendSet (e : Bool) (s : Finset Trace) := s.image (· ++ [e])

theorem extend_card (e : Bool) (s : Finset Trace) : (extendSet e s).card = s.card := by
  apply card_image_of_injective
  intro a b he
  exact List.append_cancel_right he

theorem extend_disjoint (s t : Finset Trace) : Disjoint (extendSet true s) (extendSet false t) := by
  rw [Finset.disjoint_left]
  intro a ha hb
  obtain ⟨u,_,rfl⟩ := mem_image.mp ha
  obtain ⟨v,_,he⟩ := mem_image.mp hb
  have h := congrArg List.reverse he
  simp at h

theorem selected_next {w : Word} {G G' : Trace → Prop} {c : Ch}
    (hg : ∀ x : Trace, x.length=w.length → ∀ e : Bool, G' (x++[e]) ↔ G x)
    {i : ℤ} (h : 0 ≤ i ∧ i < (states (w++[c]) : ℤ)) :
    selected (w++[c]) G' i =
      extendSet true (selected w G (i+c.left-1)) ∪
      extendSet false (selected w G (i+c.left)) := by
  ext x
  rw [mem_union,mem_selected]
  constructor
  · rintro ⟨hx,hg',he⟩
    induction x using List.reverseRecOn with
    | nil => have := hx.1; simp at this
    | append_singleton x e _ =>
      obtain ⟨h₁,h₂⟩ := (snoc_iff _ _ _ _).mp hx
      have hh := (hg x h₁.1 e).mp hg'
      cases e with
      | true =>
        left
        refine mem_image.mpr ⟨x,mem_selected.mpr ⟨h₁,hh,?_⟩,rfl⟩
        simp only [nx_append,nx_yes,bot_append,bot_singleton] at he
        omega
      | false =>
        right
        refine mem_image.mpr ⟨x,mem_selected.mpr ⟨h₁,hh,?_⟩,rfl⟩
        simp only [nx_append,nx_no,bot_append,bot_singleton] at he
        omega
  rintro (ha|ha)
  · obtain ⟨y,hy,rfl⟩ := mem_image.mp ha
    obtain ⟨h₁,h₂,he⟩ := mem_selected.mp hy
    refine ⟨(snoc_iff _ _ _ _).mpr ⟨h₁,?_⟩,(hg y h₁.1 true).mpr h₂,?_⟩
    · unfold stateAt; rw [nx_append, nx_yes,bot_append,bot_singleton];omega
    rw [nx_append,nx_yes,bot_append,bot_singleton]; omega
  obtain ⟨y,hy,rfl⟩ := mem_image.mp ha
  obtain ⟨h₁,h₂,he⟩ := mem_selected.mp hy
  refine ⟨(snoc_iff _ _ _ _).mpr ⟨h₁,?_⟩,(hg y h₁.1 false).mpr h₂,?_⟩
  · unfold stateAt; rw [nx_append,nx_no,bot_append,bot_singleton];omega
  rw [nx_append,nx_no,bot_append,bot_singleton];omega

structure Counts (w : Word) (G : Trace → Prop) (v : V) : Prop where
  dim : v.length = states w
  card : ∀ i : ℤ, (selected w G i).card = val v i

variable {w a b : Word} {G G' : Trace → Prop} {v : V}

theorem Counts.next (hc : Counts w G v) (c : Ch)
    (hg : ∀ x : Trace, x.length=w.length → ∀ e : Bool, G' (x++[e]) ↔ G x) :
    Counts (w++[c]) G' (step c v) := by
  have he : (step c v).length = states (w++[c]) := by
    unfold states
    rw [run_append,run_cons,run_nil]
    exact dim_eq c hc.dim
  refine ⟨he,?_⟩
  intro i
  by_cases hi : 0 ≤ i ∧ i < (states (w++[c]) : ℤ)
  · rw [selected_next hg hi,card_union_of_disjoint (extend_disjoint _ _),
      extend_card,extend_card,hc.card,hc.card,val_step _ _ _ hi.1 (by rw [he];exact hi.2)]
  rw [selected_off hi,card_empty,val_out (by rw [he];exact hi)]

theorem count_empty : Counts [] (fun _ => True) [1] := by
  refine ⟨rfl,?_⟩
  intro i
  by_cases h : i = 0
  · subst i
    have hh : selected [] (fun _ => True) 0 = {[]} := by
      ext x
      rw [mem_selected,mem_singleton]
      constructor
      · intro h; exact List.length_eq_zero_iff.mp h.1.1
      rintro rfl
      refine ⟨⟨rfl,?_⟩,trivial,rfl⟩
      intro a b he
      have ha : a=[] := by cases a <;> simp_all
      subst a
      exact ⟨le_rfl,by decide⟩
    rw [hh,card_singleton,val_cons_zero]
  have he : states [] = 1 := rfl
  rw [selected_off (by rw [he]; omega),card_empty,val_out (by simp;omega)]

theorem all_count (w : Word) : Counts w (fun _ => True) (run w [1]) := by
  induction w using List.reverseRecOn with
  | nil => exact count_empty
  | append_singleton w c ih =>
    simp only [run_append,run_cons,run_nil]
    exact ih.next c (by simp)

theorem Counts.last (h : Counts w G v) (hw : Valid w) :
    ((traces w).filter G).card = val v 0 := by
  have he : states w = 1 := hw.1
  have hh : selected w G 0 = (traces w).filter G := by
    ext x
    rw [mem_selected,mem_filter,mem_traces]
    refine ⟨fun h => ⟨h.1,h.2.1⟩,?_⟩
    rintro ⟨h₁,h₂⟩
    have hx := h₁.last
    unfold stateAt at hx
    rw [he] at hx
    exact ⟨h₁,h₂,by omega⟩
  rw [← hh,h.card]

theorem traces_total (hw : Valid w) : (traces w).card = total w := by
  have he := (all_count w).last hw
  simpa [total,val,List.headD_eq_head?_getD,List.head?_eq_getElem?] using he

end
end WidthTwo.Paths
end

-- Corridor.lean
section


namespace WidthTwo.Orders
open Ch Paths
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1600000
variable {p q n : ℕ}

def Pace (x : ℕ → ℕ) (n : ℕ) := ∀ t, t<n → x t ≤ x (t+1) ∧ x (t+1) ≤ x t+1

theorem pace_range {x : ℕ → ℕ} (h : Pace x n) {t u : ℕ} (ht : t ≤ u) (hu : u ≤ n) :
    x t ≤ x u ∧ x u + t ≤ x t + u := by
  induction u with
  | zero =>
    have : t=0 := by omega
    subst t;omega
  | succ u ih =>
    by_cases ht' : t ≤ u
    · have ha := ih ht' (by omega)
      have hb := h u (by omega)
      omega
    have he : t=u+1 := by omega
    subst t;omega

theorem pace_any {x : ℕ → ℕ} (h : Pace x n) {t u : ℕ} (ht : t ≤ n) (hu : u ≤ n) :
    x t ≤ x u ∨ x t + u ≤ x u + t := by
  rcases le_total t u with hh|hh
  · exact Or.inl (pace_range h hh hu).1
  exact Or.inr (pace_range h hh ht).2

def front (p q : ℕ) (x : ℕ → ℕ) (i : Fin p) (j : Fin q) :=
  i.val < x (i.val+j.val+1)

theorem front_closed {x : ℕ → ℕ} (h : Pace x (p+q)) : Closed (front p q x) := by
  intro i i' j j' hi hj h₁
  have hs := pace_any h (t:=i.val+j.val+1) (u:=i'.val+j'.val+1) (by omega) (by omega)
  unfold front at *
  omega

theorem recover_floor {x : ℕ → ℕ} (hp : Pace x (p+q)) (he : x (p+q) = p)
    (hz : x 0 = 0) {t : ℕ} (ht : t ≤ p+q) : floorAt (front p q x) t = x t := by
  obtain ⟨h₁,h₂⟩ := pace_range hp ht (show p+q ≤ p+q by omega)
  obtain ⟨h₃,h₄⟩ := pace_range hp (show 0 ≤ t by omega) ht
  apply Nat.le_antisymm
  · apply floor_le.mpr
    refine ⟨by omega,?_⟩
    intro i j hij hi
    have hs := pace_any hp (t:=i.val+j.val+1) (u:=t) (by omega) ht
    unfold front at hij
    omega
  by_contra! h
  have hx := (gate_floor (front p q x) t).1
  let i : Fin p := ⟨x t - 1,by omega⟩
  let j : Fin q := ⟨t-x t,by omega⟩
  have hh : front p q x i j := by
    unfold front
    rw [show i.val+j.val+1=t by simp only [i,j]; omega]
    dsimp [i];omega
  have hno := (gate_floor (front p q x) t).2 i j hh (by dsimp [i];omega)
  dsimp [j] at hno;omega

namespace Corridor

def frame (K : Corridor p q) : Frame p q where
  xy := front p q K.x
  yx := front q p K.y
  left := front_closed K.dx
  right := front_closed (by rw [Nat.add_comm q p];exact K.dy)
  apart := by
    intro i j hx hy
    unfold front at hx hy
    rw [Nat.add_comm j.val] at hy
    have := K.fits (i.val+j.val+1) (by omega)
    omega

theorem baseX (K : Corridor p q) : K.x 0 = 0 := by have := K.fits 0 (by omega);omega
theorem baseY (K : Corridor p q) : K.y 0 = 0 := by have := K.fits 0 (by omega);omega

theorem getX (K : Corridor p q) {t : ℕ} (ht : t ≤ p+q) : K.frame.corridor.x t = K.x t :=
  recover_floor K.dx K.finalX K.baseX ht
theorem getY (K : Corridor p q) {t : ℕ} (ht : t ≤ p+q) : K.frame.corridor.y t = K.y t :=
  recover_floor (p:=q) (q:=p) (by rw [Nat.add_comm q p];exact K.dy)
    (by rw [Nat.add_comm q p];exact K.finalY) K.baseY (by omega)

theorem complete {K : Corridor p q} (h : ∀ t, t ≤ p+q → K.x t + K.y t = t) :
    K.frame.Complete := by
  intro i j
  change front p q K.x i j ∨ front q p K.y j i
  unfold front
  rw [Nat.add_comm j.val i.val]
  have he := h (i.val+j.val+1) (by omega)
  omega

end Corridor

namespace Frame

theorem original (P : Frame p q) : P.corridor.frame = P := by
  apply Frame.ext
  · exact funext fun i => funext fun j => propext (crosses P.left i j).symm
  exact funext fun i => funext fun j => propext (crosses P.right i j).symm

theorem sub_corridor {P Q : Frame p q} :
    P.Sub Q ↔ ∀ t, t ≤ p+q →
      P.corridor.x t ≤ Q.corridor.x t ∧ P.corridor.y t ≤ Q.corridor.y t := by
  constructor
  · intro h t _
    exact ⟨floor_sub h.1 t,floor_sub h.2 t⟩
  intro h
  constructor
  · intro i j hij
    have hh := h (i.val+j.val+1) (by omega)
    exact (crosses Q.left _ _).mpr (lt_of_lt_of_le ((crosses P.left i j).mp hij) hh.1)
  intro i j hij
  have hh := h (i.val+j.val+1) (by omega)
  exact (crosses Q.right _ _).mpr (lt_of_lt_of_le ((crosses P.right i j).mp hij) hh.2)

theorem eq_corridor {P Q : Frame p q}
    (h : ∀ t, t ≤ p+q → P.corridor.x t = Q.corridor.x t ∧ P.corridor.y t = Q.corridor.y t) :
    P=Q := by
  have hp := sub_iff P Q |>.mp (sub_corridor.mpr fun t ht => ⟨(h t ht).1.le,(h t ht).2.le⟩)
  have hq := sub_iff Q P |>.mp (sub_corridor.mpr fun t ht => ⟨(h t ht).1.ge,(h t ht).2.ge⟩)
  exact ext_rel fun x y => ⟨hp x y,hq x y⟩

end Frame

def rightSum (w : Word) := (w.map Ch.right).sum
@[simp] theorem rightSum_append (a b : Word) : rightSum (a++b) = rightSum a + rightSum b := by
  simp [rightSum]
@[simp] theorem rightSum_one (c : Ch) : rightSum [c] = c.right := by simp [rightSum]
theorem states_add (w : Word) (c : Ch) :
    states (w++[c]) = states w + 1 - c.left - c.right := by
  unfold states; rw [run_append,run_cons,run_nil,dims]

def tile (x y : ℕ → ℕ) (t : ℕ) : Ch :=
  if x t < x (t+1) then if y t < y (t+1) then M else L
  else if y t < y (t+1) then R else P

def encode (x y : ℕ → ℕ) : ℕ → Word
  | 0 => []
  | t+1 => encode x y t ++ [tile x y t]

@[simp] theorem length_encode (x y : ℕ → ℕ) (t : ℕ) : (encode x y t).length = t := by
  induction t with
  | zero => rfl
  | succ t ih => simp [encode,ih]

theorem take_encode (x y : ℕ → ℕ) {t u : ℕ} (h : t≤u) :
    (encode x y u).take t = encode x y t := by
  induction u with
  | zero =>
    have : t=0 := by omega
    subst t;rfl
  | succ u ih =>
    by_cases hh : t≤u
    · rw [encode,List.take_append_of_le_length (by simpa using hh),ih hh]
    have he : t=u+1 := by omega
    subst t; exact List.take_of_length_le (by simp)

namespace Corridor
def word (K : Corridor p q) := encode K.x K.y (p+q)
@[simp] theorem length_word (K : Corridor p q) : K.word.length = p+q := length_encode _ _ _

theorem colors (K : Corridor p q) {t : ℕ} (ht : t ≤ p+q) :
    bot (encode K.x K.y t) = K.x t ∧ rightSum (encode K.x K.y t) = K.y t ∧
    states (encode K.x K.y t) + K.x t + K.y t = t+1 := by
  induction t with
  | zero => rw [K.baseX,K.baseY];exact ⟨rfl,rfl,rfl⟩
  | succ t ih =>
    obtain ⟨hl,hr,hw⟩ := ih (by omega)
    have hxl := K.dx t (by omega)
    have hyl := K.dy t (by omega)
    have hc := K.fits t (by omega)
    have hn := K.fits (t+1) ht
    rw [encode,bot_append,rightSum_append,states_add,bot_singleton,rightSum_one,hl,hr]
    unfold tile
    split <;> split <;> simp only [Ch.left,Ch.right] <;> omega

theorem limits (K : Corridor p q) {t : ℕ} (ht : t ≤ p+q) :
    bot (K.word.take t) = K.x t ∧ rightSum (K.word.take t) = K.y t ∧
    states (K.word.take t) + K.x t + K.y t = t+1 := by
  unfold word
  rw [take_encode _ _ ht]
  exact K.colors ht

theorem valid (K : Corridor p q) : Valid K.word := by
  constructor
  · have hs := (K.colors (t:=p+q) le_rfl).2.2
    rw [K.finalX,K.finalY] at hs
    change states (encode K.x K.y (p+q)) = 1
    omega
  intro a b he
  have ha : a.length ≤ p+q := by
    have hv := congrArg List.length he
    rw [length_word,List.length_append] at hv;omega
  have hs := (K.limits ha).2.2
  rw [he,List.take_left] at hs
  have h := K.fits _ ha
  change 0 < states a
  omega

end Corridor

end WidthTwo.Orders
end

-- Encode.lean
section


namespace WidthTwo.Orders
open Ch Paths
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1800000

variable {p q : ℕ} {w : Word}

def Live (w : Word) := ∀ a b, w=a++b → 0 < states a

theorem Live.init (h : Live w) {a b : Word} (he : w=a++b) : Live a :=
  fun x y hx => h x (y++b) (by rw [he,hx,List.append_assoc])

theorem Live.sum (h : Live w) : states w + bot w + rightSum w = w.length+1 := by
  induction w using List.reverseRecOn with
  | nil => rfl
  | append_singleton w c ih =>
    have h₀ := h w [c] rfl
    have h₁ := ih (h.init rfl)
    rw [states_add,bot_append,bot_singleton,rightSum_append,rightSum_one,
      List.length_append,List.length_singleton]
    cases c <;> simp only [Ch.left,Ch.right] <;> omega

theorem endpoints (h : Valid w) : bot w + rightSum w = w.length := by
  have he := Live.sum (w:=w) h.2
  have ht : states w = 1 := h.1
  omega

@[simp] theorem bot_cons (c : Ch) (w : Word) : bot (c::w) = c.left + bot w := by simp [bot]
@[simp] theorem rightSum_cons (c : Ch) (w : Word) : rightSum (c::w) = c.right + rightSum w := by
  simp [rightSum]

theorem prefix_steps (w : Word) :
    Pace (fun t => bot (w.take t)) w.length ∧ Pace (fun t => rightSum (w.take t)) w.length := by
  induction w with
  | nil => simp [Pace]
  | cons c w ih =>
    constructor
    · intro t ht
      cases t with
      | zero => cases c <;> simp [bot,Ch.left]
      | succ t =>
        have hh := ih.1 t (by simpa using ht)
        simp only [List.take_succ_cons,bot_cons] at hh ⊢;omega
    intro t ht
    cases t with
    | zero => cases c <;> simp [rightSum,Ch.right]
    | succ t =>
      have hh := ih.2 t (by simpa using ht)
      simp only [List.take_succ_cons,rightSum_cons] at hh ⊢;omega

def asCorridor (w : Word) (h : Valid w) : Corridor (bot w) (rightSum w) where
  x := fun t => bot (w.take t)
  y := fun t => rightSum (w.take t)
  dx := by rw [endpoints h]; exact (prefix_steps w).1
  dy := by rw [endpoints h]; exact (prefix_steps w).2
  fits := by
    intro t ht
    rw [endpoints h] at ht
    have ha : Live (w.take t) := Live.init (w:=w) h.2 (List.take_append_drop _ _).symm
    have hh := ha.sum
    have hs := ha (w.take t) [] (by simp)
    rw [List.length_take,min_eq_left ht] at hh
    omega
  finalX := by rw [endpoints h,List.take_length]
  finalY := by rw [endpoints h,List.take_length]

theorem same_words {z : Word} (hlen : w.length=z.length)
    (h : ∀ t, t≤w.length → bot (w.take t) = bot (z.take t) ∧
       rightSum (w.take t) = rightSum (z.take t)) : w=z := by
  induction w generalizing z with
  | nil => simpa using hlen.symm
  | cons c w ih =>
    cases z with
    | nil => simp at hlen
    | cons d z =>
      have hc := h 1 (by simp)
      have hcd : c.left=d.left ∧ c.right=d.right := hc
      have he : c=d := by cases c <;> cases d <;> simp [Ch.left,Ch.right] at hcd ⊢
      subst d
      congr 1
      apply ih (by simpa using hlen)
      intro t ht
      simpa only [List.take_succ_cons,bot_cons,rightSum_cons,Nat.add_left_cancel_iff]
        using h (t+1) (by simpa using ht)

theorem recovered_word (w : Word) (h : Valid w) :
    ((asCorridor w h).frame).corridor.word = w := by
  apply same_words (by rw [Corridor.length_word,endpoints h])
  intro t ht
  rw [Corridor.length_word] at ht
  obtain ⟨hx,hy,_⟩ := ((asCorridor w h).frame.corridor.limits ht)
  rw [(asCorridor w h).getX ht] at hx
  rw [(asCorridor w h).getY ht] at hy
  exact ⟨hx,hy⟩

theorem Frame.uniqueness {P Q : Frame p q} (he : P.corridor.word = Q.corridor.word) : P=Q := by
  apply Frame.eq_corridor
  intro t ht
  have hx := P.corridor.limits ht
  have hy := Q.corridor.limits ht
  rw [he] at hx
  exact ⟨hx.1.symm.trans hy.1,hx.2.1.symm.trans hy.2.1⟩

/-- Every total order refining the two chains is recorded by a binary word
of chain choices. -/
def record (x : ℕ → ℕ) : ℕ → Trace
  | 0 => []
  | t+1 => record x t ++ [decide (x t < x (t+1))]

@[simp] theorem length_record (x : ℕ → ℕ) (t : ℕ) : (record x t).length = t := by
  induction t with
  | zero => rfl
  | succ t ih => simp [record,ih]

theorem take_record (x : ℕ → ℕ) {t u : ℕ} (h : t≤u) :
    (record x u).take t = record x t := by
  induction u with
  | zero =>
    have : t=0 := by omega
    subst t;rfl
  | succ u ih =>
    by_cases hh : t≤u
    · rw [record,List.take_append_of_le_length (by simpa using hh),ih hh]
    have he : t=u+1 := by omega
    subst t; exact List.take_of_length_le (by simp)

def Corridor.trace (K : Corridor p q) := record K.x (p+q)
@[simp] theorem Corridor.traceLength (K : Corridor p q) : K.trace.length = p+q := length_record _ _

theorem Corridor.trace_counts (K : Corridor p q) {t : ℕ} (ht : t ≤ p+q) :
    nx (K.trace.take t) = K.x t := by
  unfold Corridor.trace
  rw [take_record _ ht]
  induction t with
  | zero => exact K.baseX.symm
  | succ t ih =>
    have hs := K.dx t (by omega)
    rw [record,nx_append,ih (by omega)]
    by_cases hh : K.x t < K.x (t+1)
    · rw [decide_eq_true hh,nx_yes]; omega
    rw [decide_eq_false hh,nx_no];omega

theorem trace_steps (x : Trace) : Pace (fun t => nx (x.take t)) x.length := by
  induction x with
  | nil => simp [Pace]
  | cons c x ih =>
    intro t ht
    cases t with
    | zero => cases c <;> simp [nx]
    | succ t =>
      have h := ih t (by simpa using ht)
      dsimp only at h
      unfold nx at *
      cases c <;> simp only [List.take_succ_cons,List.filter_cons, id_eq, ↓reduceIte,
        Bool.false_eq_true, List.length_cons] <;> omega

theorem trace_equal {x y : Trace} (hlen : x.length=y.length)
    (h : ∀ t, t≤x.length → nx (x.take t) = nx (y.take t)) : x=y := by
  induction x generalizing y with
  | nil => simpa using hlen.symm
  | cons c x ih =>
    cases y with
    | nil => simp at hlen
    | cons d y =>
      have hc := h 1 (by simp)
      have he : c=d := by cases c <;> cases d <;> first | rfl | contradiction
      subst d
      congr 1
      apply ih (by simpa using hlen)
      intro t ht
      have hh := h (t+1) (by simpa using ht)
      cases c <;> simpa [nx] using hh

theorem trace_criteria (K : Corridor p q) (x : Trace) :
    TraceOK K.word x ↔ x.length=p+q ∧ ∀ t, t ≤ p+q →
      K.x t ≤ nx (x.take t) ∧ K.y t + nx (x.take t) ≤ t := by
  constructor
  · intro h
    refine ⟨by simpa using h.1,?_⟩
    intro t ht
    have hh := h.2 (K.word.take t) (K.word.drop t) (List.take_append_drop _ _).symm
    unfold stateAt at hh
    rw [List.length_take,K.length_word,min_eq_left ht] at hh
    obtain ⟨hx,_,hs⟩ := K.limits ht
    omega
  rintro ⟨hl,h⟩
  refine ⟨by simpa using hl,?_⟩
  intro a b he
  have ha : a.length ≤ p+q := by
    have hh := congrArg List.length he
    rw [K.length_word,List.length_append] at hh
    omega
  have hc := h _ ha
  obtain ⟨hx,_,hs⟩ := K.limits ha
  rw [he,List.take_left] at hx hs
  unfold stateAt; omega

def fromTrace {x : Trace} (hl : x.length=p+q) (he : nx x = p) : Corridor p q where
  x := fun t => nx (x.take t)
  y := fun t => t-nx (x.take t)
  dx := by rw [← hl]; exact trace_steps x
  dy := by
    intro t ht
    have hh := trace_steps x t (by omega)
    dsimp only at hh
    omega
  fits := by
    intro t ht
    have hm : nx (x.take t) ≤ t :=
      le_trans (List.length_filter_le id (x.take t)) (by simp)
    omega
  finalX := by rw [← hl,List.take_length,he]
  finalY := by rw [← hl,List.take_length,he,hl];omega

theorem trace_surj {P : Frame p q} {x : Trace} (h : TraceOK P.corridor.word x) :
    ∃ Q : Frame p q, P.Extends Q ∧ Q.corridor.trace=x := by
  obtain ⟨hl,hc⟩ := (trace_criteria _ _).mp h
  have hfin := hc (p+q) le_rfl
  rw [P.corridor.finalX,P.corridor.finalY,← hl,List.take_length] at hfin
  have he : nx x=p := by omega
  let K := fromTrace hl he
  have sum (t : ℕ) (ht : t ≤ p+q) : K.x t + K.y t = t := by
    have h₀ : nx (x.take t) ≤ t := le_trans (List.length_filter_le id (x.take t)) (by simp)
    change nx (x.take t) + (t - nx (x.take t)) = t
    omega
  refine ⟨K.frame,⟨Corridor.complete sum,Frame.sub_corridor.mpr ?_⟩,?_⟩
  · intro t ht
    rw [K.getX ht,K.getY ht]
    have hy := hc t ht
    exact ⟨hy.1, show P.corridor.y t ≤ t - nx (x.take t) by omega⟩
  apply trace_equal (by simp [hl])
  intro t ht
  rw [Corridor.traceLength] at ht
  rw [Corridor.trace_counts _ ht,K.getX ht];rfl

theorem trace_inj {P Q : Frame p q} (hp : P.Complete) (hq : Q.Complete)
    (he : P.corridor.trace = Q.corridor.trace) : P=Q := by
  apply Frame.eq_corridor
  intro t ht
  have hx := P.corridor.trace_counts ht
  rw [he,Q.corridor.trace_counts ht] at hx
  have h₁ := Frame.full_sum hp ht
  have h₂ := Frame.full_sum hq ht
  omega

theorem trace_mem {P Q : Frame p q} (h : P.Extends Q) : TraceOK P.corridor.word Q.corridor.trace := by
  apply (trace_criteria _ _).mpr
  refine ⟨Q.corridor.traceLength,?_⟩
  intro t ht
  have hs := Frame.sub_corridor.mp h.2 t ht
  have hh := Frame.full_sum h.1 ht
  rw [Q.corridor.trace_counts ht]
  omega

end WidthTwo.Orders
end

-- PathCuts.lean
section


namespace WidthTwo.Paths
open Ch Finset
open scoped Classical
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1500000

def Earlier (a : Word) (i : ℕ) (x : Trace) := nx (x.take a.length) < bot a + i

theorem val_leftMask_nat (v : V) (k j : ℕ) :
    val (leftMask k v) j = if j < k then val v j else 0 := by
  induction v generalizing k j with
  | nil => simp [leftMask]
  | cons x v ih =>
    cases k with
    | zero =>
      cases j with
      | zero => simp [leftMask]
      | succ j =>
        rw [leftMask,Nat.cast_succ,val_cons _ _ (by omega),ih];simp
    | succ k =>
      cases j with
      | zero => simp [leftMask]
      | succ j =>
        rw [leftMask,Nat.cast_succ,val_cons _ _ (by omega),val_cons _ _ (by omega),ih]
        simp

theorem val_leftMask (v : V) (k : ℕ) (j : ℤ) :
    val (leftMask k v) j = if j < k then val v j else 0 := by
  by_cases hj : j < 0
  · simp [val_neg _ hj]
  obtain ⟨i,rfl⟩ : ∃ i : ℕ, j = i := ⟨j.toNat,by omega⟩
  simpa only [Int.ofNat_lt] using val_leftMask_nat v k i

theorem earlier_count (a : Word) (i : ℕ) :
    Counts a (Earlier a i) (leftMask i (run a [1])) := by
  refine ⟨length_leftMask _ _,?_⟩
  intro j
  rw [val_leftMask]
  by_cases hj : j < i
  · have hh : selected a (Earlier a i) j = selected a (fun _ => True) j := by
      ext x
      rw [mem_selected,mem_selected]
      refine ⟨fun h => ⟨h.1,trivial,h.2.2⟩,?_⟩
      rintro ⟨h,_,he⟩
      refine ⟨h,?_,he⟩
      unfold Earlier
      rw [← h.1,List.take_length];omega
    rw [hh,(all_count a).card,ite_eq_left hj]
  have he : selected a (Earlier a i) j = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro x hx
    obtain ⟨h,he,hj'⟩ := mem_selected.mp hx
    unfold Earlier at he
    rw [← h.1,List.take_length] at he; omega
  rw [he,card_empty,ite_eq_right hj]

theorem earlier_through (a b : Word) (i : ℕ) :
    Counts (a++b) (Earlier a i) (run b (leftMask i (run a [1]))) := by
  induction b using List.reverseRecOn with
  | nil => simpa using earlier_count a i
  | append_singleton b c ih =>
    rw [← List.append_assoc,run_append,run_cons,run_nil]
    apply ih.next c
    intro x hx e
    unfold Earlier
    rw [List.take_append_of_le_length (by rw [hx,List.length_append]; omega)]

theorem dot_one (v : V) : dot v [1] = val v 0 := by
  cases v with
  | nil => rfl
  | cons x v => simp [dot]

/-- Actual cardinalities of subsets of all allowed interleavings. -/
theorem traces_cut {a b : Word} (h : Valid (a++b)) (i : ℕ) :
    ((traces (a++b)).filter (Earlier a i)).card = cut a b i := by
  let v := leftMask i (run a [1])
  have hd : v.length = (run a [1]).length := length_leftMask _ _
  have hp : ∀ l r, b = l++r → 0 < (run l v).length := by
    intro l r he
    rw [run_dim _ hd,← run_append]
    exact h.2 (a++l) r (by rw [he,List.append_assoc])
  have ht : (run b v).length = [1].length := by
    rw [run_dim _ hd,← run_append,h.1]; rfl
  rw [(earlier_through a b i).last h,← dot_one, dot_run hp ht]
  exact dot_leftMask _ _ _

end WidthTwo.Paths
end

-- Balance.lean
section



/-! The probability measure here is the uniform counting measure on actual
total orders containing the given order.  Every cross-pair event agrees
with a prefix cut and every nonconstant cut comes from a pair. -/
namespace WidthTwo.Orders
open Ch Paths Finset
open scoped Classical
noncomputable section
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1800000
variable {p q : ℕ}

namespace Frame

theorem filtered_count (P : Frame p q) (G : Trace → Prop) :
    (P.extensions.filter fun Q => G Q.corridor.trace).card =
    ((traces P.corridor.word).filter G).card := by
  apply Finset.card_bij (fun Q _ => Q.corridor.trace)
  · intro Q hq
    obtain ⟨hh,hg⟩ := mem_filter.mp hq
    exact mem_filter.mpr ⟨mem_traces.mpr (trace_mem (extension_mem.mp hh)),hg⟩
  · intro Q hq R hr he
    exact trace_inj (extension_mem.mp (mem_filter.mp hq).1).1
      (extension_mem.mp (mem_filter.mp hr).1).1 he
  intro x hx
  obtain ⟨hx,hg⟩ := mem_filter.mp hx
  obtain ⟨Q,hq,he⟩ := trace_surj (mem_traces.mp hx)
  exact ⟨Q,mem_filter.mpr ⟨extension_mem.mpr hq,by rwa [he]⟩,he⟩

theorem card_extensions (P : Frame p q) :
    P.extensions.card = total P.corridor.word := by
  have h := P.filtered_count (fun _ => True)
  simpa using (show P.extensions.card = (traces P.corridor.word).card by simpa using h).trans
    (traces_total P.corridor.valid)

theorem card_cut (P : Frame p q) {a b : Word} (he : P.corridor.word=a++b) (i : ℕ) :
    (P.extensions.filter fun Q => Earlier a i Q.corridor.trace).card = cut a b i := by
  rw [filtered_count,he,traces_cut (he ▸ P.corridor.valid)]

def count (P : Frame p q) (x y : Label p q) :=
  (P.extensions.filter fun Q => Q.rel x y).card

def chance (P : Frame p q) (x y : Label p q) := minority P.extensions.card (P.count x y)
def spectrum (P : Frame p q) : Set ℝ :=
  {r | r=0 ∨ ∃ x y, r=P.chance x y}
def delta (P : Frame p q) := sSup P.spectrum

theorem chance_yx (P : Frame p q) (i : Fin p) (j : Fin q) :
    P.chance (.inl i) (.inr j) = P.chance (.inr j) (.inl i) := by
  have he : (P.extensions.filter fun Q => ¬Q.rel (.inl i) (.inr j)) =
      (P.extensions.filter fun Q => Q.rel (.inr j) (.inl i)) := by
    apply filter_congr
    intro Q hq
    have ht := (extension_mem.mp hq).1 i j
    exact ⟨fun h => ht.resolve_left h,fun h h' => Q.apart i j h' h⟩
  have h : P.count (.inl i) (.inr j) + P.count (.inr j) (.inl i) = P.extensions.card := by
    unfold count
    rw [← he]
    exact card_filter_add_card_filter_not _
  have hm : min (P.count (.inl i) (.inr j)) (P.extensions.card-P.count (.inl i) (.inr j)) =
      min (P.count (.inr j) (.inl i)) (P.extensions.card-P.count (.inr j) (.inl i)) := by omega
  unfold chance minority
  rw [hm]

theorem chance_same_x (P : Frame p q) (i j : Fin p) : P.chance (.inl i) (.inl j) = 0 := by
  by_cases h : i≤j <;> simp [chance,minority,count,rel,h]

theorem chance_same_y (P : Frame p q) (i j : Fin q) : P.chance (.inr i) (.inr j) = 0 := by
  by_cases h : i≤j <;> simp [chance,minority,count,rel,h]

theorem chance_cut {P : Frame p q} {a b : Word} (he : P.corridor.word=a++b)
    (i : Fin p) (j : Fin q) (k : ℕ) (hr : a.length=i.val+j.val+1)
    (hc : bot a+k=i.val+1) :
    P.chance (.inr j) (.inl i) = minority (total P.corridor.word) (cut a b k) := by
  have ht : a.length ≤ p+q := by omega
  have hx : P.count (.inr j) (.inl i) = cut a b k := by
    rw [← P.card_cut he k]
    unfold count
    apply congrArg Finset.card
    apply filter_congr
    intro Q hq
    have hs := full_sum (extension_mem.mp hq).1 ht
    change Q.yx j i ↔ Earlier a k Q.corridor.trace
    rw [crosses Q.right,Nat.add_comm j.val i.val,← hr]
    unfold Earlier
    rw [Q.corridor.trace_counts ht]
    change j.val < Q.corridor.y a.length ↔ _
    omega
  unfold chance
  rw [hx,card_extensions]

theorem chance_in_range (P : Frame p q) (i : Fin p) (j : Fin q) :
    P.chance (.inr j) (.inl i) ∈ balances P.corridor.word := by
  let t := i.val+j.val+1
  have ht : t ≤ p+q := by dsimp [t];omega
  let a := P.corridor.word.take t
  let b := P.corridor.word.drop t
  have he : P.corridor.word=a++b := (List.take_append_drop _ _).symm
  have hl : a.length=t := by simp [a,ht]
  by_cases hh : bot a ≤ i.val+1
  · exact ⟨a,b,i.val+1-bot a,he,chance_cut he i j _ hl (by omega)⟩
  have hx : P.xy i j := by
    have h₁ : bot a = P.corridor.x t := (P.corridor.limits ht).1
    rw [crosses P.left]
    change i.val < P.corridor.x t
    omega
  have hn : P.count (.inr j) (.inl i)=0 := by
    unfold count
    rw [Finset.card_eq_zero]
    apply eq_empty_iff_forall_notMem.mpr
    intro Q hq
    obtain ⟨hmem,hy⟩ := mem_filter.mp hq
    exact Q.apart i j ((extension_mem.mp hmem).2.1 i j hx) hy
  exact ⟨[],P.corridor.word,0,rfl,by simp [chance,hn,minority,cut,mass]⟩

theorem zero_balance (w : Word) : (0:ℝ) ∈ balances w :=
  ⟨[],w,0,rfl,by simp [minority,cut,mass]⟩

theorem spectrum_eq (P : Frame p q) : P.spectrum = balances P.corridor.word := by
  ext r
  constructor
  · rintro (rfl|⟨x,y,rfl⟩)
    · exact zero_balance _
    cases x with
    | inl i =>
      cases y with
      | inl j => rw [chance_same_x]; exact zero_balance _
      | inr j => rw [chance_yx]; exact chance_in_range P i j
    | inr j =>
      cases y with
      | inl i => exact chance_in_range P i j
      | inr i => rw [chance_same_y]; exact zero_balance _
  rintro ⟨a,b,k,he,rfl⟩
  by_cases hk : k=0
  · left; simp [hk,minority,cut,mass]
  by_cases hn : states a ≤ k
  · left
    unfold cut
    have hh : Valid (a++b) := he ▸ P.corridor.valid
    rw [he,← below_nat,below_high _ _ (by exact_mod_cast hn),seam_total hh]
    simp [minority]
  have ht : a.length ≤ p+q := by
    have hh := congrArg List.length he
    rw [Corridor.length_word,List.length_append] at hh
    omega
  have hx := floor_bounds P.xy ht
  have hy := floor_bounds P.yx (t:=a.length) (by omega)
  obtain ⟨hl,_,hs⟩ := P.corridor.limits ht
  rw [he,List.take_left] at hl hs
  change bot a = floorAt P.xy a.length at hl
  change states a + floorAt P.xy a.length + floorAt P.yx a.length = a.length+1 at hs
  let i : Fin p := ⟨bot a+k-1,by omega⟩
  let j : Fin q := ⟨a.length-(bot a+k),by omega⟩
  right
  exact ⟨.inr j,.inl i,(chance_cut he i j k (by dsimp [i,j];omega) (by dsimp [i];omega)).symm⟩

/-- The maximum smaller orientation frequency over all pairs is exactly
the strip invariant, including the cases where every pair is forced. -/
theorem actual_balance (P : Frame p q) : P.delta = balance P.corridor.word := by
  unfold delta balance;rw [spectrum_eq]

end Frame
end
end WidthTwo.Orders
end

-- Separation.lean
section

namespace WidthTwo.Orders
open Ch Paths Finset
open scoped Classical
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 2500000
variable {p q : ℕ}

theorem initial_naturals (P : Fin p → Prop) (h : ∀ i j, i ≤ j → P j → P i) :
    ∃ n : ℕ, n≤p ∧ ∀ i : Fin p, P i ↔ i.val<n := by
  by_cases hh : ∃ i, ¬P i
  · obtain ⟨i,hi⟩ := hh
    obtain ⟨j,hj,hmin⟩ := finite_min (univ.filter (fun z => ¬P z))
      ⟨i,mem_filter.mpr ⟨mem_univ _,hi⟩⟩
    refine ⟨j.val,j.isLt.le,?_⟩
    intro k
    constructor
    · intro hk
      by_contra! hbad
      exact (mem_filter.mp hj).2 (h j k hbad hk)
    intro hl
    by_contra hk
    have hn := hmin k (mem_filter.mpr ⟨mem_univ _,hk⟩) (by omega)
    omega
  exact ⟨p,le_rfl,fun i => ⟨fun _ => i.isLt, fun _ => Classical.byContradiction fun hn => hh ⟨i,hn⟩⟩⟩

namespace Frame

def Break (P : Frame p q) : Prop :=
  ∃ I : Label p q → Prop, (∃ x,I x) ∧ (∃ y,¬I y) ∧
    ∀ x y, I x → ¬I y → P.rel x y

def Bottleneck (P : Frame p q) : Prop :=
  ∃ t : ℕ, 0<t ∧ t<p+q ∧ P.corridor.x t + P.corridor.y t = t

theorem break_of_bottleneck {P : Frame p q} (hb : P.Bottleneck) : P.Break := by
  obtain ⟨t,ht,hn,hs⟩ := hb
  let a := P.corridor.x t
  let b := P.corridor.y t
  change a+b=t at hs
  have ha : a≤p := (floor_bounds P.xy (t:=t) (by omega)).2.1
  have hb : b≤q := (floor_bounds P.yx (t:=t) (by omega)).2.1
  let I : Label p q → Prop := Sum.elim (fun i => i.val<a) (fun j => j.val<b)
  refine ⟨I,?_,?_,?_⟩
  · by_cases hh : a=0
    · exact ⟨.inr ⟨0,by omega⟩,show 0 < b by omega⟩
    exact ⟨.inl ⟨0,by omega⟩,show 0 < a by omega⟩
  · by_cases hh : a<p
    · exact ⟨.inl ⟨a,hh⟩,lt_irrefl a⟩
    exact ⟨.inr ⟨b,by omega⟩,lt_irrefl b⟩
  intro x y hx hy
  cases x with
  | inl i =>
    change i.val<a at hx
    cases y with
    | inl j =>
      change ¬j.val<a at hy
      exact show i≤j by omega
    | inr j =>
      change ¬j.val<b at hy
      let u : Fin p := ⟨a-1,by omega⟩
      let v : Fin q := ⟨b,by omega⟩
      have hc : P.xy u v := by
        rw [crosses P.left,show u.val+v.val+1=t by dsimp [u,v];omega]
        change u.val < a
        dsimp [u];omega
      exact P.left (show i.val ≤ a-1 by omega) (show b ≤ j.val by omega) hc
  | inr j =>
    change j.val<b at hx
    cases y with
    | inl i =>
      change ¬i.val<a at hy
      let u : Fin q := ⟨b-1,by omega⟩
      let v : Fin p := ⟨a,by omega⟩
      have hc : P.yx u v := by
        rw [crosses P.right,show u.val+v.val+1=t by dsimp [u,v];omega]
        change u.val < b
        dsimp [u];omega
      exact P.right (show j.val ≤ b-1 by omega) (show a ≤ i.val by omega) hc
    | inr i =>
      change ¬i.val<b at hy
      exact show j≤ i by omega

theorem bottleneck_of_break {P : Frame p q} (hb : P.Break) : P.Bottleneck := by
  obtain ⟨I,⟨x,hx⟩,⟨y,hy⟩,hI⟩ := hb
  have hX (i j : Fin p) (hle : i≤j) (h : I (.inl j)) : I (.inl i) := by
    by_contra hn
    have hh : j≤ i := hI _ _ h hn
    exact hn ((le_antisymm hh hle) ▸ h)
  have hY (i j : Fin q) (hle : i≤j) (h : I (.inr j)) : I (.inr i) := by
    by_contra hn
    have hh : j≤ i := hI _ _ h hn
    exact hn ((le_antisymm hh hle) ▸ h)
  obtain ⟨a,ha,hax⟩ := initial_naturals (fun i => I (.inl i)) hX
  obtain ⟨b,hb,hby⟩ := initial_naturals (fun j => I (.inr j)) hY
  have hl : 0<a+b := by
    cases x with
    | inl i => have := (hax i).mp hx;omega
    | inr j => have := (hby j).mp hx;omega
  have hu : a+b<p+q := by
    cases y with
    | inl i => have := mt (hax i).mpr hy;omega
    | inr j => have := mt (hby j).mpr hy;omega
  have hlu : a ≤ P.corridor.x (a+b) := by
    by_cases he : b=q
    · have hh := (gate_floor P.xy (a+b)).1
      change a ≤ floorAt P.xy (a+b);omega
    by_cases hz : a=0
    · omega
    let i : Fin p := ⟨a-1,by omega⟩
    let j : Fin q := ⟨b,by omega⟩
    have hc : P.xy i j := hI _ _ ((hax i).mpr (by dsimp [i];omega))
      (mt (hby j).mp (by simp [j]))
    rw [crosses P.left,show i.val+j.val+1=a+b by dsimp [i,j];omega] at hc
    change a ≤ floorAt P.xy (a+b)
    dsimp [i] at hc;omega
  have hlv : b ≤ P.corridor.y (a+b) := by
    by_cases he : a=p
    · have hh := (gate_floor P.yx (a+b)).1
      change b ≤ floorAt P.yx (a+b);omega
    by_cases hz : b=0
    · omega
    let i : Fin q := ⟨b-1,by omega⟩
    let j : Fin p := ⟨a,by omega⟩
    have hc : P.yx i j := hI _ _ ((hby i).mpr (by dsimp [i];omega))
      (mt (hax j).mp (by simp [j]))
    rw [crosses P.right,show i.val+j.val+1=a+b by dsimp [i,j];omega] at hc
    change b ≤ floorAt P.yx (a+b)
    dsimp [i] at hc;omega
  exact ⟨a+b,hl,hu,le_antisymm (P.corridor.fits _ hu.le) (Nat.add_le_add hlu hlv)⟩

theorem indecomp_iff (P : Frame p q) :
    Indecomp P.corridor.word ↔ 2 ≤ p+q ∧ ¬P.Break := by
  constructor
  · intro hi
    refine ⟨by simpa using hi.1,?_⟩
    intro hb
    obtain ⟨t,ht,hh,he⟩ := bottleneck_of_break hb
    have hs := hi.2.2 (P.corridor.word.take t) (P.corridor.word.drop t)
      (List.take_append_drop _ _).symm
      (by rw [← List.length_pos_iff,List.length_take,Corridor.length_word];omega)
      (by rw [← List.length_pos_iff,List.length_drop,Corridor.length_word];omega)
    change 2 ≤ states (P.corridor.word.take t) at hs
    have hc := (P.corridor.limits hh.le).2.2
    omega
  rintro ⟨hh,hb⟩
  refine ⟨by simpa, P.corridor.valid.1,?_⟩
  intro a b he ha hne
  have hl := congrArg List.length he
  rw [Corridor.length_word,List.length_append] at hl
  have h₁ := List.length_pos_iff.mpr ha
  have h₂ := List.length_pos_iff.mpr hne
  have hc := (P.corridor.limits (t:=a.length) (by omega)).2.2
  rw [he,List.take_left] at hc
  have hs := P.corridor.fits a.length (by omega)
  change 2 ≤ states a
  by_contra! he'
  exact hb (break_of_bottleneck ⟨a.length,h₁,by omega,by omega⟩)

theorem indecomp_noncomplete {P : Frame p q} (hi : Indecomp P.corridor.word) : ¬P.Complete := by
  obtain ⟨hl,hn⟩ := (indecomp_iff P).mp hi
  intro h
  exact hn (break_of_bottleneck ⟨1,by decide,by omega,full_sum h (by omega)⟩)

end Frame
end WidthTwo.Orders
end

-- Label.lean
section

namespace WidthTwo.Orders
open Finset
open scoped Classical
set_option maxHeartbeats 1800000
set_option linter.unusedSimpArgs false

/-- A labelling uses only the partition into chains and their increasing
orders. It does not contain a path-count or balance hypothesis. -/
structure Labeling (α : Type) [PartialOrder α] where
  p : ℕ
  q : ℕ
  e : Label p q ≃ α
  X : ∀ i j : Fin p, e (.inl i) ≤ e (.inl j) ↔ i ≤ j
  Y : ∀ i j : Fin q, e (.inr i) ≤ e (.inr j) ↔ i ≤ j

variable {α : Type} [PartialOrder α]

theorem enumerate_color [Fintype α] {f : α → Bool} (h : Coloring f) (b : Bool) :
    ∃ n : ℕ, ∃ X : Fin n → α,
      (∀ i j, X i ≤ X j ↔ i ≤ j) ∧ (∀ x, f x = b ↔ ∃ i, X i=x) := by
  classical
  let β := {x : α // f x = b}
  let _ : LinearOrder β := {
    toPartialOrder := inferInstanceAs (PartialOrder β)
    le_total := fun x y => h.total (x.2.trans y.2.symm)
    toDecidableLE := Classical.decRel _
    toDecidableEq := Classical.decEq _
    toDecidableLT := Classical.decRel _
  }
  let e := Fintype.orderIsoFinOfCardEq β (k:=Fintype.card β) rfl
  refine ⟨Fintype.card β,fun i => (e i).val,fun i j => e.le_iff_le,?_⟩
  intro x
  constructor
  · intro hx
    exact ⟨e.symm ⟨x,hx⟩,congrArg Subtype.val (e.apply_symm_apply _)⟩
  rintro ⟨i,rfl⟩
  exact (e i).2

theorem has_labeling [Fintype α] (h : AtMostTwo α) : Nonempty (Labeling α) := by
  obtain ⟨f,hf⟩ := partition h
  obtain ⟨p,X,hX,vX⟩ := enumerate_color hf false
  obtain ⟨q,Y,hY,vY⟩ := enumerate_color hf true
  let e : Label p q → α := Sum.elim X Y
  have disj (i : Fin p) (j : Fin q) : X i ≠ Y j := by
    have h₁ := (vX _).mpr ⟨i,rfl⟩
    have h₂ := (vY _).mpr ⟨j,rfl⟩
    intro he
    rw [he,h₂] at h₁
    contradiction
  have hinj : Function.Injective e := by
    intro u v huv
    cases u with
    | inl i =>
      cases v with
      | inl j =>
        change X i = X j at huv
        exact congrArg Sum.inl (le_antisymm ((hX _ _).mp huv.le) ((hX _ _).mp huv.ge))
      | inr j => exact (disj i j huv).elim
    | inr i =>
      cases v with
      | inl j => exact (disj j i huv.symm).elim
      | inr j =>
        change Y i = Y j at huv
        exact congrArg Sum.inr (le_antisymm ((hY _ _).mp huv.le) ((hY _ _).mp huv.ge))
  have hsurj : Function.Surjective e := by
    intro x
    cases h : f x with
    | false => obtain ⟨i,hi⟩ := (vX x).mp h; exact ⟨.inl i,hi⟩
    | true => obtain ⟨i,hi⟩ := (vY x).mp h; exact ⟨.inr i,hi⟩
  exact ⟨⟨p,q,Equiv.ofBijective e ⟨hinj,hsurj⟩,hX,hY⟩⟩

namespace Labeling

def frame (C : Labeling α) : Frame C.p C.q where
  xy i j := C.e (.inl i) ≤ C.e (.inr j)
  yx i j := C.e (.inr i) ≤ C.e (.inl j)
  left := fun hi hj he => le_trans ((C.X _ _).mpr hi) (le_trans he ((C.Y _ _).mpr hj))
  right := fun hi hj he => le_trans ((C.Y _ _).mpr hi) (le_trans he ((C.X _ _).mpr hj))
  apart i j h h' := by have := C.e.injective (le_antisymm h h');contradiction

theorem lab_rel (C : Labeling α) (i j : Label C.p C.q) :
    C.frame.rel i j ↔ C.e i ≤ C.e j := by
  cases i <;> cases j
  · exact (C.X _ _).symm
  · rfl
  · rfl
  exact (C.Y _ _).symm

theorem card [Fintype α] (C : Labeling α) : Fintype.card α = C.p + C.q := by
  rw [← Fintype.card_congr C.e];simp [Label]

theorem split_iff (C : Labeling α) : C.frame.Break ↔ Separated α := by
  constructor
  · rintro ⟨I,⟨i,hi⟩,⟨j,hj⟩,h⟩
    refine ⟨{x | I (C.e.symm x)},⟨C.e i,by simpa using hi⟩,
      ⟨C.e j,by simpa using hj⟩,?_⟩
    intro x hx y hy
    simpa using (C.lab_rel _ _).mp (h _ _ hx hy)
  rintro ⟨I,⟨x,hx⟩,⟨y,hy⟩,h⟩
  refine ⟨fun i => C.e i ∈ I,⟨C.e.symm x,by simpa using hx⟩,
    ⟨C.e.symm y,by simpa using hy⟩,?_⟩
  intro i j hi hj
  exact (C.lab_rel _ _).mpr (h _ hi _ hj)

def side (C : Labeling α) (x : α) : Bool := Sum.elim (fun _ => false) (fun _ => true) (C.e.symm x)

@[simp] theorem side_left (C : Labeling α) (i : Fin C.p) : C.side (C.e (.inl i)) = false := by
  simp [side]
@[simp] theorem side_right (C : Labeling α) (i : Fin C.q) : C.side (C.e (.inr i)) = true := by
  simp [side]

theorem coloring (C : Labeling α) : Coloring C.side := by
  intro x y h
  obtain ⟨i,rfl⟩ := C.e.surjective x
  obtain ⟨j,rfl⟩ := C.e.surjective y
  cases i with
  | inl i =>
    cases j with
    | inl j =>
      rcases le_total i j with hi|hi
      · exact (h.1 ((C.X _ _).mpr hi)).elim
      exact (h.2 ((C.X _ _).mpr hi)).elim
    | inr => simp
  | inr i =>
    cases j with
    | inl => simp
    | inr j =>
      rcases le_total i j with hi|hi
      · exact (h.1 ((C.Y _ _).mpr hi)).elim
      exact (h.2 ((C.Y _ _).mpr hi)).elim

theorem exact_iff (C : Labeling α) : WidthExactlyTwo α ↔ ¬C.frame.Complete := by
  rw [Frame.complete_iff]
  constructor
  · rintro ⟨_,x,y,h⟩ hc
    obtain ⟨i,rfl⟩ := C.e.surjective x
    obtain ⟨j,rfl⟩ := C.e.surjective y
    rcases hc i j with hh|hh
    · exact h.1 ((C.lab_rel _ _).mp hh)
    exact h.2 ((C.lab_rel _ _).mp hh)
  intro hn
  refine ⟨C.coloring.width,?_⟩
  push Not at hn
  obtain ⟨i,j,h,h'⟩ := hn
  exact ⟨C.e i,C.e j,mt (C.lab_rel _ _).mpr h,mt (C.lab_rel _ _).mpr h'⟩

noncomputable def strip (C : Labeling α) := C.frame.corridor.word
theorem length [Fintype α] (C : Labeling α) : C.strip.length = Fintype.card α := by
  rw [C.card]; exact C.frame.corridor.length_word
theorem valid (C : Labeling α) : Valid C.strip := C.frame.corridor.valid
theorem atomic [Fintype α] (C : Labeling α) :
    Indecomp C.strip ↔ 2 ≤ Fintype.card α ∧ ¬ Separated α := by
  rw [C.card,← C.split_iff]; exact C.frame.indecomp_iff

end Labeling

/-- A total order extending the original relation, with no reference to
a labelling, path, search, or numerical cutoff. -/
structure LinearExtension (R : α → α → Prop) : Prop where
  refl : ∀ x, R x x
  antisymm : ∀ {x y}, R x y → R y x → x=y
  trans : ∀ {x y z}, R x y → R y z → R x z
  total : ∀ x y, R x y ∨ R y x
  mono : ∀ {x y}, x ≤ y → R x y

namespace Labeling
def induce (C : Labeling α) (Q : Frame C.p C.q) (x y : α) :=
  Q.rel (C.e.symm x) (C.e.symm y)

theorem induce_inj (C : Labeling α) : Function.Injective C.induce := by
  intro R S he
  apply Frame.ext_rel
  intro i j
  have hs := congrFun (congrFun he (C.e i)) (C.e j)
  simpa [induce] using (iff_of_eq hs)

theorem induce_extension (C : Labeling α) {Q : Frame C.p C.q} (hq : C.frame.Extends Q) :
    LinearExtension (C.induce Q) where
  refl x := Q.reflexive _
  antisymm h h' := C.e.symm.injective (Q.antisymmetric h h')
  trans h h' := Q.transitive h h'
  total x y := (Q.complete_iff.mp hq.1) _ _
  mono h := (C.frame.sub_iff _).mp hq.2 _ _ ((C.lab_rel _ _).mpr (by simpa using h))

theorem induce_surj (C : Labeling α) (R : α → α → Prop) (hR : LinearExtension R) :
    ∃ Q, C.frame.Extends Q ∧ C.induce Q = R := by
  let Q : Frame C.p C.q := {
    xy := fun i j => R (C.e (.inl i)) (C.e (.inr j))
    yx := fun i j => R (C.e (.inr i)) (C.e (.inl j))
    left := fun hi hj h => hR.trans (hR.mono ((C.X _ _).mpr hi))
      (hR.trans h (hR.mono ((C.Y _ _).mpr hj)))
    right := fun hi hj h => hR.trans (hR.mono ((C.Y _ _).mpr hi))
      (hR.trans h (hR.mono ((C.X _ _).mpr hj)))
    apart := fun i j h h' => by have := C.e.injective (hR.antisymm h h'); contradiction
  }
  have hq (i j : Label C.p C.q) : Q.rel i j ↔ R (C.e i) (C.e j) := by
    cases i <;> cases j
    · constructor
      · exact fun h => hR.mono ((C.X _ _).mpr h)
      intro h; by_contra hn
      have he := C.e.injective (hR.antisymm h (hR.mono ((C.X _ _).mpr (le_of_not_ge hn))))
      cases he
      exact hn le_rfl
    · rfl
    · rfl
    constructor
    · exact fun h => hR.mono ((C.Y _ _).mpr h)
    intro h; by_contra hn
    have he := C.e.injective (hR.antisymm h (hR.mono ((C.Y _ _).mpr (le_of_not_ge hn))))
    cases he
    exact hn le_rfl
  refine ⟨Q,⟨fun i j => hR.total _ _,fun i j h => hR.mono h,fun j i h => hR.mono h⟩,?_⟩
  funext x y; apply propext
  simpa [induce] using hq (C.e.symm x) (C.e.symm y)

end Labeling
end WidthTwo.Orders
end

-- Actual.lean
section

/-! A statement of the probability objective without a chosen partition.
The finite sample space is the set of all reflexive linear orders on the
underlying points extending the given partial order. -/
namespace WidthTwo.Orders
open Finset
open scoped Classical
noncomputable section
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1800000

def extensions (α : Type) [PartialOrder α] [Fintype α] : Finset (α → α → Prop) :=
  letI := Fintype.ofFinite (α → α → Prop)
  Finset.univ.filter LinearExtension

variable {α : Type} [PartialOrder α] [Fintype α]

theorem mem_extensions {R : α → α → Prop} :
    R ∈ extensions α ↔ LinearExtension R := by simp [extensions]

def precedes (x y : α) : ℕ := ((extensions α).filter fun R => R x y).card
def chance (x y : α) := minority (extensions α).card (precedes x y)
def spectrum (α : Type) [PartialOrder α] [Fintype α] : Set ℝ :=
  {r | r = 0 ∨ ∃ x y : α, r = chance x y}
def delta (α : Type) [PartialOrder α] [Fintype α] : ℝ := sSup (spectrum α)

theorem orientation_counts (x y : α) (hne : x ≠ y) :
    precedes x y + precedes y x = (extensions α).card := by
  have h : ((extensions α).filter fun R => ¬R x y) =
      ((extensions α).filter fun R => R y x) := by
    apply filter_congr
    intro R hR
    have hr := mem_extensions.mp hR
    exact ⟨(hr.total _ _).resolve_left,fun h h' => hne (hr.antisymm h' h)⟩
  unfold precedes
  rw [←h]
  exact card_filter_add_card_filter_not _

theorem chance_pair (x y : α) (hne : x ≠ y) :
    chance x y = (min (precedes x y) (precedes y x) : ℕ) / ((extensions α).card : ℝ) := by
  have h := orientation_counts x y hne
  unfold chance minority
  rw [show (extensions α).card - precedes x y = precedes y x by omega]

theorem chance_diag (x : α) : chance x x = 0 := by
  have he : ((extensions α).filter fun R => R x x) = extensions α :=
    filter_true_of_mem (fun _ h => (mem_extensions.mp h).refl x)
  simp [chance,precedes,he,minority]

namespace Labeling

theorem filtered_equal (C : Labeling α) (G : (α → α → Prop) → Prop) :
    (C.frame.extensions.filter fun Q => G (C.induce Q)).card =
    ((extensions α).filter G).card := by
  apply card_bij (fun Q _ => C.induce Q)
  · intro Q hq
    obtain ⟨hm,hg⟩ := mem_filter.mp hq
    exact mem_filter.mpr ⟨mem_extensions.mpr (C.induce_extension (Frame.extension_mem.mp hm)),hg⟩
  · exact fun _ _ _ _ he => C.induce_inj he
  intro R hR
  obtain ⟨hm,hg⟩ := mem_filter.mp hR
  obtain ⟨Q,hq,he⟩ := C.induce_surj R (mem_extensions.mp hm)
  exact ⟨Q,mem_filter.mpr ⟨Frame.extension_mem.mpr hq,by rwa [he]⟩,he⟩

theorem extensions_equal (C : Labeling α) :
    C.frame.extensions.card = (extensions α).card := by
  simpa using C.filtered_equal (fun _ => True)

theorem count_equal (C : Labeling α) (i j : Label C.p C.q) :
    C.frame.count i j = precedes (C.e i) (C.e j) := by
  simpa [Frame.count,precedes,induce] using C.filtered_equal (fun R => R (C.e i) (C.e j))

theorem chance_equal (C : Labeling α) (i j : Label C.p C.q) :
    C.frame.chance i j = chance (C.e i) (C.e j) := by
  unfold Frame.chance chance
  rw [C.extensions_equal,C.count_equal]

theorem balance_eq (C : Labeling α) : delta α = balance C.strip := by
  unfold strip
  rw [← Frame.actual_balance]
  unfold delta Frame.delta
  apply congrArg sSup
  ext r
  constructor
  · rintro (h|⟨x,y,rfl⟩)
    · exact Or.inl h
    obtain ⟨i,rfl⟩ := C.e.surjective x
    obtain ⟨j,rfl⟩ := C.e.surjective y
    exact Or.inr ⟨i,j,(C.chance_equal _ _).symm⟩
  rintro (h|⟨i,j,rfl⟩)
  · exact Or.inl h
  exact Or.inr ⟨C.e i,C.e j,C.chance_equal _ _⟩

theorem actual_total (C : Labeling α) : (extensions α).card = total C.strip :=
  C.extensions_equal.symm.trans C.frame.card_extensions

omit [Fintype α] in
theorem width_of_atom (C : Labeling α) (hi : Indecomp C.strip) : WidthExactlyTwo α :=
  C.exact_iff.mpr (Frame.indecomp_noncomplete hi)

end Labeling

variable {p q : ℕ}

/-- A copy of the labelled set carrying exactly the prescribed order. -/
structure Points (P : Frame p q) where
  name : Label p q

namespace Points

def equiv (P : Frame p q) : Label p q ≃ Points P :=
  ⟨fun x => ⟨x⟩,fun x => x.name,fun _ => rfl,fun _ => rfl⟩

instance (P : Frame p q) : Fintype (Points P) := Fintype.ofEquiv _ (equiv P)
instance (P : Frame p q) : PartialOrder (Points P) where
  le x y := P.rel x.name y.name
  le_refl x := P.reflexive x.name
  le_trans _ _ _ := P.transitive
  le_antisymm _ _ h h' := (equiv P).symm.injective (P.antisymmetric h h')

def labels (P : Frame p q) : Labeling (Points P) :=
  ⟨p,q,equiv P,fun _ _ => Iff.rfl,fun _ _ => Iff.rfl⟩

theorem frame_labels (P : Frame p q) : (labels P).frame = P := by
  apply Frame.ext_rel
  intro i j
  exact (labels P).lab_rel i j

theorem strip_labels (P : Frame p q) : (labels P).strip = P.corridor.word := by
  unfold Labeling.strip;rw [frame_labels];rfl

end Points

/-- Bundling permits existential quantification over all finite posets.
All upper and lower bounds are also stated for arbitrary partial orders. -/
structure Poset where
  carrier : Type
  order : PartialOrder carrier
  finite : Fintype carrier

attribute [instance] Poset.order Poset.finite

def realize (w : Word) (h : Valid w) : Poset :=
  ⟨Points (asCorridor w h).frame,inferInstance,inferInstance⟩

def canonical (w : Word) (h : Valid w) : Labeling (realize w h).carrier :=
  Points.labels (asCorridor w h).frame

theorem realized (w : Word) (h : Valid w) : (canonical w h).strip = w :=
  (Points.strip_labels _).trans (recovered_word w h)

theorem realized_delta (w : Word) (h : Valid w) :
    delta (realize w h).carrier = balance w := by rw [(canonical w h).balance_eq,realized]

theorem realized_card (w : Word) (h : Valid w) :
    Fintype.card (realize w h).carrier = w.length := by rw [← (canonical w h).length,realized]

theorem realized_atom (w : Word) (h : Indecomp w) :
    WidthExactlyTwo (realize w h.valid).carrier ∧ ¬Separated (realize w h.valid).carrier := by
  have hh : Indecomp (canonical w h.valid).strip := by rw [realized]; exact h
  exact ⟨(canonical w h.valid).width_of_atom hh,((canonical w h.valid).atomic.mp hh).2⟩

end
end WidthTwo.Orders
end

-- Uniform.lean
section

/-! The uniform distribution, the usual pairwise maximum, and the actual orientation counts without any labelling assumptions. -/
namespace WidthTwo.Orders
open Ch Paths Finset
open scoped Classical
noncomputable section
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 2300000

variable {α β : Type} [PartialOrder α] [PartialOrder β] [Fintype α] [Fintype β]

theorem extension_positive (h : AtMostTwo α) : 0<(extensions α).card := by
  obtain ⟨C⟩ := has_labeling h
  rw [C.actual_total];exact C.valid.total_pos

def beforeProb (x y : α) := (precedes x y:ℝ)/(extensions α).card

theorem before_sum {x y : α} (hne : x≠y) (h : AtMostTwo α) :
    beforeProb x y + beforeProb y x=1 := by
  have hp := extension_positive h
  unfold beforeProb
  rw [←add_div,←Nat.cast_add,orientation_counts x y hne,div_self (by exact_mod_cast hp.ne')]

theorem minority_prob {x y : α} (hne : x≠y) :
    chance x y = min (beforeProb x y) (beforeProb y x) := by
  rw [chance_pair _ _ hne]
  unfold beforeProb
  rcases le_total (precedes x y) (precedes y x) with h|h
  · rw [min_eq_left h,min_eq_left (div_le_div_of_nonneg_right (by exact_mod_cast h) (by positivity))]
  rw [min_eq_right h,min_eq_right (div_le_div_of_nonneg_right (by exact_mod_cast h) (by positivity))]

theorem actual_maximum (hw : WidthExactlyTwo α) :
    IsGreatest {z | ∃ x y : α, x≠y ∧ z=min (beforeProb x y) (beforeProb y x)} (delta α) := by
  let s := ((univ : Finset (α×α)).filter (fun p => p.1≠p.2)).image (fun p => chance p.1 p.2)
  have mem (z : ℝ) : z∈s ↔ ∃ x y : α, x≠y ∧ z=chance x y := by
    constructor
    · intro hz
      obtain ⟨⟨x,y⟩,hp,he⟩ := mem_image.mp hz
      exact ⟨x,y,(mem_filter.mp hp).2,he.symm⟩
    rintro ⟨x,y,hne,rfl⟩
    exact mem_image.mpr ⟨(x,y),mem_filter.mpr ⟨mem_univ _,hne⟩,rfl⟩
  obtain ⟨u,v,huv⟩ := hw.2
  have hn : s.Nonempty := ⟨_,(mem _).mpr ⟨u,v,huv.ne,rfl⟩⟩
  let r := s.max' hn
  obtain ⟨x,y,hxy,hr⟩ := (mem r).mp (s.max'_mem hn)
  have hp : 0≤r := by rw [hr];unfold chance minority;positivity
  have hrm : r∈spectrum α := Or.inr ⟨_,_,hr⟩
  have hub : r∈upperBounds (spectrum α) := by
    rintro z (rfl|⟨a,b,rfl⟩)
    · exact hp
    by_cases h : a=b
    · subst b;rw [chance_diag];exact hp
    exact s.le_max' _ ((mem _).mpr ⟨a,b,h,rfl⟩)
  have he : delta α=r := le_antisymm (csSup_le ⟨_,hrm⟩ hub) (le_csSup ⟨r,hub⟩ hrm)
  rw [he]
  refine ⟨⟨x,y,hxy,hr.trans (minority_prob hxy)⟩,?_⟩
  rintro z ⟨a,b,hne,rfl⟩
  rw [←minority_prob hne]
  exact hub (Or.inr ⟨a,b,rfl⟩)


end
end WidthTwo.Orders
end

-- Examples.lean
section



/-! Exact examples counted as actual total orders on the underlying points.
This is an independent consequence of the representation and dynamic program.
It does not invoke the general minimizer theorem or any pruning certificate. -/
namespace WidthTwo.Orders
open Ch
noncomputable section
set_option maxHeartbeats 200000000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false
variable {n N K : ℕ}

def minorityCounts (α : Type) [PartialOrder α] [Fintype α] : Set ℕ :=
  {k | ∃ x y : α, x≠y ∧ k=min (precedes x y) (precedes y x)}

theorem greatest_count {α : Type} [PartialOrder α] [Fintype α] (hw : WidthExactlyTwo α)
    (he : (extensions α).card=N) (hd : delta α=(K:ℝ)/N) :
    IsGreatest (minorityCounts α) K := by
  have hp : 0<N := he ▸ extension_positive hw.1
  have hs : StrictMono (fun k : ℕ => (k:ℝ)/N) := by
    intro a b h
    exact div_lt_div_of_pos_right (by exact_mod_cast h) (by exact_mod_cast hp)
  have hc (x y : α) (hne : x≠y) :
      min (beforeProb x y) (beforeProb y x) =
      (min (precedes x y) (precedes y x) : ℕ)/(N:ℝ) := by
    rw [← minority_prob hne,chance_pair x y hne,he]
  have h := actual_maximum hw
  rw [hd] at h
  constructor
  · obtain ⟨x,y,hne,hxy⟩ := h.1
    exact ⟨x,y,hne,hs.injective (hxy.trans (hc x y hne))⟩
  rintro z ⟨x,y,hne,rfl⟩
  apply hs.le_iff_le.mp
  exact h.2 (show (min (precedes x y) (precedes y x):ℕ)/(N:ℝ) ∈
    {z | ∃ a b : α, a≠b ∧ z=min (beforeProb a b) (beforeProb b a)} from ⟨x,y,hne,(hc _ _ hne).symm⟩)

def ExactExample (n N K : ℕ) := ∃ A : Poset,
  Fintype.card A.carrier = n ∧ WidthExactlyTwo A.carrier ∧ ¬Separated A.carrier ∧
  (extensions A.carrier).card = N ∧ IsGreatest (minorityCounts A.carrier) K ∧
  delta A.carrier = (K:ℝ)/N ∧ (1:ℝ)/3 < delta A.carrier ∧ delta A.carrier < decimal

def exampleTest (n N K : ℕ) (w : Word) :=
  (Entry.mk n K N [w]).realized &&
    decide (total w=N ∧ N<3*K ∧ K*1000000<348843*N)

theorem example_sound {w : Word} (h : exampleTest n N K w = true) : ExactExample n N K := by
  simp only [exampleTest,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨ht,he,hlo,hhi⟩ := h
  obtain ⟨hp,_,hwin⟩ := Entry.realized_spec ht
  obtain ⟨hl,hi,hv⟩ := hwin w (by simp)
  let A := realize w hi.valid
  let C := canonical w hi.valid
  have hN : (extensions A.carrier).card=N := C.actual_total.trans
    ((congrArg total (realized w hi.valid)).trans he)
  have hd : delta A.carrier=(K:ℝ)/N := (realized_delta _ _).trans hv
  obtain ⟨hw,ha⟩ := realized_atom w hi
  have hp' : 0 < (N:ℝ) := by exact_mod_cast (show 0<N from hp)
  refine ⟨A,(realized_card _ _).trans hl,hw,ha,hN,greatest_count hw hN hd,hd,?_,?_⟩
  · rw [hd,div_lt_div_iff₀ (by norm_num) hp',one_mul,mul_comm]
    exact_mod_cast hlo
  rw [hd,decimal,div_lt_div_iff₀ hp' (by norm_num)]
  exact_mod_cast hhi

theorem exact41 : ExactExample 41 1583915616 552536892 :=
  example_sound (w:=E41.winners.head!) (by decide +kernel)


theorem exact44 : ExactExample 44 8375886288 2921864256 :=
  example_sound (w:=E44.winners.head!) (by decide +kernel)


theorem exact47 : ExactExample 47 44291398464 15450717420 :=
  example_sound (w:=E47.winners.head!) (by decide +kernel)


theorem exact50 : ExactExample 50 234212882256 81703382580 :=
  example_sound (w:=E50.winners.head!) (by decide +kernel)


theorem exact53 : ExactExample 53 1238515431984 432046688004 :=
  example_sound (w:=E53.winners.head!) (by decide +kernel)


theorem exact56 : ExactExample 56 6549260505264 2284659712656 :=
  example_sound (w:=E56.winners.head!) (by decide +kernel)


def word74 : Word := [P,L,P,M,R,L,P,M,R,P,L,M,R,P,L,M,P,R,R,L,L,L,R,R,M,P,L,M,R,L,P,M,R,P,L,M,R,L,P,R,M,L,P,M,R,L,P,R,M,P,L,L,R,R,R,L,L,M,P,R,M,L,P,R,M,L,P,M,R,L,P,M,R,M]
theorem exact74 : ExactExample 74 62424285853860432 21776235987760704 :=
  example_sound (w:=word74) (by decide +kernel)


end
end WidthTwo.Orders
end

-- Isomorphism.lean
section


/-! Ordinary order isomorphism for an ordinal-indecomposable poset.
The two chain enumerations are forced up to simultaneous exchange. -/
namespace WidthTwo.Orders
open Ch Paths Finset
open scoped Classical
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1800000

variable {α β : Type} [PartialOrder α] [PartialOrder β]

theorem index_size [Fintype α] {p : ℕ} (X : Fin p → α) (I : α → Prop)
    (h : ∀ i j, X i ≤ X j ↔ i ≤ j)
    (hc : ∀ x, I x ↔ ∃ i, X i = x) :
    p = (univ.filter I).card := by
  have hh : (univ : Finset (Fin p)).card = (univ.filter I).card := by
    apply card_bij (fun i _ => X i)
    · intro i _
      exact mem_filter.mpr ⟨mem_univ _,(hc _).mpr ⟨i,rfl⟩⟩
    · intro i _ j _ he
      exact le_antisymm ((h _ _).mp he.le) ((h _ _).mp he.ge)
    intro x hx
    obtain ⟨i,rfl⟩ := (hc x).mp (mem_filter.mp hx).2
    exact ⟨i,mem_univ _,rfl⟩
  simpa using hh

theorem index_eq {p : ℕ} (X Y : Fin p → α)
    (h : ∀ i j, X i ≤ X j ↔ i ≤ j)
    (k : ∀ i j, Y i ≤ Y j ↔ i ≤ j)
    (hc : ∀ x, (∃ i, X i = x) ↔ ∃ j, Y j = x) :
    ∀ i, X i = Y i := by
  intro i
  induction i using WellFoundedLT.induction with
  | ind i ih =>
    obtain ⟨j,hj⟩ := (hc _).mp ⟨i,rfl⟩
    obtain ⟨l,hl⟩ := (hc _).mpr ⟨i,rfl⟩
    have hij : i ≤ j := by
      by_contra! hlt
      have he := (ih j hlt).trans hj
      exact (not_le_of_gt hlt) ((h _ _).mp he.ge)
    have hil : i ≤ l := by
      by_contra! hlt
      have he := (ih l hlt).symm.trans hl
      exact (not_le_of_gt hlt) ((k _ _).mp he.ge)
    exact le_antisymm (((h _ _).mpr hil).trans hl.le) (((k _ _).mpr hij).trans hj.le)

theorem reflect_encode (x y : ℕ → ℕ) (n : ℕ) :
    reflect (encode x y n) = encode y x n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have ht : (tile x y n).reflect = tile y x n := by
      unfold tile
      by_cases hx : x n < x (n+1) <;> by_cases hy : y n < y (n+1) <;>
        simp [hx,hy,Ch.reflect]
    rw [encode,encode,reflect_append,ih,reflect_cons,reflect_nil,ht]

namespace Labeling

theorem left_iff (C : Labeling α) (x : α) :
    C.side x = false ↔ ∃ i, C.e (.inl i) = x := by
  constructor
  · obtain ⟨i,rfl⟩ := C.e.surjective x
    cases i with
    | inl i => exact fun _ => ⟨i,rfl⟩
    | inr j => simp
  rintro ⟨i,rfl⟩;simp

theorem right_iff (C : Labeling α) (x : α) :
    C.side x = true ↔ ∃ j, C.e (.inr j) = x := by
  constructor
  · obtain ⟨j,rfl⟩ := C.e.surjective x
    cases j with
    | inl i => simp
    | inr j => exact fun _ => ⟨j,rfl⟩
  rintro ⟨j,rfl⟩;simp

theorem same [Fintype α] (C D : Labeling α) (hs : C.side = D.side) : C=D := by
  have hp : C.p = D.p := by
    have hc := index_size (fun i => C.e (.inl i)) (fun x => C.side x = false) C.X C.left_iff
    have hd := index_size (fun i => D.e (.inl i)) (fun x => D.side x = false) D.X D.left_iff
    rw [hs] at hc
    exact hc.trans hd.symm
  have hq : C.q = D.q := by
    have hc := index_size (fun i => C.e (.inr i)) (fun x => C.side x = true) C.Y C.right_iff
    have hd := index_size (fun i => D.e (.inr i)) (fun x => D.side x = true) D.Y D.right_iff
    rw [hs] at hc
    exact hc.trans hd.symm
  have hL (x : α) : (∃ i, C.e (.inl i) = x) ↔ ∃ j, D.e (.inl j) = x := by
    rw [← C.left_iff,← D.left_iff,hs]
  have hR (x : α) : (∃ i, C.e (.inr i) = x) ↔ ∃ j, D.e (.inr j) = x := by
    rw [← C.right_iff,← D.right_iff,hs]
  cases C with
  | mk p q c X Y =>
    cases D with
    | mk p' q' d U V =>
      change p = p' at hp
      change q = q' at hq
      subst p' q'
      have he : c = d := by
        apply Equiv.ext
        intro i
        cases i with
        | inl i => exact index_eq (fun j => c (.inl j)) (fun j => d (.inl j)) X U hL i
        | inr j => exact index_eq (fun k => c (.inr k)) (fun k => d (.inr k)) Y V hR j
      subst d
      rfl

def swap (C : Labeling α) : Labeling α :=
  ⟨C.q,C.p,(Equiv.sumComm _ _).trans C.e,C.Y,C.X⟩

theorem side_swap (C : Labeling α) : C.swap.side = fun x => !(C.side x) := by
  funext x
  obtain ⟨i,rfl⟩ := C.e.surjective x
  cases i with
  | inl i => rw [side_left];exact C.swap.side_right i
  | inr j => rw [side_right];exact C.swap.side_left j

theorem strip_swap (C : Labeling α) : C.swap.strip = reflect C.strip := by
  change encode C.frame.corridor.y C.frame.corridor.x (C.q + C.p) =
    reflect (encode C.frame.corridor.x C.frame.corridor.y (C.p + C.q))
  rw [Nat.add_comm C.q C.p,reflect_encode]

theorem only_two [Fintype α] (C D : Labeling α) (hi : ¬Separated α) :
    C=D ∨ C=D.swap := by
  rcases unique_coloring hi C.coloring D.coloring with h|h
  · exact Or.inl (same C D h)
  exact Or.inr (same C _ (h.trans D.side_swap.symm))

def relabel (C : Labeling α) (e : α ≃o β) : Labeling β where
  p := C.p
  q := C.q
  e := C.e.trans e.toEquiv
  X _ _ := e.le_iff_le.trans (C.X _ _)
  Y _ _ := e.le_iff_le.trans (C.Y _ _)

theorem frame_relabel (C : Labeling α) (e : α ≃o β) :
    (C.relabel e).frame = C.frame := by
  apply Frame.ext_rel
  intro i j
  exact ((C.relabel e).lab_rel _ _).trans (e.le_iff_le.trans (C.lab_rel _ _).symm)

theorem strip_relabel (C : Labeling α) (e : α ≃o β) : (C.relabel e).strip = C.strip := by
  unfold strip;rw [frame_relabel];rfl

theorem sides (C : Labeling α) : bot C.strip = C.p ∧ rightSum C.strip = C.q := by
  have hh := C.frame.corridor.colors (t:=C.p+C.q) le_rfl
  exact ⟨hh.1.trans C.frame.corridor.finalX,hh.2.1.trans C.frame.corridor.finalY⟩

theorem iso_of_eq (C : Labeling α) (D : Labeling β) (he : C.strip = D.strip) :
    Nonempty (α ≃o β) := by
  have hp : C.p = D.p := by rw [← C.sides.1,← D.sides.1,he]
  have hq : C.q = D.q := by rw [← C.sides.2,← D.sides.2,he]
  cases C with
  | mk p q c X Y =>
    cases D with
    | mk p' q' d U V =>
      change p = p' at hp
      change q = q' at hq
      subst p' q'
      let A : Labeling α := ⟨p,q,c,X,Y⟩
      let B : Labeling β := ⟨p,q,d,U,V⟩
      have hframe : A.frame=B.frame := Frame.uniqueness he
      refine ⟨⟨c.symm.trans d,?_⟩⟩
      intro x y
      change B.e (c.symm x) ≤ B.e (c.symm y) ↔ x ≤ y
      rw [← B.lab_rel,← hframe,A.lab_rel]
      exact iff_of_eq (by simp [A])

/-- This tests ordinary order isomorphism, without identifying duals. -/
theorem iso_iff [Fintype β] (C : Labeling α) (D : Labeling β) (hi : ¬Separated β) :
    Nonempty (α ≃o β) ↔ C.strip = D.strip ∨ C.strip = reflect D.strip := by
  constructor
  · rintro ⟨e⟩
    rw [← C.strip_relabel e]
    rcases only_two (C.relabel e) D hi with h|h
    · exact Or.inl (congrArg strip h)
    exact Or.inr ((congrArg strip h).trans D.strip_swap)
  rintro (h|h)
  · exact C.iso_of_eq D h
  exact C.iso_of_eq D.swap (h.trans D.strip_swap.symm)

end Labeling
end WidthTwo.Orders
end

-- Duality.lean
section

namespace WidthTwo.Orders
open Ch Paths
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 2300000
variable {α : Type} [PartialOrder α]

theorem dual_bot (w : Word) :
    bot (dual false w) + rightSum w = w.length ∧
    rightSum (dual false w) + bot w = w.length := by
  induction w with
  | nil => exact ⟨rfl,rfl⟩
  | cons c w ih =>
    rw [dual_cons,bot_append,rightSum_append,bot_singleton,rightSum_one,
      rightSum_cons,bot_cons,List.length_cons]
    cases c <;> simp only [Ch.star,Ch.left,Ch.right,Bool.false_eq_true,ite_false] <;> omega

def reversedIndex (p : ℕ) : Fin p ≃ Fin p where
  toFun i := ⟨p-1-i.val,by omega⟩
  invFun i := ⟨p-1-i.val,by omega⟩
  left_inv i := by apply Fin.ext;dsimp;omega
  right_inv i := by apply Fin.ext;dsimp;omega

namespace Labeling

def rev (C : Labeling α) : Labeling αᵒᵈ where
  p := C.p
  q := C.q
  e := (Equiv.sumCongr (reversedIndex C.p) (reversedIndex C.q)).trans C.e
  X i j := by
    change C.e (.inl (reversedIndex C.p j)) ≤ C.e (.inl (reversedIndex C.p i)) ↔ i ≤ j
    rw [C.X]
    change C.p-1-j.val ≤ C.p-1-i.val ↔ _
    omega
  Y i j := by
    change C.e (.inr (reversedIndex C.q j)) ≤ C.e (.inr (reversedIndex C.q i)) ↔ i ≤ j
    rw [C.Y]
    change C.q-1-j.val ≤ C.q-1-i.val ↔ _
    omega

theorem xcuts (C : Labeling α) (i : Fin C.p) (j : Fin C.q) :
    C.frame.xy i j ↔ i.val < bot (C.strip.take (i.val+j.val+1)) := by
  rw [crosses C.frame.left]
  exact iff_of_eq (congrArg (fun t => i.val < t)
    (C.frame.corridor.limits (t:=i.val+j.val+1) (by omega)).1.symm)

theorem ycuts (C : Labeling α) (j : Fin C.q) (i : Fin C.p) :
    C.frame.yx j i ↔ j.val < rightSum (C.strip.take (j.val+i.val+1)) := by
  rw [crosses C.frame.right]
  exact iff_of_eq (congrArg (fun t => j.val < t)
    (C.frame.corridor.limits (t:=j.val+i.val+1) (by omega)).2.1.symm)

theorem of_cuts (C : Labeling α) (w : Word) (hw : Valid w)
    (hx : bot w = C.p) (hy : rightSum w = C.q)
    (h₁ : ∀ i j, C.frame.xy i j ↔ i.val < bot (w.take (i.val+j.val+1)))
    (h₂ : ∀ j i, C.frame.yx j i ↔ j.val < rightSum (w.take (j.val+i.val+1))) :
    C.strip=w := by
  cases C with
  | mk p q e X Y =>
    change bot w=p at hx
    change rightSum w=q at hy
    subst p q
    let D : Labeling α := ⟨_,_,e,X,Y⟩
    have he : D.frame = (asCorridor w hw).frame := by
      apply Frame.ext
      · exact funext fun i => funext fun j => propext (h₁ i j)
      exact funext fun j => funext fun i => propext (h₂ j i)
    change D.strip=w
    unfold strip
    rw [he,recovered_word]

theorem strip_rev (C : Labeling α) (hi : Indecomp C.strip) :
    C.rev.strip = dual false C.strip := by
  have hn : C.strip.length=C.p+C.q := C.frame.corridor.length_word
  obtain ⟨hp,hq⟩ := C.sides
  have he := dual_bot C.strip
  apply of_cuts C.rev _ (hi.dualWord false).valid (by change _ = C.p;omega)
    (by change _ = C.q;omega)
  · intro i j
    change C.frame.yx (reversedIndex C.q j) (reversedIndex C.p i) ↔ _
    rw [C.ycuts]
    let t := i.val+j.val+1
    let a := C.strip.take (C.strip.length-t)
    let b := C.strip.drop (C.strip.length-t)
    have hs : C.strip=a++b := (List.take_append_drop _ _).symm
    have hi' : i.val<C.p := i.isLt
    have hj' : j.val<C.q := j.isLt
    have ht : b.length=t := by simp only [b,t,List.length_drop];omega
    have hr : (dual false C.strip).take (i.val+j.val+1) = dual false b := by
      rw [hs,dual_append,←show b.length=i.val+j.val+1 from ht,
        ←length_dual false b,List.take_left]
    rw [hr]
    have ht' : (reversedIndex C.q j).val + (reversedIndex C.p i).val + 1 = C.strip.length-t := by
      change C.q-1-j.val+(C.p-1-i.val)+1=_
      dsimp [t];omega
    rw [ht']
    change C.q-1-j.val < rightSum a ↔ _
    rw [hs,rightSum_append] at hq
    have h := (dual_bot b).1
    dsimp [t] at ht
    omega
  intro j i
  change C.frame.xy (reversedIndex C.p i) (reversedIndex C.q j) ↔ _
  rw [C.xcuts]
  let t := j.val+i.val+1
  let a := C.strip.take (C.strip.length-t)
  let b := C.strip.drop (C.strip.length-t)
  have hs : C.strip=a++b := (List.take_append_drop _ _).symm
  have hi' : i.val<C.p := i.isLt
  have hj' : j.val<C.q := j.isLt
  have ht : b.length=t := by simp only [b,t,List.length_drop];omega
  have hr : (dual false C.strip).take (j.val+i.val+1) = dual false b := by
    rw [hs,dual_append,←show b.length=j.val+i.val+1 from ht,
      ←length_dual false b,List.take_left]
  rw [hr]
  have ht' : (reversedIndex C.p i).val + (reversedIndex C.q j).val + 1 = C.strip.length-t := by
    change C.p-1-i.val+(C.q-1-j.val)+1=_
    dsimp [t];omega
  rw [ht']
  change C.p-1-i.val < bot a ↔ _
  rw [hs,bot_append] at hp
  have h := (dual_bot b).2
  dsimp [t] at ht
  omega

end Labeling
end WidthTwo.Orders
end

-- Band3.lean
section

namespace WidthTwo
open Ch
set_option maxHeartbeats 200000000
set_option maxRecDepth 100000
def d3r0 : Sheet := [[[],[],[],[],[(2,0)],[],[],[]]]
def d3r1 : Sheet := [[[],[],[],[],[(1,0),(4,2)],[],[(1,0),(4,2)],[]],[[],[],[],[],[(2,0)],[],[(2,0)],[]],[[],[],[],[],[(1,400),(4,2598)],[],[],[]],[[],[],[],[],[(2,0)],[],[],[]]]
def d3r2 : Sheet := [[[(1,1796),(6,2202)],[(0,2182),(3,6385),(6,4430)],[(1,1796),(6,2202)],[(0,2182),(3,6385),(6,4430)],[(1,1202),(6,2796)],[(1,1182),(3,2425),(6,8390)],[(1,0),(6,1)],[(0,98),(3,532),(6,867)]],[[],[],[],[],[],[],[],[]],[[],[(0,1786),(3,4588),(6,3623)],[],[(3,0)],[(1,1400),(6,3598)],[(0,1786),(3,5197),(6,9014)],[],[(3,0)]],[[],[],[],[],[],[],[],[]],[[(1,796),(6,4202)],[],[(1,796),(6,4202)],[],[(2,0)],[],[(2,0)],[]],[[(1,796),(6,4202)],[],[(1,796),(6,4202)],[],[(2,0)],[],[],[]],[[(1,598),(4,600)],[],[(1,598),(4,600)],[],[(4,0)],[(4,0)],[(4,0)],[(4,0)]],[[(1,598),(4,600)],[],[(1,598),(4,600)],[],[(4,0)],[(4,0)],[(4,0)],[(4,0)]],[[],[],[],[(3,0)],[],[(0,98),(3,249),(6,650)],[],[(3,0)]],[[],[],[],[],[],[],[],[]],[[],[(0,598),(5,3400)],[],[(5,0)],[],[(0,598),(5,3400)],[],[]],[[],[],[],[],[],[],[],[]],[[(1,598),(4,650)],[],[(1,598),(4,650)],[],[(4,0)],[(4,0)],[(4,0)],[(4,0)]],[[],[],[],[],[(4,0)],[(4,0)],[],[]]]
def d3r3 : Sheet := [[[(1,740),(4,1136),(7,121)],[],[(1,740),(4,1136),(7,121)],[],[(1,598),(8,1400)],[],[(1,598),(8,1400)],[]],[[],[],[],[],[],[],[],[]],[[(1,740),(4,1136),(7,121)],[],[(1,740),(4,1136),(7,121)],[],[(1,598),(8,1400)],[],[(1,598),(8,1400)],[]],[[],[],[],[],[],[],[],[]],[[(1,1296),(8,3202)],[],[(1,1296),(8,3202)],[],[(1,86),(8,912)],[],[(1,1),(4,4)],[]],[[],[],[],[],[(2,0)],[],[(2,0)],[]],[[(1,1296),(8,3202)],[],[(1,1296),(8,3202)],[],[(1,1),(4,4)],[],[(1,1),(4,4)],[]],[[],[],[],[],[(2,0)],[],[(2,0)],[]],[[],[(0,895),(3,1296),(8,306)],[],[(3,0)],[],[(0,298),(3,399),(8,300)],[],[(3,0)]],[[],[],[],[],[(1,598),(8,1650)],[],[(1,598),(8,1650)],[]],[[],[],[],[(0,900),(7,1848)],[],[],[],[(0,900),(7,1848)]],[[],[],[],[],[],[],[],[]],[[],[(0,2400),(7,5598)],[],[(0,400),(7,1598)],[],[(0,2400),(7,5598)],[],[(0,400),(7,1598)]],[[(1,398),(8,1200)],[],[(1,398),(8,1200)],[],[(1,3400),(4,9598)],[],[(1,3400),(4,9598)],[]],[[],[],[],[],[(2,0)],[],[(2,0)],[]],[[],[],[],[],[(1,150),(8,2098)],[],[],[]],[[],[],[],[],[(2,0)],[],[],[]],[[],[],[],[],[(2,0)],[],[(2,0)],[]],[[],[],[],[],[(2,0)],[],[(2,0)],[]],[[],[],[],[],[(2,0)],[],[(2,0)],[]],[[],[],[],[],[(2,0)],[],[],[]],[[(1,618),(5,9949),(6,11430)],[],[(1,618),(5,9949),(6,11430)],[],[(1,150),(6,848)],[],[(1,598),(6,1400)],[]],[[(1,618),(5,9949),(6,11430)],[],[(1,618),(5,9949),(6,11430)],[],[(1,598),(6,1400)],[],[(1,598),(6,1400)],[]],[[(1,618),(5,9949),(6,11430)],[],[(1,618),(5,9949),(6,11430)],[],[(1,598),(6,1400)],[],[(1,598),(6,1400)],[]],[[(1,618),(5,9949),(6,11430)],[],[(1,618),(5,9949),(6,11430)],[],[(1,598),(6,1400)],[],[(1,598),(6,1400)],[]],[[],[(0,4192),(5,4806)],[(5,0)],[(5,0)],[(2,588),(5,1197),(8,2212)],[(0,4192),(5,4806)],[(5,0)],[(5,0)]],[[],[],[],[],[],[],[],[]],[[],[],[(2,400),(7,848)],[(0,466),(7,1032)],[],[],[(2,400),(7,848)],[(0,466),(7,1032)]],[[],[],[],[(3,0)],[],[],[],[(3,0)]],[[(2,400),(7,848)],[(0,1),(7,4)],[(2,400),(7,848)],[(0,150),(7,723)],[(2,400),(7,848)],[(0,1),(7,4)],[(2,400),(7,848)],[(0,400),(7,1848)]],[[],[],[],[],[(1,1400),(4,4098)],[],[(1,1400),(4,4098)],[]],[[],[],[],[],[(2,0)],[],[(2,0)],[]],[[],[],[],[(3,0)],[],[],[],[]],[[],[],[],[],[(2,0)],[],[],[]],[[],[],[],[(3,0)],[],[],[],[(3,0)]],[[],[],[],[(3,0)],[],[],[],[]],[[],[],[],[],[(1,2400),(4,7598)],[],[(1,2400),(4,7598)],[]],[[],[],[],[],[(2,0)],[],[(2,0)],[]],[[],[],[],[],[],[],[],[]],[[],[],[],[],[(2,0)],[],[],[]],[[(1,598),(4,2900)],[],[(1,598),(4,2900)],[],[(4,0)],[],[],[]],[[(1,103),(5,2088),(6,2556)],[],[(1,103),(5,2088),(6,2556)],[],[(1,1202),(6,3796)],[],[(1,598),(6,1650)],[]],[[(1,103),(5,2088),(6,2556)],[],[(1,103),(5,2088),(6,2556)],[],[(1,598),(6,1650)],[],[(1,598),(6,1650)],[]],[[],[(0,1791),(3,3192),(6,1514)],[],[(3,0)],[],[(1,400),(6,2098)],[],[(3,0)]],[[],[],[],[],[(1,400),(6,2098)],[],[(1,598),(6,2900)],[]],[[],[],[],[],[(1,400),(6,4598)],[],[],[]]]
def layers3r0 : List Sheet := []
def layers3r1 : List Sheet := [d3r0]
def layers3r2 : List Sheet := [d3r0,d3r1]
def layers3r3 : List Sheet := [d3r0,d3r1,d3r2]
def layers3r4 : List Sheet := [d3r0,d3r1,d3r2,d3r3]
end WidthTwo
end

-- CheckOrder3.lean
section

namespace WidthTwo
open Ch
set_option maxHeartbeats 200000000
set_option maxRecDepth 100000
theorem e3OK : smallOK 4010000 10000000 E3 layers3r0 layers3r1 = true := by decide +kernel
theorem e3Class : Classified 3 (Entry.value E3) (Entry.winners E3) := smallOK_sound e3OK

end WidthTwo
end

-- CheckOrder4.lean
section

namespace WidthTwo
open Ch
set_option maxHeartbeats 200000000
set_option maxRecDepth 100000
theorem e4OK : smallOK 4010000 10000000 E4 layers3r1 layers3r1 = true := by decide +kernel
theorem e4Class : Classified 4 (Entry.value E4) (Entry.winners E4) := smallOK_sound e4OK

end WidthTwo
end

-- CheckOrder5.lean
section

namespace WidthTwo
open Ch
set_option maxHeartbeats 200000000
set_option maxRecDepth 100000
theorem e5OK : smallOK 4010000 10000000 E5 layers3r1 layers3r2 = true := by decide +kernel
theorem e5Class : Classified 5 (Entry.value E5) (Entry.winners E5) := smallOK_sound e5OK

end WidthTwo
end

-- CheckOrder6.lean
section

namespace WidthTwo
open Ch
set_option maxHeartbeats 200000000
set_option maxRecDepth 100000
theorem e6OK : smallOK 4010000 10000000 E6 layers3r2 layers3r2 = true := by decide +kernel
theorem e6Class : Classified 6 (Entry.value E6) (Entry.winners E6) := smallOK_sound e6OK

end WidthTwo
end

-- CheckOrder7.lean
section

namespace WidthTwo
open Ch
set_option maxHeartbeats 200000000
set_option maxRecDepth 100000
theorem e7OK : smallOK 4010000 10000000 E7 layers3r2 layers3r3 = true := by decide +kernel
theorem e7Class : Classified 7 (Entry.value E7) (Entry.winners E7) := smallOK_sound e7OK

end WidthTwo
end

-- CheckOrder8.lean
section

namespace WidthTwo
open Ch
set_option maxHeartbeats 200000000
set_option maxRecDepth 100000
theorem e8OK : smallOK 4010000 10000000 E8 layers3r3 layers3r3 = true := by decide +kernel
theorem e8Class : Classified 8 (Entry.value E8) (Entry.winners E8) := smallOK_sound e8OK

end WidthTwo
end

-- CheckOrder9.lean
section

namespace WidthTwo
open Ch
set_option maxHeartbeats 200000000
set_option maxRecDepth 100000
theorem e9OK : smallOK 4010000 10000000 E9 layers3r3 layers3r4 = true := by decide +kernel
theorem e9Class : Classified 9 (Entry.value E9) (Entry.winners E9) := smallOK_sound e9OK

end WidthTwo
end

-- Band10.lean
section

namespace WidthTwo
open Ch
set_option maxHeartbeats 200000000
set_option maxRecDepth 100000
def d10r0 : Sheet := [[[],[],[],[],[(2,0)],[],[],[]]]
def d10r1 : Sheet := [[[(1,648),(4,850)],[],[(1,648),(4,850)],[],[(1,116),(4,382)],[],[(1,0),(4,2)],[]],[[],[],[],[],[],[],[],[]]]
def d10r2 : Sheet := [[[(1,158),(5,2277),(6,3562)],[],[(1,158),(5,2277),(6,3562)],[],[(1,648),(6,2350)],[],[(1,648),(6,2350)],[]],[[(1,158),(5,2277),(6,3562)],[],[(1,158),(5,2277),(6,3562)],[],[(1,648),(6,2350)],[],[(1,648),(6,2350)],[]],[[(1,946),(6,4052)],[],[(1,946),(6,4052)],[],[(2,0)],[],[(2,0)],[]],[[(1,946),(6,4052)],[],[(1,946),(6,4052)],[],[(2,0)],[],[],[]],[[],[],[],[],[],[],[],[]],[[],[(0,648),(5,3350)],[],[(5,0)],[],[(0,648),(5,3350)],[],[]],[[(1,148),(6,1850)],[],[(1,148),(6,1850)],[],[(2,0)],[],[],[]]]
def d10r3 : Sheet := [[[],[],[],[],[],[(0,138),(3,2787),(8,11572)],[],[(0,138),(3,2787),(8,11572)]],[[],[],[],[(3,0)],[],[],[],[(3,0)]],[[],[(3,350),(8,1648)],[],[(3,350),(8,1648)],[],[(3,350),(8,1648)],[],[(3,350),(8,1648)]],[[],[],[],[(3,0)],[],[],[],[]]]
def d10r4 : Sheet := [[[],[(0,2204),(5,3297),(6,496)],[],[(0,7986),(5,10106),(9,3905)],[],[(0,2960),(5,9549),(6,6488)],[],[(0,160),(5,238)]],[[],[(0,5880),(5,7470),(9,2647)],[],[(0,452),(5,2146)],[],[(0,6542),(5,9456)],[],[(0,2850),(5,7648)]],[[],[(0,754),(5,966),(9,277)],[],[(0,1562),(5,9436)],[],[(0,5840),(5,8158)],[],[(0,4),(5,13)]],[[],[(0,5840),(5,8158)],[],[(0,4),(5,13)],[],[(0,5840),(5,8158)],[],[(0,4),(5,13)]],[[],[(0,648),(5,975)],[],[(0,4350),(5,13648)],[],[(0,648),(5,975)],[],[(0,4350),(5,13648)]],[[],[],[],[],[(2,0)],[],[],[]]]
def d10r5 : Sheet := [[[],[(4,160),(7,238)],[],[(4,160),(7,238)],[],[(4,160),(7,238)],[],[(4,160),(7,238)]],[[],[(4,160),(7,238)],[],[(4,160),(7,238)],[],[(4,160),(7,238)],[],[(4,160),(7,238)]],[[],[(4,160),(7,238)],[],[(4,160),(7,238)],[],[(4,160),(7,238)],[],[(4,160),(7,238)]],[[],[(4,160),(7,238)],[],[(4,160),(7,238)],[],[(4,160),(7,238)],[],[(4,160),(7,238)]],[[],[(4,6542),(7,9456)],[],[(4,6542),(7,9456)],[],[(4,6542),(7,9456)],[],[(4,6542),(7,9456)]],[[],[(0,2042),(7,10456)],[],[(3,0)],[],[(0,2042),(7,10456)],[],[(3,0)]],[[],[(4,6542),(7,9456)],[],[(4,6542),(7,9456)],[],[(4,6542),(7,9456)],[],[(4,6542),(7,9456)]],[[],[(0,2042),(7,10456)],[],[(3,0)],[],[(0,2042),(7,10456)],[],[(3,0)]],[[],[(0,6954),(4,32817),(7,72226)],[],[(0,2476),(7,9338),(11,183)],[],[(0,6954),(4,32817),(7,72226)],[],[(0,5840),(7,22158)]],[[],[(0,1562),(7,9436)],[],[(3,0)],[],[(0,2042),(7,9456)],[],[(3,0)]],[[],[(0,6954),(4,32817),(7,72226)],[],[(0,5840),(7,22158)],[],[(0,6954),(4,32817),(7,72226)],[],[(0,5840),(7,22158)]],[[],[(0,2042),(7,9456)],[],[(3,0)],[],[(0,2042),(7,9456)],[],[(3,0)]],[[],[(0,6954),(4,32817),(7,72226)],[],[(0,5840),(7,22158)],[],[(0,6954),(4,32817),(7,72226)],[],[(0,5840),(7,22158)]],[[],[(0,2042),(7,9456)],[],[(3,0)],[],[(0,2042),(7,9456)],[],[(3,0)]],[[],[(0,6954),(4,32817),(7,72226)],[],[(0,5840),(7,22158)],[],[(0,6954),(4,32817),(7,72226)],[],[(0,5840),(7,22158)]],[[],[(0,2042),(7,9456)],[],[(3,0)],[],[(0,2042),(7,9456)],[],[]],[[],[],[],[(0,648),(7,2725)],[],[],[],[(0,648),(7,2725)]],[[],[(0,3436),(7,18562)],[],[(3,0)],[],[(0,3436),(7,18562)],[],[(3,0)]],[[],[],[],[(0,648),(7,2725)],[],[],[],[(0,648),(7,2725)]],[[],[(0,3436),(7,18562)],[],[(3,0)],[],[(0,3436),(7,18562)],[],[]],[[],[],[],[],[],[],[],[]],[[],[],[],[(3,0)],[],[],[],[]]]
def d10r6 : Sheet := [[[(2,40586),(5,26038),(9,32373)],[(0,16268),(5,23244),(6,5485)],[(2,4350),(9,9148)],[(0,116),(9,282)],[(2,40586),(5,26038),(9,32373)],[(0,1679),(5,4842),(6,3476)],[(2,4350),(9,9148)],[(0,382),(5,516)]],[[(2,40586),(5,26038),(9,32373)],[(0,1679),(5,4842),(6,3476)],[(2,4350),(9,9148)],[(0,382),(5,516)],[(2,40586),(5,26038),(9,32373)],[(0,1679),(5,4842),(6,3476)],[(2,4350),(9,9148)],[(0,382),(5,516)]],[[(2,376),(5,284),(9,337)],[(0,18121),(5,46954),(6,26922)],[(2,3052),(9,8446)],[(0,1273),(5,1850)],[(2,376),(5,284),(9,337)],[(0,18121),(5,46954),(6,26922)],[(2,3052),(9,8446)],[(0,1273),(5,1850)]],[[],[],[(1,18796),(2,164645),(9,523556)],[],[(2,0)],[],[(2,0)],[]],[[(1,152),(5,1573),(14,51272)],[],[(1,152),(5,1573),(14,51272)],[],[(1,48),(14,3550)],[],[(1,48),(14,3550)],[]],[[(1,152),(5,1573),(14,51272)],[],[(1,152),(5,1573),(14,51272)],[],[(1,48),(14,3550)],[],[(1,48),(14,3550)],[]],[[(1,330),(14,29668)],[],[(1,330),(14,29668)],[],[(2,0)],[],[(2,0)],[]],[[(1,330),(14,29668)],[],[(1,330),(14,29668)],[],[(2,0)],[],[],[]],[[],[(0,5840),(5,10158)],[],[(0,2150),(5,7048)],[],[(0,5840),(5,10158)],[],[(0,2150),(5,7048)]],[[],[],[],[],[(2,0)],[],[],[]]]
def layers10r0 : List Sheet := []
def layers10r1 : List Sheet := [d10r0]
def layers10r2 : List Sheet := [d10r0,d10r1]
def layers10r3 : List Sheet := [d10r0,d10r1,d10r2]
def layers10r4 : List Sheet := [d10r0,d10r1,d10r2,d10r3]
def layers10r5 : List Sheet := [d10r0,d10r1,d10r2,d10r3,d10r4]
def layers10r6 : List Sheet := [d10r0,d10r1,d10r2,d10r3,d10r4,d10r5]
def layers10r7 : List Sheet := [d10r0,d10r1,d10r2,d10r3,d10r4,d10r5,d10r6]
end WidthTwo
end

-- CheckOrder10.lean
section

namespace WidthTwo
open Ch
set_option maxHeartbeats 200000000
set_option maxRecDepth 100000
theorem e10OK : smallOK 3510000 10000000 E10 layers10r4 layers10r4 = true := by decide +kernel
theorem e10Class : Classified 10 (Entry.value E10) (Entry.winners E10) := smallOK_sound e10OK

end WidthTwo
end

-- CheckOrder11.lean
section

namespace WidthTwo
open Ch
set_option maxHeartbeats 200000000
set_option maxRecDepth 100000
theorem e11OK : smallOK 3510000 10000000 E11 layers10r4 layers10r5 = true := by decide +kernel
theorem e11Class : Classified 11 (Entry.value E11) (Entry.winners E11) := smallOK_sound e11OK

end WidthTwo
end

-- CheckOrder12.lean
section

namespace WidthTwo
open Ch
set_option maxHeartbeats 200000000
set_option maxRecDepth 100000
theorem e12OK : smallOK 3510000 10000000 E12 layers10r5 layers10r5 = true := by decide +kernel
theorem e12Class : Classified 12 (Entry.value E12) (Entry.winners E12) := smallOK_sound e12OK

end WidthTwo
end

-- CheckOrder13.lean
section

namespace WidthTwo
open Ch
set_option maxHeartbeats 200000000
set_option maxRecDepth 100000
theorem e13OK : smallOK 3510000 10000000 E13 layers10r5 layers10r6 = true := by decide +kernel
theorem e13Class : Classified 13 (Entry.value E13) (Entry.winners E13) := smallOK_sound e13OK

end WidthTwo
end

-- CheckOrder14.lean
section

namespace WidthTwo
open Ch
set_option maxHeartbeats 200000000
set_option maxRecDepth 100000
theorem e14OK : smallOK 3510000 10000000 E14 layers10r6 layers10r6 = true := by decide +kernel
theorem e14Class : Classified 14 (Entry.value E14) (Entry.winners E14) := smallOK_sound e14OK

end WidthTwo
end

-- CheckOrder15.lean
section

namespace WidthTwo
open Ch
set_option maxHeartbeats 200000000
set_option maxRecDepth 100000
theorem e15OK : smallOK 3510000 10000000 E15 layers10r6 layers10r7 = true := by decide +kernel
theorem e15Class : Classified 15 (Entry.value E15) (Entry.winners E15) := smallOK_sound e15OK

end WidthTwo
end

-- CheckOrder16.lean
section

namespace WidthTwo
open Ch
set_option maxHeartbeats 200000000
set_option maxRecDepth 100000
theorem e16OK : smallOK 3510000 10000000 E16 layers10r7 layers10r7 = true := by decide +kernel
theorem e16Class : Classified 16 (Entry.value E16) (Entry.winners E16) := smallOK_sound e16OK

end WidthTwo
end

-- Band17.lean
section

namespace WidthTwo
open Ch
set_option maxHeartbeats 200000000
set_option maxRecDepth 100000
def d17r0 : Sheet := [[[],[],[],[],[(2,0)],[],[],[]]]
def d17r1 : Sheet := [[[(1,2710),(4,3538)],[],[(1,2710),(4,3538)],[],[(1,4366),(4,14382)],[],[(1,0),(4,2)],[]],[[],[],[],[],[],[],[],[]]]
def d17r2 : Sheet := [[[(1,600),(5,9641),(6,14756)],[],[(1,600),(5,9641),(6,14756)],[],[(1,2710),(6,9788)],[],[(1,2710),(6,9788)],[]],[[(1,600),(5,9641),(6,14756)],[],[(1,600),(5,9641),(6,14756)],[],[(1,2710),(6,9788)],[],[(1,2710),(6,9788)],[]],[[(1,11898),(6,50600)],[],[(1,11898),(6,50600)],[],[(2,0)],[],[(2,0)],[]],[[(1,11898),(6,50600)],[],[(1,11898),(6,50600)],[],[(2,0)],[],[],[]],[[],[],[],[],[],[],[],[]],[[],[(0,8132),(5,41866)],[],[(5,0)],[],[(0,8132),(5,41866)],[],[]],[[(1,1882),(6,23116)],[],[(1,1882),(6,23116)],[],[(2,0)],[],[],[]]]
def d17r3 : Sheet := [[[],[],[],[],[],[(0,1962),(3,35095),(8,144190)],[],[(0,1962),(3,35095),(8,144190)]],[[],[],[],[(3,0)],[],[],[],[(3,0)]],[[],[(3,4366),(8,20632)],[],[(3,4366),(8,20632)],[],[(3,4366),(8,20632)],[],[(3,4366),(8,20632)]],[[],[],[],[(3,0)],[],[],[],[]]]
def d17r4 : Sheet := [[[],[(0,28484),(5,41265),(6,5248)],[],[(0,99078),(5,123118),(9,52801)],[(2,8973),(5,30808),(10,91466)],[(0,34736),(5,118349),(6,84412)],[(2,8973),(5,30808),(10,91466)],[(0,18132),(5,26866)]],[[],[(0,72876),(5,90906),(9,36215)],[],[(0,5600),(5,26898)],[(2,8973),(5,30808),(10,91466)],[(0,81930),(5,118068)],[(2,8973),(5,30808),(10,91466)],[(0,35616),(5,95632)]],[[],[(0,9334),(5,11738),(9,3925)],[],[(0,19270),(5,118228)],[],[(0,73196),(5,101802)],[],[(0,4),(5,13)]],[[],[(0,73196),(5,101802)],[],[(0,4),(5,13)],[],[(0,73196),(5,101802)],[],[(0,4),(5,13)]],[[],[(0,16265),(5,24358)],[],[(0,54366),(5,170632)],[],[(0,16265),(5,24358)],[],[(0,54366),(5,170632)]],[[],[],[],[],[(2,0)],[],[],[]]]
def d17r5 : Sheet := [[[],[(4,18132),(7,26866)],[],[(4,18132),(7,26866)],[],[(4,18132),(7,26866)],[],[(4,18132),(7,26866)]],[[],[(4,18132),(7,26866)],[],[(4,18132),(7,26866)],[],[(4,18132),(7,26866)],[],[(4,18132),(7,26866)]],[[],[(4,81930),(7,118068)],[],[(4,81930),(7,118068)],[],[(4,81930),(7,118068)],[],[(4,81930),(7,118068)]],[[],[(0,25680),(7,130568)],[],[(3,0)],[],[(0,25680),(7,130568)],[],[(3,0)]],[[],[(0,82734),(4,420105),(7,897158)],[],[(0,30408),(7,112862),(11,6727)],[],[(0,82734),(4,420105),(7,897158)],[],[(0,73196),(7,276802)]],[[],[(0,19270),(7,118228)],[],[(3,0)],[],[(0,25680),(7,118068)],[],[(3,0)]],[[],[(0,82734),(4,420105),(7,897158)],[],[(0,73196),(7,276802)],[],[(0,82734),(4,420105),(7,897158)],[],[(0,73196),(7,276802)]],[[],[(0,25680),(7,118068)],[],[(3,0)],[],[(0,25680),(7,118068)],[],[(3,0)]],[[],[(0,82734),(4,420105),(7,897158)],[],[(0,73196),(7,276802)],[],[(0,82734),(4,420105),(7,897158)],[],[(0,73196),(7,276802)]],[[],[(0,25680),(7,118068)],[],[(3,0)],[],[(0,25680),(7,118068)],[],[(3,0)]],[[],[(0,82734),(4,420105),(7,897158)],[],[(0,73196),(7,276802)],[],[(0,82734),(4,420105),(7,897158)],[],[(0,73196),(7,276802)]],[[],[(0,25680),(7,118068)],[],[(3,0)],[],[(0,25680),(7,118068)],[],[]],[[],[],[],[(0,5421),(7,22702)],[],[],[],[(0,5421),(7,22702)]],[[],[(0,43228),(7,231770)],[],[(3,0)],[],[(0,43228),(7,231770)],[],[(3,0)]],[[],[],[],[(0,5421),(7,22702)],[],[],[],[(0,5421),(7,22702)]],[[],[(0,43228),(7,231770)],[],[(3,0)],[],[(0,43228),(7,231770)],[],[]],[[],[(3,620),(12,11878)],[],[(3,620),(12,11878)],[],[(3,620),(12,11878)],[],[(3,620),(12,11878)]],[[],[],[],[(3,0)],[],[],[],[]]]
def d17r6 : Sheet := [[[(2,514778),(5,348262),(9,374457)],[(0,211172),(5,290664),(6,60661)],[(2,54366),(9,114382)],[(0,4366),(9,10632)],[(2,514778),(5,348262),(9,374457)],[(0,221159),(5,661340),(6,492498)],[(2,54366),(9,114382)],[(0,14382),(5,19366)]],[[(2,514778),(5,348262),(9,374457)],[(0,221159),(5,661340),(6,492498)],[(2,54366),(9,114382)],[(0,14382),(5,19366)],[(2,514778),(5,348262),(9,374457)],[(0,221159),(5,661340),(6,492498)],[(2,54366),(9,114382)],[(0,14382),(5,19366)]],[[(2,417182),(5,329514),(9,340801)],[(0,217873),(5,582734),(6,349390)],[(2,38100),(9,105648)],[(0,31890),(5,46233)],[(2,417182),(5,329514),(9,340801)],[(0,217873),(5,582734),(6,349390)],[(2,38100),(9,105648)],[(0,31890),(5,46233)]],[[],[],[(1,248348),(2,2067381),(9,6521768)],[],[(2,0)],[],[(2,0)],[]],[[],[(0,73196),(5,126802)],[],[(0,26866),(5,88132)],[],[(0,73196),(5,126802)],[],[(0,26866),(5,88132)]],[[(1,680),(14,174318)],[],[(1,680),(14,174318)],[],[(2,0)],[],[],[]]]
def d17r7 : Sheet := [[[(1,1105736),(4,1628434),(8,90827)],[],[(1,349718),(4,525280)],[(3,146783),(4,861492),(11,2335472)],[(1,464760),(4,358329),(8,2214408)],[],[(1,313100),(4,899398)],[(4,26962),(11,79286)]],[[],[],[],[],[],[],[],[]],[[],[],[],[(3,0)],[],[],[],[(3,0)]],[[],[],[],[],[],[],[],[]],[[],[],[],[(3,0)],[],[],[],[]]]
def d17r8 : Sheet := [[[(1,1115585),(5,6043448),(6,21454140),(13,31036823)],[],[(1,1878551),(5,48647606),(6,186313915),(13,420397424)],[],[(1,232472),(6,1309239),(13,1408286)],[],[(1,1185398),(6,11854039),(13,27810560)],[]],[[(1,23180),(6,121818)],[],[(1,23180),(6,121818)],[],[(2,0)],[],[(2,0)],[]],[[],[(0,1538708),(5,2144309),(6,341980)],[],[(0,3553590),(5,3111694),(9,3709713)],[],[(0,2446836),(5,7860373),(6,5780288)],[],[(0,143196),(5,201802)]],[[],[(0,797322),(5,686848),(9,865827)],[],[(0,49078),(9,338420)],[],[(0,654846),(5,895152)],[],[(0,55616),(5,145632)]],[[],[(0,2446836),(5,7860373),(6,5780288)],[],[(0,143196),(5,201802)],[],[(0,2446836),(5,7860373),(6,5780288)],[],[(0,143196),(5,201802)]],[[],[(0,654846),(5,895152)],[],[(0,55616),(5,145632)],[],[(0,654846),(5,895152)],[],[(0,55616),(5,145632)]],[[],[(0,1230346),(5,1009398),(9,1485253)],[],[(0,86098),(9,901400)],[],[(0,593708),(5,781290)],[],[(0,123757),(5,335616)]],[[],[(0,593708),(5,781290)],[],[(0,123757),(5,335616)],[],[(0,593708),(5,781290)],[],[(0,123757),(5,335616)]],[[],[],[],[],[],[],[],[]],[[],[],[],[],[],[],[],[]],[[],[],[],[],[(2,0)],[],[(2,0)],[]],[[],[],[],[],[(2,0)],[],[],[]],[[],[(0,130127),(5,185496)],[],[(0,161578),(5,500920)],[],[(0,130127),(5,185496)],[],[(0,84366),(5,260632)]],[[],[],[],[],[],[],[],[]]]
def d17r9 : Sheet := [[[],[(3,206043),(4,916500),(7,952454)],[],[(0,9328),(4,387245),(7,578424)],[],[(3,206043),(4,916500),(7,952454)],[],[(4,143196),(7,201802)]],[[],[(0,9328),(4,387245),(7,578424)],[],[(0,9328),(4,387245),(7,578424)],[],[(4,143196),(7,201802)],[],[(4,143196),(7,201802)]],[[],[(3,206043),(4,916500),(7,952454)],[],[(4,143196),(7,201802)],[],[(3,206043),(4,916500),(7,952454)],[],[(4,143196),(7,201802)]],[[],[(4,143196),(7,201802)],[],[(4,143196),(7,201802)],[],[(4,143196),(7,201802)],[],[(4,143196),(7,201802)]],[[],[(0,2938866),(4,27360775),(7,48150356)],[],[(0,654846),(7,2395152)],[],[(0,2938866),(4,27360775),(7,48150356)],[],[(0,654846),(7,2395152)]],[[],[(0,2018982),(7,7518647),(11,3849868)],[],[(3,0)],[],[(0,43212),(7,198036)],[],[(3,0)]],[[],[(0,2938866),(4,27360775),(7,48150356)],[],[(0,654846),(7,2395152)],[],[(0,2938866),(4,27360775),(7,48150356)],[],[(0,654846),(7,2395152)]],[[],[(0,43212),(7,198036)],[],[(3,0)],[],[(0,43212),(7,198036)],[],[(3,0)]],[[],[(3,206043),(4,916500),(7,952454)],[],[(4,143196),(7,201802)],[],[(3,206043),(4,916500),(7,952454)],[],[(4,143196),(7,201802)]],[[],[(4,143196),(7,201802)],[],[(4,143196),(7,201802)],[],[(4,143196),(7,201802)],[],[(4,143196),(7,201802)]],[[],[(3,206043),(4,916500),(7,952454)],[],[(4,143196),(7,201802)],[],[(3,206043),(4,916500),(7,952454)],[],[(4,143196),(7,201802)]],[[],[(4,143196),(7,201802)],[],[(4,143196),(7,201802)],[],[(4,143196),(7,201802)],[],[(4,143196),(7,201802)]],[[],[(0,2938866),(4,27360775),(7,48150356)],[],[(0,654846),(7,2395152)],[],[(0,2938866),(4,27360775),(7,48150356)],[],[(0,654846),(7,2395152)]],[[],[(0,43212),(7,198036)],[],[(3,0)],[],[(0,43212),(7,198036)],[],[(3,0)]],[[],[(0,2938866),(4,27360775),(7,48150356)],[],[(0,654846),(7,2395152)],[],[(0,2938866),(4,27360775),(7,48150356)],[],[(0,654846),(7,2395152)]],[[],[(0,43212),(7,198036)],[],[(3,0)],[],[(0,43212),(7,198036)],[],[]],[[],[(0,814254),(4,14634053),(11,53951690)],[],[(0,67588),(11,601160)],[],[(0,814254),(4,14634053),(11,53951690)],[],[(0,197902),(7,702096)]],[[],[(0,86098),(11,901400)],[],[(3,0)],[],[(0,43212),(7,180536)],[],[(3,0)]],[[],[(0,814254),(4,14634053),(11,53951690)],[],[(0,197902),(7,702096)],[],[(0,814254),(4,14634053),(11,53951690)],[],[(0,197902),(7,702096)]],[[],[(0,43212),(7,180536)],[],[(3,0)],[],[(0,43212),(7,180536)],[],[(3,0)]],[[],[(0,814254),(4,14634053),(11,53951690)],[],[(0,197902),(7,702096)],[],[(0,814254),(4,14634053),(11,53951690)],[],[(0,197902),(7,702096)]],[[],[(0,43212),(7,180536)],[],[(3,0)],[],[(0,43212),(7,180536)],[],[(3,0)]],[[],[(0,814254),(4,14634053),(11,53951690)],[],[(0,197902),(7,702096)],[],[(0,814254),(4,14634053),(11,53951690)],[],[(0,197902),(7,702096)]],[[],[(0,43212),(7,180536)],[],[(3,0)],[],[(0,43212),(7,180536)],[],[]],[[],[(3,263506),(4,7739206),(7,11222285)],[],[(4,160696),(7,242427)],[],[(3,263506),(4,7739206),(7,11222285)],[],[(4,160696),(7,242427)]],[[],[(4,160696),(7,242427)],[],[(4,160696),(7,242427)],[],[(4,160696),(7,242427)],[],[(4,160696),(7,242427)]],[[],[(3,263506),(4,7739206),(7,11222285)],[],[(4,160696),(7,242427)],[],[(3,263506),(4,7739206),(7,11222285)],[],[(4,160696),(7,242427)]],[[],[(4,160696),(7,242427)],[],[(4,160696),(7,242427)],[],[(4,160696),(7,242427)],[],[(4,160696),(7,242427)]],[[],[(4,11632),(7,17116)],[],[(4,11632),(7,17116)],[],[(4,11632),(7,17116)],[],[(4,11632),(7,17116)]],[[],[(0,358932),(7,1941066)],[],[(3,0)],[],[(0,358932),(7,1941066)],[],[(3,0)]],[[],[(4,11632),(7,17116)],[],[(4,11632),(7,17116)],[],[(4,11632),(7,17116)],[],[(4,11632),(7,17116)]],[[],[(0,358932),(7,1941066)],[],[(3,0)],[],[(0,358932),(7,1941066)],[],[]],[[(1,5890517),(4,7964182),(8,1495298)],[],[(1,235856),(4,342267)],[],[(1,1366),(8,9132)],[],[(1,103745),(4,293128)],[]],[[(1,235856),(4,342267)],[],[(1,235856),(4,342267)],[],[(1,103745),(4,293128)],[],[(1,103745),(4,293128)],[]],[[(1,46086),(4,72662)],[],[(1,46086),(4,72662)],[],[(1,119350),(4,380648)],[],[(1,119350),(4,380648)],[]],[[],[],[],[(3,0)],[],[],[],[]],[[],[(0,385666),(4,4813190),(11,25619891)],[],[(0,43375),(7,172248)],[],[(0,385666),(4,4813190),(11,25619891)],[],[(0,43375),(7,172248)]],[[],[(0,358932),(7,1766066)],[],[(3,0)],[],[(0,358932),(7,1766066)],[],[(3,0)]],[[],[(0,385666),(4,4813190),(11,25619891)],[],[(0,43375),(7,172248)],[],[(0,385666),(4,4813190),(11,25619891)],[],[(0,43375),(7,172248)]],[[],[(0,358932),(7,1766066)],[],[(3,0)],[],[(0,358932),(7,1766066)],[],[]],[[],[],[],[],[],[],[],[]],[[],[(0,36176),(11,1626322)],[],[(3,0)],[],[(0,36176),(11,1626322)],[],[]],[[(1,300920),(4,1486578)],[],[(1,300920),(4,1486578)],[],[(4,0)],[],[],[]]]
def layers17r0 : List Sheet := []
def layers17r1 : List Sheet := [d17r0]
def layers17r2 : List Sheet := [d17r0,d17r1]
def layers17r3 : List Sheet := [d17r0,d17r1,d17r2]
def layers17r4 : List Sheet := [d17r0,d17r1,d17r2,d17r3]
def layers17r5 : List Sheet := [d17r0,d17r1,d17r2,d17r3,d17r4]
def layers17r6 : List Sheet := [d17r0,d17r1,d17r2,d17r3,d17r4,d17r5]
def layers17r7 : List Sheet := [d17r0,d17r1,d17r2,d17r3,d17r4,d17r5,d17r6]
def layers17r8 : List Sheet := [d17r0,d17r1,d17r2,d17r3,d17r4,d17r5,d17r6,d17r7]
def layers17r9 : List Sheet := [d17r0,d17r1,d17r2,d17r3,d17r4,d17r5,d17r6,d17r7,d17r8]
def layers17r10 : List Sheet := [d17r0,d17r1,d17r2,d17r3,d17r4,d17r5,d17r6,d17r7,d17r8,d17r9]
end WidthTwo
end

-- CheckOrder17.lean
section

namespace WidthTwo
open Ch
set_option maxHeartbeats 200000000
set_option maxRecDepth 100000
theorem e17OK : smallOK 3493600 10000000 E17 layers17r7 layers17r8 = true := by decide +kernel
theorem e17Class : Classified 17 (Entry.value E17) (Entry.winners E17) := smallOK_sound e17OK

end WidthTwo
end

-- CheckOrder18.lean
section

namespace WidthTwo
open Ch
set_option maxHeartbeats 200000000
set_option maxRecDepth 100000
theorem e18OK : smallOK 3493600 10000000 E18 layers17r8 layers17r8 = true := by decide +kernel
theorem e18Class : Classified 18 (Entry.value E18) (Entry.winners E18) := smallOK_sound e18OK

end WidthTwo
end

-- CheckOrder19.lean
section

namespace WidthTwo
open Ch
set_option maxHeartbeats 200000000
set_option maxRecDepth 100000
theorem e19OK : smallOK 3493600 10000000 E19 layers17r8 layers17r9 = true := by decide +kernel
theorem e19Class : Classified 19 (Entry.value E19) (Entry.winners E19) := smallOK_sound e19OK

end WidthTwo
end

-- CheckOrder20.lean
section

namespace WidthTwo
open Ch
set_option maxHeartbeats 200000000
set_option maxRecDepth 100000
theorem e20OK : smallOK 3493600 10000000 E20 layers17r9 layers17r9 = true := by decide +kernel
theorem e20Class : Classified 20 (Entry.value E20) (Entry.winners E20) := smallOK_sound e20OK

end WidthTwo
end

-- CheckOrder21.lean
section

namespace WidthTwo
open Ch
set_option maxHeartbeats 200000000
set_option maxRecDepth 100000
theorem e21OK : smallOK 3493600 10000000 E21 layers17r9 layers17r10 = true := by decide +kernel
theorem e21Class : Classified 21 (Entry.value E21) (Entry.winners E21) := smallOK_sound e21OK

end WidthTwo
end

-- CheckOrder22.lean
section

namespace WidthTwo
open Ch
set_option maxHeartbeats 200000000
set_option maxRecDepth 100000
theorem e22OK : smallOK 3493600 10000000 E22 layers17r10 layers17r10 = true := by decide +kernel
theorem e22Class : Classified 22 (Entry.value E22) (Entry.winners E22) := smallOK_sound e22OK

end WidthTwo
end

-- Band23.lean
section

namespace WidthTwo
open Ch
set_option maxHeartbeats 200000000
set_option maxRecDepth 100000
def d23r0 : Sheet := [[[],[],[],[],[(2,0)],[],[],[]]]
def d23r1 : Sheet := [[[(1,217028),(4,282970)],[],[(1,217028),(4,282970)],[],[(1,348912),(4,1151086)],[],[(1,0),(4,2)],[]],[[],[],[],[],[],[],[],[]]]
def d23r2 : Sheet := [[[(1,46738),(5,774637),(6,1178622)],[],[(1,46738),(5,774637),(6,1178622)],[],[(1,217028),(6,782970)],[],[(1,217028),(6,782970)],[]],[[(1,46738),(5,774637),(6,1178622)],[],[(1,46738),(5,774637),(6,1178622)],[],[(1,217028),(6,782970)],[],[(1,217028),(6,782970)],[]],[[(1,953260),(6,4046738)],[],[(1,953260),(6,4046738)],[],[(2,0)],[],[(2,0)],[]],[[(1,953260),(6,4046738)],[],[(1,953260),(6,4046738)],[],[(2,0)],[],[],[]],[[],[],[],[],[],[],[],[]],[[],[(0,651086),(5,3348912)],[],[(5,0)],[],[(0,651086),(5,3348912)],[],[]],[[(1,151086),(6,1848912)],[],[(1,151086),(6,1848912)],[],[(2,0)],[],[],[]]]
def d23r3 : Sheet := [[[],[],[],[],[],[(0,161956),(3,2813043),(8,11524998)],[],[(0,161956),(3,2813043),(8,11524998)]],[[],[],[],[(3,0)],[],[],[],[(3,0)]],[[],[(3,348912),(8,1651086)],[],[(3,348912),(8,1651086)],[],[(3,348912),(8,1651086)],[],[(3,348912),(8,1651086)]],[[],[],[],[(3,0)],[],[],[],[]]]
def d23r4 : Sheet := [[[],[(0,2298914),(5,3302173),(6,398910)],[],[(0,719070),(5,889030),(9,391897)],[(2,730435),(5,2475000),(10,7294562)],[(0,2729342),(5,9445649),(6,6825006)],[(2,730435),(5,2475000),(10,7294562)],[(0,1451086),(5,2148912)]],[[],[(0,5816302),(5,7218472),(9,2965223)],[],[(0,446738),(5,2153260)],[(2,730435),(5,2475000),(10,7294562)],[(0,6557608),(5,9442390)],[(2,730435),(5,2475000),(10,7294562)],[(0,2848912),(5,7651086)]],[[],[(0,744564),(5,931520),(9,323913)],[],[(0,1535868),(5,9464130)],[],[(0,5859782),(5,8140216)],[],[(0,4),(5,13)]],[[],[(0,5859782),(5,8140216)],[],[(0,4),(5,13)],[],[(0,5859782),(5,8140216)],[],[(0,4),(5,13)]],[[],[(0,651086),(5,973912)],[],[(0,4348912),(5,13651086)],[],[(0,651086),(5,973912)],[],[(0,4348912),(5,13651086)]],[[],[],[],[],[(2,0)],[],[],[]]]
def d23r5 : Sheet := [[[],[(3,9487),(4,808794),(7,1181716)],[],[(4,1451086),(7,2148912)],[],[(3,9487),(4,808794),(7,1181716)],[],[(4,1451086),(7,2148912)]],[[],[(4,1451086),(7,2148912)],[],[(4,1451086),(7,2148912)],[],[(4,1451086),(7,2148912)],[],[(4,1451086),(7,2148912)]],[[],[(4,6557608),(7,9442390)],[],[(4,6557608),(7,9442390)],[],[(4,6557608),(7,9442390)],[],[(4,6557608),(7,9442390)]],[[],[(0,2057608),(7,10442390)],[],[(3,0)],[],[(0,2057608),(7,10442390)],[],[(3,0)]],[[],[(0,6527164),(4,33823933),(7,71648900)],[],[(0,2420650),(7,8944556),(11,634791)],[],[(0,6527164),(4,33823933),(7,71648900)],[],[(0,5859782),(7,22140216)]],[[],[(0,1535868),(7,9464130)],[],[(3,0)],[],[(0,2057608),(7,9442390)],[],[(3,0)]],[[],[(0,6527164),(4,33823933),(7,71648900)],[],[(0,5859782),(7,22140216)],[],[(0,6527164),(4,33823933),(7,71648900)],[],[(0,5859782),(7,22140216)]],[[],[(0,2057608),(7,9442390)],[],[(3,0)],[],[(0,2057608),(7,9442390)],[],[(3,0)]],[[],[(0,6527164),(4,33823933),(7,71648900)],[],[(0,5859782),(7,22140216)],[],[(0,6527164),(4,33823933),(7,71648900)],[],[(0,5859782),(7,22140216)]],[[],[(0,2057608),(7,9442390)],[],[(3,0)],[],[(0,2057608),(7,9442390)],[],[(3,0)]],[[],[(0,6527164),(4,33823933),(7,71648900)],[],[(0,5859782),(7,22140216)],[],[(0,6527164),(4,33823933),(7,71648900)],[],[(0,5859782),(7,22140216)]],[[],[(0,2057608),(7,9442390)],[],[(3,0)],[],[(0,2057608),(7,9442390)],[],[]],[[],[],[],[(0,72342),(7,302656)],[],[],[],[(0,72342),(7,302656)]],[[],[(0,314920),(7,1685078)],[],[(3,0)],[],[(0,314920),(7,1685078)],[],[(3,0)]],[[],[],[],[(0,72342),(7,302656)],[],[],[],[(0,72342),(7,302656)]],[[],[(0,314920),(7,1685078)],[],[(3,0)],[],[(0,314920),(7,1685078)],[],[]],[[],[(3,98912),(12,1901086)],[],[(3,98912),(12,1901086)],[],[(3,98912),(12,1901086)],[],[(3,98912),(12,1901086)]],[[],[],[],[(3,0)],[],[],[],[]]]
def d23r6 : Sheet := [[[(2,41344580),(5,28357656),(9,29297761)],[(0,17064146),(5,23255434),(6,4680417)],[(2,4348912),(9,9151086)],[(0,348912),(9,851086)],[(2,41344580),(5,28357656),(9,29297761)],[(0,17478239),(5,52807598),(6,39714160)],[(2,4348912),(9,9151086)],[(0,1151086),(5,1548912)]],[[(2,41344580),(5,28357656),(9,29297761)],[(0,17478239),(5,52807598),(6,39714160)],[(2,4348912),(9,9151086)],[(0,1151086),(5,1548912)],[(2,41344580),(5,28357656),(9,29297761)],[(0,17478239),(5,52807598),(6,39714160)],[(2,4348912),(9,9151086)],[(0,1151086),(5,1548912)]],[[(2,33531536),(5,26788084),(9,26680377)],[(0,17241285),(5,46527164),(6,28231548)],[(2,3046738),(9,8453260)],[(0,1276086),(5,1848912)],[(2,33531536),(5,26788084),(9,26680377)],[(0,17241285),(5,46527164),(6,28231548)],[(2,3046738),(9,8453260)],[(0,1276086),(5,1848912)]],[[],[],[(1,2879972),(2,23656213),(9,74463812)],[],[(2,0)],[],[(2,0)],[]],[[],[],[],[],[],[],[],[]],[[(1,57608),(14,13942390)],[],[(1,57608),(14,13942390)],[],[(2,0)],[],[],[]]]
def d23r7 : Sheet := [[[(1,88185842),(4,129244464),(8,8569691)],[],[(1,27996740),(4,42003258)],[(3,12121775),(4,69107626),(11,186270596)],[(1,12346492),(4,9283789),(8,59369716)],[],[(1,25046738),(4,71953260)],[(4,2161956),(11,6338042)]],[[],[],[],[],[],[(0,331544),(3,7969595),(16,663198858)],[],[(0,331544),(3,7969595),(16,663198858)]],[[],[],[],[(3,0)],[],[],[],[(3,0)]],[[],[(3,140216),(16,12859782)],[],[(3,140216),(16,12859782)],[],[(3,140216),(16,12859782)],[],[(3,140216),(16,12859782)]],[[],[],[],[(3,0)],[],[],[],[]]]
def d23r8 : Sheet := [[[(1,90606653),(5,503748710),(6,1738179298),(13,2439465335)],[],[(1,127015127),(5,4049277272),(6,14961905523),(13,33440802074)],[],[(1,19259846),(6,106652359),(13,110087792)],[],[(1,96844760),(6,952739559),(13,2218415678)],[]],[[(1,1857608),(6,9742390)],[],[(1,1857608),(6,9742390)],[],[(2,0)],[],[(2,0)],[]],[[],[(0,5402036),(5,7459829),(6,1138132)],[],[(0,283405348),(5,244874604),(9,301720045)],[(2,395663),(5,1379360),(18,83324974)],[(0,192881242),(5,627523785),(6,466594970)],[(2,395663),(5,1379360),(18,83324974)],[(0,11459782),(5,16140216)]],[[],[(0,63531496),(5,53898810),(9,70569691)],[],[(0,3909780),(9,27090218)],[(2,395663),(5,1379360),(18,83324974)],[(0,52414132),(5,71585866)],[(2,395663),(5,1379360),(18,83324974)],[(0,27632),(5,72366)]],[[],[(0,97783632),(5,78518260),(9,121698105)],[],[(0,6844560),(9,72155438)],[],[(0,47529350),(5,62470648)],[],[(0,202062),(5,547936)]],[[],[(0,47529350),(5,62470648)],[],[(0,202062),(5,547936)],[],[(0,47529350),(5,62470648)],[],[(0,202062),(5,547936)]],[[],[(0,651086),(5,927037)],[],[(0,12909780),(5,40090218)],[],[(0,651086),(5,927037)],[],[(0,293430),(5,906568)]],[[],[],[],[],[(2,0)],[],[],[]]]
def d23r9 : Sheet := [[[],[(3,193275075),(4,809992728),(7,822732194)],[],[(0,728208),(4,16077365),(7,25194424)],[],[(3,193275075),(4,809992728),(7,822732194)],[],[(4,11459782),(7,16140216)]],[[],[(0,728208),(4,16077365),(7,25194424)],[],[(0,728208),(4,16077365),(7,25194424)],[],[(4,11459782),(7,16140216)],[],[(4,11459782),(7,16140216)]],[[],[(0,227956912),(4,2204271063),(7,3843772022)],[],[(0,52414132),(7,191585866)],[],[(0,227956912),(4,2204271063),(7,3843772022)],[],[(0,52414132),(7,191585866)]],[[],[(0,160379236),(7,588285671),(11,322335090)],[],[(3,0)],[],[(0,3461956),(7,15838042)],[],[(3,0)]],[[],[(0,61222444),(4,1181916305),(11,4308861248)],[],[(0,5377170),(11,48122828)],[],[(0,61222444),(4,1181916305),(11,4308861248)],[],[(0,5281038),(7,18718960)]],[[],[(0,6844560),(11,72155438)],[],[(3,0)],[],[(0,3461956),(7,14438042)],[],[(3,0)]],[[],[(0,61222444),(4,1181916305),(11,4308861248)],[],[(0,5281038),(7,18718960)],[],[(0,61222444),(4,1181916305),(11,4308861248)],[],[(0,5281038),(7,18718960)]],[[],[(0,3461956),(7,14438042)],[],[(3,0)],[],[(0,3461956),(7,14438042)],[],[(3,0)]],[[],[(0,61222444),(4,1181916305),(11,4308861248)],[],[(0,5281038),(7,18718960)],[],[(0,61222444),(4,1181916305),(11,4308861248)],[],[(0,5281038),(7,18718960)]],[[],[(0,3461956),(7,14438042)],[],[(3,0)],[],[(0,3461956),(7,14438042)],[],[(3,0)]],[[],[(0,61222444),(4,1181916305),(11,4308861248)],[],[(0,5281038),(7,18718960)],[],[(0,61222444),(4,1181916305),(11,4308861248)],[],[(0,5281038),(7,18718960)]],[[],[(0,3461956),(7,14438042)],[],[(3,0)],[],[(0,3461956),(7,14438042)],[],[]],[[],[(0,29109612),(4,390297248),(11,2046093137)],[],[(0,72342),(7,287031)],[],[(0,29109612),(4,390297248),(11,2046093137)],[],[(0,72342),(7,287031)]],[[],[(0,28759786),(7,141240212)],[],[(3,0)],[],[(0,28759786),(7,141240212)],[],[(3,0)]],[[],[(0,29109612),(4,390297248),(11,2046093137)],[],[(0,72342),(7,287031)],[],[(0,29109612),(4,390297248),(11,2046093137)],[],[(0,72342),(7,287031)]],[[],[(0,28759786),(7,141240212)],[],[(3,0)],[],[(0,28759786),(7,141240212)],[],[]],[[],[],[],[],[],[],[],[]],[[],[(0,2925002),(11,130074996)],[],[(3,0)],[],[(0,2925002),(11,130074996)],[],[]]]
def d23r10 : Sheet := [[[],[],[],[],[],[],[],[]],[[],[],[],[],[],[],[],[]],[[],[],[],[],[(2,0)],[],[(2,0)],[]],[[],[],[],[],[(2,0)],[],[],[]]]
def d23r11 : Sheet := [[[(1,1407082734),(4,1995300047),(7,254617216)],[],[(1,1790439390),(4,6109384514),(7,4458176093)],[],[(1,981411980),(4,1139577920),(8,631010097)],[],[(1,17230072),(4,25169926)],[]],[[(1,1790439390),(4,6109384514),(7,4458176093)],[],[(1,1790439390),(4,6109384514),(7,4458176093)],[],[(1,17230072),(4,25169926)],[],[(1,17230072),(4,25169926)],[]],[[(1,2133711043),(4,2489584408),(8,1309704546)],[],[(1,39062682),(4,55437316)],[],[(1,3584678144),(4,1230512933),(8,17497808920)],[],[(1,3161412),(4,8432336)],[]],[[(1,39062682),(4,55437316)],[],[(1,39062682),(4,55437316)],[],[(1,3161412),(4,8432336)],[],[(1,3161412),(4,8432336)],[]],[[],[],[],[],[],[],[],[]],[[],[],[],[(3,0)],[],[],[],[(3,0)]],[[],[],[],[],[],[],[],[]],[[],[],[],[(3,0)],[],[],[],[]],[[(1,264637228),(4,312087010),(8,145275759)],[],[(1,70100366),(4,95899632)],[],[(1,6013040),(8,41736958)],[],[(1,35651086),(4,98948912)],[]],[[(1,70100366),(4,95899632)],[],[(1,70100366),(4,95899632)],[],[(1,35651086),(4,98948912)],[],[(1,35651086),(4,98948912)],[]],[[(1,93105440),(4,137394558)],[],[(1,93105440),(4,137394558)],[],[(1,4817662),(4,15057336)],[],[(1,4817662),(4,15057336)],[]],[[],[],[],[(3,0)],[],[],[],[]]]
def d23r12 : Sheet := [[[(2,139471262),(5,1418814214),(6,1838714521)],[],[(2,139471262),(5,1418814214),(6,1838714521)],[],[(5,17230072),(6,25169926)],[],[(5,17230072),(6,25169926)],[]],[[(2,139471262),(5,1418814214),(6,1838714521)],[],[(2,139471262),(5,1418814214),(6,1838714521)],[],[(5,17230072),(6,25169926)],[],[(5,17230072),(6,25169926)],[]],[[(5,17230072),(6,25169926)],[],[(5,17230072),(6,25169926)],[],[(5,17230072),(6,25169926)],[],[(5,17230072),(6,25169926)],[]],[[(5,17230072),(6,25169926)],[],[(5,17230072),(6,25169926)],[],[(5,17230072),(6,25169926)],[],[(5,17230072),(6,25169926)],[]],[[(2,139471262),(5,1418814214),(6,1838714521)],[],[(2,139471262),(5,1418814214),(6,1838714521)],[],[(5,17230072),(6,25169926)],[],[(5,17230072),(6,25169926)],[]],[[(2,139471262),(5,1418814214),(6,1838714521)],[],[(2,139471262),(5,1418814214),(6,1838714521)],[],[(5,17230072),(6,25169926)],[],[(5,17230072),(6,25169926)],[]],[[(5,17230072),(6,25169926)],[],[(5,17230072),(6,25169926)],[],[(5,17230072),(6,25169926)],[],[(5,17230072),(6,25169926)],[]],[[(5,17230072),(6,25169926)],[],[(5,17230072),(6,25169926)],[],[(5,17230072),(6,25169926)],[],[(5,17230072),(6,25169926)],[]],[[(5,39062682),(6,55437316)],[],[(5,39062682),(6,55437316)],[],[(5,39062682),(6,55437316)],[],[(5,39062682),(6,55437316)],[]],[[(5,39062682),(6,55437316)],[],[(5,39062682),(6,55437316)],[],[(5,39062682),(6,55437316)],[],[(5,39062682),(6,55437316)],[]],[[(1,1264756),(6,6235242)],[],[(1,1264756),(6,6235242)],[],[(2,0)],[],[(2,0)],[]],[[(1,1264756),(6,6235242)],[],[(1,1264756),(6,6235242)],[],[(2,0)],[],[(2,0)],[]],[[(5,39062682),(6,55437316)],[],[(5,39062682),(6,55437316)],[],[(5,39062682),(6,55437316)],[],[(5,39062682),(6,55437316)],[]],[[(5,39062682),(6,55437316)],[],[(5,39062682),(6,55437316)],[],[(5,39062682),(6,55437316)],[],[(5,39062682),(6,55437316)],[]],[[(1,1264756),(6,6235242)],[],[(1,1264756),(6,6235242)],[],[(2,0)],[],[(2,0)],[]],[[(1,1264756),(6,6235242)],[],[(1,1264756),(6,6235242)],[],[(2,0)],[],[],[]],[[],[],[],[],[],[],[],[]],[[],[],[],[],[],[],[],[]],[[],[],[],[],[],[],[],[]],[[],[],[],[],[],[],[],[]],[[],[(0,2674397590),(5,3230854822),(9,1317747585)],[],[(0,75968442),(9,597031556)],[],[(0,362655458),(5,512344540)],[],[(0,62948912),(5,175651086)]],[[],[(0,362655458),(5,512344540)],[],[(0,62948912),(5,175651086)],[],[(0,362655458),(5,512344540)],[],[(0,62948912),(5,175651086)]],[[],[],[],[],[],[],[],[]],[[],[],[],[],[],[],[],[]],[[(1,125151106),(6,722848892)],[],[(1,125151106),(6,722848892)],[],[(2,0)],[],[(2,0)],[]],[[(1,125151106),(6,722848892)],[],[(1,125151106),(6,722848892)],[],[(2,0)],[],[],[]],[[],[(0,39716306),(5,61033692)],[],[(0,134909780),(5,427090218)],[],[(0,39716306),(5,61033692)],[],[(0,134909780),(5,427090218)]],[[],[],[],[],[(2,0)],[],[],[]],[[(1,7719391049),(5,44852403330),(6,90016205618)],[],[(1,7719391049),(5,44852403330),(6,90016205618)],[],[(1,2307333323),(6,7986469112),(10,1684197562)],[],[(1,212210),(6,787788)],[]],[[(1,7719391049),(5,44852403330),(6,90016205618)],[],[(1,7719391049),(5,44852403330),(6,90016205618)],[],[(1,212210),(6,787788)],[],[(1,212210),(6,787788)],[]],[[(1,769555082),(6,2661067997),(10,2403876918)],[],[(1,74620662),(6,333379336)],[],[(2,0)],[],[(2,0)],[]],[[(1,74620662),(6,333379336)],[],[(1,74620662),(6,333379336)],[],[(2,0)],[],[(2,0)],[]],[[(1,7719391049),(5,44852403330),(6,90016205618)],[],[(1,7719391049),(5,44852403330),(6,90016205618)],[],[(1,212210),(6,787788)],[],[(1,212210),(6,787788)],[]],[[(1,7719391049),(5,44852403330),(6,90016205618)],[],[(1,7719391049),(5,44852403330),(6,90016205618)],[],[(1,212210),(6,787788)],[],[(1,212210),(6,787788)],[]],[[(1,74620662),(6,333379336)],[],[(1,74620662),(6,333379336)],[],[(2,0)],[],[(2,0)],[]],[[(1,74620662),(6,333379336)],[],[(1,74620662),(6,333379336)],[],[(2,0)],[],[],[]],[[(1,1082442),(5,18952469),(26,28636965086)],[],[(1,1082442),(5,18952469),(26,28636965086)],[],[(1,10345048),(6,42654950)],[],[(1,10345048),(6,42654950)],[]],[[(1,1082442),(5,18952469),(26,28636965086)],[],[(1,1082442),(5,18952469),(26,28636965086)],[],[(1,10345048),(6,42654950)],[],[(1,10345048),(6,42654950)],[]],[[(1,125151106),(6,653848892)],[],[(1,125151106),(6,653848892)],[],[(2,0)],[],[(2,0)],[]],[[(1,125151106),(6,653848892)],[],[(1,125151106),(6,653848892)],[],[(2,0)],[],[],[]],[[],[],[],[],[],[],[],[]],[[(1,22832),(26,301977166)],[],[(1,22832),(26,301977166)],[],[(2,0)],[],[],[]]]
def d23r13 : Sheet := [[[],[(4,5114405368),(7,21202175066),(8,16376419563)],[],[(4,5114405368),(7,21202175066),(8,16376419563)],[],[(7,380555422),(8,462444576)],[],[(7,380555422),(8,462444576)]],[[],[(4,5114405368),(7,21202175066),(8,16376419563)],[],[(4,5114405368),(7,21202175066),(8,16376419563)],[],[(7,380555422),(8,462444576)],[],[(7,380555422),(8,462444576)]],[[],[(7,380555422),(8,462444576)],[],[(7,380555422),(8,462444576)],[],[(7,380555422),(8,462444576)],[],[(7,380555422),(8,462444576)]],[[],[(7,380555422),(8,462444576)],[],[(7,380555422),(8,462444576)],[],[(7,380555422),(8,462444576)],[],[(7,380555422),(8,462444576)]],[[],[(7,143724990),(8,206275008)],[],[(7,143724990),(8,206275008)],[],[(7,143724990),(8,206275008)],[],[(7,143724990),(8,206275008)]],[[],[(0,2013608),(7,10626390)],[],[(3,0)],[],[(0,2013608),(7,10626390)],[],[(3,0)]],[[],[(7,143724990),(8,206275008)],[],[(7,143724990),(8,206275008)],[],[(7,143724990),(8,206275008)],[],[(7,143724990),(8,206275008)]],[[],[(0,2013608),(7,10626390)],[],[(3,0)],[],[(0,2013608),(7,10626390)],[],[(3,0)]],[[],[(7,380555422),(8,462444576)],[],[(7,380555422),(8,462444576)],[],[(7,380555422),(8,462444576)],[],[(7,380555422),(8,462444576)]],[[],[(7,380555422),(8,462444576)],[],[(7,380555422),(8,462444576)],[],[(7,380555422),(8,462444576)],[],[(7,380555422),(8,462444576)]],[[],[(7,380555422),(8,462444576)],[],[(7,380555422),(8,462444576)],[],[(7,380555422),(8,462444576)],[],[(7,380555422),(8,462444576)]],[[],[(7,380555422),(8,462444576)],[],[(7,380555422),(8,462444576)],[],[(7,380555422),(8,462444576)],[],[(7,380555422),(8,462444576)]],[[],[(7,143724990),(8,206275008)],[],[(7,143724990),(8,206275008)],[],[(7,143724990),(8,206275008)],[],[(7,143724990),(8,206275008)]],[[],[(0,2013608),(7,10626390)],[],[(3,0)],[],[(0,2013608),(7,10626390)],[],[(3,0)]],[[],[(7,143724990),(8,206275008)],[],[(7,143724990),(8,206275008)],[],[(7,143724990),(8,206275008)],[],[(7,143724990),(8,206275008)]],[[],[(0,2013608),(7,10626390)],[],[(3,0)],[],[(0,2013608),(7,10626390)],[],[]],[[],[(0,21996693),(4,322122236),(19,15460881068)],[],[(0,40295050),(7,154704948)],[],[(0,21996693),(4,322122236),(19,15460881068)],[],[(0,40295050),(7,154704948)]],[[],[(0,2461683782),(7,8382436038),(11,7432880177)],[],[(3,0)],[],[(0,671202),(7,3160796)],[],[(3,0)]],[[],[(0,21996693),(4,322122236),(19,15460881068)],[],[(0,40295050),(7,154704948)],[],[(0,21996693),(4,322122236),(19,15460881068)],[],[(0,40295050),(7,154704948)]],[[],[(0,671202),(7,3160796)],[],[(3,0)],[],[(0,671202),(7,3160796)],[],[(3,0)]],[[],[(0,21996693),(4,322122236),(19,15460881068)],[],[(0,40295050),(7,154704948)],[],[(0,21996693),(4,322122236),(19,15460881068)],[],[(0,40295050),(7,154704948)]],[[],[(0,671202),(7,3160796)],[],[(3,0)],[],[(0,671202),(7,3160796)],[],[(3,0)]],[[],[(0,21996693),(4,322122236),(19,15460881068)],[],[(0,40295050),(7,154704948)],[],[(0,21996693),(4,322122236),(19,15460881068)],[],[(0,40295050),(7,154704948)]],[[],[(0,671202),(7,3160796)],[],[(3,0)],[],[(0,671202),(7,3160796)],[],[]],[[(1,17791804190),(4,25468694013),(7,3953501794)],[(3,7629667526),(7,8576798539),(8,25787533932)],[(1,82282627157),(4,545220320482),(7,534214052358)],[(3,7629667526),(7,8576798539),(8,25787533932)],[(1,37306592392),(4,19198061664),(8,58600345941)],[(3,178240212),(8,367759786)],[(1,863677198),(4,1251322800)],[(3,178240212),(8,367759786)]],[[(1,82282627157),(4,545220320482),(7,534214052358)],[(3,7629667526),(7,8576798539),(8,25787533932)],[(1,82282627157),(4,545220320482),(7,534214052358)],[(3,7629667526),(7,8576798539),(8,25787533932)],[(1,863677198),(4,1251322800)],[(3,178240212),(8,367759786)],[(1,863677198),(4,1251322800)],[(3,178240212),(8,367759786)]],[[(1,1514130352),(4,495899848),(8,2958969797)],[(3,178240212),(8,367759786)],[(1,778542426),(4,1092457572)],[(3,178240212),(8,367759786)],[(1,11376236),(8,88623762)],[(3,178240212),(8,367759786)],[(1,337240212),(4,879259786)],[(3,178240212),(8,367759786)]],[[(1,778542426),(4,1092457572)],[(3,178240212),(8,367759786)],[(1,778542426),(4,1092457572)],[(3,178240212),(8,367759786)],[(1,337240212),(4,879259786)],[(3,178240212),(8,367759786)],[(1,337240212),(4,879259786)],[(3,178240212),(8,367759786)]],[[],[(7,52674996),(8,73525002)],[],[(7,52674996),(8,73525002)],[],[(7,52674996),(8,73525002)],[],[(7,52674996),(8,73525002)]],[[],[],[],[(3,0)],[],[],[],[(3,0)]],[[],[(7,52674996),(8,73525002)],[],[(7,52674996),(8,73525002)],[],[(7,52674996),(8,73525002)],[],[(7,52674996),(8,73525002)]],[[],[],[],[(3,0)],[],[],[],[]],[[],[(0,8393075),(4,86404612),(19,5515952310)],[],[(0,13238768),(7,57011230)],[],[(0,8393075),(4,86404612),(19,5515952310)],[],[(0,13238768),(7,57011230)]],[[],[(0,34462686),(7,193537312)],[],[(3,0)],[],[(0,34462686),(7,193537312)],[],[(3,0)]],[[],[(0,8393075),(4,86404612),(19,5515952310)],[],[(0,13238768),(7,57011230)],[],[(0,8393075),(4,86404612),(19,5515952310)],[],[(0,13238768),(7,57011230)]],[[],[(0,34462686),(7,193537312)],[],[(3,0)],[],[(0,34462686),(7,193537312)],[],[]],[[],[],[],[],[],[],[],[]],[[],[],[],[(3,0)],[],[],[],[]],[[],[],[],[],[],[],[],[]],[[],[],[],[(3,0)],[],[],[],[(3,0)]],[[],[],[],[],[],[],[],[]],[[],[],[],[(3,0)],[],[],[],[]]]
def d23r14 : Sheet := [[[],[(0,8944022),(9,26102851)],[],[(0,11122818),(9,121377180)],[],[(0,8944022),(9,26102851)],[],[(0,1040579348),(5,2861420650)]],[[],[(0,8944022),(9,26102851)],[],[(0,1040579348),(5,2861420650)],[],[(0,8944022),(9,26102851)],[],[(0,1040579348),(5,2861420650)]],[[],[(0,8464130),(5,12785868)],[],[(0,28442390),(5,89557608)],[],[(0,8464130),(5,12785868)],[],[(0,28442390),(5,89557608)]],[[],[],[],[],[(2,0)],[],[],[]],[[],[],[],[],[],[],[],[]],[[],[],[],[],[],[],[],[]],[[],[],[],[],[(2,0)],[],[(2,0)],[]],[[],[],[],[],[(2,0)],[],[],[]],[[(2,1477166),(21,384522832)],[],[(2,1477166),(21,384522832)],[],[(2,1477166),(21,384522832)],[],[(2,1477166),(21,384522832)],[]],[[],[],[],[],[(2,0)],[],[],[]],[[],[(0,60391046914),(5,85257530237),(6,11125422846)],[],[(0,60856709606),(5,68728775438),(9,41728514953)],[],[(0,11275183816),(5,38247959645),(6,28001856536)],[],[(0,3215202),(5,4672796)]],[[],[(0,43806726948),(5,49710776322),(9,28930496727)],[],[(0,145292075420),(5,21201230387),(9,765769694190)],[],[(0,364915596),(5,515084402)],[],[(0,471394558),(5,1254105440)]],[[],[(0,11275183816),(5,38247959645),(6,28001856536)],[],[(0,3215202),(5,4672796)],[],[(0,11275183816),(5,38247959645),(6,28001856536)],[],[(0,3215202),(5,4672796)]],[[],[(0,364915596),(5,515084402)],[],[(0,471394558),(5,1254105440)],[],[(0,364915596),(5,515084402)],[],[(0,471394558),(5,1254105440)]],[[],[(0,26756744290),(5,30692777206),(9,16132478501)],[],[(0,42590198),(9,310409800)],[],[(0,109310272),(5,148689726)],[],[(0,25994836),(5,71911412)]],[[],[(0,109310272),(5,148689726)],[],[(0,25994836),(5,71911412)],[],[(0,109310272),(5,148689726)],[],[(0,25994836),(5,71911412)]],[[],[],[],[],[],[],[],[]],[[],[],[],[],[],[],[],[]],[[],[],[],[],[(2,0)],[],[(2,0)],[]],[[],[],[],[],[(2,0)],[],[],[]],[[],[(0,108731528),(5,159643470)],[],[(0,717894558),(5,2240105440)],[],[(0,108731528),(5,159643470)],[],[(0,717894558),(5,2240105440)]],[[],[],[],[],[(2,0)],[],[],[]]]
def d23r15 : Sheet := [[[],[(0,3984350170),(4,244135327312),(11,743981072515)],[],[(0,290903102),(11,2608096896)],[],[(0,3984350170),(4,244135327312),(11,743981072515)],[],[(0,8944022),(11,70665351)]],[[],[(0,11122818),(11,121377180)],[],[(3,0)],[],[(0,851479472),(7,3856520526)],[],[(3,0)]],[[],[(0,3984350170),(4,244135327312),(11,743981072515)],[],[(0,8944022),(11,70665351)],[],[(0,3984350170),(4,244135327312),(11,743981072515)],[],[(0,8944022),(11,70665351)]],[[],[(0,851479472),(7,3856520526)],[],[(3,0)],[],[(0,851479472),(7,3856520526)],[],[(3,0)]],[[],[(0,3984350170),(4,244135327312),(11,743981072515)],[],[(0,8944022),(11,70665351)],[],[(0,3984350170),(4,244135327312),(11,743981072515)],[],[(0,8944022),(11,70665351)]],[[],[(0,851479472),(7,3856520526)],[],[(3,0)],[],[(0,851479472),(7,3856520526)],[],[(3,0)]],[[],[(0,3984350170),(4,244135327312),(11,743981072515)],[],[(0,8944022),(11,70665351)],[],[(0,3984350170),(4,244135327312),(11,743981072515)],[],[(0,8944022),(11,70665351)]],[[],[(0,851479472),(7,3856520526)],[],[(3,0)],[],[(0,851479472),(7,3856520526)],[],[]],[[],[(0,151158843),(4,5509439606),(11,22743651548)],[],[(0,4923240),(11,52826758)],[],[(0,151158843),(4,5509439606),(11,22743651548)],[],[(0,4923240),(11,52826758)]],[[],[(0,1489492),(7,8110506)],[],[(3,0)],[],[(0,1489492),(7,8110506)],[],[(3,0)]],[[],[(0,151158843),(4,5509439606),(11,22743651548)],[],[(0,4923240),(11,52826758)],[],[(0,151158843),(4,5509439606),(11,22743651548)],[],[(0,4923240),(11,52826758)]],[[],[(0,1489492),(7,8110506)],[],[(3,0)],[],[(0,1489492),(7,8110506)],[],[]],[[],[],[],[],[],[],[],[]],[[],[(0,93838122),(11,3490161876)],[],[(3,0)],[],[(0,93838122),(11,3490161876)],[],[]],[[(1,23837263178),(4,33499782266),(7,4482954553)],[],[(1,32080007181),(4,108098586472),(7,79400406344)],[],[(1,138103502908),(4,150847350840),(8,101693146249)],[],[(1,215922832),(4,312077166)],[]],[[(1,32080007181),(4,108098586472),(7,79400406344)],[],[(1,32080007181),(4,108098586472),(7,79400406344)],[],[(1,215922832),(4,312077166)],[],[(1,215922832),(4,312077166)],[]],[[(1,32863849349),(4,36049811332),(8,23553339316)],[],[(1,245392402),(4,344357596)],[],[(1,92566272),(8,522433726)],[],[(1,210783692),(4,559216306)],[]],[[(1,245392402),(4,344357596)],[],[(1,245392402),(4,344357596)],[],[(1,210783692),(4,559216306)],[],[(1,210783692),(4,559216306)],[]],[[],[],[],[],[],[],[],[]],[[],[],[],[(3,0)],[],[],[],[(3,0)]],[[],[],[],[],[],[],[],[]],[[],[],[],[(3,0)],[],[],[],[]],[[(1,59079593190),(4,65451517156),(8,39626889651)],[],[(1,883525058),(4,1194474940)],[],[(1,5283948),(8,40716050)],[],[(1,745090218),(4,2053909780)],[]],[[(1,883525058),(4,1194474940)],[],[(1,883525058),(4,1194474940)],[],[(1,745090218),(4,2053909780)],[],[(1,745090218),(4,2053909780)],[]],[[(1,390001112),(4,569498886)],[],[(1,390001112),(4,569498886)],[],[(1,320783692),(4,999216306)],[],[(1,320783692),(4,999216306)],[]],[[],[],[],[(3,0)],[],[],[],[]],[[],[],[],[],[],[],[],[]],[[],[(0,433726),(23,1412566272)],[],[(3,0)],[],[(0,433726),(23,1412566272)],[],[]],[[],[(3,12036145583),(4,96567760002),(7,120214094412)],[],[(4,3215202),(7,4672796)],[],[(3,12036145583),(4,96567760002),(7,120214094412)],[],[(4,3215202),(7,4672796)]],[[],[(4,3215202),(7,4672796)],[],[(4,3215202),(7,4672796)],[],[(4,3215202),(7,4672796)],[],[(4,3215202),(7,4672796)]],[[],[(3,12036145583),(4,96567760002),(7,120214094412)],[],[(4,3215202),(7,4672796)],[],[(3,12036145583),(4,96567760002),(7,120214094412)],[],[(4,3215202),(7,4672796)]],[[],[(4,3215202),(7,4672796)],[],[(4,3215202),(7,4672796)],[],[(4,3215202),(7,4672796)],[],[(4,3215202),(7,4672796)]],[[],[(4,364915596),(7,515084402)],[],[(4,364915596),(7,515084402)],[],[(4,364915596),(7,515084402)],[],[(4,364915596),(7,515084402)]],[[],[(0,47215329406),(7,228430757439),(11,5422913152)],[],[(3,0)],[],[(0,350412006),(7,1709087992)],[],[(3,0)]],[[],[(4,364915596),(7,515084402)],[],[(4,364915596),(7,515084402)],[],[(4,364915596),(7,515084402)],[],[(4,364915596),(7,515084402)]],[[],[(0,350412006),(7,1709087992)],[],[(3,0)],[],[(0,350412006),(7,1709087992)],[],[(3,0)]],[[],[(3,12036145583),(4,96567760002),(7,120214094412)],[],[(4,3215202),(7,4672796)],[],[(3,12036145583),(4,96567760002),(7,120214094412)],[],[(4,3215202),(7,4672796)]],[[],[(4,3215202),(7,4672796)],[],[(4,3215202),(7,4672796)],[],[(4,3215202),(7,4672796)],[],[(4,3215202),(7,4672796)]],[[],[(3,12036145583),(4,96567760002),(7,120214094412)],[],[(4,3215202),(7,4672796)],[],[(3,12036145583),(4,96567760002),(7,120214094412)],[],[(4,3215202),(7,4672796)]],[[],[(4,3215202),(7,4672796)],[],[(4,3215202),(7,4672796)],[],[(4,3215202),(7,4672796)],[],[(4,3215202),(7,4672796)]],[[],[(4,364915596),(7,515084402)],[],[(4,364915596),(7,515084402)],[],[(4,364915596),(7,515084402)],[],[(4,364915596),(7,515084402)]],[[],[(0,350412006),(7,1709087992)],[],[(3,0)],[],[(0,350412006),(7,1709087992)],[],[(3,0)]],[[],[(4,364915596),(7,515084402)],[],[(4,364915596),(7,515084402)],[],[(4,364915596),(7,515084402)],[],[(4,364915596),(7,515084402)]],[[],[(0,350412006),(7,1709087992)],[],[(3,0)],[],[(0,350412006),(7,1709087992)],[],[]],[[],[(0,163524686588),(4,991489694013),(7,1951753619396)],[],[(0,44037241322),(7,146975332076),(11,43655426599)],[],[(0,163524686588),(4,991489694013),(7,1951753619396)],[],[(0,983792456),(7,3628207542)]],[[],[(0,30165346748),(7,95988979529),(11,109440673720)],[],[(3,0)],[],[(0,350412006),(7,1550087992)],[],[(3,0)]],[[],[(0,163524686588),(4,991489694013),(7,1951753619396)],[],[(0,983792456),(7,3628207542)],[],[(0,163524686588),(4,991489694013),(7,1951753619396)],[],[(0,983792456),(7,3628207542)]],[[],[(0,350412006),(7,1550087992)],[],[(3,0)],[],[(0,350412006),(7,1550087992)],[],[(3,0)]],[[],[(0,163524686588),(4,991489694013),(7,1951753619396)],[],[(0,983792456),(7,3628207542)],[],[(0,163524686588),(4,991489694013),(7,1951753619396)],[],[(0,983792456),(7,3628207542)]],[[],[(0,350412006),(7,1550087992)],[],[(3,0)],[],[(0,350412006),(7,1550087992)],[],[(3,0)]],[[],[(0,163524686588),(4,991489694013),(7,1951753619396)],[],[(0,983792456),(7,3628207542)],[],[(0,163524686588),(4,991489694013),(7,1951753619396)],[],[(0,983792456),(7,3628207542)]],[[],[(0,350412006),(7,1550087992)],[],[(3,0)],[],[(0,350412006),(7,1550087992)],[],[]],[[],[(4,10917608),(7,16912390)],[],[(4,10917608),(7,16912390)],[],[(4,10917608),(7,16912390)],[],[(4,10917608),(7,16912390)]],[[],[(4,10917608),(7,16912390)],[],[(4,10917608),(7,16912390)],[],[(4,10917608),(7,16912390)],[],[(4,10917608),(7,16912390)]],[[],[(4,10917608),(7,16912390)],[],[(4,10917608),(7,16912390)],[],[(4,10917608),(7,16912390)],[],[(4,10917608),(7,16912390)]],[[],[(4,10917608),(7,16912390)],[],[(4,10917608),(7,16912390)],[],[(4,10917608),(7,16912390)],[],[(4,10917608),(7,16912390)]],[[],[],[],[],[],[],[],[]],[[],[(0,586883788),(7,3357116210)],[],[(3,0)],[],[(0,586883788),(7,3357116210)],[],[(3,0)]],[[],[],[],[],[],[],[],[]],[[],[(0,586883788),(7,3357116210)],[],[(3,0)],[],[(0,586883788),(7,3357116210)],[],[]],[[(1,4605516037),(4,5664873970),(8,2097609990)],[],[(1,104825006),(4,148612492)],[],[(1,361053096),(8,2771946902)],[],[(1,45567662),(4,127369836)],[]],[[(1,104825006),(4,148612492)],[],[(1,104825006),(4,148612492)],[],[(1,45567662),(4,127369836)],[],[(1,45567662),(4,127369836)],[]],[[(1,735077222),(4,1133422776)],[],[(1,735077222),(4,1133422776)],[],[(1,25022390),(4,79297608)],[],[(1,25022390),(4,79297608)],[]],[[],[],[],[(3,0)],[],[],[],[]],[[],[],[],[(0,12081280),(7,49543718)],[],[],[],[(0,12081280),(7,49543718)]],[[],[(0,586883788),(7,3039116210)],[],[(3,0)],[],[(0,586883788),(7,3039116210)],[],[(3,0)]],[[],[],[],[(0,12081280),(7,49543718)],[],[],[],[(0,12081280),(7,49543718)]],[[],[(0,586883788),(7,3039116210)],[],[(3,0)],[],[(0,586883788),(7,3039116210)],[],[]],[[],[],[],[],[],[],[],[]],[[],[],[],[(3,0)],[],[],[],[]]]
def layers23r0 : List Sheet := []
def layers23r1 : List Sheet := [d23r0]
def layers23r2 : List Sheet := [d23r0,d23r1]
def layers23r3 : List Sheet := [d23r0,d23r1,d23r2]
def layers23r4 : List Sheet := [d23r0,d23r1,d23r2,d23r3]
def layers23r5 : List Sheet := [d23r0,d23r1,d23r2,d23r3,d23r4]
def layers23r6 : List Sheet := [d23r0,d23r1,d23r2,d23r3,d23r4,d23r5]
def layers23r7 : List Sheet := [d23r0,d23r1,d23r2,d23r3,d23r4,d23r5,d23r6]
def layers23r8 : List Sheet := [d23r0,d23r1,d23r2,d23r3,d23r4,d23r5,d23r6,d23r7]
def layers23r9 : List Sheet := [d23r0,d23r1,d23r2,d23r3,d23r4,d23r5,d23r6,d23r7,d23r8]
def layers23r10 : List Sheet := [d23r0,d23r1,d23r2,d23r3,d23r4,d23r5,d23r6,d23r7,d23r8,d23r9]
def layers23r11 : List Sheet := [d23r0,d23r1,d23r2,d23r3,d23r4,d23r5,d23r6,d23r7,d23r8,d23r9,d23r10]
def layers23r12 : List Sheet := [d23r0,d23r1,d23r2,d23r3,d23r4,d23r5,d23r6,d23r7,d23r8,d23r9,d23r10,d23r11]
def layers23r13 : List Sheet := [d23r0,d23r1,d23r2,d23r3,d23r4,d23r5,d23r6,d23r7,d23r8,d23r9,d23r10,d23r11,d23r12]
def layers23r14 : List Sheet := [d23r0,d23r1,d23r2,d23r3,d23r4,d23r5,d23r6,d23r7,d23r8,d23r9,d23r10,d23r11,d23r12,d23r13]
def layers23r15 : List Sheet := [d23r0,d23r1,d23r2,d23r3,d23r4,d23r5,d23r6,d23r7,d23r8,d23r9,d23r10,d23r11,d23r12,d23r13,d23r14]
def layers23r16 : List Sheet := [d23r0,d23r1,d23r2,d23r3,d23r4,d23r5,d23r6,d23r7,d23r8,d23r9,d23r10,d23r11,d23r12,d23r13,d23r14,d23r15]
end WidthTwo
end

-- CheckOrder23.lean
section

namespace WidthTwo
open Ch
set_option maxHeartbeats 200000000
set_option maxRecDepth 100000
theorem e23OK : smallOK 3489130 10000000 E23 layers23r10 layers23r11 = true := by decide +kernel
theorem e23Class : Classified 23 (Entry.value E23) (Entry.winners E23) := smallOK_sound e23OK

end WidthTwo
end

-- CheckOrder24.lean
section

namespace WidthTwo
open Ch
set_option maxHeartbeats 200000000
set_option maxRecDepth 100000
theorem e24OK : smallOK 3489130 10000000 E24 layers23r11 layers23r11 = true := by decide +kernel
theorem e24Class : Classified 24 (Entry.value E24) (Entry.winners E24) := smallOK_sound e24OK

end WidthTwo
end

-- CheckOrder25.lean
section

namespace WidthTwo
open Ch
set_option maxHeartbeats 200000000
set_option maxRecDepth 100000
theorem e25OK : smallOK 3489130 10000000 E25 layers23r11 layers23r12 = true := by decide +kernel
theorem e25Class : Classified 25 (Entry.value E25) (Entry.winners E25) := smallOK_sound e25OK

end WidthTwo
end

-- CheckOrder26.lean
section

namespace WidthTwo
open Ch
set_option maxHeartbeats 200000000
set_option maxRecDepth 100000
theorem e26OK : smallOK 3489130 10000000 E26 layers23r12 layers23r12 = true := by decide +kernel
theorem e26Class : Classified 26 (Entry.value E26) (Entry.winners E26) := smallOK_sound e26OK

end WidthTwo
end

-- CheckOrder27.lean
section

namespace WidthTwo
open Ch
set_option maxHeartbeats 200000000
set_option maxRecDepth 100000
theorem e27OK : smallOK 3489130 10000000 E27 layers23r12 layers23r13 = true := by decide +kernel
theorem e27Class : Classified 27 (Entry.value E27) (Entry.winners E27) := smallOK_sound e27OK

end WidthTwo
end

-- CheckOrder28.lean
section

namespace WidthTwo
open Ch
set_option maxHeartbeats 200000000
set_option maxRecDepth 100000
theorem e28OK : smallOK 3489130 10000000 E28 layers23r13 layers23r13 = true := by decide +kernel
theorem e28Class : Classified 28 (Entry.value E28) (Entry.winners E28) := smallOK_sound e28OK

end WidthTwo
end

-- CheckOrder29.lean
section

namespace WidthTwo
open Ch
set_option maxHeartbeats 200000000
set_option maxRecDepth 100000
theorem e29OK : smallOK 3489130 10000000 E29 layers23r13 layers23r14 = true := by decide +kernel
theorem e29Class : Classified 29 (Entry.value E29) (Entry.winners E29) := smallOK_sound e29OK

end WidthTwo
end

-- CheckOrder30.lean
section

namespace WidthTwo
open Ch
set_option maxHeartbeats 200000000
set_option maxRecDepth 100000
theorem e30OK : smallOK 3489130 10000000 E30 layers23r14 layers23r14 = true := by decide +kernel
theorem e30Class : Classified 30 (Entry.value E30) (Entry.winners E30) := smallOK_sound e30OK

end WidthTwo
end

-- CheckOrder31.lean
section

namespace WidthTwo
open Ch
set_option maxHeartbeats 200000000
set_option maxRecDepth 100000
theorem e31OK : smallOK 3489130 10000000 E31 layers23r14 layers23r15 = true := by decide +kernel
theorem e31Class : Classified 31 (Entry.value E31) (Entry.winners E31) := smallOK_sound e31OK

end WidthTwo
end

-- CheckOrder32.lean
section

namespace WidthTwo
open Ch
set_option maxHeartbeats 200000000
set_option maxRecDepth 100000
theorem e32OK : smallOK 3489130 10000000 E32 layers23r15 layers23r15 = true := by decide +kernel
theorem e32Class : Classified 32 (Entry.value E32) (Entry.winners E32) := smallOK_sound e32OK

end WidthTwo
end

-- CheckOrder33.lean
section

namespace WidthTwo
open Ch
set_option maxHeartbeats 200000000
set_option maxRecDepth 100000
theorem e33OK : smallOK 3489130 10000000 E33 layers23r15 layers23r16 = true := by decide +kernel
theorem e33Class : Classified 33 (Entry.value E33) (Entry.winners E33) := smallOK_sound e33OK

end WidthTwo
end

-- Band34.lean
section

namespace WidthTwo
open Ch
set_option maxHeartbeats 200000000
set_option maxRecDepth 100000
def d34r0 : Sheet := [[[],[],[],[],[(2,0)],[],[],[]]]
def d34r1 : Sheet := [[[(1,2170518),(4,2829480)],[],[(1,2170518),(4,2829480)],[],[(1,3488442),(4,11511556)],[],[(1,0),(4,2)],[]],[[],[],[],[],[],[],[],[]]]
def d34r2 : Sheet := [[[(1,465328),(5,7751417),(6,11783252)],[],[(1,465328),(5,7751417),(6,11783252)],[],[(1,2170518),(6,7829480)],[],[(1,2170518),(6,7829480)],[]],[[(1,465328),(5,7751417),(6,11783252)],[],[(1,465328),(5,7751417),(6,11783252)],[],[(1,2170518),(6,7829480)],[],[(1,2170518),(6,7829480)],[]],[[(1,9534670),(6,40465328)],[],[(1,9534670),(6,40465328)],[],[(2,0)],[],[(2,0)],[]],[[(1,9534670),(6,40465328)],[],[(1,9534670),(6,40465328)],[],[(2,0)],[],[],[]],[[],[],[],[],[],[],[],[]],[[],[(0,6511556),(5,33488442)],[],[(5,0)],[],[(0,6511556),(5,33488442)],[],[]],[[(1,1511556),(6,18488442)],[],[(1,1511556),(6,18488442)],[],[(2,0)],[],[],[]]]
def d34r3 : Sheet := [[[],[],[],[],[],[(0,1627126),(3,28138683),(8,115234188)],[],[(0,1627126),(3,28138683),(8,115234188)]],[[],[],[],[(3,0)],[],[],[],[(3,0)]],[[],[(3,3488442),(8,16511556)],[],[(3,3488442),(8,16511556)],[],[(3,3488442),(8,16511556)],[],[(3,3488442),(8,16511556)]],[[],[],[],[(3,0)],[],[],[],[]]]
def d34r4 : Sheet := [[[],[(0,23020064),(5,33023113),(6,3956820)],[],[(0,79072390),(5,97685550),(9,43242057)],[(2,1046227),(5,3537972),(10,10415798)],[(0,27217172),(5,94422149),(6,68360676)],[(2,1046227),(5,3537972),(10,10415798)],[(0,14511556),(5,21488442)]],[[],[(0,58141732),(5,72101602),(9,29756663)],[],[(0,4465328),(5,21534670)],[(2,1046227),(5,3537972),(10,10415798)],[(0,65580898),(5,94419100)],[(2,1046227),(5,3537972),(10,10415798)],[(0,28488442),(5,76511556)]],[[],[(0,7442214),(5,9303530),(9,3254253)],[],[(0,15349758),(5,94650240)],[],[(0,58604012),(5,81395986)],[],[(0,4),(5,13)]],[[],[(0,58604012),(5,81395986)],[],[(0,4),(5,13)],[],[(0,58604012),(5,81395986)],[],[(0,4),(5,13)]],[[],[(0,500888),(5,749110)],[],[(0,43488442),(5,136511556)],[],[(0,500888),(5,749110)],[],[(0,43488442),(5,136511556)]],[[],[],[],[],[(2,0)],[],[],[]]]
def d34r5 : Sheet := [[[],[(3,1362447),(4,89060194),(7,129577356)],[],[(4,14511556),(7,21488442)],[],[(3,1362447),(4,89060194),(7,129577356)],[],[(4,14511556),(7,21488442)]],[[],[(4,14511556),(7,21488442)],[],[(4,14511556),(7,21488442)],[],[(4,14511556),(7,21488442)],[],[(4,14511556),(7,21488442)]],[[],[(4,65580898),(7,94419100)],[],[(4,65580898),(7,94419100)],[],[(4,65580898),(7,94419100)],[],[(4,65580898),(7,94419100)]],[[],[(0,20580898),(7,104419100)],[],[(3,0)],[],[(0,20580898),(7,104419100)],[],[(3,0)]],[[],[(0,65130814),(4,338570473),(7,716298710)],[],[(0,24187960),(7,89315726),(11,6496311)],[],[(0,65130814),(4,338570473),(7,716298710)],[],[(0,58604012),(7,221395986)]],[[],[(0,15349758),(7,94650240)],[],[(3,0)],[],[(0,20580898),(7,94419100)],[],[(3,0)]],[[],[(0,65130814),(4,338570473),(7,716298710)],[],[(0,58604012),(7,221395986)],[],[(0,65130814),(4,338570473),(7,716298710)],[],[(0,58604012),(7,221395986)]],[[],[(0,20580898),(7,94419100)],[],[(3,0)],[],[(0,20580898),(7,94419100)],[],[(3,0)]],[[],[(0,65130814),(4,338570473),(7,716298710)],[],[(0,58604012),(7,221395986)],[],[(0,65130814),(4,338570473),(7,716298710)],[],[(0,58604012),(7,221395986)]],[[],[(0,20580898),(7,94419100)],[],[(3,0)],[],[(0,20580898),(7,94419100)],[],[(3,0)]],[[],[(0,65130814),(4,338570473),(7,716298710)],[],[(0,58604012),(7,221395986)],[],[(0,65130814),(4,338570473),(7,716298710)],[],[(0,58604012),(7,221395986)]],[[],[(0,20580898),(7,94419100)],[],[(3,0)],[],[(0,20580898),(7,94419100)],[],[]],[[],[],[],[(0,2170518),(7,9079480)],[],[],[],[(0,2170518),(7,9079480)]],[[],[(0,34650240),(7,185349758)],[],[(3,0)],[],[(0,34650240),(7,185349758)],[],[(3,0)]],[[],[],[],[(0,2170518),(7,9079480)],[],[],[],[(0,2170518),(7,9079480)]],[[],[(0,34650240),(7,185349758)],[],[(3,0)],[],[(0,34650240),(7,185349758)],[],[]],[[],[(3,988442),(12,19011556)],[],[(3,988442),(12,19011556)],[],[(3,988442),(12,19011556)],[],[(3,988442),(12,19011556)]],[[],[],[],[(3,0)],[],[],[],[]]]
def d34r6 : Sheet := [[[(2,413695190),(5,284339826),(9,291964981)],[(0,170903216),(5,232557784),(6,46538997)],[(2,43488442),(9,91511556)],[(0,3488442),(9,8511556)],[(2,413695190),(5,284339826),(9,291964981)],[(0,174452639),(5,527922788),(6,397624570)],[(2,43488442),(9,91511556)],[(0,11511556),(5,15488442)]],[[(2,413695190),(5,284339826),(9,291964981)],[(0,174452639),(5,527922788),(6,397624570)],[(2,43488442),(9,91511556)],[(0,11511556),(5,15488442)],[(2,413695190),(5,284339826),(9,291964981)],[(0,174452639),(5,527922788),(6,397624570)],[(2,43488442),(9,91511556)],[(0,11511556),(5,15488442)]],[[(2,335556506),(5,268536934),(9,265906557)],[(0,172122945),(5,465130814),(6,282746238)],[(2,30465328),(9,84534670)],[(0,12761556),(5,18488442)],[(2,335556506),(5,268536934),(9,265906557)],[(0,172122945),(5,465130814),(6,282746238)],[(2,30465328),(9,84534670)],[(0,12761556),(5,18488442)]],[[],[],[(1,202046720),(2,1656246877),(9,5211706400)],[],[(2,0)],[],[(2,0)],[]],[[],[],[],[],[],[],[],[]],[[(1,580898),(14,139419100)],[],[(1,580898),(14,139419100)],[],[(2,0)],[],[],[]]]
def d34r7 : Sheet := [[[(1,881438672),(4,1290861114),(8,87700211)],[],[(1,279996950),(4,420003048)],[(3,121800335),(4,691365496),(11,1861834166)],[(1,370177468),(4,277261069),(8,1782561460)],[],[(1,250465328),(4,719534670)],[(4,21627126),(11,63372872)]],[[],[],[],[],[],[(0,3682994),(3,80182355),(16,6631134648)],[],[(0,3682994),(3,80182355),(16,6631134648)]],[[],[],[],[(3,0)],[],[],[],[(3,0)]],[[],[(3,1395986),(16,128604012)],[],[(3,1395986),(16,128604012)],[],[(3,1395986),(16,128604012)],[],[(3,1395986),(16,128604012)]],[[],[],[],[(3,0)],[],[],[],[]]]
def d34r8 : Sheet := [[[(1,908156393),(5,5068644620),(6,17415371488),(13,24327827495)],[],[(1,1234388807),(5,40734788402),(6,149706339963),(13,334114482824)],[],[(1,193615916),(6,1069463959),(13,1096920122)],[],[(1,971541170),(6,9534183159),(13,22174275668)],[]],[[(1,18580898),(6,97419100)],[],[(1,18580898),(6,97419100)],[],[(2,0)],[],[(2,0)],[]],[[],[(0,177748022),(5,245115569),(6,37136406)],[],[(0,2832698038),(5,2442504654),(9,3024797305)],[(2,4143503),(5,14001770),(18,832854724)],[(0,1924408072),(5,6273230445),(6,4672361480)],[(2,4143503),(5,14001770),(18,832854724)],[(0,114604012),(5,161395986)]],[[],[(0,634924066),(5,537375720),(9,707700211)],[],[(0,39072390),(9,270927608)],[(2,4143503),(5,14001770),(18,832854724)],[(0,524181862),(5,715818136)],[(2,4143503),(5,14001770),(18,832854724)],[(0,44488442),(5,116511556)]],[[],[(0,976846362),(5,781749670),(9,1221403965)],[],[(0,68378970),(9,721621028)],[],[(0,475343660),(5,624656338)],[],[(0,99011556),(5,268488442)]],[[],[(0,475343660),(5,624656338)],[],[(0,99011556),(5,268488442)],[],[(0,475343660),(5,624656338)],[],[(0,99011556),(5,268488442)]],[[],[(0,6511556),(5,9269692)],[],[(0,129072390),(5,400927608)],[],[(0,6511556),(5,9269692)],[],[(0,67488442),(5,208511556)]],[[],[],[],[],[(2,0)],[],[],[]]]
def d34r9 : Sheet := [[[],[(3,1951126635),(4,8105263218),(7,8203610144)],[],[(0,101187486),(4,2077989737),(7,3280822774)],[],[(3,1951126635),(4,8105263218),(7,8203610144)],[],[(4,114604012),(7,161395986)]],[[],[(0,101187486),(4,2077989737),(7,3280822774)],[],[(0,101187486),(4,2077989737),(7,3280822774)],[],[(4,114604012),(7,161395986)],[],[(4,114604012),(7,161395986)]],[[],[(0,2268576442),(4,22066392903),(7,38425030652)],[],[(0,524181862),(7,1915818136)],[],[(0,2268576442),(4,22066392903),(7,38425030652)],[],[(0,524181862),(7,1915818136)]],[[],[(0,1602041206),(7,5862559991),(11,3245398800)],[],[(3,0)],[],[(0,34627126),(7,158372872)],[],[(3,0)]],[[],[(0,606202894),(4,11836364165),(11,43077432938)],[],[(0,53725680),(11,481274318)],[],[(0,606202894),(4,11836364165),(11,43077432938)],[],[(0,158447886),(7,561552112)]],[[],[(0,68378970),(11,721621028)],[],[(3,0)],[],[(0,34627126),(7,144372872)],[],[(3,0)]],[[],[(0,606202894),(4,11836364165),(11,43077432938)],[],[(0,158447886),(7,561552112)],[],[(0,606202894),(4,11836364165),(11,43077432938)],[],[(0,158447886),(7,561552112)]],[[],[(0,34627126),(7,144372872)],[],[(3,0)],[],[(0,34627126),(7,144372872)],[],[(3,0)]],[[],[(0,606202894),(4,11836364165),(11,43077432938)],[],[(0,158447886),(7,561552112)],[],[(0,606202894),(4,11836364165),(11,43077432938)],[],[(0,158447886),(7,561552112)]],[[],[(0,34627126),(7,144372872)],[],[(3,0)],[],[(0,34627126),(7,144372872)],[],[(3,0)]],[[],[(0,606202894),(4,11836364165),(11,43077432938)],[],[(0,158447886),(7,561552112)],[],[(0,606202894),(4,11836364165),(11,43077432938)],[],[(0,158447886),(7,561552112)]],[[],[(0,34627126),(7,144372872)],[],[(3,0)],[],[(0,34627126),(7,144372872)],[],[]],[[],[(0,288416142),(4,3911028938),(11,20455554917)],[],[(0,2170518),(7,8610730)],[],[(0,288416142),(4,3911028938),(11,20455554917)],[],[(0,2170518),(7,8610730)]],[[],[(0,287667256),(7,1412332742)],[],[(3,0)],[],[(0,287667256),(7,1412332742)],[],[(3,0)]],[[],[(0,288416142),(4,3911028938),(11,20455554917)],[],[(0,2170518),(7,8610730)],[],[(0,288416142),(4,3911028938),(11,20455554917)],[],[(0,2170518),(7,8610730)]],[[],[(0,287667256),(7,1412332742)],[],[(3,0)],[],[(0,287667256),(7,1412332742)],[],[]],[[],[],[],[],[],[],[],[]],[[],[(0,29297432),(11,1300702566)],[],[(3,0)],[],[(0,29297432),(11,1300702566)],[],[]]]
def d34r10 : Sheet := [[[],[],[],[],[],[],[],[]],[[],[],[],[],[],[],[],[]],[[(1,384216),(22,749615782)],[],[(1,384216),(22,749615782)],[],[(2,0)],[],[(2,0)],[]],[[(1,384216),(22,749615782)],[],[(1,384216),(22,749615782)],[],[(2,0)],[],[],[]]]
def d34r11 : Sheet := [[[(1,14089998084),(4,19953758927),(7,2526242986)],[(3,22410934),(4,8941412),(24,9688647651)],[(1,17856986100),(4,61072441664),(7,44650572233)],[(3,22410934),(4,8941412),(24,9688647651)],[(1,29432069772),(4,34142601792),(8,18985328433)],[(3,16980),(24,11545518)],[(1,172309202),(4,251690796)],[(3,16980),(24,11545518)]],[[(1,17856986100),(4,61072441664),(7,44650572233)],[(3,22410934),(4,8941412),(24,9688647651)],[(1,17856986100),(4,61072441664),(7,44650572233)],[(3,22410934),(4,8941412),(24,9688647651)],[(1,172309202),(4,251690796)],[(3,16980),(24,11545518)],[(1,172309202),(4,251690796)],[(3,16980),(24,11545518)]],[[(1,21328416683),(4,24861315698),(8,13140267616)],[(3,16980),(24,11545518)],[(1,390655912),(4,554344086)],[(3,16980),(24,11545518)],[(1,35827775594),(4,12200349473),(8,175101874930)],[(3,16980),(24,11545518)],[(1,31613442),(4,84324056)],[(3,16980),(24,11545518)]],[[(1,390655912),(4,554344086)],[(3,16980),(24,11545518)],[(1,390655912),(4,554344086)],[(3,16980),(24,11545518)],[(1,31613442),(4,84324056)],[(3,16980),(24,11545518)],[(1,31613442),(4,84324056)],[(3,16980),(24,11545518)]],[[],[],[],[],[],[(3,2332742),(24,2087667256)],[],[(3,2332742),(24,2087667256)]],[[],[],[],[(3,0)],[],[],[],[(3,0)]],[[],[(3,2332742),(24,2087667256)],[],[(3,2332742),(24,2087667256)],[],[(3,2332742),(24,2087667256)],[],[(3,2332742),(24,2087667256)]],[[],[],[],[(3,0)],[],[],[],[]]]
def d34r12 : Sheet := [[[(5,19622765),(6,25502346),(26,3174874886)],[],[(5,19622765),(6,25502346),(26,3174874886)],[],[(5,153841277),(6,83255672),(26,98592903048)],[],[(5,153841277),(6,83255672),(26,98592903048)],[]],[[(5,19622765),(6,25502346),(26,3174874886)],[],[(5,19622765),(6,25502346),(26,3174874886)],[],[(5,153841277),(6,83255672),(26,98592903048)],[],[(5,153841277),(6,83255672),(26,98592903048)],[]],[[],[(0,26723086300),(5,32230181452),(9,13276732245)],[],[(0,759127272),(9,5970872726)],[],[(0,3626937248),(5,5123062750)],[],[(0,629488442),(5,1756511556)]],[[],[(0,3626937248),(5,5123062750)],[],[(0,629488442),(5,1756511556)],[],[(0,3626937248),(5,5123062750)],[],[(0,629488442),(5,1756511556)]],[[],[(0,30554228),(5,46945770)],[],[(0,1349072390),(5,4270927608)],[],[(0,30554228),(5,46945770)],[],[(0,1349072390),(5,4270927608)]],[[],[],[],[],[(2,0)],[],[],[]]]
def d34r13 : Sheet := [[[],[(0,202078833),(4,3280614206),(19,154567306958)],[],[(0,92998390),(7,357001608)],[],[(0,202078833),(4,3280614206),(19,154567306958)],[],[(0,92998390),(7,357001608)]],[[],[(0,24583868012),(7,83449187628),(11,74736944357)],[],[(3,0)],[],[(0,6713632),(7,31606366)],[],[(3,0)]],[[],[(0,202078833),(4,3280614206),(19,154567306958)],[],[(0,92998390),(7,357001608)],[],[(0,202078833),(4,3280614206),(19,154567306958)],[],[(0,92998390),(7,357001608)]],[[],[(0,6713632),(7,31606366)],[],[(3,0)],[],[(0,6713632),(7,31606366)],[],[(3,0)]],[[],[(0,202078833),(4,3280614206),(19,154567306958)],[],[(0,92998390),(7,357001608)],[],[(0,202078833),(4,3280614206),(19,154567306958)],[],[(0,92998390),(7,357001608)]],[[],[(0,6713632),(7,31606366)],[],[(3,0)],[],[(0,6713632),(7,31606366)],[],[(3,0)]],[[],[(0,202078833),(4,3280614206),(19,154567306958)],[],[(0,92998390),(7,357001608)],[],[(0,202078833),(4,3280614206),(19,154567306958)],[],[(0,92998390),(7,357001608)]],[[],[(0,6713632),(7,31606366)],[],[(3,0)],[],[(0,6713632),(7,31606366)],[],[]],[[],[(0,77574635),(4,885411142),(19,55144514220)],[],[(0,132401658),(7,570098340)],[],[(0,77574635),(4,885411142),(19,55144514220)],[],[(0,132401658),(7,570098340)]],[[],[(0,344719156),(7,1935280842)],[],[(3,0)],[],[(0,344719156),(7,1935280842)],[],[(3,0)]],[[],[(0,77574635),(4,885411142),(19,55144514220)],[],[(0,132401658),(7,570098340)],[],[(0,77574635),(4,885411142),(19,55144514220)],[],[(0,132401658),(7,570098340)]],[[],[(0,344719156),(7,1935280842)],[],[(3,0)],[],[(0,344719156),(7,1935280842)],[],[]],[[],[],[],[],[],[],[],[]],[[],[(0,9747516),(19,5380252482)],[],[(3,0)],[],[(0,9747516),(19,5380252482)],[],[]]]
def d34r14 : Sheet := [[[],[],[],[],[],[],[],[]],[[],[],[],[],[],[],[],[]],[[(1,140880),(30,3099859118)],[],[(1,140880),(30,3099859118)],[],[(2,0)],[],[(2,0)],[]],[[(1,140880),(30,3099859118)],[],[(1,140880),(30,3099859118)],[],[(2,0)],[],[],[]]]
def d34r15 : Sheet := [[[(1,238701098168),(4,335009598536),(7,44489303293)],[(3,207396986),(4,91167356),(32,960041435655)],[(1,319986104601),(4,1080617549602),(7,795186345794)],[(3,207396986),(4,91167356),(32,960041435655)],[(1,1380514219198),(4,1506168172050),(8,1019757608749)],[(3,295022),(32,2292204976)],[(1,2159337562),(4,3120662436)],[(3,295022),(32,2292204976)]],[[(1,319986104601),(4,1080617549602),(7,795186345794)],[(3,207396986),(4,91167356),(32,960041435655)],[(1,319986104601),(4,1080617549602),(7,795186345794)],[(3,207396986),(4,91167356),(32,960041435655)],[(1,2159337562),(4,3120662436)],[(3,295022),(32,2292204976)],[(1,2159337562),(4,3120662436)],[(3,295022),(32,2292204976)]],[[(1,328490822849),(4,359904311062),(8,236274866086)],[(3,295022),(32,2292204976)],[(1,2454108832),(4,3443391166)],[(3,295022),(32,2292204976)],[(1,925167402),(8,5224832596)],[(3,295022),(32,2292204976)],[(1,2107795022),(4,5592204976)],[(3,295022),(32,2292204976)]],[[(1,2454108832),(4,3443391166)],[(3,295022),(32,2292204976)],[(1,2454108832),(4,3443391166)],[(3,295022),(32,2292204976)],[(1,2107795022),(4,5592204976)],[(3,295022),(32,2292204976)],[(1,2107795022),(4,5592204976)],[(3,295022),(32,2292204976)]],[[],[],[],[],[],[(3,842528),(32,8614157470)],[],[(3,842528),(32,8614157470)]],[[],[],[],[(3,0)],[],[],[],[(3,0)]],[[],[(3,842528),(32,8614157470)],[],[(3,842528),(32,8614157470)],[],[(3,842528),(32,8614157470)],[],[(3,842528),(32,8614157470)]],[[],[],[],[(3,0)],[],[],[],[]]]
def d34r16 : Sheet := [[[(5,2440337562),(6,3762162436)],[],[(5,2440337562),(6,3762162436)],[],[(5,2440337562),(6,3762162436)],[],[(5,2440337562),(6,3762162436)],[]],[[(5,2440337562),(6,3762162436)],[],[(5,2440337562),(6,3762162436)],[],[(5,2440337562),(6,3762162436)],[],[(5,2440337562),(6,3762162436)],[]],[[],[(0,296276025482),(5,370516646284),(9,124957328231)],[],[(0,3294656922),(9,24695343076)],[],[(0,28891082),(5,41108916)],[],[(0,12959072390),(5,36290927608)]],[[],[(0,28891082),(5,41108916)],[],[(0,12959072390),(5,36290927608)],[],[(0,28891082),(5,41108916)],[],[(0,12959072390),(5,36290927608)]],[[],[(0,1087430018),(5,1682569980)],[],[(0,1854887478),(5,5885112520)],[],[(0,1087430018),(5,1682569980)],[],[(0,1854887478),(5,5885112520)]],[[],[],[],[],[(2,0)],[],[],[]]]
def d34r17 : Sheet := [[[],[],[],[(0,2975781548),(7,11518218450)],[],[],[],[(0,2975781548),(7,11518218450)]],[[],[(0,161203512522),(7,618062210080),(11,361384277395)],[],[(3,0)],[],[(0,2054832596),(7,9799167402)],[],[(3,0)]],[[],[],[],[(0,2975781548),(7,11518218450)],[],[],[],[(0,2975781548),(7,11518218450)]],[[],[(0,2054832596),(7,9799167402)],[],[(3,0)],[],[(0,2054832596),(7,9799167402)],[],[(3,0)]],[[],[],[],[(0,2975781548),(7,11518218450)],[],[],[],[(0,2975781548),(7,11518218450)]],[[],[(0,2054832596),(7,9799167402)],[],[(3,0)],[],[(0,2054832596),(7,9799167402)],[],[(3,0)]],[[],[],[],[(0,2975781548),(7,11518218450)],[],[],[],[(0,2975781548),(7,11518218450)]],[[],[(0,2054832596),(7,9799167402)],[],[(3,0)],[],[(0,2054832596),(7,9799167402)],[],[]],[[],[],[],[(0,362476672),(7,1572523326)],[],[],[],[(0,362476672),(7,1572523326)]],[[],[(0,703701288),(7,4001298710)],[],[(3,0)],[],[(0,703701288),(7,4001298710)],[],[(3,0)]],[[],[],[],[(0,362476672),(7,1572523326)],[],[],[],[(0,362476672),(7,1572523326)]],[[],[(0,703701288),(7,4001298710)],[],[(3,0)],[],[(0,703701288),(7,4001298710)],[],[]],[[],[],[],[],[],[],[],[]],[[],[],[],[(3,0)],[],[],[],[]]]
def d34r18 : Sheet := [[[(2,519547340219723),(5,278198557208418),(9,64743382925974),(13,763768299645881)],[(0,6653133818759855),(5,3588692891208846),(6,59938629725632310),(13,169557135854398985)],[(2,1031104069958),(9,1997304879901),(13,2291841050138)],[(0,6884146442),(13,41885853556)],[(2,5061240917036),(5,3390856221583),(9,2954052861378)],[(0,954255448533412),(5,3318860320136002),(6,2988814839336069),(13,169760251994513)],[(2,9249297432),(9,16780702566)],[(0,2327205335486),(5,1979415198324),(9,1619219466187)]],[[(2,5061240917036),(5,3390856221583),(9,2954052861378)],[(0,312523928230),(5,661383033299),(6,418693038468)],[(2,9249297432),(9,16780702566)],[(0,3849321763493),(5,2043084746350),(9,4722873490154)],[(2,5061240917036),(5,3390856221583),(9,2954052861378)],[(0,1869150113866),(5,6490014200927),(6,5714525685204)],[(2,9249297432),(9,16780702566)],[(0,33170945318),(5,42109054680)]],[[(2,5061240917036),(5,3390856221583),(9,2954052861378)],[(0,485494338018),(5,772814905059),(6,327890756920)],[(2,9249297432),(9,16780702566)],[(0,217445204000),(5,9095649717),(9,443379146280)],[(2,5061240917036),(5,3390856221583),(9,2954052861378)],[(0,1869150113866),(5,6490014200927),(6,5714525685204)],[(2,9249297432),(9,16780702566)],[(0,33170945318),(5,42109054680)]],[[(2,5061240917036),(5,3390856221583),(9,2954052861378)],[(0,1869150113866),(5,6490014200927),(6,5714525685204)],[(2,9249297432),(9,16780702566)],[(0,33170945318),(5,42109054680)],[(2,5061240917036),(5,3390856221583),(9,2954052861378)],[(0,1869150113866),(5,6490014200927),(6,5714525685204)],[(2,9249297432),(9,16780702566)],[(0,33170945318),(5,42109054680)]],[[(2,1617549900032),(5,1119492403354),(9,958227696611)],[(0,2134446155516),(5,2875604073979),(6,716549770502)],[(2,12959072390),(9,24680927608)],[(0,20248726556),(9,45381273442)],[(2,1617549900032),(5,1119492403354),(9,958227696611)],[(0,1244240110590),(5,4200223563644),(6,3575506325763)],[(2,12959072390),(9,24680927608)],[(0,21504047706),(5,27745952292)]],[[(2,1617549900032),(5,1119492403354),(9,958227696611)],[(0,1244240110590),(5,4200223563644),(6,3575506325763)],[(2,12959072390),(9,24680927608)],[(0,21504047706),(5,27745952292)],[(2,1617549900032),(5,1119492403354),(9,958227696611)],[(0,1244240110590),(5,4200223563644),(6,3575506325763)],[(2,12959072390),(9,24680927608)],[(0,21504047706),(5,27745952292)]],[[(2,3900256350164),(5,3210639943947),(9,2512293705886)],[(0,1853621720124),(5,5434292742065),(6,3759435537808)],[(2,17563817150),(9,44886182848)],[(0,5615781548),(5,7876218450)],[(2,3900256350164),(5,3210639943947),(9,2512293705886)],[(0,1853621720124),(5,5434292742065),(6,3759435537808)],[(2,17563817150),(9,44886182848)],[(0,5615781548),(5,7876218450)]],[[],[],[(1,14704796679677),(2,124549385542052),(9,370942447778268)],[],[(2,0)],[],[(2,0)],[]],[[(2,310612914761),(5,184319090248),(9,284872994988)],[(0,325522857332),(5,443324754619),(6,82552388046)],[(2,1854887478),(9,3950112520)],[(0,88544212746),(5,16944721882),(9,187283065369)],[(2,310612914761),(5,184319090248),(9,284872994988)],[(0,619330107314),(5,1910432926361),(6,1436486966322)],[(2,1854887478),(9,3950112520)],[(0,1967430018),(5,2676569980)]],[[(2,310612914761),(5,184319090248),(9,284872994988)],[(0,619330107314),(5,1910432926361),(6,1436486966322)],[(2,1854887478),(9,3950112520)],[(0,1967430018),(5,2676569980)],[(2,310612914761),(5,184319090248),(9,284872994988)],[(0,619330107314),(5,1910432926361),(6,1436486966322)],[(2,1854887478),(9,3950112520)],[(0,1967430018),(5,2676569980)]],[[(2,497258807357),(5,349395138064),(9,522576054576)],[],[(2,2622344938),(9,7317655060)],[],[(2,497258807357),(5,349395138064),(9,522576054576)],[],[(2,2622344938),(9,7317655060)],[]],[[],[],[],[],[(2,0)],[],[(2,0)],[]],[[(1,1082126),(5,12043076),(38,960236874795)],[],[(1,1082126),(5,12043076),(38,960236874795)],[],[(1,708),(38,127874290)],[],[(1,708),(38,127874290)],[]],[[(1,1082126),(5,12043076),(38,960236874795)],[],[(1,1082126),(5,12043076),(38,960236874795)],[],[(1,708),(38,127874290)],[],[(1,708),(38,127874290)],[]],[[(1,19212),(38,4274980786)],[],[(1,19212),(38,4274980786)],[],[(2,0)],[],[(2,0)],[]],[[(1,19212),(38,4274980786)],[],[(1,19212),(38,4274980786)],[],[(2,0)],[],[],[]],[[],[],[],[],[],[],[],[]],[[],[],[],[],[(2,0)],[],[],[]]]
def d34r19 : Sheet := [[[(1,60675101795123),(4,92255307757590),(8,839870447284)],[],[(1,18303986726),(4,27923513272)],[(3,19173630755675),(4,104801748156890),(11,266683791087432)],[(1,38363669241902),(4,30836751644643),(8,177849099113452)],[],[(1,13237269498),(4,38238730500)],[(4,12193998338),(11,33876001660)]],[[(1,1558966924001),(4,2240869088544),(8,212103987452)],[],[(1,6101328908),(4,9073671090)],[],[(1,647212034140),(4,347437492234),(8,3407370473623)],[],[(1,5433841250),(4,15546158748)],[]],[[(1,6101328908),(4,9073671090)],[],[(1,6101328908),(4,9073671090)],[],[(1,5433841250),(4,15546158748)],[],[(1,5433841250),(4,15546158748)],[]],[[],[],[],[],[],[],[],[]],[[],[],[],[(3,0)],[],[],[],[(3,0)]],[[],[],[],[],[],[],[],[]],[[],[],[],[(3,0)],[],[],[],[]],[[],[],[],[],[],[],[],[]],[[],[],[],[(3,0)],[],[],[],[]]]
def d34r20 : Sheet := [[[(1,2701165157604265),(5,15561783765863825),(6,54076657006262036),(13,72657856080269870)],[],[(1,1777987609539177),(5,289175762210759177),(6,1007943507672869120),(13,2134783994736832522)],[],[(1,5226388769011),(6,30293668020192),(13,32181773210794)],[],[(1,8097204019171),(6,80784612086394),(13,179050813894432)],[]],[[(1,47935200486),(6,259064799512)],[],[(1,47935200486),(6,259064799512)],[],[(2,0)],[],[(2,0)],[]],[[],[],[],[],[(1,6101328908),(6,24818671090)],[],[(1,6101328908),(6,24818671090)],[]],[[],[],[],[],[(1,6101328908),(6,24818671090)],[],[(1,6101328908),(6,24818671090)],[]],[[(1,1630515098),(6,8415484900)],[],[(1,1630515098),(6,8415484900)],[],[(2,0)],[],[(2,0)],[]],[[(1,1630515098),(6,8415484900)],[],[(1,1630515098),(6,8415484900)],[],[(2,0)],[],[(2,0)],[]],[[],[],[],[],[(1,6101328908),(6,24818671090)],[],[(1,6101328908),(6,24818671090)],[]],[[],[],[],[],[(1,6101328908),(6,24818671090)],[],[(1,6101328908),(6,24818671090)],[]],[[(1,1630515098),(6,8415484900)],[],[(1,1630515098),(6,8415484900)],[],[(2,0)],[],[(2,0)],[]],[[(1,1630515098),(6,8415484900)],[],[(1,1630515098),(6,8415484900)],[],[(2,0)],[],[],[]],[[],[(0,1165901412776),(5,1609321660889),(6,241566926332)],[],[(0,5406359777590),(5,4763599351074),(9,5621640871333)],[],[(0,1785868080570),(5,5836165147156),(6,4344006772271)],[],[(0,4947972558),(5,6980027440)]],[[],[(0,1218399921487),(5,1057709814858),(9,1314460263652)],[],[(0,1714997242),(9,11715002756)],[],[(0,11311188946),(5,15473811052)],[],[(0,480372872),(5,1259127126)]],[[],[(0,1785868080570),(5,5836165147156),(6,4344006772271)],[],[(0,4947972558),(5,6980027440)],[],[(0,1785868080570),(5,5836165147156),(6,4344006772271)],[],[(0,4947972558),(5,6980027440)]],[[],[(0,11311188946),(5,15473811052)],[],[(0,480372872),(5,1259127126)],[],[(0,11311188946),(5,15473811052)],[],[(0,480372872),(5,1259127126)]],[[],[(0,1904039751336),(5,1582659538078),(9,2265120710583)],[],[(0,756876706),(9,7798123292)],[],[(0,20504892992),(5,26995107006)],[],[(0,17097430018),(5,46412569980)]],[[],[(0,20504892992),(5,26995107006)],[],[(0,17097430018),(5,46412569980)],[],[(0,20504892992),(5,26995107006)],[],[(0,17097430018),(5,46412569980)]],[[],[],[],[],[],[],[],[]],[[],[],[],[],[],[],[],[]],[[],[],[],[],[(2,0)],[],[(2,0)],[]],[[],[],[],[],[(2,0)],[],[],[]],[[],[(0,8992460216),(5,12822539782)],[],[(0,5584997242),(5,17330002756)],[],[(0,8992460216),(5,12822539782)],[],[(0,728872872),(5,2253127126)]],[[],[],[],[],[(2,0)],[],[],[]],[[],[],[],[],[],[],[],[]],[[],[],[],[],[],[],[],[]],[[],[],[],[],[(2,0)],[],[(2,0)],[]],[[],[],[],[],[(2,0)],[],[],[]],[[],[],[],[],[],[],[],[]],[[],[],[],[],[(2,0)],[],[],[]]]
def d34r21 : Sheet := [[[(1,1040526687182476),(4,1665898694264700),(7,2306002665324874),(12,5707111993227946)],[(3,2230437981093668),(4,971154087410759),(8,2053633777456806),(12,606196784038763)],[(1,977001866430),(4,2615092491392),(7,1957485642175)],[(3,4208458260854),(4,2313071372741),(8,3526180366402)],[(1,3800189747219),(8,2208235347318),(12,15202784905460)],[(3,460043896),(8,1209956102)],[(1,23916555667958),(4,22568401241066),(8,14266043090973)],[(3,41970846),(8,78029152)]],[[(1,3693858314532),(4,7399768418648),(7,4278013266817)],[(3,4208458260854),(4,2313071372741),(8,3526180366402)],[(1,1548207943815),(4,5516653999042),(7,4825252057140)],[(3,4208458260854),(4,2313071372741),(8,3526180366402)],[(1,20590191890078),(4,14730961004726),(8,20321447105193)],[(3,41970846),(8,78029152)],[(1,11175091670),(4,14440908328)],[(3,41970846),(8,78029152)]],[[(1,4456711029772),(4,6954259363118),(7,2683569607107)],[(3,4208458260854),(4,2313071372741),(8,3526180366402)],[(1,1548207943815),(4,5516653999042),(7,4825252057140)],[(3,4208458260854),(4,2313071372741),(8,3526180366402)],[(1,17263828112198),(4,6893520768386),(8,26376851119413)],[(3,41970846),(8,78029152)],[(1,11175091670),(4,14440908328)],[(3,41970846),(8,78029152)]],[[(1,1548207943815),(4,5516653999042),(7,4825252057140)],[(3,4208458260854),(4,2313071372741),(8,3526180366402)],[(1,1548207943815),(4,5516653999042),(7,4825252057140)],[(3,4208458260854),(4,2313071372741),(8,3526180366402)],[(1,11175091670),(4,14440908328)],[(3,41970846),(8,78029152)],[(1,11175091670),(4,14440908328)],[(3,41970846),(8,78029152)]],[[(1,1611160618690),(4,2169583435862),(7,491735945445)],[(3,503987174099),(4,287384362118),(8,430698463780)],[(1,1550070156343),(4,5364083455994),(7,4538600387660)],[(3,503987174099),(4,287384362118),(8,430698463780)],[(1,5040725671632),(4,1109816108048),(8,9597858220317)],[(3,5433841250),(8,10576158748)],[(1,3629527720),(4,4762472278)],[(3,5433841250),(8,10576158748)]],[[(1,1550070156343),(4,5364083455994),(7,4538600387660)],[(3,503987174099),(4,287384362118),(8,430698463780)],[(1,1550070156343),(4,5364083455994),(7,4538600387660)],[(3,503987174099),(4,287384362118),(8,430698463780)],[(1,3629527720),(4,4762472278)],[(3,5433841250),(8,10576158748)],[(1,3629527720),(4,4762472278)],[(3,5433841250),(8,10576158748)]],[[(1,7794662975283),(4,23189931857900),(7,15871995166814)],[(3,12766512682952),(4,8929857585041),(8,12248159732004)],[(1,7794662975283),(4,23189931857900),(7,15871995166814)],[(3,12766512682952),(4,8929857585041),(8,12248159732004)],[(1,3968776302),(4,5648723696)],[(3,596710592),(8,1546089406)],[(1,3968776302),(4,5648723696)],[(3,596710592),(8,1546089406)]],[[],[],[],[(3,0)],[],[],[],[(3,0)]],[[],[(3,3532385746128),(4,14957750916180),(7,15282353337689)],[],[(0,155337690972),(4,4031717369816),(7,6232484939209)],[],[(3,3532385746128),(4,14957750916180),(7,15282353337689)],[],[(4,4947972558),(7,6980027440)]],[[],[(0,155337690972),(4,4031717369816),(7,6232484939209)],[],[(0,155337690972),(4,4031717369816),(7,6232484939209)],[],[(4,4947972558),(7,6980027440)],[],[(4,4947972558),(7,6980027440)]],[[],[(3,3532385746128),(4,14957750916180),(7,15282353337689)],[],[(4,4947972558),(7,6980027440)],[],[(3,3532385746128),(4,14957750916180),(7,15282353337689)],[],[(4,4947972558),(7,6980027440)]],[[],[(4,4947972558),(7,6980027440)],[],[(4,4947972558),(7,6980027440)],[],[(4,4947972558),(7,6980027440)],[],[(4,4947972558),(7,6980027440)]],[[],[(0,537463896918),(4,5108633776531),(7,8956957326548)],[],[(0,11311188946),(7,41423811052)],[],[(0,537463896918),(4,5108633776531),(7,8956957326548)],[],[(0,11311188946),(7,41423811052)]],[[],[(0,3144375569632),(7,11856747891497),(11,5773666538868)],[],[(3,0)],[],[(0,59679582),(7,273880416)],[],[(3,0)]],[[],[(0,537463896918),(4,5108633776531),(7,8956957326548)],[],[(0,11311188946),(7,41423811052)],[],[(0,537463896918),(4,5108633776531),(7,8956957326548)],[],[(0,11311188946),(7,41423811052)]],[[],[(0,59679582),(7,273880416)],[],[(3,0)],[],[(0,59679582),(7,273880416)],[],[(3,0)]],[[],[(3,3532385746128),(4,14957750916180),(7,15282353337689)],[],[(4,4947972558),(7,6980027440)],[],[(3,3532385746128),(4,14957750916180),(7,15282353337689)],[],[(4,4947972558),(7,6980027440)]],[[],[(4,4947972558),(7,6980027440)],[],[(4,4947972558),(7,6980027440)],[],[(4,4947972558),(7,6980027440)],[],[(4,4947972558),(7,6980027440)]],[[],[(3,3532385746128),(4,14957750916180),(7,15282353337689)],[],[(4,4947972558),(7,6980027440)],[],[(3,3532385746128),(4,14957750916180),(7,15282353337689)],[],[(4,4947972558),(7,6980027440)]],[[],[(4,4947972558),(7,6980027440)],[],[(4,4947972558),(7,6980027440)],[],[(4,4947972558),(7,6980027440)],[],[(4,4947972558),(7,6980027440)]],[[],[(0,537463896918),(4,5108633776531),(7,8956957326548)],[],[(0,11311188946),(7,41423811052)],[],[(0,537463896918),(4,5108633776531),(7,8956957326548)],[],[(0,11311188946),(7,41423811052)]],[[],[(0,59679582),(7,273880416)],[],[(3,0)],[],[(0,59679582),(7,273880416)],[],[(3,0)]],[[],[(0,537463896918),(4,5108633776531),(7,8956957326548)],[],[(0,11311188946),(7,41423811052)],[],[(0,537463896918),(4,5108633776531),(7,8956957326548)],[],[(0,11311188946),(7,41423811052)]],[[],[(0,59679582),(7,273880416)],[],[(3,0)],[],[(0,59679582),(7,273880416)],[],[]],[[],[(0,1351301846554),(4,21266779503743),(11,80396448649700)],[],[(0,4742504070),(11,41617495928)],[],[(0,1351301846554),(4,21266779503743),(11,80396448649700)],[],[(0,6834964330),(7,24275035668)]],[[],[(0,756876706),(11,7798123292)],[],[(3,0)],[],[(0,59679582),(7,249600416)],[],[(3,0)]],[[],[(0,1351301846554),(4,21266779503743),(11,80396448649700)],[],[(0,6834964330),(7,24275035668)],[],[(0,1351301846554),(4,21266779503743),(11,80396448649700)],[],[(0,6834964330),(7,24275035668)]],[[],[(0,59679582),(7,249600416)],[],[(3,0)],[],[(0,59679582),(7,249600416)],[],[(3,0)]],[[],[(0,1351301846554),(4,21266779503743),(11,80396448649700)],[],[(0,6834964330),(7,24275035668)],[],[(0,1351301846554),(4,21266779503743),(11,80396448649700)],[],[(0,6834964330),(7,24275035668)]],[[],[(0,59679582),(7,249600416)],[],[(3,0)],[],[(0,59679582),(7,249600416)],[],[(3,0)]],[[],[(0,1351301846554),(4,21266779503743),(11,80396448649700)],[],[(0,6834964330),(7,24275035668)],[],[(0,1351301846554),(4,21266779503743),(11,80396448649700)],[],[(0,6834964330),(7,24275035668)]],[[],[(0,59679582),(7,249600416)],[],[(3,0)],[],[(0,59679582),(7,249600416)],[],[]],[[],[(3,263651019040),(4,5738834406100),(7,8211524574857)],[],[(4,5554972558),(7,8387527440)],[],[(3,263651019040),(4,5738834406100),(7,8211524574857)],[],[(4,5554972558),(7,8387527440)]],[[],[(4,5554972558),(7,8387527440)],[],[(4,5554972558),(7,8387527440)],[],[(4,5554972558),(7,8387527440)],[],[(4,5554972558),(7,8387527440)]],[[],[(3,263651019040),(4,5738834406100),(7,8211524574857)],[],[(4,5554972558),(7,8387527440)],[],[(3,263651019040),(4,5738834406100),(7,8211524574857)],[],[(4,5554972558),(7,8387527440)]],[[],[(4,5554972558),(7,8387527440)],[],[(4,5554972558),(7,8387527440)],[],[(4,5554972558),(7,8387527440)],[],[(4,5554972558),(7,8387527440)]],[[],[(4,4020481066),(7,5919518932)],[],[(4,4020481066),(7,5919518932)],[],[(4,4020481066),(7,5919518932)],[],[(4,4020481066),(7,5919518932)]],[[],[(0,12399923190),(7,67120076808)],[],[(3,0)],[],[(0,12399923190),(7,67120076808)],[],[(3,0)]],[[],[(4,4020481066),(7,5919518932)],[],[(4,4020481066),(7,5919518932)],[],[(4,4020481066),(7,5919518932)],[],[(4,4020481066),(7,5919518932)]],[[],[(0,12399923190),(7,67120076808)],[],[(3,0)],[],[(0,12399923190),(7,67120076808)],[],[]],[[(1,8684360282222),(4,11599402117722),(8,2475207600053)],[],[(1,32707550810),(4,47342449188)],[],[(1,1636014258),(8,11065985740)],[],[(1,28732569980),(4,81137430018)],[]],[[(1,32707550810),(4,47342449188)],[],[(1,32707550810),(4,47342449188)],[],[(1,28732569980),(4,81137430018)],[],[(1,28732569980),(4,81137430018)],[]],[[(1,49921936),(4,78515562)],[],[(1,49921936),(4,78515562)],[],[(1,4130009146),(4,13169990852)],[],[(1,4130009146),(4,13169990852)],[]],[[],[],[],[(3,0)],[],[],[],[]],[[],[(0,1288444630078),(4,13815078549281),(11,76370666820638)],[],[(0,2997486738),(7,11912513260)],[],[(0,1288444630078),(4,13815078549281),(11,76370666820638)],[],[(0,2997486738),(7,11912513260)]],[[],[(0,12399923190),(7,61050076808)],[],[(3,0)],[],[(0,12399923190),(7,61050076808)],[],[(3,0)]],[[],[(0,1288444630078),(4,13815078549281),(11,76370666820638)],[],[(0,2997486738),(7,11912513260)],[],[(0,1288444630078),(4,13815078549281),(11,76370666820638)],[],[(0,2997486738),(7,11912513260)]],[[],[(0,12399923190),(7,61050076808)],[],[(3,0)],[],[(0,12399923190),(7,61050076808)],[],[]],[[],[],[],[],[],[],[],[]],[[],[(0,603731486),(11,28116268512)],[],[(3,0)],[],[(0,603731486),(11,28116268512)],[],[]],[[(1,12379095424),(4,17179945117),(7,2460959456)],[],[(1,8968433646136),(4,29679203533069),(7,22009872820792)],[],[(1,15577774818118),(4,15090152591838),(8,14200852590041)],[],[(1,7928515098),(4,11283484900)],[]],[[(1,8968433646136),(4,29679203533069),(7,22009872820792)],[],[(1,8968433646136),(4,29679203533069),(7,22009872820792)],[],[(1,7928515098),(4,11283484900)],[],[(1,7928515098),(4,11283484900)],[]],[[(1,10789140273816),(4,10423423604106),(8,9929076122075)],[],[(1,36175063152),(4,49944936846)],[],[(1,1789505750),(8,11352494248)],[],[(1,15425027440),(4,40609972558)],[]],[[(1,36175063152),(4,49944936846)],[],[(1,36175063152),(4,49944936846)],[],[(1,15425027440),(4,40609972558)],[],[(1,15425027440),(4,40609972558)],[]],[[],[],[],[],[],[],[],[]],[[],[],[],[(3,0)],[],[],[],[(3,0)]],[[],[],[],[],[],[],[],[]],[[],[],[],[(3,0)],[],[],[],[]],[[(1,1200101145902),(4,1151338923274),(8,1131459930821)],[],[(1,2515965446),(4,3344034552)],[],[(1,5480016412),(8,50289983586)],[],[(1,1369127126),(4,3737372872)],[]],[[(1,2515965446),(4,3344034552)],[],[(1,2515965446),(4,3344034552)],[],[(1,1369127126),(4,3737372872)],[],[(1,1369127126),(4,3737372872)],[]],[[(1,49921936),(4,71796812)],[],[(1,49921936),(4,71796812)],[],[(1,7810009146),(4,24209990852)],[],[(1,7810009146),(4,24209990852)],[]],[[],[],[],[(3,0)],[],[],[],[]],[[],[],[],[],[],[],[],[]],[[],[],[],[(3,0)],[],[],[],[(3,0)]],[[],[],[],[],[],[],[],[]],[[],[],[],[(3,0)],[],[],[],[]],[[],[],[],[],[],[],[],[]],[[],[],[],[(3,0)],[],[],[],[]]]
def layers34r0 : List Sheet := []
def layers34r1 : List Sheet := [d34r0]
def layers34r2 : List Sheet := [d34r0,d34r1]
def layers34r3 : List Sheet := [d34r0,d34r1,d34r2]
def layers34r4 : List Sheet := [d34r0,d34r1,d34r2,d34r3]
def layers34r5 : List Sheet := [d34r0,d34r1,d34r2,d34r3,d34r4]
def layers34r6 : List Sheet := [d34r0,d34r1,d34r2,d34r3,d34r4,d34r5]
def layers34r7 : List Sheet := [d34r0,d34r1,d34r2,d34r3,d34r4,d34r5,d34r6]
def layers34r8 : List Sheet := [d34r0,d34r1,d34r2,d34r3,d34r4,d34r5,d34r6,d34r7]
def layers34r9 : List Sheet := [d34r0,d34r1,d34r2,d34r3,d34r4,d34r5,d34r6,d34r7,d34r8]
def layers34r10 : List Sheet := [d34r0,d34r1,d34r2,d34r3,d34r4,d34r5,d34r6,d34r7,d34r8,d34r9]
def layers34r11 : List Sheet := [d34r0,d34r1,d34r2,d34r3,d34r4,d34r5,d34r6,d34r7,d34r8,d34r9,d34r10]
def layers34r12 : List Sheet := [d34r0,d34r1,d34r2,d34r3,d34r4,d34r5,d34r6,d34r7,d34r8,d34r9,d34r10,d34r11]
def layers34r13 : List Sheet := [d34r0,d34r1,d34r2,d34r3,d34r4,d34r5,d34r6,d34r7,d34r8,d34r9,d34r10,d34r11,d34r12]
def layers34r14 : List Sheet := [d34r0,d34r1,d34r2,d34r3,d34r4,d34r5,d34r6,d34r7,d34r8,d34r9,d34r10,d34r11,d34r12,d34r13]
def layers34r15 : List Sheet := [d34r0,d34r1,d34r2,d34r3,d34r4,d34r5,d34r6,d34r7,d34r8,d34r9,d34r10,d34r11,d34r12,d34r13,d34r14]
def layers34r16 : List Sheet := [d34r0,d34r1,d34r2,d34r3,d34r4,d34r5,d34r6,d34r7,d34r8,d34r9,d34r10,d34r11,d34r12,d34r13,d34r14,d34r15]
def layers34r17 : List Sheet := [d34r0,d34r1,d34r2,d34r3,d34r4,d34r5,d34r6,d34r7,d34r8,d34r9,d34r10,d34r11,d34r12,d34r13,d34r14,d34r15,d34r16]
def layers34r18 : List Sheet := [d34r0,d34r1,d34r2,d34r3,d34r4,d34r5,d34r6,d34r7,d34r8,d34r9,d34r10,d34r11,d34r12,d34r13,d34r14,d34r15,d34r16,d34r17]
def layers34r19 : List Sheet := [d34r0,d34r1,d34r2,d34r3,d34r4,d34r5,d34r6,d34r7,d34r8,d34r9,d34r10,d34r11,d34r12,d34r13,d34r14,d34r15,d34r16,d34r17,d34r18]
def layers34r20 : List Sheet := [d34r0,d34r1,d34r2,d34r3,d34r4,d34r5,d34r6,d34r7,d34r8,d34r9,d34r10,d34r11,d34r12,d34r13,d34r14,d34r15,d34r16,d34r17,d34r18,d34r19]
def layers34r21 : List Sheet := [d34r0,d34r1,d34r2,d34r3,d34r4,d34r5,d34r6,d34r7,d34r8,d34r9,d34r10,d34r11,d34r12,d34r13,d34r14,d34r15,d34r16,d34r17,d34r18,d34r19,d34r20]
def layers34r22 : List Sheet := [d34r0,d34r1,d34r2,d34r3,d34r4,d34r5,d34r6,d34r7,d34r8,d34r9,d34r10,d34r11,d34r12,d34r13,d34r14,d34r15,d34r16,d34r17,d34r18,d34r19,d34r20,d34r21]
end WidthTwo
end

-- CheckOrder34.lean
section

namespace WidthTwo
open Ch
set_option maxHeartbeats 200000000
set_option maxRecDepth 100000
theorem e34OK : smallOK 3488443 10000000 E34 layers34r16 layers34r16 = true := by decide +kernel
theorem e34Class : Classified 34 (Entry.value E34) (Entry.winners E34) := smallOK_sound e34OK

end WidthTwo
end

-- CheckOrder35.lean
section

namespace WidthTwo
open Ch
set_option maxHeartbeats 200000000
set_option maxRecDepth 100000
theorem e35OK : smallOK 3488443 10000000 E35 layers34r16 layers34r17 = true := by decide +kernel
theorem e35Class : Classified 35 (Entry.value E35) (Entry.winners E35) := smallOK_sound e35OK

end WidthTwo
end

-- CheckOrder36.lean
section

namespace WidthTwo
open Ch
set_option maxHeartbeats 200000000
set_option maxRecDepth 100000
theorem e36OK : smallOK 3488443 10000000 E36 layers34r17 layers34r17 = true := by decide +kernel
theorem e36Class : Classified 36 (Entry.value E36) (Entry.winners E36) := smallOK_sound e36OK

end WidthTwo
end

-- CheckOrder37.lean
section

namespace WidthTwo
open Ch
set_option maxHeartbeats 200000000
set_option maxRecDepth 100000
theorem e37OK : smallOK 3488443 10000000 E37 layers34r17 layers34r18 = true := by decide +kernel
theorem e37Class : Classified 37 (Entry.value E37) (Entry.winners E37) := smallOK_sound e37OK

end WidthTwo
end

-- CheckOrder38.lean
section

namespace WidthTwo
open Ch
set_option maxHeartbeats 200000000
set_option maxRecDepth 100000
theorem e38OK : smallOK 3488443 10000000 E38 layers34r18 layers34r18 = true := by decide +kernel
theorem e38Class : Classified 38 (Entry.value E38) (Entry.winners E38) := smallOK_sound e38OK

end WidthTwo
end

-- CheckOrder39.lean
section

namespace WidthTwo
open Ch
set_option maxHeartbeats 200000000
set_option maxRecDepth 100000
theorem e39OK : smallOK 3488443 10000000 E39 layers34r18 layers34r19 = true := by decide +kernel
theorem e39Class : Classified 39 (Entry.value E39) (Entry.winners E39) := smallOK_sound e39OK

end WidthTwo
end

-- CheckOrder40.lean
section

namespace WidthTwo
open Ch
set_option maxHeartbeats 200000000
set_option maxRecDepth 100000
theorem e40OK : smallOK 3488443 10000000 E40 layers34r19 layers34r19 = true := by decide +kernel
theorem e40Class : Classified 40 (Entry.value E40) (Entry.winners E40) := smallOK_sound e40OK

end WidthTwo
end

-- CheckOrder41.lean
section

namespace WidthTwo
open Ch
set_option maxHeartbeats 200000000
set_option maxRecDepth 100000
theorem e41OK : smallOK 3488443 10000000 E41 layers34r19 layers34r20 = true := by decide +kernel
theorem e41Class : Classified 41 (Entry.value E41) (Entry.winners E41) := smallOK_sound e41OK

end WidthTwo
end

-- CheckOrder42.lean
section

namespace WidthTwo
open Ch
set_option maxHeartbeats 200000000
set_option maxRecDepth 100000
theorem e42OK : smallOK 3488443 10000000 E42 layers34r20 layers34r20 = true := by decide +kernel
theorem e42Class : Classified 42 (Entry.value E42) (Entry.winners E42) := smallOK_sound e42OK

end WidthTwo
end

-- CheckOrder43.lean
section

namespace WidthTwo
open Ch
set_option maxHeartbeats 200000000
set_option maxRecDepth 100000
theorem e43OK : smallOK 3488443 10000000 E43 layers34r20 layers34r21 = true := by decide +kernel
theorem e43Class : Classified 43 (Entry.value E43) (Entry.winners E43) := smallOK_sound e43OK

end WidthTwo
end

-- CheckOrder44.lean
section

namespace WidthTwo
open Ch
set_option maxHeartbeats 200000000
set_option maxRecDepth 100000
theorem e44OK : smallOK 3488443 10000000 E44 layers34r21 layers34r21 = true := by decide +kernel
theorem e44Class : Classified 44 (Entry.value E44) (Entry.winners E44) := smallOK_sound e44OK

end WidthTwo
end

-- CheckOrder45.lean
section

namespace WidthTwo
open Ch
set_option maxHeartbeats 200000000
set_option maxRecDepth 100000
theorem e45OK : smallOK 3488443 10000000 E45 layers34r21 layers34r22 = true := by decide +kernel
theorem e45Class : Classified 45 (Entry.value E45) (Entry.winners E45) := smallOK_sound e45OK

end WidthTwo
end

-- CheckOrder46.lean
section

namespace WidthTwo
open Ch
set_option maxHeartbeats 200000000
set_option maxRecDepth 100000
theorem e46OK : smallOK 3488443 10000000 E46 layers34r22 layers34r22 = true := by decide +kernel
theorem e46Class : Classified 46 (Entry.value E46) (Entry.winners E46) := smallOK_sound e46OK

end WidthTwo
end

-- Band47.lean
section

namespace WidthTwo
open Ch
set_option maxHeartbeats 200000000
set_option maxRecDepth 100000
def d47r0 : Sheet := [[[],[],[],[],[(2,0)],[],[],[]]]
def d47r1 : Sheet := [[[(1,1302312),(4,1697686)],[],[(1,1302312),(4,1697686)],[],[(1,697686),(4,2302312)],[],[(1,0),(4,2)],[]],[[],[],[],[],[],[],[],[]]]
def d47r2 : Sheet := [[[(1,279182),(5,4650885),(6,7069930)],[],[(1,279182),(5,4650885),(6,7069930)],[],[(1,1302312),(6,4697686)],[],[(1,1302312),(6,4697686)],[]],[[(1,279182),(5,4650885),(6,7069930)],[],[(1,279182),(5,4650885),(6,7069930)],[],[(1,1302312),(6,4697686)],[],[(1,1302312),(6,4697686)],[]],[[(1,1906938),(6,8093060)],[],[(1,1906938),(6,8093060)],[],[(2,0)],[],[(2,0)],[]],[[(1,1906938),(6,8093060)],[],[(1,1906938),(6,8093060)],[],[(2,0)],[],[],[]],[[],[],[],[],[],[],[],[]],[[],[(0,1302312),(5,6697686)],[],[(5,0)],[],[(0,1302312),(5,6697686)],[],[]],[[(1,302312),(6,3697686)],[],[(1,302312),(6,3697686)],[],[(2,0)],[],[],[]]]
def d47r3 : Sheet := [[[],[],[],[],[],[(0,325442),(3,5627755),(8,23046800)],[],[(0,325442),(3,5627755),(8,23046800)]],[[],[],[],[(3,0)],[],[],[],[(3,0)]],[[],[(3,697686),(8,3302312)],[],[(3,697686),(8,3302312)],[],[(3,697686),(8,3302312)],[],[(3,697686),(8,3302312)]],[[],[],[],[(3,0)],[],[],[],[]]]
def d47r4 : Sheet := [[[],[(0,1534694),(5,2201541),(6,263762)],[],[(0,15814418),(5,19536858),(9,8648721)],[(2,1464763),(5,4953198),(10,14582036)],[(0,5443256),(5,18884349),(6,13672392)],[(2,1464763),(5,4953198),(10,14582036)],[(0,2902312),(5,4297686)]],[[],[(0,11628296),(5,14420126),(9,5951575)],[],[(0,68696),(5,331302)],[(2,1464763),(5,4953198),(10,14582036)],[(0,13116190),(5,18883808)],[(2,1464763),(5,4953198),(10,14582036)],[(0,1899228),(5,5100770)]],[[],[(0,1488434),(5,1860678),(9,650885)],[],[(0,3069930),(5,18930068)],[],[(0,11720816),(5,16279182)],[],[(0,4),(5,13)]],[[],[(0,11720816),(5,16279182)],[],[(0,4),(5,13)],[],[(0,11720816),(5,16279182)],[],[(0,4),(5,13)]],[[],[(0,1302312),(5,1947686)],[],[(0,2899228),(5,9100770)],[],[(0,1302312),(5,1947686)],[],[(0,2899228),(5,9100770)]],[[],[],[],[],[(2,0)],[],[],[]]]
def d47r5 : Sheet := [[[],[(3,273231),(4,17812254),(7,25914512)],[],[(4,2902312),(7,4297686)],[],[(3,273231),(4,17812254),(7,25914512)],[],[(4,2902312),(7,4297686)]],[[],[(4,2902312),(7,4297686)],[],[(4,2902312),(7,4297686)],[],[(4,2902312),(7,4297686)],[],[(4,2902312),(7,4297686)]],[[],[(4,13116190),(7,18883808)],[],[(4,13116190),(7,18883808)],[],[(4,13116190),(7,18883808)],[],[(4,13116190),(7,18883808)]],[[],[(0,4116190),(7,20883808)],[],[(3,0)],[],[(0,4116190),(7,20883808)],[],[(3,0)]],[[],[(0,13025834),(4,67714865),(7,143259298)],[],[(0,4837548),(7,17862842),(11,1299607)],[],[(0,13025834),(4,67714865),(7,143259298)],[],[(0,11720816),(7,44279182)]],[[],[(0,3069930),(7,18930068)],[],[(3,0)],[],[(0,4116190),(7,18883808)],[],[(3,0)]],[[],[(0,13025834),(4,67714865),(7,143259298)],[],[(0,11720816),(7,44279182)],[],[(0,13025834),(4,67714865),(7,143259298)],[],[(0,11720816),(7,44279182)]],[[],[(0,4116190),(7,18883808)],[],[(3,0)],[],[(0,4116190),(7,18883808)],[],[(3,0)]],[[],[(0,13025834),(4,67714865),(7,143259298)],[],[(0,11720816),(7,44279182)],[],[(0,13025834),(4,67714865),(7,143259298)],[],[(0,11720816),(7,44279182)]],[[],[(0,4116190),(7,18883808)],[],[(3,0)],[],[(0,4116190),(7,18883808)],[],[(3,0)]],[[],[(0,13025834),(4,67714865),(7,143259298)],[],[(0,11720816),(7,44279182)],[],[(0,13025834),(4,67714865),(7,143259298)],[],[(0,11720816),(7,44279182)]],[[],[(0,4116190),(7,18883808)],[],[(3,0)],[],[(0,4116190),(7,18883808)],[],[]],[[],[],[],[(0,1302312),(7,5447686)],[],[],[],[(0,1302312),(7,5447686)]],[[],[(0,6930068),(7,37069930)],[],[(3,0)],[],[(0,6930068),(7,37069930)],[],[(3,0)]],[[],[],[],[(0,1302312),(7,5447686)],[],[],[],[(0,1302312),(7,5447686)]],[[],[(0,6930068),(7,37069930)],[],[(3,0)],[],[(0,6930068),(7,37069930)],[],[]],[[],[(3,197686),(12,3802312)],[],[(3,197686),(12,3802312)],[],[(3,197686),(12,3802312)],[],[(3,197686),(12,3802312)]],[[],[],[],[(3,0)],[],[],[],[]]]
def d47r6 : Sheet := [[[(2,27579872),(5,18956580),(9,19463545)],[(0,11393750),(5,15503854),(6,3102393)],[(2,2899228),(9,6100770)],[(0,697686),(9,1702312)],[(2,27579872),(5,18956580),(9,19463545)],[(0,34889759),(5,105584200),(6,79526038)],[(2,2899228),(9,6100770)],[(0,2302312),(5,3097686)]],[[(2,27579872),(5,18956580),(9,19463545)],[(0,34889759),(5,105584200),(6,79526038)],[(2,2899228),(9,6100770)],[(0,2302312),(5,3097686)],[(2,27579872),(5,18956580),(9,19463545)],[(0,34889759),(5,105584200),(6,79526038)],[(2,2899228),(9,6100770)],[(0,2302312),(5,3097686)]],[[(2,67111862),(5,53708914),(9,53179221)],[(0,34423913),(5,93025834),(6,56550250)],[(2,6093060),(9,16906938)],[(0,2552312),(5,3697686)],[(2,67111862),(5,53708914),(9,53179221)],[(0,34423913),(5,93025834),(6,56550250)],[(2,6093060),(9,16906938)],[(0,2552312),(5,3697686)]],[[],[],[(1,40410388),(2,331250101),(9,1042339508)],[],[(2,0)],[],[(2,0)],[]],[[],[],[],[],[],[],[],[]],[[(1,116190),(14,27883808)],[],[(1,116190),(14,27883808)],[],[(2,0)],[],[],[]]]
def d47r7 : Sheet := [[[(1,176286756),(4,258168534),(8,17544707)],[],[(1,55999458),(4,84000540)],[(3,24361423),(4,138273772),(11,372364802)],[(1,222104962),(4,166347889),(8,1069547146)],[],[(1,50093060),(4,143906938)],[(4,4325442),(11,12674556)]],[[],[],[],[],[],[(0,737454),(3,16037603),(16,1326224940)],[],[(0,737454),(3,16037603),(16,1326224940)]],[[],[],[],[(3,0)],[],[],[],[(3,0)]],[[],[(3,279182),(16,25720816)],[],[(3,279182),(16,25720816)],[],[(3,279182),(16,25720816)],[],[(3,279182),(16,25720816)]],[[],[],[],[(3,0)],[],[],[],[]]]
def d47r8 : Sheet := [[[(1,181636145),(5,1013801488),(6,3483152500),(13,4865409863)],[],[(1,246794471),(5,8147521326),(6,29941471275),(13,66822212924)],[],[(1,38725552),(6,213899639),(13,219374806)],[],[(1,194315438),(6,1906852439),(13,4434832120)],[]],[[(1,3716190),(6,19483808)],[],[(1,3716190),(6,19483808)],[],[(2,0)],[],[(2,0)],[]],[[],[(0,248851348),(5,343161909),(6,51986740)],[],[(0,566536450),(5,488486394),(9,604977153)],[(2,829135),(5,2800838),(18,166570024)],[(0,29605488),(5,96510877),(6,71883632)],[(2,829135),(5,2800838),(18,166570024)],[(0,22920816),(5,32279182)]],[[],[(0,126983902),(5,107471388),(9,141544707)],[],[(0,7814418),(9,54185580)],[(2,829135),(5,2800838),(18,166570024)],[(0,104836466),(5,143163532)],[(2,829135),(5,2800838),(18,166570024)],[(0,8897686),(5,23302312)]],[[],[(0,195366966),(5,156341938),(9,244291093)],[],[(0,13675638),(9,144324360)],[],[(0,95068848),(5,124931150)],[],[(0,6600770),(5,17899228)]],[[],[(0,95068848),(5,124931150)],[],[(0,6600770),(5,17899228)],[],[(0,95068848),(5,124931150)],[],[(0,6600770),(5,17899228)]],[[],[(0,1302312),(5,1853936)],[],[(0,25814418),(5,80185580)],[],[(0,1302312),(5,1853936)],[],[(0,4499228),(5,13900770)]],[[],[],[],[],[(2,0)],[],[],[]]]
def d47r9 : Sheet := [[[],[(3,390268123),(4,1621065070),(7,1640666804)],[],[(0,20252682),(4,415569841),(7,656177474)],[],[(3,390268123),(4,1621065070),(7,1640666804)],[],[(4,22920816),(7,32279182)]],[[],[(0,20252682),(4,415569841),(7,656177474)],[],[(0,20252682),(4,415569841),(7,656177474)],[],[(4,22920816),(7,32279182)],[],[(4,22920816),(7,32279182)]],[[],[(0,453689686),(4,4413333735),(7,7684976576)],[],[(0,104836466),(7,383163532)],[],[(0,453689686),(4,4413333735),(7,7684976576)],[],[(0,104836466),(7,383163532)]],[[],[(0,320404162),(7,1172464727),(11,649131108)],[],[(3,0)],[],[(0,6925442),(7,31674556)],[],[(3,0)]],[[],[(0,121226554),(4,2367312893),(11,8615460550)],[],[(0,10745028),(11,96254970)],[],[(0,121226554),(4,2367312893),(11,8615460550)],[],[(0,95068848),(7,336931150)]],[[],[(0,13675638),(11,144324360)],[],[(3,0)],[],[(0,6925442),(7,28874556)],[],[(3,0)]],[[],[(0,121226554),(4,2367312893),(11,8615460550)],[],[(0,95068848),(7,336931150)],[],[(0,121226554),(4,2367312893),(11,8615460550)],[],[(0,95068848),(7,336931150)]],[[],[(0,6925442),(7,28874556)],[],[(3,0)],[],[(0,6925442),(7,28874556)],[],[(3,0)]],[[],[(0,121226554),(4,2367312893),(11,8615460550)],[],[(0,95068848),(7,336931150)],[],[(0,121226554),(4,2367312893),(11,8615460550)],[],[(0,95068848),(7,336931150)]],[[],[(0,6925442),(7,28874556)],[],[(3,0)],[],[(0,6925442),(7,28874556)],[],[(3,0)]],[[],[(0,121226554),(4,2367312893),(11,8615460550)],[],[(0,95068848),(7,336931150)],[],[(0,121226554),(4,2367312893),(11,8615460550)],[],[(0,95068848),(7,336931150)]],[[],[(0,6925442),(7,28874556)],[],[(3,0)],[],[(0,6925442),(7,28874556)],[],[]],[[],[(0,57676986),(4,782224550),(11,4091098461)],[],[(0,1302312),(7,5166436)],[],[(0,57676986),(4,782224550),(11,4091098461)],[],[(0,1302312),(7,5166436)]],[[],[(0,57533612),(7,282466386)],[],[(3,0)],[],[(0,57533612),(7,282466386)],[],[(3,0)]],[[],[(0,57676986),(4,782224550),(11,4091098461)],[],[(0,1302312),(7,5166436)],[],[(0,57676986),(4,782224550),(11,4091098461)],[],[(0,1302312),(7,5166436)]],[[],[(0,57533612),(7,282466386)],[],[(3,0)],[],[(0,57533612),(7,282466386)],[],[]],[[],[],[],[],[],[],[],[]],[[],[(0,5859596),(11,260140402)],[],[(3,0)],[],[(0,5859596),(11,260140402)],[],[]]]
def d47r10 : Sheet := [[[],[],[],[],[],[],[],[]],[[],[],[],[],[],[],[],[]],[[(1,230758),(22,449769240)],[],[(1,230758),(22,449769240)],[],[(2,0)],[],[(2,0)],[]],[[(1,230758),(22,449769240)],[],[(1,230758),(22,449769240)],[],[(2,0)],[],[],[]]]
def d47r11 : Sheet := [[[(1,2818044264),(4,3990753551),(7,505202182)],[(3,13524744),(4,5452250),(24,5813023003)],[(1,3571286808),(4,12214438484),(7,8930274705)],[(3,13524744),(4,5452250),(24,5813023003)],[(1,17659169970),(4,20485248510),(8,11391581517)],[(3,10186),(24,6927312)],[(1,103385580),(4,151014418)],[(3,10186),(24,6927312)]],[[(1,3571286808),(4,12214438484),(7,8930274705)],[(3,13524744),(4,5452250),(24,5813023003)],[(1,3571286808),(4,12214438484),(7,8930274705)],[(3,13524744),(4,5452250),(24,5813023003)],[(1,103385580),(4,151014418)],[(3,10186),(24,6927312)],[(1,103385580),(4,151014418)],[(3,10186),(24,6927312)]],[[(1,12796989267),(4,14916548172),(8,7884462558)],[(3,10186),(24,6927312)],[(1,234393750),(4,332606248)],[(3,10186),(24,6927312)],[(1,7165510854),(4,2439825865),(8,35020663278)],[(3,10186),(24,6927312)],[(1,903240),(4,2409258)],[(3,10186),(24,6927312)]],[[(1,234393750),(4,332606248)],[(3,10186),(24,6927312)],[(1,234393750),(4,332606248)],[(3,10186),(24,6927312)],[(1,903240),(4,2409258)],[(3,10186),(24,6927312)],[(1,903240),(4,2409258)],[(3,10186),(24,6927312)]],[[],[],[],[],[],[(3,466386),(24,417533612)],[],[(3,466386),(24,417533612)]],[[],[],[],[(3,0)],[],[],[],[(3,0)]],[[],[(3,466386),(24,417533612)],[],[(3,466386),(24,417533612)],[],[(3,466386),(24,417533612)],[],[(3,466386),(24,417533612)]],[[],[],[],[(3,0)],[],[],[],[]]]
def d47r12 : Sheet := [[[(5,11940881),(6,15561268),(26,1904497848)],[],[(5,11940881),(6,15561268),(26,1904497848)],[],[(5,30959701),(6,16939756),(26,19718100540)],[],[(5,30959701),(6,16939756),(26,19718100540)],[]],[[(5,11940881),(6,15561268),(26,1904497848)],[],[(5,11940881),(6,15561268),(26,1904497848)],[],[(5,30959701),(6,16939756),(26,19718100540)],[],[(5,30959701),(6,16939756),(26,19718100540)],[]],[[],[(0,172405438),(5,207930766),(9,85663793)],[],[(0,151824156),(9,1194175842)],[],[(0,725388340),(5,1024611658)],[],[(0,125897686),(5,351302312)]],[[],[(0,725388340),(5,1024611658)],[],[(0,125897686),(5,351302312)],[],[(0,725388340),(5,1024611658)],[],[(0,125897686),(5,351302312)]],[[],[(0,79441092),(5,122058906)],[],[(0,269814418),(5,854185580)],[],[(0,79441092),(5,122058906)],[],[(0,269814418),(5,854185580)]],[[],[],[],[],[(2,0)],[],[],[]]]
def d47r13 : Sheet := [[[],[(0,40374105),(4,656261162),(19,30913364730)],[],[(0,725388340),(7,2784611658)],[],[(0,40374105),(4,656261162),(19,30913364730)],[],[(0,725388340),(7,2784611658)]],[[],[(0,4916696816),(7,16688963760),(11,14948339421)],[],[(3,0)],[],[(0,4028190),(7,18963808)],[],[(3,0)]],[[],[(0,40374105),(4,656261162),(19,30913364730)],[],[(0,725388340),(7,2784611658)],[],[(0,40374105),(4,656261162),(19,30913364730)],[],[(0,725388340),(7,2784611658)]],[[],[(0,4028190),(7,18963808)],[],[(3,0)],[],[(0,4028190),(7,18963808)],[],[(3,0)]],[[],[(0,40374105),(4,656261162),(19,30913364730)],[],[(0,725388340),(7,2784611658)],[],[(0,40374105),(4,656261162),(19,30913364730)],[],[(0,725388340),(7,2784611658)]],[[],[(0,4028190),(7,18963808)],[],[(3,0)],[],[(0,4028190),(7,18963808)],[],[(3,0)]],[[],[(0,40374105),(4,656261162),(19,30913364730)],[],[(0,725388340),(7,2784611658)],[],[(0,40374105),(4,656261162),(19,30913364730)],[],[(0,725388340),(7,2784611658)]],[[],[(0,4028190),(7,18963808)],[],[(3,0)],[],[(0,4028190),(7,18963808)],[],[]],[[],[(0,15500123),(4,177131986),(19,11028867888)],[],[(0,79441092),(7,342058906)],[],[(0,15500123),(4,177131986),(19,11028867888)],[],[(0,79441092),(7,342058906)]],[[],[(0,206832138),(7,1161167860)],[],[(3,0)],[],[(0,206832138),(7,1161167860)],[],[(3,0)]],[[],[(0,15500123),(4,177131986),(19,11028867888)],[],[(0,79441092),(7,342058906)],[],[(0,15500123),(4,177131986),(19,11028867888)],[],[(0,79441092),(7,342058906)]],[[],[(0,206832138),(7,1161167860)],[],[(3,0)],[],[(0,206832138),(7,1161167860)],[],[]],[[],[],[],[],[],[],[],[]],[[],[(0,1949952),(19,1076050046)],[],[(3,0)],[],[(0,1949952),(19,1076050046)],[],[]]]
def d47r14 : Sheet := [[[],[],[],[],[],[],[],[]],[[],[],[],[],[],[],[],[]],[[(1,85486),(30,1859914512)],[],[(1,85486),(30,1859914512)],[],[(2,0)],[],[(2,0)],[]],[[(1,85486),(30,1859914512)],[],[(1,85486),(30,1859914512)],[],[(2,0)],[],[],[]]]
def d47r15 : Sheet := [[[(1,4340089510),(4,6091086102),(7,808824385)],[(3,44188182),(4,21224512),(32,192002587303)],[(1,63995325217),(4,216122652126),(7,159040022654)],[(3,44188182),(4,21224512),(32,192002587303)],[(1,276101630890),(4,301228265358),(8,203958103749)],[(3,58906),(32,458441092)],[(1,431867766),(4,624132232)],[(3,58906),(32,458441092)]],[[(1,63995325217),(4,216122652126),(7,159040022654)],[(3,44188182),(4,21224512),(32,192002587303)],[(1,63995325217),(4,216122652126),(7,159040022654)],[(3,44188182),(4,21224512),(32,192002587303)],[(1,431867766),(4,624132232)],[(3,58906),(32,458441092)],[(1,431867766),(4,624132232)],[(3,58906),(32,458441092)]],[[(1,65697820649),(4,71979479266),(8,47256700082)],[(3,58906),(32,458441092)],[(1,490822196),(4,688677802)],[(3,58906),(32,458441092)],[(1,185032326),(8,1044967672)],[(3,58906),(32,458441092)],[(1,5474790),(4,14525208)],[(3,58906),(32,458441092)]],[[(1,490822196),(4,688677802)],[(3,58906),(32,458441092)],[(1,490822196),(4,688677802)],[(3,58906),(32,458441092)],[(1,5474790),(4,14525208)],[(3,58906),(32,458441092)],[(1,5474790),(4,14525208)],[(3,58906),(32,458441092)]],[[],[],[],[],[],[(3,167860),(32,1722832138)],[],[(3,167860),(32,1722832138)]],[[],[],[],[(3,0)],[],[],[],[(3,0)]],[[],[(3,167860),(32,1722832138)],[],[(3,167860),(32,1722832138)],[],[(3,167860),(32,1722832138)],[],[(3,167860),(32,1722832138)]],[[],[],[],[(3,0)],[],[],[],[]]]
def d47r16 : Sheet := [[[(5,488067766),(6,752432232)],[],[(5,488067766),(6,752432232)],[],[(5,488067766),(6,752432232)],[],[(5,488067766),(6,752432232)],[]],[[(5,488067766),(6,752432232)],[],[(5,488067766),(6,752432232)],[],[(5,488067766),(6,752432232)],[],[(5,488067766),(6,752432232)],[]],[[],[(0,59254707046),(5,74101458064),(9,24993834887)],[],[(0,658926006),(9,4939073992)],[],[(0,595157040),(5,846842958)],[],[(0,2591814418),(5,7258185580)]],[[],[(0,595157040),(5,846842958)],[],[(0,2591814418),(5,7258185580)],[],[(0,595157040),(5,846842958)],[],[(0,2591814418),(5,7258185580)]],[[],[(0,217486270),(5,336513728)],[],[(0,123659136),(5,392340862)],[],[(0,217486270),(5,336513728)],[],[(0,123659136),(5,392340862)]],[[],[],[],[],[(2,0)],[],[],[]]]
def d47r17 : Sheet := [[[],[],[],[(0,595157040),(7,2303642958)],[],[],[],[(0,595157040),(7,2303642958)]],[[],[(0,32240266406),(7,123607464628),(11,72282268963)],[],[(3,0)],[],[(0,410967672),(7,1959832326)],[],[(3,0)]],[[],[],[],[(0,595157040),(7,2303642958)],[],[],[],[(0,595157040),(7,2303642958)]],[[],[(0,410967672),(7,1959832326)],[],[(3,0)],[],[(0,410967672),(7,1959832326)],[],[(3,0)]],[[],[],[],[(0,595157040),(7,2303642958)],[],[],[],[(0,595157040),(7,2303642958)]],[[],[(0,410967672),(7,1959832326)],[],[(3,0)],[],[(0,410967672),(7,1959832326)],[],[(3,0)]],[[],[],[],[(0,595157040),(7,2303642958)],[],[],[],[(0,595157040),(7,2303642958)]],[[],[(0,410967672),(7,1959832326)],[],[(3,0)],[],[(0,410967672),(7,1959832326)],[],[]],[[],[],[],[(0,217486270),(7,943513728)],[],[],[],[(0,217486270),(7,943513728)]],[[],[(0,140740700),(7,800259298)],[],[(3,0)],[],[(0,140740700),(7,800259298)],[],[(3,0)]],[[],[],[],[(0,217486270),(7,943513728)],[],[],[],[(0,217486270),(7,943513728)]],[[],[(0,140740700),(7,800259298)],[],[(3,0)],[],[(0,140740700),(7,800259298)],[],[]],[[],[(3,13728),(36,657486270)],[],[(3,13728),(36,657486270)],[],[(3,13728),(36,657486270)],[],[(3,13728),(36,657486270)]],[[],[],[],[(3,0)],[],[],[],[]]]
def d47r18 : Sheet := [[[(2,103907061133115),(5,55639512451870),(9,12938531186274),(13,152766411228737)],[(0,1330549430485103),(5,717438854228922),(6,11987709281101698),(13,33911820892184273)],[(2,206213931730),(9,399419372917),(13,458416695350)],[(0,1376819686),(13,8377180312)],[(2,112472773736),(5,75354875983),(9,65642350278)],[(0,190843446945416),(5,663761480089726),(6,597768161957629),(13,33965083007225)],[(2,1849859596),(9,3356140402)],[(0,465438784682),(5,395870102424),(9,323859112891)]],[[(2,112472773736),(5,75354875983),(9,65642350278)],[(0,20835470992),(5,44092189899),(6,27912339106)],[(2,1849859596),(9,3356140402)],[(0,769859590045),(5,408590604058),(9,944605805894)],[(2,112472773736),(5,75354875983),(9,65642350278)],[(0,124606770700),(5,432666177183),(6,380973052114)],[(2,1849859596),(9,3356140402)],[(0,6634193970),(5,8421806028)]],[[(2,112472773736),(5,75354875983),(9,65642350278)],[(0,97100858270),(5,154562959539),(6,65576182188)],[(2,1849859596),(9,3356140402)],[(0,304420805362),(5,12720501633),(9,620746693002)],[(2,112472773736),(5,75354875983),(9,65642350278)],[(0,124606770700),(5,432666177183),(6,380973052114)],[(2,1849859596),(9,3356140402)],[(0,6634193970),(5,8421806028)]],[[(2,112472773736),(5,75354875983),(9,65642350278)],[(0,124606770700),(5,432666177183),(6,380973052114)],[(2,1849859596),(9,3356140402)],[(0,6634193970),(5,8421806028)],[(2,112472773736),(5,75354875983),(9,65642350278)],[(0,124606770700),(5,432666177183),(6,380973052114)],[(2,1849859596),(9,3356140402)],[(0,6634193970),(5,8421806028)]],[[(2,970536668990),(5,671717314084),(9,574908016923)],[(0,426896821952),(5,575120827819),(6,143302350226)],[(2,2591814418),(9,4936185580)],[(0,4049737312),(9,9076262686)],[(2,970536668990),(5,671717314084),(9,574908016923)],[(0,248841738218),(5,840041898304),(6,715110363475)],[(2,2591814418),(9,4936185580)],[(0,4300812662),(5,5549187336)]],[[(2,970536668990),(5,671717314084),(9,574908016923)],[(0,248841738218),(5,840041898304),(6,715110363475)],[(2,2591814418),(9,4936185580)],[(0,4300812662),(5,5549187336)],[(2,970536668990),(5,671717314084),(9,574908016923)],[(0,248841738218),(5,840041898304),(6,715110363475)],[(2,2591814418),(9,4936185580)],[(0,4300812662),(5,5549187336)]],[[(2,780057764984),(5,642146356731),(9,502433878282)],[(0,123572072874),(5,362284907997),(6,250633019126)],[(2,3512761258),(9,8977238740)],[(0,1123157040),(5,1575242958)],[(2,780057764984),(5,642146356731),(9,502433878282)],[(0,123572072874),(5,362284907997),(6,250633019126)],[(2,3512761258),(9,8977238740)],[(0,1123157040),(5,1575242958)]],[[],[],[(1,2941033465301),(2,24909929239176),(9,74188363295520)],[],[(2,0)],[],[(2,0)],[]],[[(2,20707706885),(5,12288488446),(9,18990804666)],[(0,21701902898),(5,29554989859),(6,5503107240)],[(2,123659136),(9,263340862)],[(0,17708674022),(5,3388134646),(9,37457591329)],[(2,20707706885),(5,12288488446),(9,18990804666)],[(0,123863164334),(5,382085265057),(6,287301570606)],[(2,123659136),(9,263340862)],[(0,393486270),(5,535313728)]],[[(2,20707706885),(5,12288488446),(9,18990804666)],[(0,123863164334),(5,382085265057),(6,287301570606)],[(2,123659136),(9,263340862)],[(0,393486270),(5,535313728)],[(2,20707706885),(5,12288488446),(9,18990804666)],[(0,123863164334),(5,382085265057),(6,287301570606)],[(2,123659136),(9,263340862)],[(0,393486270),(5,535313728)]],[[(2,99452806421),(5,69881866084),(9,104511327492)],[],[(2,7386880),(9,20613118)],[],[(2,99452806421),(5,69881866084),(9,104511327492)],[],[(2,7386880),(9,20613118)],[]],[[],[],[],[],[(2,0)],[],[(2,0)],[]],[[],[],[],[],[],[],[],[]],[[(1,306),(38,185499692)],[],[(1,306),(38,185499692)],[],[(2,0)],[],[],[]]]
def d47r19 : Sheet := [[[(1,12134952571715),(4,18450799861218),(8,168303567064)],[],[(1,3660801842),(4,5584698156)],[(3,3834918905483),(4,20960444124918),(11,53336470969596)],[(1,7672681252826),(4,6167041705395),(8,35570181041776)],[],[(1,2647453590),(4,7647746408)],[(4,2438809150),(11,6775190848)]],[[(1,311791559817),(4,448166932404),(8,42429507776)],[],[(1,1220267280),(4,1814732718)],[],[(1,388324385506),(4,208446129844),(8,2044441484647)],[],[(1,1086768158),(4,3109231840)],[]],[[(1,1220267280),(4,1814732718)],[],[(1,1220267280),(4,1814732718)],[],[(1,1086768158),(4,3109231840)],[],[(1,1086768158),(4,3109231840)],[]],[[],[],[],[],[],[(0,975352),(3,23903438),(40,4957830121207)],[],[(0,975352),(3,23903438),(40,4957830121207)]],[[],[],[],[(3,0)],[],[],[],[(3,0)]],[[],[(3,4868),(40,1110995130)],[],[(3,4868),(40,1110995130)],[],[(3,4868),(40,1110995130)],[],[(3,4868),(40,1110995130)]],[[],[],[],[(3,0)],[],[],[],[]]]
def d47r20 : Sheet := [[[(1,3781725876646557),(5,21787865843546837),(6,75708786469980430),(13,101718068623826172)],[],[(1,355073052250801),(5,57838704621230801),(6,201589959968371988),(13,426952512804146406)],[],[(1,33720447867),(6,195448219626),(13,207617332504)],[],[(1,1619497639347),(6,16157046828054),(13,35809981532596)],[]],[[(1,9587069682),(6,51812930316)],[],[(1,9587069682),(6,51812930316)],[],[(2,0)],[],[(2,0)],[]],[[],[],[],[],[(1,1220267280),(6,4963732718)],[],[(1,1220267280),(6,4963732718)],[]],[[],[],[],[],[(1,1220267280),(6,4963732718)],[],[(1,1220267280),(6,4963732718)],[]],[[(1,326103990),(6,1683096008)],[],[(1,326103990),(6,1683096008)],[],[(2,0)],[],[(2,0)],[]],[[(1,326103990),(6,1683096008)],[],[(1,326103990),(6,1683096008)],[],[(2,0)],[],[(2,0)],[]],[[],[],[],[],[(1,1220267280),(6,4963732718)],[],[(1,1220267280),(6,4963732718)],[]],[[],[],[],[],[(1,1220267280),(6,4963732718)],[],[(1,1220267280),(6,4963732718)],[]],[[(1,326103990),(6,1683096008)],[],[(1,326103990),(6,1683096008)],[],[(2,0)],[],[(2,0)],[]],[[(1,326103990),(6,1683096008)],[],[(1,326103990),(6,1683096008)],[],[(2,0)],[],[],[]],[[],[(0,233184131292),(5,321864439009),(6,48309429696)],[],[(0,1081266041218),(5,952692702174),(9,1124361256605)],[(2,2346880),(5,8253134),(42,1245670199983)],[(0,357164030038),(5,1167228662712),(6,868815307247)],[(2,2346880),(5,8253134),(42,1245670199983)],[(0,141370732),(5,199429266)]],[[],[(0,243678280591),(5,211534945830),(9,262900773576)],[],[(0,342996886),(9,2343003112)],[(2,2346880),(5,8253134),(42,1245670199983)],[(0,2262239822),(5,3094760176)],[(2,2346880),(5,8253134),(42,1245670199983)],[(0,96074556),(5,251825442)]],[[],[(0,380803642332),(5,316516972810),(9,453043384855)],[],[(0,151373662),(9,1559626336)],[],[(0,4100983636),(5,5399016362)],[],[(0,1139828756),(5,3094171242)]],[[],[(0,4100983636),(5,5399016362)],[],[(0,1139828756),(5,3094171242)],[],[(0,4100983636),(5,5399016362)],[],[(0,1139828756),(5,3094171242)]],[[],[(0,1798494252),(5,2564505746)],[],[(0,1116996886),(5,3466003112)],[],[(0,1798494252),(5,2564505746)],[],[(0,48591518),(5,150208480)]],[[],[],[],[],[(2,0)],[],[],[]]]
def d47r21 : Sheet := [[[(1,208096564488592),(4,333166212134208),(7,461205352686374),(12,1141439878690822)],[(3,446083210394120),(4,194230570340839),(8,410707868784562),(12,121262876480475)],[(1,195406436778),(4,523018329236),(7,391491233983)],[(3,841699072194),(4,462639004477),(8,705203923326)],[(1,760027842979),(8,441593611970),(12,3040620545048)],[(3,276018118),(8,725981880)],[(1,4783290513730),(4,4513566136902),(8,2853343349365)],[(3,579197686),(8,1076802312)]],[[(1,738789503496),(4,1479953380940),(7,855585115561)],[(3,841699072194),(4,462639004477),(8,705203923326)],[(1,309633064743),(4,1103327033086),(7,965062702168)],[(3,841699072194),(4,462639004477),(8,705203923326)],[(1,4118016940810),(4,2946076163842),(8,4064426895345)],[(3,579197686),(8,1076802312)],[(1,2235019938),(4,2888180060)],[(3,579197686),(8,1076802312)]],[[(1,891359696656),(4,1390851774170),(7,536696529171)],[(3,841699072194),(4,462639004477),(8,705203923326)],[(1,309633064743),(4,1103327033086),(7,965062702168)],[(3,841699072194),(4,462639004477),(8,705203923326)],[(1,3452743367890),(4,1378586190782),(8,5275510441325)],[(3,579197686),(8,1076802312)],[(1,2235019938),(4,2888180060)],[(3,579197686),(8,1076802312)]],[[(1,309633064743),(4,1103327033086),(7,965062702168)],[(3,841699072194),(4,462639004477),(8,705203923326)],[(1,309633064743),(4,1103327033086),(7,965062702168)],[(3,841699072194),(4,462639004477),(8,705203923326)],[(1,2235019938),(4,2888180060)],[(3,579197686),(8,1076802312)],[(1,2235019938),(4,2888180060)],[(3,579197686),(8,1076802312)]],[[(1,322237701118),(4,433916722466),(7,98341576413)],[(3,100798356899),(4,57479865170),(8,86135777928)],[(1,310005740695),(4,1072812994454),(7,907732064848)],[(3,100798356899),(4,57479865170),(8,86135777928)],[(1,3024412622190),(4,665773336622),(8,5758854041185)],[(3,1086768158),(8,2115231840)],[(1,2177718166),(4,2857481832)],[(3,1086768158),(8,2115231840)]],[[(1,310005740695),(4,1072812994454),(7,907732064848)],[(3,100798356899),(4,57479865170),(8,86135777928)],[(1,310005740695),(4,1072812994454),(7,907732064848)],[(3,100798356899),(4,57479865170),(8,86135777928)],[(1,2177718166),(4,2857481832)],[(3,1086768158),(8,2115231840)],[(1,2177718166),(4,2857481832)],[(3,1086768158),(8,2115231840)]],[[(1,1558896697155),(4,4637969553008),(7,3174451749834)],[(3,2553331217276),(4,1786052285177),(8,2449522497544)],[(1,1558896697155),(4,4637969553008),(7,3174451749834)],[(3,2553331217276),(4,1786052285177),(8,2449522497544)],[(1,2381267280),(4,3389232718)],[(3,119342036),(8,309217962)],[(1,2381267280),(4,3389232718)],[(3,119342036),(8,309217962)]],[[],[],[],[(3,0)],[],[],[],[(3,0)]],[[],[(3,706557140260),(4,2991573409528),(7,3056367450209)],[],[(0,31095927456),(4,806290920652),(7,1246521151889)],[],[(3,706557140260),(4,2991573409528),(7,3056367450209)],[],[(4,141370732),(7,199429266)]],[[],[(0,31095927456),(4,806290920652),(7,1246521151889)],[],[(0,31095927456),(4,806290920652),(7,1246521151889)],[],[(4,141370732),(7,199429266)],[],[(4,141370732),(7,199429266)]],[[],[(0,107486798370),(4,1021739639587),(7,1791384562040)],[],[(0,2262239822),(7,8284760176)],[],[(0,107486798370),(4,1021739639587),(7,1791384562040)],[],[(0,2262239822),(7,8284760176)]],[[],[(0,628867489396),(7,2371261229681),(11,1154829280920)],[],[(3,0)],[],[(0,11935946),(7,54776052)],[],[(3,0)]],[[],[(0,270234173494),(4,4253430727295),(11,16079241099208)],[],[(0,948491538),(11,8323508460)],[],[(0,270234173494),(4,4253430727295),(11,16079241099208)],[],[(0,4100983636),(7,14565016362)]],[[],[(0,151373662),(11,1559626336)],[],[(3,0)],[],[(0,11935946),(7,49920052)],[],[(3,0)]],[[],[(0,270234173494),(4,4253430727295),(11,16079241099208)],[],[(0,4100983636),(7,14565016362)],[],[(0,270234173494),(4,4253430727295),(11,16079241099208)],[],[(0,4100983636),(7,14565016362)]],[[],[(0,11935946),(7,49920052)],[],[(3,0)],[],[(0,11935946),(7,49920052)],[],[(3,0)]],[[],[(0,270234173494),(4,4253430727295),(11,16079241099208)],[],[(0,4100983636),(7,14565016362)],[],[(0,270234173494),(4,4253430727295),(11,16079241099208)],[],[(0,4100983636),(7,14565016362)]],[[],[(0,11935946),(7,49920052)],[],[(3,0)],[],[(0,11935946),(7,49920052)],[],[(3,0)]],[[],[(0,270234173494),(4,4253430727295),(11,16079241099208)],[],[(0,4100983636),(7,14565016362)],[],[(0,270234173494),(4,4253430727295),(11,16079241099208)],[],[(0,4100983636),(7,14565016362)]],[[],[(0,11935946),(7,49920052)],[],[(3,0)],[],[(0,11935946),(7,49920052)],[],[]],[[],[(0,257665600810),(4,2763085819337),(11,15274086579850)],[],[(0,1798494252),(7,7147505746)],[],[(0,257665600810),(4,2763085819337),(11,15274086579850)],[],[(0,1798494252),(7,7147505746)]],[[],[(0,2479991618),(7,12210008380)],[],[(3,0)],[],[(0,2479991618),(7,12210008380)],[],[(3,0)]],[[],[(0,257665600810),(4,2763085819337),(11,15274086579850)],[],[(0,1798494252),(7,7147505746)],[],[(0,257665600810),(4,2763085819337),(11,15274086579850)],[],[(0,1798494252),(7,7147505746)]],[[],[(0,2479991618),(7,12210008380)],[],[(3,0)],[],[(0,2479991618),(7,12210008380)],[],[]],[[],[],[],[],[],[],[],[]],[[],[(0,120748682),(11,5623251316)],[],[(3,0)],[],[(0,120748682),(11,5623251316)],[],[]]]
def d47r22 : Sheet := [[[],[(0,8377362511842),(5,12419081678836),(9,540265809319)],[],[(0,10437924327116),(5,5498730685954),(9,54473454986927)],[],[(0,12737923452),(5,19192076546)],[],[(0,3813150276),(5,10952849722)]],[[],[(0,12737923452),(5,19192076546)],[],[(0,3813150276),(5,10952849722)],[],[(0,12737923452),(5,19192076546)],[],[(0,3813150276),(5,10952849722)]],[[],[],[],[],[],[],[],[]],[[],[],[],[],[],[],[],[]],[[],[],[],[],[(2,0)],[],[(2,0)],[]],[[],[],[],[],[(2,0)],[],[],[]]]
def d47r23 : Sheet := [[[],[],[],[],[],[],[],[]],[[],[(0,1684685408),(7,8898914590)],[],[(3,0)],[],[(0,1684685408),(7,8898914590)],[],[(3,0)]],[[],[],[],[],[],[],[],[]],[[],[(0,1684685408),(7,8898914590)],[],[(3,0)],[],[(0,1684685408),(7,8898914590)],[],[(3,0)]],[[],[],[],[],[],[],[],[]],[[],[(0,1684685408),(7,8898914590)],[],[(3,0)],[],[(0,1684685408),(7,8898914590)],[],[(3,0)]],[[],[],[],[],[],[],[],[]],[[],[(0,1684685408),(7,8898914590)],[],[(3,0)],[],[(0,1684685408),(7,8898914590)],[],[]],[[(1,10531893106564),(4,14911473862445),(7,1889645030988)],[],[(1,13363691129476),(4,45693776394389),(7,33413090476132)],[],[(1,32942020917138),(4,38166139303338),(8,21313883779521)],[],[(1,4470603112),(4,6528596886)],[]],[[(1,13363691129476),(4,45693776394389),(7,33413090476132)],[],[(1,13363691129476),(4,45693776394389),(7,33413090476132)],[],[(1,4470603112),(4,6528596886)],[],[(1,4470603112),(4,6528596886)],[]],[[(1,23864787924996),(4,27782876714646),(8,14753447360355)],[],[(1,20272512930),(4,28759487068)],[],[(1,26710131100414),(4,8861314722027),(8,131002272177556)],[],[(1,8748505746),(4,23332494252)],[]],[[(1,20272512930),(4,28759487068)],[],[(1,20272512930),(4,28759487068)],[],[(1,8748505746),(4,23332494252)],[],[(1,8748505746),(4,23332494252)],[]],[[],[],[],[],[],[],[],[]],[[],[],[],[(3,0)],[],[],[],[(3,0)]],[[],[],[],[],[],[],[],[]],[[],[],[],[(3,0)],[],[],[],[]],[[(1,2957510986570),(4,3479922825190),(8,1638602188237)],[],[(1,18192010296),(4,24875989702)],[],[(1,4147503830),(8,28874496168)],[],[(1,770825442),(4,2139074556)],[]],[[(1,18192010296),(4,24875989702)],[],[(1,18192010296),(4,24875989702)],[],[(1,770825442),(4,2139074556)],[],[(1,770825442),(4,2139074556)],[]],[[(1,1006687948),(4,1484937050)],[],[(1,1006687948),(4,1484937050)],[],[(1,4443835248),(4,13888164750)],[],[(1,4443835248),(4,13888164750)],[]],[[],[],[],[(3,0)],[],[],[],[]]]
def d47r24 : Sheet := [[[(2,61273018852467491),(5,25933724198850762),(9,61528436684256250),(13,9558568412425493)],[(0,6736598935353473),(5,10724609025600984),(6,15027350262828362),(13,37214751822217177)],[(2,429387790),(9,976112208)],[(0,20088519148333),(9,12297197083748),(13,78313023767916)],[(2,14085222842606),(5,6931514146279),(9,13401897011112)],[(0,2779192798436),(5,7369572254179),(6,5453466947382)],[(2,1626059136),(9,3035940862)],[(0,5043628460258),(5,4934272645884),(9,2778778893855)]],[[(2,429387790),(9,976112208)],[(0,33079912528842),(9,12727758587146),(13,153635742884009)],[(2,429387790),(9,976112208)],[(0,429387790),(9,9136862208)],[(2,1626059136),(9,3035940862)],[(0,26613846207896),(5,28002963937922),(9,9764613854179)],[(2,1626059136),(9,3035940862)],[(0,13584027536),(9,78531972462)]],[[(2,14085222842606),(5,6931514146279),(9,13401897011112)],[(0,6975101144516),(5,13904289453411),(6,7931865402070)],[(2,1626059136),(9,3035940862)],[(0,61260680773313),(5,47121253179850),(9,55852338046834)],[(2,14085222842606),(5,6931514146279),(9,13401897011112)],[(0,21129549825680),(5,76208859983715),(6,66754548190602)],[(2,1626059136),(9,3035940862)],[(0,29424393360),(5,38183606638)]],[[(2,1626059136),(9,3035940862)],[(0,43877574745481),(5,36217857683618),(9,34308167570898)],[(2,1626059136),(9,3035940862)],[(0,377251316),(9,2428811182)],[(2,1626059136),(9,3035940862)],[(0,27267145156),(5,34156854842)],[(2,1626059136),(9,3035940862)],[(0,3025259136),(5,7388340862)]],[[(2,14085222842606),(5,6931514146279),(9,13401897011112)],[(0,131122135814),(5,204209912475),(6,77449951708)],[(2,1626059136),(9,3035940862)],[(0,25955281551500),(5,12581344658655),(9,36400885789842)],[(2,14085222842606),(5,6931514146279),(9,13401897011112)],[(0,21129549825680),(5,76208859983715),(6,66754548190602)],[(2,1626059136),(9,3035940862)],[(0,29424393360),(5,38183606638)]],[[(2,1626059136),(9,3035940862)],[(0,17263728537584),(5,8214893745695),(9,24543553716718)],[(2,1626059136),(9,3035940862)],[(0,10560056750),(9,76911943248)],[(2,1626059136),(9,3035940862)],[(0,27267145156),(5,34156854842)],[(2,1626059136),(9,3035940862)],[(0,3025259136),(5,7388340862)]],[[(2,14085222842606),(5,6931514146279),(9,13401897011112)],[(0,21129549825680),(5,76208859983715),(6,66754548190602)],[(2,1626059136),(9,3035940862)],[(0,29424393360),(5,38183606638)],[(2,14085222842606),(5,6931514146279),(9,13401897011112)],[(0,21129549825680),(5,76208859983715),(6,66754548190602)],[(2,1626059136),(9,3035940862)],[(0,29424393360),(5,38183606638)]],[[(2,1626059136),(9,3035940862)],[(0,27267145156),(5,34156854842)],[(2,1626059136),(9,3035940862)],[(0,3025259136),(5,7388340862)],[(2,1626059136),(9,3035940862)],[(0,27267145156),(5,34156854842)],[(2,1626059136),(9,3035940862)],[(0,3025259136),(5,7388340862)]],[[(2,13471356773048),(5,6902974023610),(9,13101571203339)],[(0,9085034349698),(5,12234579343515),(6,2705226306784)],[(2,3813150276),(9,7454849722)],[(0,45818773954604),(5,15144428657935),(9,79556483387458)],[(2,13471356773048),(5,6902974023610),(9,13101571203339)],[(0,42349940349056),(5,148167573324502),(6,125484868326439)],[(2,3813150276),(9,7454849722)],[(0,57336801328),(5,75557198670)]],[[(2,3813150276),(9,7454849722)],[(0,28435667926772),(5,6411526832015),(9,55841819241210)],[(2,3813150276),(9,7454849722)],[(0,4524035678),(9,38050964320)],[(2,3813150276),(9,7454849722)],[(0,53022304920),(5,67503695078)],[(2,3813150276),(9,7454849722)],[(0,7311150276),(5,18335849722)]],[[(2,13471356773048),(5,6902974023610),(9,13101571203339)],[(0,42349940349056),(5,148167573324502),(6,125484868326439)],[(2,3813150276),(9,7454849722)],[(0,57336801328),(5,75557198670)],[(2,13471356773048),(5,6902974023610),(9,13101571203339)],[(0,42349940349056),(5,148167573324502),(6,125484868326439)],[(2,3813150276),(9,7454849722)],[(0,57336801328),(5,75557198670)]],[[(2,3813150276),(9,7454849722)],[(0,53022304920),(5,67503695078)],[(2,3813150276),(9,7454849722)],[(0,34711498402),(5,87240501596)],[(2,3813150276),(9,7454849722)],[(0,53022304920),(5,67503695078)],[(2,3813150276),(9,7454849722)],[(0,7311150276),(5,18335849722)]],[[(2,31735875831932),(5,20305451757855),(9,35059022410210)],[(0,21389005255100),(5,64069767590991),(6,43836081153906)],[(2,15753947238),(9,40912052760)],[(0,25105923452),(5,35870076546)],[(2,31735875831932),(5,20305451757855),(9,35059022410210)],[(0,21389005255100),(5,64069767590991),(6,43836081153906)],[(2,15753947238),(9,40912052760)],[(0,25105923452),(5,35870076546)]],[[(2,15753947238),(9,40912052760)],[(0,22948675248),(5,31843324750)],[(2,15753947238),(9,40912052760)],[(0,1379327198),(5,4171172800)],[(2,15753947238),(9,40912052760)],[(0,22948675248),(5,31843324750)],[(2,15753947238),(9,40912052760)],[(0,36741947238),(5,106198052760)]],[[],[],[],[],[(2,0)],[],[(2,0)],[]],[[],[],[],[],[(2,0)],[],[],[]],[[(2,1638623737643),(5,15964513055764),(6,20565851206590)],[],[(2,1638623737643),(5,15964513055764),(6,20565851206590)],[],[(5,4470603112),(6,6528596886)],[],[(5,4470603112),(6,6528596886)],[]],[[(2,1638623737643),(5,15964513055764),(6,20565851206590)],[],[(2,1638623737643),(5,15964513055764),(6,20565851206590)],[],[(5,4470603112),(6,6528596886)],[],[(5,4470603112),(6,6528596886)],[]],[[(5,4470603112),(6,6528596886)],[],[(5,4470603112),(6,6528596886)],[],[(5,4470603112),(6,6528596886)],[],[(5,4470603112),(6,6528596886)],[]],[[(5,4470603112),(6,6528596886)],[],[(5,4470603112),(6,6528596886)],[],[(5,4470603112),(6,6528596886)],[],[(5,4470603112),(6,6528596886)],[]],[[(2,1638623737643),(5,15964513055764),(6,20565851206590)],[],[(2,1638623737643),(5,15964513055764),(6,20565851206590)],[],[(5,4470603112),(6,6528596886)],[],[(5,4470603112),(6,6528596886)],[]],[[(2,1638623737643),(5,15964513055764),(6,20565851206590)],[],[(2,1638623737643),(5,15964513055764),(6,20565851206590)],[],[(5,4470603112),(6,6528596886)],[],[(5,4470603112),(6,6528596886)],[]],[[(5,4470603112),(6,6528596886)],[],[(5,4470603112),(6,6528596886)],[],[(5,4470603112),(6,6528596886)],[],[(5,4470603112),(6,6528596886)],[]],[[(5,4470603112),(6,6528596886)],[],[(5,4470603112),(6,6528596886)],[],[(5,4470603112),(6,6528596886)],[],[(5,4470603112),(6,6528596886)],[]],[[(5,20272512930),(6,28759487068)],[],[(5,20272512930),(6,28759487068)],[],[(5,20272512930),(6,28759487068)],[],[(5,20272512930),(6,28759487068)],[]],[[(5,20272512930),(6,28759487068)],[],[(5,20272512930),(6,28759487068)],[],[(5,20272512930),(6,28759487068)],[],[(5,20272512930),(6,28759487068)],[]],[[(1,6457004070),(6,31807995928)],[],[(1,6457004070),(6,31807995928)],[],[(2,0)],[],[(2,0)],[]],[[(1,6457004070),(6,31807995928)],[],[(1,6457004070),(6,31807995928)],[],[(2,0)],[],[(2,0)],[]],[[(5,20272512930),(6,28759487068)],[],[(5,20272512930),(6,28759487068)],[],[(5,20272512930),(6,28759487068)],[],[(5,20272512930),(6,28759487068)],[]],[[(5,20272512930),(6,28759487068)],[],[(5,20272512930),(6,28759487068)],[],[(5,20272512930),(6,28759487068)],[],[(5,20272512930),(6,28759487068)],[]],[[(1,6457004070),(6,31807995928)],[],[(1,6457004070),(6,31807995928)],[],[(2,0)],[],[(2,0)],[]],[[(1,6457004070),(6,31807995928)],[],[(1,6457004070),(6,31807995928)],[],[(2,0)],[],[],[]],[[],[],[],[],[],[],[],[]],[[],[],[],[],[],[],[],[]],[[],[],[],[],[],[],[],[]],[[],[],[],[],[],[],[],[]],[[],[(0,10007298700465),(5,12080035577332),(9,4954129722200)],[],[(0,938714182),(9,7375285816)],[],[(0,7838621946),(5,11073878052)],[],[(0,1360574556),(5,3796825442)]],[[],[(0,7838621946),(5,11073878052)],[],[(0,1360574556),(5,3796825442)],[],[(0,7838621946),(5,11073878052)],[],[(0,1360574556),(5,3796825442)]],[[],[],[],[],[],[],[],[]],[[],[],[],[],[],[],[],[]],[[(1,10829005028),(6,62498994970)],[],[(1,10829005028),(6,62498994970)],[],[(2,0)],[],[(2,0)],[]],[[(1,10829005028),(6,62498994970)],[],[(1,10829005028),(6,62498994970)],[],[(2,0)],[],[],[]],[[],[(0,13735495210),(5,21107504788)],[],[(0,11663996886),(5,36928003112)],[],[(0,13735495210),(5,21107504788)],[],[(0,11663996886),(5,36928003112)]],[[],[],[],[],[(2,0)],[],[],[]],[[(1,927925298104),(5,5419934355765),(6,10854484346128)],[],[(1,927925298104),(5,5419934355765),(6,10854484346128)],[],[(1,8570075649888),(6,29588054454182),(10,6425293895927)],[],[(1,18192010296),(6,67503989702)],[]],[[(1,927925298104),(5,5419934355765),(6,10854484346128)],[],[(1,927925298104),(5,5419934355765),(6,10854484346128)],[],[(1,18192010296),(6,67503989702)],[],[(1,18192010296),(6,67503989702)],[]],[[(1,5724732474470),(6,19697538673985),(10,18067790851542)],[],[(1,6457004070),(6,28825995928)],[],[(2,0)],[],[(2,0)],[]],[[(1,6457004070),(6,28825995928)],[],[(1,6457004070),(6,28825995928)],[],[(2,0)],[],[(2,0)],[]],[[(1,927925298104),(5,5419934355765),(6,10854484346128)],[],[(1,927925298104),(5,5419934355765),(6,10854484346128)],[],[(1,18192010296),(6,67503989702)],[],[(1,18192010296),(6,67503989702)],[]],[[(1,927925298104),(5,5419934355765),(6,10854484346128)],[],[(1,927925298104),(5,5419934355765),(6,10854484346128)],[],[(1,18192010296),(6,67503989702)],[],[(1,18192010296),(6,67503989702)],[]],[[(1,6457004070),(6,28825995928)],[],[(1,6457004070),(6,28825995928)],[],[(2,0)],[],[(2,0)],[]],[[(1,6457004070),(6,28825995928)],[],[(1,6457004070),(6,28825995928)],[],[(2,0)],[],[],[]],[[(1,7597356),(5,75872006),(50,321131424530635)],[],[(1,7597356),(5,75872006),(50,321131424530635)],[],[(1,1006687948),(6,4149187050)],[],[(1,1006687948),(6,4149187050)],[]],[[(1,7597356),(5,75872006),(50,321131424530635)],[],[(1,7597356),(5,75872006),(50,321131424530635)],[],[(1,1006687948),(6,4149187050)],[],[(1,1006687948),(6,4149187050)],[]],[[(1,10829005028),(6,56534994970)],[],[(1,10829005028),(6,56534994970)],[],[(2,0)],[],[(2,0)],[]],[[(1,10829005028),(6,56534994970)],[],[(1,10829005028),(6,56534994970)],[],[(2,0)],[],[],[]],[[],[],[],[],[],[],[],[]],[[(1,1436),(50,52220498562)],[],[(1,1436),(50,52220498562)],[],[(2,0)],[],[],[]]]
def d47r25 : Sheet := [[[(1,228978905335467),(4,336920005098306),(8,18176473566224)],[],[(1,16900115800),(4,25375384198)],[],[(1,141928162207608),(4,61150119778221),(8,769276822014168)],[],[(1,60601580138),(4,173786419860)],[]],[[(1,16900115800),(4,25375384198)],[],[(1,16900115800),(4,25375384198)],[],[(1,60601580138),(4,173786419860)],[],[(1,60601580138),(4,173786419860)],[]],[[(1,14886739902),(4,24296760096)],[],[(1,14886739902),(4,24296760096)],[],[(1,52548076546),(4,169471923452)],[],[(1,52548076546),(4,169471923452)],[]],[[],[(0,5407403258),(11,133784596740)],[],[(3,0)],[],[(0,5407403258),(11,133784596740)],[],[]],[[],[(4,1636555737946),(7,6644407357120),(8,5069651404931)],[],[(4,1636555737946),(7,6644407357120),(8,5069651404931)],[],[(7,2742043282),(8,3331956716)],[],[(7,2742043282),(8,3331956716)]],[[],[(4,1636555737946),(7,6644407357120),(8,5069651404931)],[],[(4,1636555737946),(7,6644407357120),(8,5069651404931)],[],[(7,2742043282),(8,3331956716)],[],[(7,2742043282),(8,3331956716)]],[[],[(7,2742043282),(8,3331956716)],[],[(7,2742043282),(8,3331956716)],[],[(7,2742043282),(8,3331956716)],[],[(7,2742043282),(8,3331956716)]],[[],[(7,2742043282),(8,3331956716)],[],[(7,2742043282),(8,3331956716)],[],[(7,2742043282),(8,3331956716)],[],[(7,2742043282),(8,3331956716)]],[[],[(7,6212753950),(8,8917246048)],[],[(7,6212753950),(8,8917246048)],[],[(7,6212753950),(8,8917246048)],[],[(7,6212753950),(8,8917246048)]],[[],[(0,870479568),(7,4593920430)],[],[(3,0)],[],[(0,870479568),(7,4593920430)],[],[(3,0)]],[[],[(7,6212753950),(8,8917246048)],[],[(7,6212753950),(8,8917246048)],[],[(7,6212753950),(8,8917246048)],[],[(7,6212753950),(8,8917246048)]],[[],[(0,870479568),(7,4593920430)],[],[(3,0)],[],[(0,870479568),(7,4593920430)],[],[(3,0)]],[[],[(7,2742043282),(8,3331956716)],[],[(7,2742043282),(8,3331956716)],[],[(7,2742043282),(8,3331956716)],[],[(7,2742043282),(8,3331956716)]],[[],[(7,2742043282),(8,3331956716)],[],[(7,2742043282),(8,3331956716)],[],[(7,2742043282),(8,3331956716)],[],[(7,2742043282),(8,3331956716)]],[[],[(7,2742043282),(8,3331956716)],[],[(7,2742043282),(8,3331956716)],[],[(7,2742043282),(8,3331956716)],[],[(7,2742043282),(8,3331956716)]],[[],[(7,2742043282),(8,3331956716)],[],[(7,2742043282),(8,3331956716)],[],[(7,2742043282),(8,3331956716)],[],[(7,2742043282),(8,3331956716)]],[[],[(7,6212753950),(8,8917246048)],[],[(7,6212753950),(8,8917246048)],[],[(7,6212753950),(8,8917246048)],[],[(7,6212753950),(8,8917246048)]],[[],[(0,870479568),(7,4593920430)],[],[(3,0)],[],[(0,870479568),(7,4593920430)],[],[(3,0)]],[[],[(7,6212753950),(8,8917246048)],[],[(7,6212753950),(8,8917246048)],[],[(7,6212753950),(8,8917246048)],[],[(7,6212753950),(8,8917246048)]],[[],[(0,870479568),(7,4593920430)],[],[(3,0)],[],[(0,870479568),(7,4593920430)],[],[]],[[],[(0,5923018568892),(4,17871242869003),(11,115543320562102)],[],[(0,7838621946),(7,30096378052)],[],[(0,5923018568892),(4,17871242869003),(11,115543320562102)],[],[(0,7838621946),(7,30096378052)]],[[],[(0,9220653477992),(7,31402098107673),(11,27843394414332)],[],[(3,0)],[],[(0,870479568),(7,4099200430)],[],[(3,0)]],[[],[(0,5923018568892),(4,17871242869003),(11,115543320562102)],[],[(0,7838621946),(7,30096378052)],[],[(0,5923018568892),(4,17871242869003),(11,115543320562102)],[],[(0,7838621946),(7,30096378052)]],[[],[(0,870479568),(7,4099200430)],[],[(3,0)],[],[(0,870479568),(7,4099200430)],[],[(3,0)]],[[],[(0,5923018568892),(4,17871242869003),(11,115543320562102)],[],[(0,7838621946),(7,30096378052)],[],[(0,5923018568892),(4,17871242869003),(11,115543320562102)],[],[(0,7838621946),(7,30096378052)]],[[],[(0,870479568),(7,4099200430)],[],[(3,0)],[],[(0,870479568),(7,4099200430)],[],[(3,0)]],[[],[(0,5923018568892),(4,17871242869003),(11,115543320562102)],[],[(0,7838621946),(7,30096378052)],[],[(0,5923018568892),(4,17871242869003),(11,115543320562102)],[],[(0,7838621946),(7,30096378052)]],[[],[(0,870479568),(7,4099200430)],[],[(3,0)],[],[(0,870479568),(7,4099200430)],[],[]],[[(1,4035403499258),(4,5768886715320),(7,890367785419)],[(3,18871273032017),(7,21649748848764),(8,64291766119216)],[(1,102428396872580),(4,679384246691575),(7,666155678435842)],[(3,18871273032017),(7,21649748848764),(8,64291766119216)],[(1,34778179333976),(4,17684044118724),(8,54962606547297)],[(3,5137336126),(8,10599663872)],[(1,18672130806),(4,27047869192)],[(3,5137336126),(8,10599663872)]],[[(1,102428396872580),(4,679384246691575),(7,666155678435842)],[(3,18871273032017),(7,21649748848764),(8,64291766119216)],[(1,102428396872580),(4,679384246691575),(7,666155678435842)],[(3,18871273032017),(7,21649748848764),(8,64291766119216)],[(1,18672130806),(4,27047869192)],[(3,5137336126),(8,10599663872)],[(1,18672130806),(4,27047869192)],[(3,5137336126),(8,10599663872)]],[[(1,36641766746756),(4,11650652063600),(8,72203779189641)],[(3,5137336126),(8,10599663872)],[(1,67330018438),(4,94455981560)],[(3,5137336126),(8,10599663872)],[(1,1718626256),(8,13411373742)],[(3,5137336126),(8,10599663872)],[(1,9720336126),(4,25342663872)],[(3,5137336126),(8,10599663872)]],[[(1,67330018438),(4,94455981560)],[(3,5137336126),(8,10599663872)],[(1,67330018438),(4,94455981560)],[(3,5137336126),(8,10599663872)],[(1,9720336126),(4,25342663872)],[(3,5137336126),(8,10599663872)],[(1,9720336126),(4,25342663872)],[(3,5137336126),(8,10599663872)]],[[],[(7,2277051316),(8,3178548682)],[],[(7,2277051316),(8,3178548682)],[],[(7,2277051316),(8,3178548682)],[],[(7,2277051316),(8,3178548682)]],[[],[],[],[(3,0)],[],[],[],[(3,0)]],[[],[(7,2277051316),(8,3178548682)],[],[(7,2277051316),(8,3178548682)],[],[(7,2277051316),(8,3178548682)],[],[(7,2277051316),(8,3178548682)]],[[],[],[],[(3,0)],[],[],[],[]],[[],[],[],[(0,13735495210),(7,59152504788)],[],[],[],[(0,13735495210),(7,59152504788)]],[[],[(0,17878491858),(7,100399508140)],[],[(3,0)],[],[(0,17878491858),(7,100399508140)],[],[(3,0)]],[[],[],[],[(0,13735495210),(7,59152504788)],[],[],[],[(0,13735495210),(7,59152504788)]],[[],[(0,17878491858),(7,100399508140)],[],[(3,0)],[],[(0,17878491858),(7,100399508140)],[],[]],[[],[],[],[],[],[],[],[]],[[],[],[],[(3,0)],[],[],[],[]],[[],[],[],[],[],[],[],[]],[[],[],[],[(3,0)],[],[],[],[(3,0)]],[[],[],[],[],[],[],[],[]],[[],[],[],[(3,0)],[],[],[],[]]]
def d47r26 : Sheet := [[[],[],[],[],[],[],[],[]],[[],[],[],[],[],[],[],[]],[[(1,6403695208),(6,33612304790)],[],[(1,6403695208),(6,33612304790)],[],[(2,0)],[],[(2,0)],[]],[[(1,6403695208),(6,33612304790)],[],[(1,6403695208),(6,33612304790)],[],[(2,0)],[],[(2,0)],[]],[[],[],[],[],[],[],[],[]],[[],[],[],[],[],[],[],[]],[[(1,6403695208),(6,33612304790)],[],[(1,6403695208),(6,33612304790)],[],[(2,0)],[],[(2,0)],[]],[[(1,6403695208),(6,33612304790)],[],[(1,6403695208),(6,33612304790)],[],[(2,0)],[],[],[]],[[],[],[],[],[],[],[],[]],[[],[],[],[],[],[],[],[]],[[(1,36772362870),(6,230971637128)],[],[(1,36772362870),(6,230971637128)],[],[(2,0)],[],[(2,0)],[]],[[(1,36772362870),(6,230971637128)],[],[(1,36772362870),(6,230971637128)],[],[(2,0)],[],[],[]],[[],[(0,49492478928),(9,144435521070)],[],[(0,7692499998),(9,83967500000)],[],[(0,49492478928),(9,144435521070)],[],[(0,89969985392),(5,247412014606)]],[[],[(0,49492478928),(9,144435521070)],[],[(0,89969985392),(5,247412014606)],[],[(0,49492478928),(9,144435521070)],[],[(0,89969985392),(5,247412014606)]],[[],[(0,45376491858),(5,68538508140)],[],[(0,38117245090),(5,120026754908)],[],[(0,45376491858),(5,68538508140)],[],[(0,38117245090),(5,120026754908)]],[[],[],[],[],[(2,0)],[],[],[]],[[(2,128065467423160),(5,78856291761596),(9,111088584815241)],[(0,127567791074724),(5,173677410800636),(6,32800502124637)],[(2,11663996886),(9,24780003112)],[(0,330756761989410),(5,36998367065190),(9,741891566945397)],[(2,128065467423160),(5,78856291761596),(9,111088584815241)],[(0,246097111467513),(5,756282647976614),(6,568891206555870)],[(2,11663996886),(9,24780003112)],[(0,24734695210),(5,33575704788)]],[[(2,128065467423160),(5,78856291761596),(9,111088584815241)],[(0,246097111467513),(5,756282647976614),(6,568891206555870)],[(2,11663996886),(9,24780003112)],[(0,24734695210),(5,33575704788)],[(2,128065467423160),(5,78856291761596),(9,111088584815241)],[(0,246097111467513),(5,756282647976614),(6,568891206555870)],[(2,11663996886),(9,24780003112)],[(0,24734695210),(5,33575704788)]],[[(2,411374657367848),(5,298718663463697),(9,407012625168452)],[],[(2,32920492336),(9,91761507662)],[],[(2,411374657367848),(5,298718663463697),(9,407012625168452)],[],[(2,32920492336),(9,91761507662)],[]],[[],[],[],[],[(2,0)],[],[(2,0)],[]],[[],[],[],[],[],[],[],[]],[[],[],[],[],[],[],[],[]],[[],[],[],[],[(2,0)],[],[(2,0)],[]],[[],[],[],[],[(2,0)],[],[],[]],[[],[],[],[],[],[],[],[]],[[],[],[],[],[(2,0)],[],[],[]],[[],[(0,113040217217424),(5,159374995443203),(6,20630973339370)],[],[(0,682446283454370),(5,770056057076046),(9,469262235469581)],[],[(0,147117086834436),(5,500212303281260),(6,366895029884301)],[],[(0,4170239568),(5,6060480430)]],[[],[(0,491239009598091),(5,556946339814348),(9,325461592587558)],[],[(0,271532470473402),(5,39160018069033),(9,1432217233457562)],[],[(0,47331745330),(5,66803254668)],[],[(0,727830292),(5,1936419706)]],[[],[(0,147117086834436),(5,500212303281260),(6,366895029884301)],[],[(0,4170239568),(5,6060480430)],[],[(0,147117086834436),(5,500212303281260),(6,366895029884301)],[],[(0,4170239568),(5,6060480430)]],[[],[(0,47331745330),(5,66803254668)],[],[(0,727830292),(5,1936419706)],[],[(0,47331745330),(5,66803254668)],[],[(0,727830292),(5,1936419706)]],[[],[(0,300031735741812),(5,343836622552650),(9,181660949705535)],[],[(0,17698556),(9,129051442)],[],[(0,85070992098),(5,115701007900)],[],[(0,71924494252),(5,198973505746)]],[[],[(0,85070992098),(5,115701007900)],[],[(0,71924494252),(5,198973505746)],[],[(0,85070992098),(5,115701007900)],[],[(0,71924494252),(5,198973505746)]],[[],[],[],[],[],[],[],[]],[[],[],[],[],[],[],[],[]],[[],[],[],[],[(2,0)],[],[(2,0)],[]],[[],[],[],[],[(2,0)],[],[],[]],[[],[(0,37609497126),(5,55211502872)],[],[(0,2586354016),(5,8070645982)],[],[(0,37609497126),(5,55211502872)],[],[(0,2586354016),(5,8070645982)]],[[],[],[],[],[(2,0)],[],[],[]]]
def layers47r0 : List Sheet := []
def layers47r1 : List Sheet := [d47r0]
def layers47r2 : List Sheet := [d47r0,d47r1]
def layers47r3 : List Sheet := [d47r0,d47r1,d47r2]
def layers47r4 : List Sheet := [d47r0,d47r1,d47r2,d47r3]
def layers47r5 : List Sheet := [d47r0,d47r1,d47r2,d47r3,d47r4]
def layers47r6 : List Sheet := [d47r0,d47r1,d47r2,d47r3,d47r4,d47r5]
def layers47r7 : List Sheet := [d47r0,d47r1,d47r2,d47r3,d47r4,d47r5,d47r6]
def layers47r8 : List Sheet := [d47r0,d47r1,d47r2,d47r3,d47r4,d47r5,d47r6,d47r7]
def layers47r9 : List Sheet := [d47r0,d47r1,d47r2,d47r3,d47r4,d47r5,d47r6,d47r7,d47r8]
def layers47r10 : List Sheet := [d47r0,d47r1,d47r2,d47r3,d47r4,d47r5,d47r6,d47r7,d47r8,d47r9]
def layers47r11 : List Sheet := [d47r0,d47r1,d47r2,d47r3,d47r4,d47r5,d47r6,d47r7,d47r8,d47r9,d47r10]
def layers47r12 : List Sheet := [d47r0,d47r1,d47r2,d47r3,d47r4,d47r5,d47r6,d47r7,d47r8,d47r9,d47r10,d47r11]
def layers47r13 : List Sheet := [d47r0,d47r1,d47r2,d47r3,d47r4,d47r5,d47r6,d47r7,d47r8,d47r9,d47r10,d47r11,d47r12]
def layers47r14 : List Sheet := [d47r0,d47r1,d47r2,d47r3,d47r4,d47r5,d47r6,d47r7,d47r8,d47r9,d47r10,d47r11,d47r12,d47r13]
def layers47r15 : List Sheet := [d47r0,d47r1,d47r2,d47r3,d47r4,d47r5,d47r6,d47r7,d47r8,d47r9,d47r10,d47r11,d47r12,d47r13,d47r14]
def layers47r16 : List Sheet := [d47r0,d47r1,d47r2,d47r3,d47r4,d47r5,d47r6,d47r7,d47r8,d47r9,d47r10,d47r11,d47r12,d47r13,d47r14,d47r15]
def layers47r17 : List Sheet := [d47r0,d47r1,d47r2,d47r3,d47r4,d47r5,d47r6,d47r7,d47r8,d47r9,d47r10,d47r11,d47r12,d47r13,d47r14,d47r15,d47r16]
def layers47r18 : List Sheet := [d47r0,d47r1,d47r2,d47r3,d47r4,d47r5,d47r6,d47r7,d47r8,d47r9,d47r10,d47r11,d47r12,d47r13,d47r14,d47r15,d47r16,d47r17]
def layers47r19 : List Sheet := [d47r0,d47r1,d47r2,d47r3,d47r4,d47r5,d47r6,d47r7,d47r8,d47r9,d47r10,d47r11,d47r12,d47r13,d47r14,d47r15,d47r16,d47r17,d47r18]
def layers47r20 : List Sheet := [d47r0,d47r1,d47r2,d47r3,d47r4,d47r5,d47r6,d47r7,d47r8,d47r9,d47r10,d47r11,d47r12,d47r13,d47r14,d47r15,d47r16,d47r17,d47r18,d47r19]
def layers47r21 : List Sheet := [d47r0,d47r1,d47r2,d47r3,d47r4,d47r5,d47r6,d47r7,d47r8,d47r9,d47r10,d47r11,d47r12,d47r13,d47r14,d47r15,d47r16,d47r17,d47r18,d47r19,d47r20]
def layers47r22 : List Sheet := [d47r0,d47r1,d47r2,d47r3,d47r4,d47r5,d47r6,d47r7,d47r8,d47r9,d47r10,d47r11,d47r12,d47r13,d47r14,d47r15,d47r16,d47r17,d47r18,d47r19,d47r20,d47r21]
def layers47r23 : List Sheet := [d47r0,d47r1,d47r2,d47r3,d47r4,d47r5,d47r6,d47r7,d47r8,d47r9,d47r10,d47r11,d47r12,d47r13,d47r14,d47r15,d47r16,d47r17,d47r18,d47r19,d47r20,d47r21,d47r22]
def layers47r24 : List Sheet := [d47r0,d47r1,d47r2,d47r3,d47r4,d47r5,d47r6,d47r7,d47r8,d47r9,d47r10,d47r11,d47r12,d47r13,d47r14,d47r15,d47r16,d47r17,d47r18,d47r19,d47r20,d47r21,d47r22,d47r23]
def layers47r25 : List Sheet := [d47r0,d47r1,d47r2,d47r3,d47r4,d47r5,d47r6,d47r7,d47r8,d47r9,d47r10,d47r11,d47r12,d47r13,d47r14,d47r15,d47r16,d47r17,d47r18,d47r19,d47r20,d47r21,d47r22,d47r23,d47r24]
def layers47r26 : List Sheet := [d47r0,d47r1,d47r2,d47r3,d47r4,d47r5,d47r6,d47r7,d47r8,d47r9,d47r10,d47r11,d47r12,d47r13,d47r14,d47r15,d47r16,d47r17,d47r18,d47r19,d47r20,d47r21,d47r22,d47r23,d47r24,d47r25]
def layers47r27 : List Sheet := [d47r0,d47r1,d47r2,d47r3,d47r4,d47r5,d47r6,d47r7,d47r8,d47r9,d47r10,d47r11,d47r12,d47r13,d47r14,d47r15,d47r16,d47r17,d47r18,d47r19,d47r20,d47r21,d47r22,d47r23,d47r24,d47r25,d47r26]
end WidthTwo
end

-- CheckOrder47.lean
section

namespace WidthTwo
open Ch
set_option maxHeartbeats 200000000
set_option maxRecDepth 100000
theorem e47OK : smallOK 3488435 10000000 E47 layers47r22 layers47r23 = true := by decide +kernel
theorem e47Class : Classified 47 (Entry.value E47) (Entry.winners E47) := smallOK_sound e47OK

end WidthTwo
end

-- CheckOrder48.lean
section

namespace WidthTwo
open Ch
set_option maxHeartbeats 200000000
set_option maxRecDepth 100000
theorem e48OK : smallOK 3488435 10000000 E48 layers47r23 layers47r23 = true := by decide +kernel
theorem e48Class : Classified 48 (Entry.value E48) (Entry.winners E48) := smallOK_sound e48OK

end WidthTwo
end

-- CheckOrder49.lean
section

namespace WidthTwo
open Ch
set_option maxHeartbeats 200000000
set_option maxRecDepth 100000
theorem e49OK : smallOK 3488435 10000000 E49 layers47r23 layers47r24 = true := by decide +kernel
theorem e49Class : Classified 49 (Entry.value E49) (Entry.winners E49) := smallOK_sound e49OK

end WidthTwo
end

-- CheckOrder50.lean
section

namespace WidthTwo
open Ch
set_option maxHeartbeats 200000000
set_option maxRecDepth 100000
theorem e50OK : smallOK 3488435 10000000 E50 layers47r24 layers47r24 = true := by decide +kernel
theorem e50Class : Classified 50 (Entry.value E50) (Entry.winners E50) := smallOK_sound e50OK

end WidthTwo
end

-- CheckOrder51.lean
section

namespace WidthTwo
open Ch
set_option maxHeartbeats 200000000
set_option maxRecDepth 100000
theorem e51OK : smallOK 3488435 10000000 E51 layers47r24 layers47r25 = true := by decide +kernel
theorem e51Class : Classified 51 (Entry.value E51) (Entry.winners E51) := smallOK_sound e51OK

end WidthTwo
end

-- CheckOrder52.lean
section

namespace WidthTwo
open Ch
set_option maxHeartbeats 200000000
set_option maxRecDepth 100000
theorem e52OK : smallOK 3488435 10000000 E52 layers47r25 layers47r25 = true := by decide +kernel
theorem e52Class : Classified 52 (Entry.value E52) (Entry.winners E52) := smallOK_sound e52OK

end WidthTwo
end

-- CheckOrder53.lean
section

namespace WidthTwo
open Ch
set_option maxHeartbeats 200000000
set_option maxRecDepth 100000
theorem e53OK : smallOK 3488435 10000000 E53 layers47r25 layers47r26 = true := by decide +kernel
theorem e53Class : Classified 53 (Entry.value E53) (Entry.winners E53) := smallOK_sound e53OK

end WidthTwo
end

-- CheckOrder54.lean
section

namespace WidthTwo
open Ch
set_option maxHeartbeats 200000000
set_option maxRecDepth 100000
theorem e54OK : smallOK 3488435 10000000 E54 layers47r26 layers47r26 = true := by decide +kernel
theorem e54Class : Classified 54 (Entry.value E54) (Entry.winners E54) := smallOK_sound e54OK

end WidthTwo
end

-- CheckOrder55.lean
section

namespace WidthTwo
open Ch
set_option maxHeartbeats 200000000
set_option maxRecDepth 100000
theorem e55OK : smallOK 3488435 10000000 E55 layers47r26 layers47r27 = true := by decide +kernel
theorem e55Class : Classified 55 (Entry.value E55) (Entry.winners E55) := smallOK_sound e55OK

end WidthTwo
end

-- CheckOrder56.lean
section

namespace WidthTwo
open Ch
set_option maxHeartbeats 200000000
set_option maxRecDepth 100000
theorem e56OK : smallOK 3488435 10000000 E56 layers47r27 layers47r27 = true := by decide +kernel
theorem e56Class : Classified 56 (Entry.value E56) (Entry.winners E56) := smallOK_sound e56OK

end WidthTwo
end

-- SmallCertified.lean
section























































namespace WidthTwo
open Ch
set_option maxHeartbeats 200000000
set_option maxRecDepth 100000
theorem small_minima (n : ℕ) (hl : 2 ≤ n) (hu : n ≤ 56) :
    Classified n (smallEntry n).value (smallEntry n).winners := by
  interval_cases n
  · simpa [smallEntry,E2,Entry.value] using two_classified
  · exact e3Class
  · exact e4Class
  · exact e5Class
  · exact e6Class
  · exact e7Class
  · exact e8Class
  · exact e9Class
  · exact e10Class
  · exact e11Class
  · exact e12Class
  · exact e13Class
  · exact e14Class
  · exact e15Class
  · exact e16Class
  · exact e17Class
  · exact e18Class
  · exact e19Class
  · exact e20Class
  · exact e21Class
  · exact e22Class
  · exact e23Class
  · exact e24Class
  · exact e25Class
  · exact e26Class
  · exact e27Class
  · exact e28Class
  · exact e29Class
  · exact e30Class
  · exact e31Class
  · exact e32Class
  · exact e33Class
  · exact e34Class
  · exact e35Class
  · exact e36Class
  · exact e37Class
  · exact e38Class
  · exact e39Class
  · exact e40Class
  · exact e41Class
  · exact e42Class
  · exact e43Class
  · exact e44Class
  · exact e45Class
  · exact e46Class
  · exact e47Class
  · exact e48Class
  · exact e49Class
  · exact e50Class
  · exact e51Class
  · exact e52Class
  · exact e53Class
  · exact e54Class
  · exact e55Class
  · exact e56Class

end WidthTwo
end

-- Matrix.lean
section


namespace WidthTwo
open Ch
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1500000

structure Block where
  a : ℕ
  b : ℕ
  c : ℕ
  d : ℕ
  deriving Repr, DecidableEq, Inhabited

def Block.transpose (M : Block) := Block.mk M.a M.c M.b M.d

def aligned (w : Word) (s : Bool) (M : Block) : Bool :=
  decide (orient s (run w [1,0]) = [M.a,M.c]) &&
  decide (orient s (run w [0,1]) = [M.b,M.d])

theorem Mix.basis (p q : ℕ) : Mix p q 1 ⟨[1,0],[0,1]⟩ [p,q] := by
  refine ⟨by decide, ⟨rfl,rfl⟩, ?_⟩
  intro i
  by_cases h : i = 0
  · subst i; simp
  by_cases h₁ : i = 1
  · subst i; simp [val]
  have he (a b : ℕ) : val [a,b] i = 0 := val_out (by simp; omega)
  simp [he]

def Span.along (v : Span) (w : Word) : Span := ⟨run w v.lo,run w v.hi⟩

theorem Mix.along {l r t : ℕ} {x : Span} {v : V} (h : Mix l r t x v) (w : Word) :
    Mix l r t (x.along w) (run w v) := by
  induction w generalizing x v with
  | nil => exact h
  | cons c w ih => exact ih (h.move c)

theorem aligned_formula {w : Word} {s : Bool} {M : Block} (hm : aligned w s M = true)
    (p q : ℕ) :
    orient s (run w [p,q]) = [M.a*p + M.b*q,M.c*p + M.d*q] := by
  simp only [aligned,Bool.and_eq_true,decide_eq_true_eq] at hm
  have h := ((Mix.basis p q).along w).orientBy s
  have hlen := h.size.1.symm
  simp only [Span.orientBy,Span.along,hm.1,List.length_cons,List.length_nil] at hlen
  obtain ⟨x,y,he⟩ := two_iff.mp hlen
  have h₁ := h.eqn 0
  have h₂ := h.eqn 1
  simp only [Span.orientBy,Span.along,hm.1,hm.2,he] at h₁ h₂
  simp [val] at h₁ h₂
  rw [he,← h₁,← h₂]
  simp [Nat.mul_comm]

def stepC : Block := ⟨697050,1301130,505644,943848⟩
def stepB : Block := ⟨42,27,32,21⟩

theorem C_matrix : aligned C true stepC = true := by decide +kernel
theorem B_matrix : aligned B true stepB = true := by decide +kernel
theorem C_back_matrix : aligned (dual true C) true stepC.transpose = true := by decide +kernel
theorem B_back_matrix : aligned (dual true B) true stepB.transpose = true := by decide +kernel

theorem advance_C (p q : ℕ) : run C [p,q] = [697050*p+1301130*q,505644*p+943848*q] :=
  aligned_formula C_matrix p q
theorem advance_B (p q : ℕ) : run B [p,q] = [42*p+27*q,32*p+21*q] :=
  aligned_formula B_matrix p q
theorem back_C (p q : ℕ) : run (dual true C) [p,q] = [697050*p+505644*q,1301130*p+943848*q] :=
  aligned_formula C_back_matrix p q
theorem back_B (p q : ℕ) : run (dual true B) [p,q] = [42*p+32*q,27*p+21*q] :=
  aligned_formula B_back_matrix p q

end WidthTwo
end

-- Cap0Data.lean
section

namespace WidthTwo
open Ch
set_option maxHeartbeats 200000000
set_option maxRecDepth 100000

def cap0D0 : Sheet := [[[],[],[],[],[(2,0)],[],[],[]]]
def cap0D1 : Sheet := [[[(1,10852626),(4,14147372)],[],[(1,10852626),(4,14147372)],[],[(1,17442118),(4,57557880)],[],[(1,0),(4,2)],[]],[[],[],[],[],[],[],[],[]]]
def cap0D2 : Sheet := [[[(1,2326356),(5,38757793),(6,58915848)],[],[(1,2326356),(5,38757793),(6,58915848)],[],[(1,10852626),(6,39147372)],[],[(1,10852626),(6,39147372)],[]],[[(1,2326356),(5,38757793),(6,58915848)],[],[(1,2326356),(5,38757793),(6,58915848)],[],[(1,10852626),(6,39147372)],[],[(1,10852626),(6,39147372)],[]],[[(1,47673642),(6,202326356)],[],[(1,47673642),(6,202326356)],[],[(2,0)],[],[(2,0)],[]],[[(1,47673642),(6,202326356)],[],[(1,47673642),(6,202326356)],[],[(2,0)],[],[],[]],[[],[],[],[],[],[],[],[]],[[],[(0,32557880),(5,167442118)],[],[(5,0)],[],[(0,32557880),(5,167442118)],[],[]],[[(1,7557880),(6,92442118)],[],[(1,7557880),(6,92442118)],[],[(2,0)],[],[],[]]]
def cap0D3 : Sheet := [[[],[],[],[],[],[(0,8136690),(3,140694571),(8,576168736)],[],[(0,8136690),(3,140694571),(8,576168736)]],[[],[],[],[(3,0)],[],[],[],[(3,0)]],[[],[(3,17442118),(8,82557880)],[],[(3,17442118),(8,82557880)],[],[(3,17442118),(8,82557880)],[],[(3,17442118),(8,82557880)]],[[],[],[],[(3,0)],[],[],[],[]]]
def cap0D4 : Sheet := [[[],[(0,115104644),(5,165115761),(6,19779592)],[],[(0,35941672),(5,44401152),(9,19657173)],[(2,36620667),(5,123831262),(10,364548068)],[(0,136075208),(5,472105949),(6,341818840)],[(2,36620667),(5,123831262),(10,364548068)],[(0,72557880),(5,107442118)]],[[],[(0,290705688),(5,360496398),(9,148797911)],[],[(0,22326356),(5,107673642)],[(2,36620667),(5,123831262),(10,364548068)],[(0,327905166),(5,472094832)],[(2,36620667),(5,123831262),(10,364548068)],[(0,142442118),(5,382557880)]],[[],[(0,37210594),(5,46516022),(9,16273381)],[],[(0,76747546),(5,473252452)],[],[(0,293020928),(5,406979070)],[],[(0,4),(5,13)]],[[],[(0,293020928),(5,406979070)],[],[(0,4),(5,13)],[],[(0,293020928),(5,406979070)],[],[(0,4),(5,13)]],[[],[(0,32557880),(5,48692118)],[],[(0,217442118),(5,682557880)],[],[(0,32557880),(5,48692118)],[],[(0,217442118),(5,682557880)]],[[],[],[],[],[(2,0)],[],[],[]]]
def cap0D5 : Sheet := [[[],[(3,623343),(4,40483084),(7,58893570)],[],[(4,72557880),(7,107442118)],[],[(3,623343),(4,40483084),(7,58893570)],[],[(4,72557880),(7,107442118)]],[[],[(4,72557880),(7,107442118)],[],[(4,72557880),(7,107442118)],[],[(4,72557880),(7,107442118)],[],[(4,72557880),(7,107442118)]],[[],[(4,327905166),(7,472094832)],[],[(4,327905166),(7,472094832)],[],[(4,327905166),(7,472094832)],[],[(4,327905166),(7,472094832)]],[[],[(0,102905166),(7,522094832)],[],[(3,0)],[],[(0,102905166),(7,522094832)],[],[(3,0)]],[[],[(0,325634394),(4,1692898641),(7,3581466962)],[],[(0,120937212),(7,446560490),(11,32502295)],[],[(0,325634394),(4,1692898641),(7,3581466962)],[],[(0,293020928),(7,1106979070)]],[[],[(0,76747546),(7,473252452)],[],[(3,0)],[],[(0,102905166),(7,472094832)],[],[(3,0)]],[[],[(0,325634394),(4,1692898641),(7,3581466962)],[],[(0,293020928),(7,1106979070)],[],[(0,325634394),(4,1692898641),(7,3581466962)],[],[(0,293020928),(7,1106979070)]],[[],[(0,102905166),(7,472094832)],[],[(3,0)],[],[(0,102905166),(7,472094832)],[],[(3,0)]],[[],[(0,325634394),(4,1692898641),(7,3581466962)],[],[(0,293020928),(7,1106979070)],[],[(0,325634394),(4,1692898641),(7,3581466962)],[],[(0,293020928),(7,1106979070)]],[[],[(0,102905166),(7,472094832)],[],[(3,0)],[],[(0,102905166),(7,472094832)],[],[(3,0)]],[[],[(0,325634394),(4,1692898641),(7,3581466962)],[],[(0,293020928),(7,1106979070)],[],[(0,325634394),(4,1692898641),(7,3581466962)],[],[(0,293020928),(7,1106979070)]],[[],[(0,102905166),(7,472094832)],[],[(3,0)],[],[(0,102905166),(7,472094832)],[],[]],[[],[],[],[(0,10852626),(7,45397372)],[],[],[],[(0,10852626),(7,45397372)]],[[],[(0,15750222),(7,84249776)],[],[(3,0)],[],[(0,15750222),(7,84249776)],[],[(3,0)]],[[],[],[],[(0,10852626),(7,45397372)],[],[],[],[(0,10852626),(7,45397372)]],[[],[(0,15750222),(7,84249776)],[],[(3,0)],[],[(0,15750222),(7,84249776)],[],[]],[[],[(3,4942118),(12,95057880)],[],[(3,4942118),(12,95057880)],[],[(3,4942118),(12,95057880)],[],[(3,4942118),(12,95057880)]],[[],[],[],[(3,0)],[],[],[],[]]]
def cap0D6 : Sheet := [[[(2,2068510802),(5,1421805790),(9,1459683405)],[(0,854552660),(5,1162789404),(6,232657933)],[(2,217442118),(9,457557880)],[(0,17442118),(9,42557880)],[(2,2068510802),(5,1421805790),(9,1459683405)],[(0,872217119),(5,2639592536),(6,1988190342)],[(2,217442118),(9,457557880)],[(0,57557880),(5,77442118)]],[[(2,2068510802),(5,1421805790),(9,1459683405)],[(0,872217119),(5,2639592536),(6,1988190342)],[(2,217442118),(9,457557880)],[(0,57557880),(5,77442118)],[(2,2068510802),(5,1421805790),(9,1459683405)],[(0,872217119),(5,2639592536),(6,1988190342)],[(2,217442118),(9,457557880)],[(0,57557880),(5,77442118)]],[[(2,1677816230),(5,1342776354),(9,1329407413)],[(0,860574217),(5,2325634394),(6,1413791386)],[(2,152326356),(9,422673642)],[(0,63807880),(5,92442118)],[(2,1677816230),(5,1342776354),(9,1329407413)],[(0,860574217),(5,2325634394),(6,1413791386)],[(2,152326356),(9,422673642)],[(0,63807880),(5,92442118)]],[[],[],[(1,1010296292),(2,8281277973),(9,26058425732)],[],[(2,0)],[],[(2,0)],[]],[[],[],[],[],[],[],[],[]],[[(1,2905166),(14,697094832)],[],[(1,2905166),(14,697094832)],[],[(2,0)],[],[],[]]]
def cap0D7 : Sheet := [[[(1,4407134708),(4,6454084294),(8,438780995)],[],[(1,1399988882),(4,2100011116)],[(3,609083087),(4,3456867900),(11,9309049010)],[(1,1850856976),(4,1386130309),(8,8913012712)],[],[(1,12910580),(4,37089418)],[(4,108136690),(11,316863308)]],[[],[],[],[],[],[(0,1086254),(3,23587043),(16,1950326700)],[],[(0,1086254),(3,23587043),(16,1950326700)]],[[],[],[],[(3,0)],[],[],[],[(3,0)]],[[],[(3,6979070),(16,643020928)],[],[(3,6979070),(16,643020928)],[],[(3,6979070),(16,643020928)],[],[(3,6979070),(16,643020928)]],[[],[],[],[(3,0)],[],[],[],[]]]
def cap0D8 : Sheet := [[[(1,4541074001),(5,25347576992),(6,87081549636),(13,121629799367)],[],[(1,6166946663),(5,203707760798),(6,748543896811),(13,1670531395724)],[],[(1,968221760),(6,5347730679),(13,5484047558)],[],[(1,4858138142),(6,47671864279),(13,110869997576)],[]],[[(1,92905166),(6,487094832)],[],[(1,92905166),(6,487094832)],[],[(2,0)],[],[(2,0)],[]],[[],[(0,6221427812),(5,8579051669),(6,1299520516)],[],[(0,14163300786),(5,12211651114),(9,15125048097)],[(2,20743631),(5,70037942),(18,4164218424)],[(0,9621424908),(5,31365871717),(6,23362703372)],[(2,20743631),(5,70037942),(18,4164218424)],[(0,573020928),(5,806979070)]],[[],[(0,3174565710),(5,2686653292),(9,3538780995)],[],[(0,195358402),(9,1354641596)],[(2,20743631),(5,70037942),(18,4164218424)],[(0,2620914978),(5,3579085020)],[(2,20743631),(5,70037942),(18,4164218424)],[(0,222442118),(5,582557880)]],[[],[(0,4884093478),(5,3908268642),(9,6107637877)],[],[(0,341885542),(9,3608114456)],[],[(0,2376725312),(5,3123274686)],[],[(0,495057880),(5,1342442118)]],[[],[(0,2376725312),(5,3123274686)],[],[(0,495057880),(5,1342442118)],[],[(0,2376725312),(5,3123274686)],[],[(0,495057880),(5,1342442118)]],[[],[(0,32557880),(5,46348368)],[],[(0,645358402),(5,2004641596)],[],[(0,32557880),(5,46348368)],[],[(0,337442118),(5,1042557880)]],[[],[],[],[],[(2,0)],[],[],[]]]
def cap0D9 : Sheet := [[[],[(3,9758200987),(4,40527061726),(7,41014737284)],[],[(0,506848570),(4,10388262353),(7,16404889074)],[],[(3,9758200987),(4,40527061726),(7,41014737284)],[],[(4,573020928),(7,806979070)]],[[],[(0,506848570),(4,10388262353),(7,16404889074)],[],[(0,506848570),(4,10388262353),(7,16404889074)],[],[(4,573020928),(7,806979070)],[],[(4,573020928),(7,806979070)]],[[],[(0,11341346118),(4,110335273831),(7,192123380048)],[],[(0,2620914978),(7,9579085020)],[],[(0,11341346118),(4,110335273831),(7,192123380048)],[],[(0,2620914978),(7,9579085020)]],[[],[(0,8009961330),(7,29309963735),(11,16230074932)],[],[(3,0)],[],[(0,173136690),(7,791863308)],[],[(3,0)]],[[],[(0,3030173034),(4,59184224477),(11,215385602486)],[],[(0,268621972),(11,2406378026)],[],[(0,3030173034),(4,59184224477),(11,215385602486)],[],[(0,792241770),(7,2807758228)]],[[],[(0,341885542),(11,3608114456)],[],[(3,0)],[],[(0,173136690),(7,721863308)],[],[(3,0)]],[[],[(0,3030173034),(4,59184224477),(11,215385602486)],[],[(0,792241770),(7,2807758228)],[],[(0,3030173034),(4,59184224477),(11,215385602486)],[],[(0,792241770),(7,2807758228)]],[[],[(0,173136690),(7,721863308)],[],[(3,0)],[],[(0,173136690),(7,721863308)],[],[(3,0)]],[[],[(0,3030173034),(4,59184224477),(11,215385602486)],[],[(0,792241770),(7,2807758228)],[],[(0,3030173034),(4,59184224477),(11,215385602486)],[],[(0,792241770),(7,2807758228)]],[[],[(0,173136690),(7,721863308)],[],[(3,0)],[],[(0,173136690),(7,721863308)],[],[(3,0)]],[[],[(0,3030173034),(4,59184224477),(11,215385602486)],[],[(0,792241770),(7,2807758228)],[],[(0,3030173034),(4,59184224477),(11,215385602486)],[],[(0,792241770),(7,2807758228)]],[[],[(0,173136690),(7,721863308)],[],[(3,0)],[],[(0,173136690),(7,721863308)],[],[]],[[],[(0,1441706218),(4,19556270486),(11,102277023293)],[],[(0,10852626),(7,43053622)],[],[(0,1441706218),(4,19556270486),(11,102277023293)],[],[(0,10852626),(7,43053622)]],[[],[(0,1438345980),(7,7061654018)],[],[(3,0)],[],[(0,1438345980),(7,7061654018)],[],[(3,0)]],[[],[(0,1441706218),(4,19556270486),(11,102277023293)],[],[(0,10852626),(7,43053622)],[],[(0,1441706218),(4,19556270486),(11,102277023293)],[],[(0,10852626),(7,43053622)]],[[],[(0,1438345980),(7,7061654018)],[],[(3,0)],[],[(0,1438345980),(7,7061654018)],[],[]],[[],[],[],[],[],[],[],[]],[[],[(0,146493788),(11,6503506210)],[],[(3,0)],[],[(0,146493788),(11,6503506210)],[],[]]]
def cap0D10 : Sheet := [[[],[],[],[],[],[],[],[]],[[],[],[],[],[],[],[],[]],[[(1,641886),(22,1249358112)],[],[(1,641886),(22,1249358112)],[],[(2,0)],[],[(2,0)],[]],[[(1,641886),(22,1249358112)],[],[(1,641886),(22,1249358112)],[],[(2,0)],[],[],[]]]
def cap0D11 : Sheet := [[[(1,3063159534),(4,4337778287),(7,549062176)],[(3,37872784),(4,15485042),(24,16146642171)],[(1,89278305832),(4,305359217444),(7,223262476721)],[(3,37872784),(4,15485042),(24,16146642171)],[(1,147158911008),(4,170706757668),(8,94934331321)],[(3,84872),(24,57727626)],[(1,861547198),(4,1258452800)],[(3,84872),(24,57727626)]],[[(1,89278305832),(4,305359217444),(7,223262476721)],[(3,37872784),(4,15485042),(24,16146642171)],[(1,89278305832),(4,305359217444),(7,223262476721)],[(3,37872784),(4,15485042),(24,16146642171)],[(1,861547198),(4,1258452800)],[(3,84872),(24,57727626)],[(1,861547198),(4,1258452800)],[(3,84872),(24,57727626)]],[[(1,305561227),(4,356165482),(8,188273288)],[(3,84872),(24,57727626)],[(1,651094542),(4,923905456)],[(3,84872),(24,57727626)],[(1,179136222134),(4,60987105641),(8,875526672222)],[(3,84872),(24,57727626)],[(1,22581016),(4,60231482)],[(3,84872),(24,57727626)]],[[(1,651094542),(4,923905456)],[(3,84872),(24,57727626)],[(1,651094542),(4,923905456)],[(3,84872),(24,57727626)],[(1,22581016),(4,60231482)],[(3,84872),(24,57727626)],[(1,22581016),(4,60231482)],[(3,84872),(24,57727626)]],[[],[],[],[],[],[(3,11654018),(24,10438345980)],[],[(3,11654018),(24,10438345980)]],[[],[],[],[(3,0)],[],[],[],[(3,0)]],[[],[(3,11654018),(24,10438345980)],[],[(3,11654018),(24,10438345980)],[],[(3,11654018),(24,10438345980)],[],[(3,11654018),(24,10438345980)]],[[],[],[],[(3,0)],[],[],[],[]]]
def cap0D12 : Sheet := [[[(5,101458277),(6,132708950),(26,15865832770)],[],[(5,101458277),(6,132708950),(26,15865832770)],[],[(5,780693173),(6,433595708),(26,492935711116)],[],[(5,780693173),(6,433595708),(26,492935711116)],[]],[[(5,101458277),(6,132708950),(26,15865832770)],[],[(5,101458277),(6,132708950),(26,15865832770)],[],[(5,780693173),(6,433595708),(26,492935711116)],[],[(5,780693173),(6,433595708),(26,492935711116)],[]],[[],[(0,133612512432),(5,161139956448),(9,66397531117)],[],[(0,3795558508),(9,29854441490)],[],[(0,18134739716),(5,25615260282)],[],[(0,3147442118),(5,8782557880)]],[[],[(0,18134739716),(5,25615260282)],[],[(0,3147442118),(5,8782557880)],[],[(0,18134739716),(5,25615260282)],[],[(0,3147442118),(5,8782557880)]],[[],[(0,1986030740),(5,3051469258)],[],[(0,6745358402),(5,21354641596)],[],[(0,1986030740),(5,3051469258)],[],[(0,6745358402),(5,21354641596)]],[[],[],[],[],[(2,0)],[],[],[]]]
def cap0D13 : Sheet := [[[],[(0,1007894521),(4,16411370330),(19,772830735146)],[],[(0,6044913238),(7,23205086760)],[],[(0,1007894521),(4,16411370330),(19,772830735146)],[],[(0,6044913238),(7,23205086760)]],[[],[(0,122914732928),(7,417193512256),(11,373741754813)],[],[(3,0)],[],[(0,33568388),(7,158031610)],[],[(3,0)]],[[],[(0,1007894521),(4,16411370330),(19,772830735146)],[],[(0,6044913238),(7,23205086760)],[],[(0,1007894521),(4,16411370330),(19,772830735146)],[],[(0,6044913238),(7,23205086760)]],[[],[(0,33568388),(7,158031610)],[],[(3,0)],[],[(0,33568388),(7,158031610)],[],[(3,0)]],[[],[(0,1007894521),(4,16411370330),(19,772830735146)],[],[(0,6044913238),(7,23205086760)],[],[(0,1007894521),(4,16411370330),(19,772830735146)],[],[(0,6044913238),(7,23205086760)]],[[],[(0,33568388),(7,158031610)],[],[(3,0)],[],[(0,33568388),(7,158031610)],[],[(3,0)]],[[],[(0,1007894521),(4,16411370330),(19,772830735146)],[],[(0,6044913238),(7,23205086760)],[],[(0,1007894521),(4,16411370330),(19,772830735146)],[],[(0,6044913238),(7,23205086760)]],[[],[(0,33568388),(7,158031610)],[],[(3,0)],[],[(0,33568388),(7,158031610)],[],[]],[[],[(0,386984987),(4,4430041218),(19,275720473792)],[],[(0,662010246),(7,2850489752)],[],[(0,386984987),(4,4430041218),(19,275720473792)],[],[(0,662010246),(7,2850489752)]],[[],[(0,574536226),(7,3225463772)],[],[(3,0)],[],[(0,574536226),(7,3225463772)],[],[(3,0)]],[[],[(0,386984987),(4,4430041218),(19,275720473792)],[],[(0,662010246),(7,2850489752)],[],[(0,386984987),(4,4430041218),(19,275720473792)],[],[(0,662010246),(7,2850489752)]],[[],[(0,574536226),(7,3225463772)],[],[(3,0)],[],[(0,574536226),(7,3225463772)],[],[]],[[],[],[],[],[],[],[],[]],[[],[(0,48764560),(19,26901235438)],[],[(3,0)],[],[(0,48764560),(19,26901235438)],[],[]]]
def cap0D14 : Sheet := [[[],[],[],[],[],[],[],[]],[[],[],[],[],[],[],[],[]],[[(1,723572),(30,15499276426)],[],[(1,723572),(30,15499276426)],[],[(2,0)],[],[(2,0)],[]],[[(1,723572),(30,15499276426)],[],[(1,723572),(30,15499276426)],[],[(2,0)],[],[],[]]]
def cap0D15 : Sheet := [[[(1,1193551390076),(4,1675049638220),(7,222398971701)],[(3,1199512070),(4,635299280),(32,4799865188647)],[(1,1599816780865),(4,5403036280398),(7,3976096938734)],[(3,1199512070),(4,635299280),(32,4799865188647)],[(1,6902498319066),(4,7530518717182),(8,5099182963749)],[(3,1469258),(32,11461030740)],[(1,10796703078),(4,15603296920)],[(3,1469258),(32,11461030740)]],[[(1,1599816780865),(4,5403036280398),(7,3976096938734)],[(3,1199512070),(4,635299280),(32,4799865188647)],[(1,1599816780865),(4,5403036280398),(7,3976096938734)],[(3,1199512070),(4,635299280),(32,4799865188647)],[(1,10796703078),(4,15603296920)],[(3,1469258),(32,11461030740)],[(1,10796703078),(4,15603296920)],[(3,1469258),(32,11461030740)]],[[(1,1642433479049),(4,1799438578578),(8,1181477942370)],[(3,1469258),(32,11461030740)],[(1,12270569988),(4,17216930010)],[(3,1469258),(32,11461030740)],[(1,4625767798),(8,26124232200)],[(3,1469258),(32,11461030740)],[(1,1505567036),(4,3994432962)],[(3,1469258),(32,11461030740)]],[[(1,12270569988),(4,17216930010)],[(3,1469258),(32,11461030740)],[(1,12270569988),(4,17216930010)],[(3,1469258),(32,11461030740)],[(1,1505567036),(4,3994432962)],[(3,1469258),(32,11461030740)],[(1,1505567036),(4,3994432962)],[(3,1469258),(32,11461030740)]],[[],[(3,238926698),(7,389814902),(32,4433321258397)],[],[(3,238926698),(7,389814902),(32,4433321258397)],[],[(3,4173956),(32,43070826042)],[],[(3,4173956),(32,43070826042)]],[[],[],[],[(3,0)],[],[],[],[(3,0)]],[[],[(3,4173956),(32,43070826042)],[],[(3,4173956),(32,43070826042)],[],[(3,4173956),(32,43070826042)],[],[(3,4173956),(32,43070826042)]],[[],[],[],[(3,0)],[],[],[],[]]]
def cap0D16 : Sheet := [[[],[(0,1481350244438),(5,1852470959904),(9,624928795655)],[],[(0,16472961958),(9,123477038040)],[],[(0,14878951616),(5,21171048382)],[],[(0,64795358402),(5,181454641596)]],[[],[(0,14878951616),(5,21171048382)],[],[(0,64795358402),(5,181454641596)],[],[(0,14878951616),(5,21171048382)],[],[(0,64795358402),(5,181454641596)]],[[],[(0,5437166126),(5,8412833872)],[],[(0,9274432306),(5,29425567692)],[],[(0,5437166126),(5,8412833872)],[],[(0,9274432306),(5,29425567692)]],[[(1,11690),(34,1159363308)],[],[(1,11690),(34,1159363308)],[],[(2,0)],[],[],[]]]
def cap0D17 : Sheet := [[[],[],[],[(0,14878951616),(7,57591048382)],[],[],[],[(0,14878951616),(7,57591048382)]],[[],[(0,805991396758),(7,3090012407172),(11,1807246196067)],[],[(3,0)],[],[(0,10274232200),(7,48995767798)],[],[(3,0)]],[[],[],[],[(0,14878951616),(7,57591048382)],[],[],[],[(0,14878951616),(7,57591048382)]],[[],[(0,10274232200),(7,48995767798)],[],[(3,0)],[],[(0,10274232200),(7,48995767798)],[],[(3,0)]],[[],[],[],[(0,14878951616),(7,57591048382)],[],[],[],[(0,14878951616),(7,57591048382)]],[[],[(0,10274232200),(7,48995767798)],[],[(3,0)],[],[(0,10274232200),(7,48995767798)],[],[(3,0)]],[[],[],[],[(0,14878951616),(7,57591048382)],[],[],[],[(0,14878951616),(7,57591048382)]],[[],[(0,10274232200),(7,48995767798)],[],[(3,0)],[],[(0,10274232200),(7,48995767798)],[],[]],[[],[],[],[(0,1812388708),(7,7862611290)],[],[],[],[(0,1812388708),(7,7862611290)]],[[],[(0,3518533036),(7,20006466962)],[],[(3,0)],[],[(0,3518533036),(7,20006466962)],[],[(3,0)]],[[],[],[],[(0,1812388708),(7,7862611290)],[],[],[],[(0,1812388708),(7,7862611290)]],[[],[(0,3518533036),(7,20006466962)],[],[(3,0)],[],[(0,3518533036),(7,20006466962)],[],[]]]
def cap0D18 : Sheet := [[[(2,2597592286448891),(5,1390980846653326),(9,323108190694674),(13,3819606576203105)],[(0,33261029097787247),(5,17925481015273450),(6,299692148786675762),(13,847809302550263537)],[(2,5155107414146),(9,9984028215765),(13,11462114370086)],[(0,34420156118),(13,209429843880)],[(2,25306611398720),(5,16955639480271),(9,14768499121006)],[(0,4770818676991128),(5,16593666564431598),(6,14944385842105309),(13,849583216471961)],[(2,46246493788),(9,83903506210)],[(0,11635889732570),(5,9896299757224),(9,8097010510203)]],[[(2,25306611398720),(5,16955639480271),(9,14768499121006)],[(0,1562717281122),(5,3306912948899),(6,2093369769976)],[(2,46246493788),(9,83903506210)],[(0,19246323058301),(5,10213843019082),(9,23616233922614)],[(2,25306611398720),(5,16955639480271),(9,14768499121006)],[(0,9345167929110),(5,32449812486623),(6,28573469584264)],[(2,46246493788),(9,83903506210)],[(0,165855021026),(5,210544978972)]],[[(2,25306611398720),(5,16955639480271),(9,14768499121006)],[(0,2427591130126),(5,3864073236979),(6,1639335632892)],[(2,46246493788),(9,83903506210)],[(0,7610433325730),(5,317543261857),(9,15519223412410)],[(2,25306611398720),(5,16955639480271),(9,14768499121006)],[(0,9345167929110),(5,32449812486623),(6,28573469584264)],[(2,46246493788),(9,83903506210)],[(0,165855021026),(5,210544978972)]],[[(2,25306611398720),(5,16955639480271),(9,14768499121006)],[(0,9345167929110),(5,32449812486623),(6,28573469584264)],[(2,46246493788),(9,83903506210)],[(0,165855021026),(5,210544978972)],[(2,25306611398720),(5,16955639480271),(9,14768499121006)],[(0,9345167929110),(5,32449812486623),(6,28573469584264)],[(2,46246493788),(9,83903506210)],[(0,165855021026),(5,210544978972)]],[[(2,8087884079588),(5,5597899458214),(9,4790566462195)],[(0,10672686228560),(5,14378021151339),(6,3582292620098)],[(2,64795358402),(9,123404641596)],[(0,101243152880),(9,226906847118)],[(2,8087884079588),(5,5597899458214),(9,4790566462195)],[(0,6220823519002),(5,21000948952784),(6,17878077528211)],[(2,64795358402),(9,123404641596)],[(0,107520425830),(5,138729574168)]],[[(2,8087884079588),(5,5597899458214),(9,4790566462195)],[(0,6220823519002),(5,21000948952784),(6,17878077528211)],[(2,64795358402),(9,123404641596)],[(0,107520425830),(5,138729574168)],[(2,8087884079588),(5,5597899458214),(9,4790566462195)],[(0,6220823519002),(5,21000948952784),(6,17878077528211)],[(2,64795358402),(9,123404641596)],[(0,107520425830),(5,138729574168)]],[[(2,19501671447944),(5,16054301796283),(9,12559976755770)],[(0,9267621076624),(5,27171234245177),(6,18797894678196)],[(2,87818955482),(9,224431044516)],[(0,28078951616),(5,39381048382)],[(2,19501671447944),(5,16054301796283),(9,12559976755770)],[(0,9267621076624),(5,27171234245177),(6,18797894678196)],[(2,87818955482),(9,224431044516)],[(0,28078951616),(5,39381048382)]],[[],[],[(1,73528431160373),(2,622750055556248),(9,1854704663283376)],[],[(2,0)],[],[(2,0)],[]],[[(2,1553096836145),(5,921694288716),(9,1424233875136)],[(0,1627682520488),(5,2216624892459),(6,412692587050)],[(2,9274432306),(9,19750567692)],[(0,442710952150),(5,84675025638),(9,936474022209)],[(2,1553096836145),(5,921694288716),(9,1424233875136)],[(0,3096479108894),(5,9552085418945),(6,7182685472158)],[(2,9274432306),(9,19750567692)],[(0,9837166126),(5,13382833872)]],[[(2,1553096836145),(5,921694288716),(9,1424233875136)],[(0,3096479108894),(5,9552085418945),(6,7182685472158)],[(2,9274432306),(9,19750567692)],[(0,9837166126),(5,13382833872)],[(2,1553096836145),(5,921694288716),(9,1424233875136)],[(0,3096479108894),(5,9552085418945),(6,7182685472158)],[(2,9274432306),(9,19750567692)],[(0,9837166126),(5,13382833872)]],[[(2,2486356733813),(5,1747145998644),(9,2612647267540)],[],[(2,13111698486),(9,36588301512)],[],[(2,2486356733813),(5,1747145998644),(9,2612647267540)],[],[(2,13111698486),(9,36588301512)],[]],[[],[],[],[],[(2,0)],[],[(2,0)],[]]]
def cap0D19 : Sheet := [[[(1,303371441737091),(4,461260837370002),(8,4219120892904)],[],[(1,91520203490),(4,139617296508)],[(3,95879719039307),(4,524014410396902),(11,1333401720563788)],[(1,191815190476298),(4,154165240811251),(8,889267168712448)],[],[(1,66186328966),(4,191193671032)],[(4,60970560686),(11,169379439312)]],[[(1,7794725121065),(4,11203932324484),(8,1061042554448)],[],[(1,30506734496),(4,45368265502)],[],[(1,3236003471152),(4,1736860151254),(8,17037236377591)],[],[(1,27169200782),(4,77730799216)],[]],[[(1,30506734496),(4,45368265502)],[],[(1,30506734496),(4,45368265502)],[],[(1,27169200782),(4,77730799216)],[],[(1,27169200782),(4,77730799216)],[]]]
def cap0D20 : Sheet := [[[(1,94546459876184445),(5,544744546085482805),(6,1892770994891986046),(13,2542849169496346700)],[],[(1,8858469868273873),(5,1446091941798533873),(6,5039793044392235492),(13,10673662805090956758)],[],[(1,26135311651395),(6,151478012364868),(13,160895825983734)],[],[(1,40489430226675),(6,403930525078534),(13,895243194694788)],[]],[[(1,239677777570),(6,1295322222428)],[],[(1,239677777570),(6,1295322222428)],[],[(2,0)],[],[(2,0)],[]],[[],[],[],[],[(1,30506734496),(6,124093265502)],[],[(1,30506734496),(6,124093265502)],[]],[[],[],[],[],[(1,30506734496),(6,124093265502)],[],[(1,30506734496),(6,124093265502)],[]],[[(1,8152633766),(6,42077366232)],[],[(1,8152633766),(6,42077366232)],[],[(2,0)],[],[(2,0)],[]],[[(1,8152633766),(6,42077366232)],[],[(1,8152633766),(6,42077366232)],[],[(2,0)],[],[(2,0)],[]],[[],[],[],[],[(1,30506734496),(6,124093265502)],[],[(1,30506734496),(6,124093265502)],[]],[[],[],[],[],[(1,30506734496),(6,124093265502)],[],[(1,30506734496),(6,124093265502)],[]],[[(1,8152633766),(6,42077366232)],[],[(1,8152633766),(6,42077366232)],[],[(2,0)],[],[(2,0)],[]],[[(1,8152633766),(6,42077366232)],[],[(1,8152633766),(6,42077366232)],[],[(2,0)],[],[],[]]]
def cap0D21 : Sheet := [[[(1,5202107059038240),(4,8328681868199632),(7,11530302503908374),(12,28536608768853750)],[(3,11151926755991576),(4,4855755608575079),(8,10267035684876130),(12,3032395100557211)],[(1,4885373141722),(4,13075452314468),(7,9787074543807)],[(3,21042736505714),(4,11566840659485),(8,17628972834798)],[(1,19000342348259),(8,11037969287026),(12,76017738364712)],[(3,2300055100),(8,6049944898)],[(1,119581541148146),(4,112835159526710),(8,71338299325141)],[(3,4826647372),(8,8973352626)]],[[(1,18470362008088),(4,36998823925916),(7,21389014065993)],[(3,21042736505714),(4,11566840659485),(8,17628972834798)],[(1,7740528277927),(4,27583043991918),(7,24126997730152)],[(3,21042736505714),(4,11566840659485),(8,17628972834798)],[(1,102949673218106),(4,73647842797490),(8,101615483984401)],[(3,4826647372),(8,8973352626)],[(1,55875554642),(4,72204445356)],[(3,4826647372),(8,8973352626)]],[[(1,22284604591008),(4,34771290908426),(7,13416804500563)],[(3,21042736505714),(4,11566840659485),(8,17628972834798)],[(1,7740528277927),(4,27583043991918),(7,24126997730152)],[(3,21042736505714),(4,11566840659485),(8,17628972834798)],[(1,86317805288066),(4,34460526068270),(8,131892668643661)],[(3,4826647372),(8,8973352626)],[(1,55875554642),(4,72204445356)],[(3,4826647372),(8,8973352626)]],[[(1,7740528277927),(4,27583043991918),(7,24126997730152)],[(3,21042736505714),(4,11566840659485),(8,17628972834798)],[(1,7740528277927),(4,27583043991918),(7,24126997730152)],[(3,21042736505714),(4,11566840659485),(8,17628972834798)],[(1,55875554642),(4,72204445356)],[(3,4826647372),(8,8973352626)],[(1,55875554642),(4,72204445356)],[(3,4826647372),(8,8973352626)]],[[(1,8056137736302),(4,10847919296978),(7,2458342966717)],[(3,2519991195299),(4,1437101375426),(8,2153257429272)],[(1,7749853347351),(4,26820195475334),(7,22693721177312)],[(3,2519991195299),(4,1437101375426),(8,2153257429272)],[(1,25203172742388),(4,5546753976116),(8,47992073281493)],[(3,27169200782),(8,52880799216)],[(1,18147669292),(4,23812330706)],[(3,27169200782),(8,52880799216)]],[[(1,7749853347351),(4,26820195475334),(7,22693721177312)],[(3,2519991195299),(4,1437101375426),(8,2153257429272)],[(1,7749853347351),(4,26820195475334),(7,22693721177312)],[(3,2519991195299),(4,1437101375426),(8,2153257429272)],[(1,18147669292),(4,23812330706)],[(3,27169200782),(8,52880799216)],[(1,18147669292),(4,23812330706)],[(3,27169200782),(8,52880799216)]],[[(1,38971161002371),(4,115948650175232),(7,79363138822394)],[(3,63834284255948),(4,44654134015385),(8,61234231728664)],[(1,38971161002371),(4,115948650175232),(7,79363138822394)],[(3,63834284255948),(4,44654134015385),(8,61234231728664)],[(1,19843911498),(4,28243588500)],[(3,2983548068),(8,7730451930)],[(1,19843911498),(4,28243588500)],[(3,2983548068),(8,7730451930)]],[[],[],[],[(3,0)],[],[],[],[(3,0)]]]
def cap0D22 : Sheet := [[[],[(0,209432308473490),(5,310470282409668),(9,13515159116839)],[],[(0,260945385184028),(5,137452283910834),(9,1361855080905135)],[],[(0,318448634060),(5,479801365938)],[],[(0,285986230846),(5,821463769152)]],[[],[(0,318448634060),(5,479801365938)],[],[(0,285986230846),(5,821463769152)],[],[(0,318448634060),(5,479801365938)],[(5,1269152),(46,285986230846)],[(0,285986230846),(5,821463769152)]]]
def cap0D23 : Sheet := [[[],[],[],[],[],[],[],[]],[[],[(0,42117314032),(7,222472685966)],[],[(3,0)],[],[(0,42117314032),(7,222472685966)],[],[(3,0)]],[[],[],[],[],[],[],[],[]],[[],[(0,42117314032),(7,222472685966)],[],[(3,0)],[],[(0,42117314032),(7,222472685966)],[],[(3,0)]],[[],[],[],[],[],[],[],[]],[[],[(0,42117314032),(7,222472685966)],[],[(3,0)],[],[(0,42117314032),(7,222472685966)],[],[(3,0)]],[[],[],[],[],[],[],[],[]]]
def cap0D24 : Sheet := [[[(2,1531803340436290403),(5,648341997737345530),(9,1538113321267513386),(13,239085044258850677)],[(0,168404911852843937),(5,268099618228979944),(6,375689302649476730),(13,930388918418699385)],[(2,3578104788),(9,8134395210)],[(0,502203269759757),(9,307377512066612),(13,1957887718173628)],[(2,1056406187208476),(5,519911860001079),(9,1005079502790442)],[(0,208448360984606),(5,552717679247979),(6,409001359767412)],[(2,121954432306),(9,227695567692)],[(0,126089988718482),(5,123352831431244),(9,69474179850271)]],[[(2,3578104788),(9,8134395210)],[(0,826984433802490),(9,318111985518138),(13,3840988930679369)],[(2,3578104788),(9,8134395210)],[(0,3578104788),(9,76140645210)],[(2,121954432306),(9,227695567692)],[(0,665341793310888),(5,700052078406450),(9,244141728282659)],[(2,121954432306),(9,227695567692)],[(0,339598081568),(9,1963301918430)]],[[(2,1056406187208476),(5,519911860001079),(9,1005079502790442)],[(0,523150046903486),(5,1042821430404331),(6,594872722692180)],[(2,121954432306),(9,227695567692)],[(0,1531506498242017),(5,1177974599246586),(9,1396375702511394)],[(2,1056406187208476),(5,519911860001079),(9,1005079502790442)],[(0,528217909035296),(5,1905212313181091),(6,1668893727783610)],[(2,121954432306),(9,227695567692)],[(0,735610567456),(5,954589432542)]],[[(2,121954432306),(9,227695567692)],[(0,1096930242805033),(5,905401859838802),(9,857757897356162)],[(2,121954432306),(9,227695567692)],[(0,554776436),(9,3571786062)],[(2,121954432306),(9,227695567692)],[(0,681679535508),(5,853920464490)],[(2,121954432306),(9,227695567692)],[(0,226894432306),(5,554125567692)]],[[(2,1056406187208476),(5,519911860001079),(9,1005079502790442)],[(0,9834427684964),(5,15315742223635),(6,5808480091398)],[(2,121954432306),(9,227695567692)],[(0,648876577212636),(5,314504779227871),(9,910056443559490)],[(2,1056406187208476),(5,519911860001079),(9,1005079502790442)],[(0,528217909035296),(5,1905212313181091),(6,1668893727783610)],[(2,121954432306),(9,227695567692)],[(0,735610567456),(5,954589432542)]],[[(2,121954432306),(9,227695567692)],[(0,431588449494144),(5,205349781432351),(9,613616169073502)],[(2,121954432306),(9,227695567692)],[(0,263998681886),(9,1922801318112)],[(2,121954432306),(9,227695567692)],[(0,681679535508),(5,853920464490)],[(2,121954432306),(9,227695567692)],[(0,226894432306),(5,554125567692)]],[[(2,1056406187208476),(5,519911860001079),(9,1005079502790442)],[(0,528217909035296),(5,1905212313181091),(6,1668893727783610)],[(2,121954432306),(9,227695567692)],[(0,735610567456),(5,954589432542)],[(2,1056406187208476),(5,519911860001079),(9,1005079502790442)],[(0,528217909035296),(5,1905212313181091),(6,1668893727783610)],[(2,121954432306),(9,227695567692)],[(0,735610567456),(5,954589432542)]],[[(2,121954432306),(9,227695567692)],[(0,681679535508),(5,853920464490)],[(2,121954432306),(9,227695567692)],[(0,226894432306),(5,554125567692)],[(2,121954432306),(9,227695567692)],[(0,681679535508),(5,853920464490)],[(2,121954432306),(9,227695567692)],[(0,226894432306),(5,554125567692)]],[[(2,1010366152802138),(5,517769803485120),(9,982556693712739)],[(0,681393952955288),(5,917593574221075),(6,202875472823634)],[(2,285986230846),(9,559113769152)],[(0,1145458163765884),(5,378553846089231),(9,1988980140144882)],[(2,1010366152802138),(5,517769803485120),(9,982556693712739)],[(0,1058707980769808),(5,3704171301427910),(6,3137180267802279)],[(2,285986230846),(9,559113769152)],[(0,1433421435072),(5,1888928564926)]],[[(2,285986230846),(9,559113769152)],[(0,710881908328900),(5,160243850498191),(9,1396099591172906)],[(2,285986230846),(9,559113769152)],[(0,113099491022),(9,951275508976)],[(2,285986230846),(9,559113769152)],[(0,1325559371176),(5,1687590628822)],[(2,285986230846),(9,559113769152)],[(0,548336230846),(5,1375188769152)]],[[(2,1010366152802138),(5,517769803485120),(9,982556693712739)],[(0,1058707980769808),(5,3704171301427910),(6,3137180267802279)],[(2,285986230846),(9,559113769152)],[(0,1433421435072),(5,1888928564926)],[(2,1010366152802138),(5,517769803485120),(9,982556693712739)],[(0,1058707980769808),(5,3704171301427910),(6,3137180267802279)],[(2,285986230846),(9,559113769152)],[(0,1433421435072),(5,1888928564926)]],[[(2,285986230846),(9,559113769152)],[(0,1325559371176),(5,1687590628822)],[(2,285986230846),(9,559113769152)],[(0,867785552210),(5,2181014447788)],[(2,285986230846),(9,559113769152)],[(0,1325559371176),(5,1687590628822)],[(2,285986230846),(9,559113769152)],[(0,548336230846),(5,1375188769152)]],[[(2,793410917455820),(5,507675754218271),(9,876422078325906)],[(0,534707565805836),(5,1601735977709903),(6,1095927806484258)],[(2,393848294742),(9,1022801705256)],[(0,627648634060),(5,896751365938)],[(2,793410917455820),(5,507675754218271),(9,876422078325906)],[(0,534707565805836),(5,1601735977709903),(6,1095927806484258)],[(2,393848294742),(9,1022801705256)],[(0,627648634060),(5,896751365938)]],[[(2,393848294742),(9,1022801705256)],[(0,573717602112),(5,796082397886)],[(2,393848294742),(9,1022801705256)],[(0,2028415838),(5,6134084160)],[(2,393848294742),(9,1022801705256)],[(0,573717602112),(5,796082397886)],[(2,393848294742),(9,1022801705256)],[(0,918548294742),(5,2654951705256)]],[[],[],[],[],[(2,0)],[],[(2,0)],[]],[[],[],[],[],[(2,0)],[],[],[]]]
def cap0D25 : Sheet := [[[(1,5724423559435115),(4,8422811057667058),(8,454649982897824)],[],[(1,422503621736),(4,634383878262)],[],[(1,1182721989351810),(4,509509773490137),(8,6410727437158050)],[],[(1,1515039302042),(4,4344660697956)],[]],[[(1,422503621736),(4,634383878262)],[],[(1,422503621736),(4,634383878262)],[],[(1,1515039302042),(4,4344660697956)],[],[(1,1515039302042),(4,4344660697956)],[]],[[(1,372169137710),(4,607418362288)],[],[(1,372169137710),(4,607418362288)],[],[(1,1313701365938),(4,4236798634060)],[],[(1,1313701365938),(4,4236798634060)],[]],[[],[(0,135186909482),(11,3344613090516)],[],[(3,0)],[],[(0,135186909482),(11,3344613090516)],[],[]]]
def cap0D26 : Sheet := [[[(1,4205830976),(5,14427084563),(54,33125408588959458)],[],[(1,4205830976),(5,14427084563),(54,33125408588959458)],[],[(1,496736),(54,1736233878262)],[],[(1,496736),(54,1736233878262)],[]],[[(1,4205830976),(5,14427084563),(54,33125408588959458)],[],[(1,4205830976),(5,14427084563),(54,33125408588959458)],[],[(1,496736),(54,1736233878262)],[],[(1,496736),(54,1736233878262)],[]],[[(1,160093056632),(6,840306943366)],[],[(1,160093056632),(6,840306943366)],[],[(2,0)],[],[(2,0)],[]],[[(1,160093056632),(6,840306943366)],[],[(1,160093056632),(6,840306943366)],[],[(2,0)],[],[(2,0)],[]],[[(1,4205830976),(5,14427084563),(54,33125408588959458)],[],[(1,4205830976),(5,14427084563),(54,33125408588959458)],[],[(1,496736),(54,1736233878262)],[],[(1,496736),(54,1736233878262)],[]],[[(1,4205830976),(5,14427084563),(54,33125408588959458)],[],[(1,4205830976),(5,14427084563),(54,33125408588959458)],[],[(1,496736),(54,1736233878262)],[],[(1,496736),(54,1736233878262)],[]],[[(1,160093056632),(6,840306943366)],[],[(1,160093056632),(6,840306943366)],[],[(2,0)],[],[(2,0)],[]],[[(1,160093056632),(6,840306943366)],[],[(1,160093056632),(6,840306943366)],[],[(2,0)],[],[],[]],[[],[],[],[],[],[],[],[]],[[],[],[],[],[],[],[],[]],[[(1,306437820108),(6,1924762179890)],[],[(1,306437820108),(6,1924762179890)],[],[(2,0)],[],[(2,0)],[]],[[(1,306437820108),(6,1924762179890)],[],[(1,306437820108),(6,1924762179890)],[],[(2,0)],[],[],[]]]
def cap0D27 : Sheet := [[[(1,1125199236424830),(4,1539010711666232),(7,258128301908935)],[(3,13871515783052710),(4,4355349208396214),(8,21128955258551073)],[(1,29921226294029158),(4,94912252160144270),(7,71100148595826569)],[(3,13871515783052710),(4,4355349208396214),(8,21128955258551073)],[(1,5300037220540218),(4,3228350872836570),(8,7704648556623209)],[(3,437900455312),(8,949724544686)],[(1,232866379236),(4,322183620762)],[(3,437900455312),(8,949724544686)]],[[(1,29921226294029158),(4,94912252160144270),(7,71100148595826569)],[(3,13871515783052710),(4,4355349208396214),(8,21128955258551073)],[(1,29921226294029158),(4,94912252160144270),(7,71100148595826569)],[(3,13871515783052710),(4,4355349208396214),(8,21128955258551073)],[(1,232866379236),(4,322183620762)],[(3,437900455312),(8,949724544686)],[(1,232866379236),(4,322183620762)],[(3,437900455312),(8,949724544686)]],[[(1,3287148907865784),(4,1733384147088048),(8,5442309295046165)],[(3,437900455312),(8,949724544686)],[(1,2138876095530),(4,2867573904468)],[(3,437900455312),(8,949724544686)],[(1,295790929208),(8,2438209070790)],[(3,437900455312),(8,949724544686)],[(1,2701326365938),(4,7012048634060)],[(3,437900455312),(8,949724544686)]],[[(1,2138876095530),(4,2867573904468)],[(3,437900455312),(8,949724544686)],[(1,2138876095530),(4,2867573904468)],[(3,437900455312),(8,949724544686)],[(1,2701326365938),(4,7012048634060)],[(3,437900455312),(8,949724544686)],[(1,2701326365938),(4,7012048634060)],[(3,437900455312),(8,949724544686)]],[[],[],[],[],[],[],[],[]],[[],[],[],[(3,0)],[],[],[],[(3,0)]],[[],[],[],[],[],[],[],[]],[[],[],[],[(3,0)],[],[],[],[]]]
def cap0D28 : Sheet := [[[(2,6569665328042423),(5,51772535650860782),(6,65656046971096792)],[],[(2,6569665328042423),(5,51772535650860782),(6,65656046971096792)],[],[(5,780206637710),(6,1158343362288)],[],[(5,780206637710),(6,1158343362288)],[]],[[(2,6569665328042423),(5,51772535650860782),(6,65656046971096792)],[],[(2,6569665328042423),(5,51772535650860782),(6,65656046971096792)],[],[(5,780206637710),(6,1158343362288)],[],[(5,780206637710),(6,1158343362288)],[]],[[(5,780206637710),(6,1158343362288)],[],[(5,780206637710),(6,1158343362288)],[],[(5,780206637710),(6,1158343362288)],[],[(5,780206637710),(6,1158343362288)],[]],[[(5,780206637710),(6,1158343362288)],[],[(5,780206637710),(6,1158343362288)],[],[(5,780206637710),(6,1158343362288)],[],[(5,780206637710),(6,1158343362288)],[]],[[],[(0,9930122782654666),(5,13832539334395450),(9,1975517082949881)],[],[(0,181784051742002876),(5,28762772448898485),(9,1104142298259098636)],[],[(0,357127396688),(5,524352603310)],[],[(0,7899860358638),(5,22462889641360)]],[[],[(0,357127396688),(5,524352603310)],[],[(0,7899860358638),(5,22462889641360)],[],[(0,357127396688),(5,524352603310)],[],[(0,7899860358638),(5,22462889641360)]],[[(5,5672290011170),(6,8203959988828)],[],[(5,5672290011170),(6,8203959988828)],[],[(5,5672290011170),(6,8203959988828)],[],[(5,5672290011170),(6,8203959988828)],[]],[[(5,5672290011170),(6,8203959988828)],[],[(5,5672290011170),(6,8203959988828)],[],[(5,5672290011170),(6,8203959988828)],[],[(5,5672290011170),(6,8203959988828)],[]],[[(1,1782719507520),(6,9318280492478)],[],[(1,1782719507520),(6,9318280492478)],[],[(2,0)],[],[(2,0)],[]],[[(1,1782719507520),(6,9318280492478)],[],[(1,1782719507520),(6,9318280492478)],[],[(2,0)],[],[],[]],[[],[(0,3932699003870),(5,6269725996128)],[],[(0,1709268362288),(5,5473381637710)],[],[(0,3932699003870),(5,6269725996128)],[],[(0,1709268362288),(5,5473381637710)]],[[],[],[],[],[(2,0)],[],[],[]]]
def cap0D29 : Sheet := [[[],[(0,4195651886624425),(4,41322840678915230),(19,1193368830534460342)],[],[(0,119042465562),(7,477331534436)],[],[(0,4195651886624425),(4,41322840678915230),(19,1193368830534460342)],[],[(0,119042465562),(7,477331534436)]],[[],[(0,28564822163391608),(7,140376416279509182),(11,10522745432099207)],[],[(3,0)],[],[(0,33465613732),(7,168769386266)],[],[(3,0)]],[[],[(0,4195651886624425),(4,41322840678915230),(19,1193368830534460342)],[],[(0,119042465562),(7,477331534436)],[],[(0,4195651886624425),(4,41322840678915230),(19,1193368830534460342)],[],[(0,119042465562),(7,477331534436)]],[[],[(0,33465613732),(7,168769386266)],[],[(3,0)],[],[(0,33465613732),(7,168769386266)],[],[(3,0)]],[[],[(0,4195651886624425),(4,41322840678915230),(19,1193368830534460342)],[],[(0,119042465562),(7,477331534436)],[],[(0,4195651886624425),(4,41322840678915230),(19,1193368830534460342)],[],[(0,119042465562),(7,477331534436)]],[[],[(0,33465613732),(7,168769386266)],[],[(3,0)],[],[(0,33465613732),(7,168769386266)],[],[(3,0)]],[[],[(0,4195651886624425),(4,41322840678915230),(19,1193368830534460342)],[],[(0,119042465562),(7,477331534436)],[],[(0,4195651886624425),(4,41322840678915230),(19,1193368830534460342)],[],[(0,119042465562),(7,477331534436)]],[[],[(0,33465613732),(7,168769386266)],[],[(3,0)],[],[(0,33465613732),(7,168769386266)],[],[]],[[],[(0,253777021688876),(4,1662212536756145),(19,66990687441554976)],[],[(0,24699889318),(19,1957250110680)],[],[(0,253777021688876),(4,1662212536756145),(19,66990687441554976)],[],[(0,24699889318),(19,1957250110680)]],[[],[(0,551224840272),(7,3312125159726)],[],[(3,0)],[],[(0,551224840272),(7,3312125159726)],[],[(3,0)]],[[],[(0,253777021688876),(4,1662212536756145),(19,66990687441554976)],[],[(0,24699889318),(19,1957250110680)],[],[(0,253777021688876),(4,1662212536756145),(19,66990687441554976)],[],[(0,24699889318),(19,1957250110680)]],[[],[(0,551224840272),(7,3312125159726)],[],[(3,0)],[],[(0,551224840272),(7,3312125159726)],[],[]],[[],[],[],[],[],[],[],[]],[[],[],[],[(3,0)],[],[],[],[]]]
def cap0Proof : List Sheet := [cap0D0,cap0D1,cap0D2,cap0D3,cap0D4,cap0D5,cap0D6,cap0D7,cap0D8,cap0D9,cap0D10,cap0D11,cap0D12,cap0D13,cap0D14,cap0D15,cap0D16,cap0D17,cap0D18,cap0D19,cap0D20,cap0D21,cap0D22,cap0D23,cap0D24,cap0D25,cap0D26,cap0D27,cap0D28,cap0D29]
theorem cap0Len : cap0Proof.length = 30 := by decide +kernel
theorem cap0OK : forced C (search 34884238 100000000 [cap0] cap0Proof) = true := by decide +kernel

end WidthTwo
end

-- Cap1Data.lean
section

namespace WidthTwo
open Ch
set_option maxHeartbeats 200000000
set_option maxRecDepth 100000

def cap1D0 : Sheet := [[[],[],[],[],[(2,0)],[],[],[]]]
def cap1D1 : Sheet := [[[(1,65115762732),(4,84884237266)],[],[(1,65115762732),(4,84884237266)],[],[(1,11628079088),(4,38371920910)],[],[(1,0),(4,2)],[]],[[],[],[],[],[],[],[],[]]]
def cap1D2 : Sheet := [[[(1,13958135402),(5,232546780125),(6,353495084470)],[],[(1,13958135402),(5,232546780125),(6,353495084470)],[],[(1,65115762732),(6,234884237266)],[],[(1,65115762732),(6,234884237266)],[]],[[(1,13958135402),(5,232546780125),(6,353495084470)],[],[(1,13958135402),(5,232546780125),(6,353495084470)],[],[(1,65115762732),(6,234884237266)],[],[(1,65115762732),(6,234884237266)],[]],[[(1,95347288198),(6,404652711800)],[],[(1,95347288198),(6,404652711800)],[],[(2,0)],[],[(2,0)],[]],[[(1,95347288198),(6,404652711800)],[],[(1,95347288198),(6,404652711800)],[],[(2,0)],[],[],[]],[[],[],[],[],[],[],[],[]],[[],[(0,65115762732),(5,334884237266)],[],[(5,0)],[],[(0,65115762732),(5,334884237266)],[],[]],[[(1,15115762732),(6,184884237266)],[],[(1,15115762732),(6,184884237266)],[],[(2,0)],[],[],[]]]
def cap1D3 : Sheet := [[[],[],[],[],[],[(0,16273390062),(3,281389152795),(8,1152337457140)],[],[(0,16273390062),(3,281389152795),(8,1152337457140)]],[[],[],[],[(3,0)],[],[],[],[(3,0)]],[[],[(3,34884237266),(8,165115762732)],[],[(3,34884237266),(8,165115762732)],[],[(3,34884237266),(8,165115762732)],[],[(3,34884237266),(8,165115762732)]],[[],[],[],[(3,0)],[],[],[],[]]]
def cap1D4 : Sheet := [[[],[(0,230209322984),(5,330231525465),(6,39559151548)],[],[(0,790716778878),(5,976825250918),(9,432457970201)],[(2,24413785507),(5,82554180952),(10,243032033538)],[(0,272150336636),(5,944211863349),(6,683637800012)],[(2,24413785507),(5,82554180952),(10,243032033538)],[(0,16123973636),(5,23876026362)]],[[],[(0,581411355276),(5,720992709306),(9,297595935415)],[],[(0,44652711800),(5,215347288198)],[(2,24413785507),(5,82554180952),(10,243032033538)],[(0,655810339130),(5,944189660868)],[(2,24413785507),(5,82554180952),(10,243032033538)],[(0,40697748180),(5,109302251818)]],[[],[(0,74421186334),(5,93032033538),(9,32546780125)],[],[(0,153495084470),(5,946504915528)],[],[(0,83720266370),(5,116279733628)],[],[(0,4),(5,13)]],[[],[(0,83720266370),(5,116279733628)],[],[(0,4),(5,13)],[],[(0,83720266370),(5,116279733628)],[],[(0,4),(5,13)]],[[],[(0,65115762732),(5,97384237266)],[],[(0,434884237266),(5,1365115762732)],[],[(0,65115762732),(5,97384237266)],[],[(0,434884237266),(5,1365115762732)]],[[],[],[],[],[(2,0)],[],[],[]]]
def cap1D5 : Sheet := [[[],[(3,13713908111),(4,890627968954),(7,1295658122932)],[],[(4,16123973636),(7,23876026362)],[],[(3,13713908111),(4,890627968954),(7,1295658122932)],[],[(4,16123973636),(7,23876026362)]],[[],[(4,16123973636),(7,23876026362)],[],[(4,16123973636),(7,23876026362)],[],[(4,16123973636),(7,23876026362)],[],[(4,16123973636),(7,23876026362)]],[[],[(4,655810339130),(7,944189660868)],[],[(4,655810339130),(7,944189660868)],[],[(4,655810339130),(7,944189660868)],[],[(4,655810339130),(7,944189660868)]],[[],[(0,205810339130),(7,1044189660868)],[],[(3,0)],[],[(0,205810339130),(7,1044189660868)],[],[(3,0)]],[[],[(0,93038377104),(4,483685376757),(7,1023276246136)],[],[(0,241874406208),(7,893120843462),(11,65004750327)],[],[(0,93038377104),(4,483685376757),(7,1023276246136)],[],[(0,83720266370),(7,316279733628)]],[[],[(0,153495084470),(7,946504915528)],[],[(3,0)],[],[(0,205810339130),(7,944189660868)],[],[(3,0)]],[[],[(0,93038377104),(4,483685376757),(7,1023276246136)],[],[(0,83720266370),(7,316279733628)],[],[(0,93038377104),(4,483685376757),(7,1023276246136)],[],[(0,83720266370),(7,316279733628)]],[[],[(0,205810339130),(7,944189660868)],[],[(3,0)],[],[(0,205810339130),(7,944189660868)],[],[(3,0)]],[[],[(0,93038377104),(4,483685376757),(7,1023276246136)],[],[(0,83720266370),(7,316279733628)],[],[(0,93038377104),(4,483685376757),(7,1023276246136)],[],[(0,83720266370),(7,316279733628)]],[[],[(0,205810339130),(7,944189660868)],[],[(3,0)],[],[(0,205810339130),(7,944189660868)],[],[(3,0)]],[[],[(0,93038377104),(4,483685376757),(7,1023276246136)],[],[(0,83720266370),(7,316279733628)],[],[(0,93038377104),(4,483685376757),(7,1023276246136)],[],[(0,83720266370),(7,316279733628)]],[[],[(0,205810339130),(7,944189660868)],[],[(3,0)],[],[(0,205810339130),(7,944189660868)],[],[]],[[],[],[],[(0,65115762732),(7,272384237266)],[],[],[],[(0,65115762732),(7,272384237266)]],[[],[(0,346504915528),(7,1853495084470)],[],[(3,0)],[],[(0,346504915528),(7,1853495084470)],[],[(3,0)]],[[],[],[],[(0,65115762732),(7,272384237266)],[],[],[],[(0,65115762732),(7,272384237266)]],[[],[(0,346504915528),(7,1853495084470)],[],[(3,0)],[],[(0,346504915528),(7,1853495084470)],[],[]],[[],[(3,9884237266),(12,190115762732)],[],[(3,9884237266),(12,190115762732)],[],[(3,9884237266),(12,190115762732)],[],[(3,9884237266),(12,190115762732)]],[[],[],[],[(3,0)],[],[],[],[]]]
def cap1D6 : Sheet := [[[(2,4137021872078),(5,2843612396362),(9,2919365731557)],[(0,1709105601272),(5,2325578813664),(6,465315585061)],[(2,434884237266),(9,915115762732)],[(0,11628079088),(9,28371920910)],[(2,4137021872078),(5,2843612396362),(9,2919365731557)],[(0,1744433888159),(5,5279184910540),(6,3976381201298)],[(2,434884237266),(9,915115762732)],[(0,38371920910),(5,51628079088)]],[[(2,4137021872078),(5,2843612396362),(9,2919365731557)],[(0,1744433888159),(5,5279184910540),(6,3976381201298)],[(2,434884237266),(9,915115762732)],[(0,38371920910),(5,51628079088)],[(2,4137021872078),(5,2843612396362),(9,2919365731557)],[(0,1744433888159),(5,5279184910540),(6,3976381201298)],[(2,434884237266),(9,915115762732)],[(0,38371920910),(5,51628079088)]],[[(2,1118544239760),(5,895184470004),(9,886271290233)],[(0,1721148126673),(5,4651268639734),(6,2827583233590)],[(2,304652711800),(9,845347288198)],[(0,127615762732),(5,184884237266)],[(2,1118544239760),(5,895184470004),(9,886271290233)],[(0,1721148126673),(5,4651268639734),(6,2827583233590)],[(2,304652711800),(9,845347288198)],[(0,127615762732),(5,184884237266)]],[[],[],[(1,2020593064648),(2,16562556280781),(9,52116850654568)],[],[(2,0)],[],[(2,0)],[]],[[],[],[],[],[],[],[],[]],[[(1,5810339130),(14,1394189660868)],[],[(1,5810339130),(14,1394189660868)],[],[(2,0)],[],[],[]]]
def cap1D7 : Sheet := [[[(1,8814268970136),(4,12908166900434),(8,877564129427)],[],[(1,399996828216),(4,600003171782)],[(3,1218166797583),(4,6913736110592),(11,18618097091822)],[(1,11105141166382),(4,8316777850489),(8,53478080983126)],[],[(1,2504652711800),(4,7195347288198)],[(4,216273390062),(11,633726609936)]],[[],[],[],[],[],[(0,36933062154),(3,801960014963),(16,66311106922880)],[],[(0,36933062154),(3,801960014963),(16,66311106922880)]],[[],[],[],[(3,0)],[],[],[],[(3,0)]],[[],[(3,13958135402),(16,1286041864596)],[],[(3,13958135402),(16,1286041864596)],[],[(3,13958135402),(16,1286041864596)],[],[(3,13958135402),(16,1286041864596)]],[[],[],[],[(3,0)],[],[],[],[]]]
def cap1D8 : Sheet := [[[(1,9082150233785),(5,50695187229748),(6,174163135100840),(13,243259527435623)],[],[(1,12333855170951),(5,407415779818506),(6,1497087886753115),(13,3341062478257424)],[],[(1,1936444607572),(6,10695464497239),(13,10968090895186)],[],[(1,9716279586698),(6,95343735802039),(13,221739984611260)],[]],[[(1,185810339130),(6,974189660868)],[],[(1,185810339130),(6,974189660868)],[],[(2,0)],[],[(2,0)],[]],[[],[(0,12442857512008),(5,17158103391309),(6,2599039096680)],[],[(0,28326600127790),(5,24423295570694),(9,30250104301513)],[(2,41487463375),(5,140076108098),(18,8328436428524)],[(0,19242845118736),(5,62731741294173),(6,46725413587088)],[(2,41487463375),(5,140076108098),(18,8328436428524)],[(0,1146041864596),(5,1613958135402)]],[[],[(0,6349131004922),(5,5373304865648),(9,7077564129427)],[],[(0,390716778878),(9,2709283221120)],[(2,41487463375),(5,140076108098),(18,8328436428524)],[(0,5241830001246),(5,7158169998752)],[(2,41487463375),(5,140076108098),(18,8328436428524)],[(0,444884237266),(5,1165115762732)]],[[],[(0,9768185901746),(5,7816533623198),(9,12215280475053)],[],[(0,683771014898),(9,7216228985100)],[],[(0,4753450679508),(5,6246549320490)],[],[(0,990115762732),(5,2684884237266)]],[[],[(0,4753450679508),(5,6246549320490)],[],[(0,990115762732),(5,2684884237266)],[],[(0,4753450679508),(5,6246549320490)],[],[(0,990115762732),(5,2684884237266)]],[[],[(0,65115762732),(5,92696737266)],[],[(0,1290716778878),(5,4009283221120)],[],[(0,65115762732),(5,92696737266)],[],[(0,674884237266),(5,2085115762732)]],[[],[],[],[],[(2,0)],[],[],[]]]
def cap1D9 : Sheet := [[[],[(3,1774220143843),(4,7368557195200),(7,7457222660954)],[],[(0,1013704098902),(4,20776511832121),(7,32809784068974)],[],[(3,1774220143843),(4,7368557195200),(7,7457222660954)],[],[(4,1146041864596),(7,1613958135402)]],[[],[(0,1013704098902),(4,20776511832121),(7,32809784068974)],[],[(0,1013704098902),(4,20776511832121),(7,32809784068974)],[],[(4,1146041864596),(7,1613958135402)],[],[(4,1146041864596),(7,1613958135402)]],[[],[(0,7560893503088),(4,73556857643991),(7,128082248852918)],[],[(0,5241830001246),(7,19158169998752)],[],[(0,7560893503088),(4,73556857643991),(7,128082248852918)],[],[(0,5241830001246),(7,19158169998752)]],[[],[(0,254284457040),(7,930474695495),(11,515240847462)],[],[(3,0)],[],[(0,346273390062),(7,1583726609936)],[],[(3,0)]],[[],[(0,6060339645254),(4,118368467308853),(11,430771193045890)],[],[(0,537243896888),(11,4812756103110)],[],[(0,6060339645254),(4,118368467308853),(11,430771193045890)],[],[(0,4753450679508),(7,16846549320490)]],[[],[(0,683771014898),(11,7216228985100)],[],[(3,0)],[],[(0,346273390062),(7,1443726609936)],[],[(3,0)]],[[],[(0,6060339645254),(4,118368467308853),(11,430771193045890)],[],[(0,4753450679508),(7,16846549320490)],[],[(0,6060339645254),(4,118368467308853),(11,430771193045890)],[],[(0,4753450679508),(7,16846549320490)]],[[],[(0,346273390062),(7,1443726609936)],[],[(3,0)],[],[(0,346273390062),(7,1443726609936)],[],[(3,0)]],[[],[(0,6060339645254),(4,118368467308853),(11,430771193045890)],[],[(0,4753450679508),(7,16846549320490)],[],[(0,6060339645254),(4,118368467308853),(11,430771193045890)],[],[(0,4753450679508),(7,16846549320490)]],[[],[(0,346273390062),(7,1443726609936)],[],[(3,0)],[],[(0,346273390062),(7,1443726609936)],[],[(3,0)]],[[],[(0,6060339645254),(4,118368467308853),(11,430771193045890)],[],[(0,4753450679508),(7,16846549320490)],[],[(0,6060339645254),(4,118368467308853),(11,430771193045890)],[],[(0,4753450679508),(7,16846549320490)]],[[],[(0,346273390062),(7,1443726609936)],[],[(3,0)],[],[(0,346273390062),(7,1443726609936)],[],[]],[[],[(0,2883409578566),(4,39112549569890),(11,204554040851541)],[],[(0,65115762732),(7,258321737266)],[],[(0,2883409578566),(4,39112549569890),(11,204554040851541)],[],[(0,65115762732),(7,258321737266)]],[[],[(0,2876692036032),(7,14123307963966)],[],[(3,0)],[],[(0,2876692036032),(7,14123307963966)],[],[(3,0)]],[[],[(0,2883409578566),(4,39112549569890),(11,204554040851541)],[],[(0,65115762732),(7,258321737266)],[],[(0,2883409578566),(4,39112549569890),(11,204554040851541)],[],[(0,65115762732),(7,258321737266)]],[[],[(0,2876692036032),(7,14123307963966)],[],[(3,0)],[],[(0,2876692036032),(7,14123307963966)],[],[]],[[],[],[],[],[],[],[],[]],[[],[(0,41855375510),(11,1858144624488)],[],[(3,0)],[],[(0,41855375510),(11,1858144624488)],[],[]]]
def cap1D10 : Sheet := [[[],[],[],[],[],[],[],[]],[[],[],[],[],[],[],[],[]],[[(1,11554070818),(22,22488445929180)],[],[(1,11554070818),(22,22488445929180)],[],[(2,0)],[],[(2,0)],[]],[[(1,11554070818),(22,22488445929180)],[],[(1,11554070818),(22,22488445929180)],[],[(2,0)],[],[],[]]]
def cap1D11 : Sheet := [[[(1,46968453021454),(4,66512600685743),(7,8418946292800)],[(3,681745948044),(4,278770815590),(24,290639483236363)],[(1,178556561083868),(4,610718412053384),(7,446525026862745)],[(3,681745948044),(4,278770815590),(24,290639483236363)],[(1,882953433118110),(4,1024240402820250),(8,569606164061637)],[(3,509237266),(24,346365762732)],[(1,5169283221120),(4,7550716778878)],[(3,509237266),(24,346365762732)]],[[(1,178556561083868),(4,610718412053384),(7,446525026862745)],[(3,681745948044),(4,278770815590),(24,290639483236363)],[(1,178556561083868),(4,610718412053384),(7,446525026862745)],[(3,681745948044),(4,278770815590),(24,290639483236363)],[(1,5169283221120),(4,7550716778878)],[(3,509237266),(24,346365762732)],[(1,5169283221120),(4,7550716778878)],[(3,509237266),(24,346365762732)]],[[(1,639845183604387),(4,745810410880992),(8,394244405514618)],[(3,509237266),(24,346365762732)],[(1,11719701867090),(4,16630298132908)],[(3,509237266),(24,346365762732)],[(1,358272423991554),(4,121974099488305),(8,1751053476520138)],[(3,509237266),(24,346365762732)],[(1,316134237266),(4,843240762732)],[(3,509237266),(24,346365762732)]],[[(1,11719701867090),(4,16630298132908)],[(3,509237266),(24,346365762732)],[(1,11719701867090),(4,16630298132908)],[(3,509237266),(24,346365762732)],[(1,316134237266),(4,843240762732)],[(3,509237266),(24,346365762732)],[(1,316134237266),(4,843240762732)],[(3,509237266),(24,346365762732)]],[[],[],[],[],[],[(3,23307963966),(24,20876692036032)],[],[(3,23307963966),(24,20876692036032)]],[[],[],[],[(3,0)],[],[],[],[(3,0)]],[[],[(3,23307963966),(24,20876692036032)],[],[(3,23307963966),(24,20876692036032)],[],[(3,23307963966),(24,20876692036032)],[],[(3,23307963966),(24,20876692036032)]],[[],[],[],[(3,0)],[],[],[],[]]]
def cap1D12 : Sheet := [[[(5,608826276761),(6,796372754728),(26,95194800968508)],[],[(5,608826276761),(6,796372754728),(26,95194800968508)],[],[(5,1561474054381),(6,867323643136),(26,985871202302480)],[],[(5,1561474054381),(6,867323643136),(26,985871202302480)],[]],[[(5,608826276761),(6,796372754728),(26,95194800968508)],[],[(5,608826276761),(6,796372754728),(26,95194800968508)],[],[(5,1561474054381),(6,867323643136),(26,985871202302480)],[],[(5,1561474054381),(6,867323643136),(26,985871202302480)],[]],[[],[(0,267225002577668),(5,322279829283956),(9,132795168138373)],[],[(0,7591116423536),(9,59708883576462)],[],[(0,5181354263182),(5,7318645736816)],[],[(0,6294884237266),(5,17565115762732)]],[[],[(0,5181354263182),(5,7318645736816)],[],[(0,6294884237266),(5,17565115762732)],[],[(0,5181354263182),(5,7318645736816)],[],[(0,6294884237266),(5,17565115762732)]],[[],[(0,3972061526712),(5,6102938473286)],[],[(0,13490716778878),(5,42709283221120)],[],[(0,3972061526712),(5,6102938473286)],[],[(0,13490716778878),(5,42709283221120)]],[[],[],[],[],[(2,0)],[],[],[]]]
def cap1D13 : Sheet := [[[],[(0,2015769958145),(4,32822804030582),(19,1545661426011270)],[],[(0,36269479842280),(7,139230520157718)],[],[(0,2015769958145),(4,32822804030582),(19,1545661426011270)],[],[(0,36269479842280),(7,139230520157718)]],[[],[(0,245829430680596),(7,834386624220500),(11,747483945098901)],[],[(3,0)],[],[(0,201410339130),(7,948189660868)],[],[(3,0)]],[[],[(0,2015769958145),(4,32822804030582),(19,1545661426011270)],[],[(0,36269479842280),(7,139230520157718)],[],[(0,2015769958145),(4,32822804030582),(19,1545661426011270)],[],[(0,36269479842280),(7,139230520157718)]],[[],[(0,201410339130),(7,948189660868)],[],[(3,0)],[],[(0,201410339130),(7,948189660868)],[],[(3,0)]],[[],[(0,2015769958145),(4,32822804030582),(19,1545661426011270)],[],[(0,36269479842280),(7,139230520157718)],[],[(0,2015769958145),(4,32822804030582),(19,1545661426011270)],[],[(0,36269479842280),(7,139230520157718)]],[[],[(0,201410339130),(7,948189660868)],[],[(3,0)],[],[(0,201410339130),(7,948189660868)],[],[(3,0)]],[[],[(0,2015769958145),(4,32822804030582),(19,1545661426011270)],[],[(0,36269479842280),(7,139230520157718)],[],[(0,2015769958145),(4,32822804030582),(19,1545661426011270)],[],[(0,36269479842280),(7,139230520157718)]],[[],[(0,201410339130),(7,948189660868)],[],[(3,0)],[],[(0,201410339130),(7,948189660868)],[],[]],[[],[(0,257987731427),(4,2953368411188),(19,183813643857382)],[],[(0,14135450272),(7,60864549726)],[],[(0,257987731427),(4,2953368411188),(19,183813643857382)],[],[(0,14135450272),(7,60864549726)]],[[],[(0,10341652381398),(7,58058347618600)],[],[(3,0)],[],[(0,10341652381398),(7,58058347618600)],[],[(3,0)]],[[],[(0,257987731427),(4,2953368411188),(19,183813643857382)],[],[(0,14135450272),(7,60864549726)],[],[(0,257987731427),(4,2953368411188),(19,183813643857382)],[],[(0,14135450272),(7,60864549726)]],[[],[(0,10341652381398),(7,58058347618600)],[],[(3,0)],[],[(0,10341652381398),(7,58058347618600)],[],[]],[[],[],[],[],[],[],[],[]],[[],[(0,1266614648),(19,698733385350)],[],[(3,0)],[],[(0,1266614648),(19,698733385350)],[],[]]]
def cap1D14 : Sheet := [[[],[],[],[],[],[],[],[]],[[],[],[],[],[],[],[],[]],[[(1,4341877066),(30,92995658122932)],[],[(1,4341877066),(30,92995658122932)],[],[(2,0)],[],[(2,0)],[]],[[(1,4341877066),(30,92995658122932)],[],[(1,4341877066),(30,92995658122932)],[],[(2,0)],[],[],[]]]
def cap1D15 : Sheet := [[[(1,2387103130613760),(4,3350099289006352),(7,444797580379885)],[(3,2400265104402),(4,1271968832932),(32,9599727766062663)],[(1,3199632693263337),(4,10806072167821306),(7,7952195138915354)],[(3,2400265104402),(4,1271968832932),(32,9599727766062663)],[(1,13804996082451830),(4,15061034974669418),(8,10198368942878749)],[(3,2938473286),(32,22922061526712)],[(1,21593406274546),(4,31206593725452)],[(3,2938473286),(32,22922061526712)]],[[(1,3199632693263337),(4,10806072167821306),(7,7952195138915354)],[(3,2400265104402),(4,1271968832932),(32,9599727766062663)],[(1,3199632693263337),(4,10806072167821306),(7,7952195138915354)],[(3,2400265104402),(4,1271968832932),(32,9599727766062663)],[(1,21593406274546),(4,31206593725452)],[(3,2938473286),(32,22922061526712)],[(1,21593406274546),(4,31206593725452)],[(3,2938473286),(32,22922061526712)]],[[(1,3284866800541649),(4,3598876523596046),(8,2362956675862302)],[(3,2938473286),(32,22922061526712)],[(1,24541140175176),(4,34433859824822)],[(3,2938473286),(32,22922061526712)],[(1,3083845023168),(8,17416154976830)],[(3,2938473286),(32,22922061526712)],[(1,21077938473286),(4,55922061526712)],[(3,2938473286),(32,22922061526712)]],[[(1,24541140175176),(4,34433859824822)],[(3,2938473286),(32,22922061526712)],[(1,24541140175176),(4,34433859824822)],[(3,2938473286),(32,22922061526712)],[(1,21077938473286),(4,55922061526712)],[(3,2938473286),(32,22922061526712)],[(1,21077938473286),(4,55922061526712)],[(3,2938473286),(32,22922061526712)]],[[],[(3,1432210401620),(7,2341461800136),(32,26599926327798241)],[],[(3,1432210401620),(7,2341461800136),(32,26599926327798241)],[],[(3,8347618600),(32,86141652381398)],[],[(3,8347618600),(32,86141652381398)]],[[],[],[],[(3,0)],[],[],[],[(3,0)]],[[],[(3,8347618600),(32,86141652381398)],[],[(3,8347618600),(32,86141652381398)],[],[(3,8347618600),(32,86141652381398)],[],[(3,8347618600),(32,86141652381398)]],[[],[],[],[(3,0)],[],[],[],[]]]
def cap1D16 : Sheet := [[[],[(0,2962700260709026),(5,3704941062570164),(9,1249858676720807)],[],[(0,10981973818128),(9,82318026181870)],[],[(0,4251129081282),(5,6048870918716)],[],[(0,129590716778878),(5,362909283221120)]],[[],[(0,4251129081282),(5,6048870918716)],[],[(0,129590716778878),(5,362909283221120)],[],[(0,4251129081282),(5,6048870918716)],[],[(0,129590716778878),(5,362909283221120)]],[[],[(0,10874332376410),(5,16825667623588)],[],[(0,18548864575150),(5,58851135424848)],[],[(0,10874332376410),(5,16825667623588)],[],[(0,18548864575150),(5,58851135424848)]],[[(1,23390062),(34,2318726609936)],[],[(1,23390062),(34,2318726609936)],[],[(2,0)],[],[],[]]]
def cap1D17 : Sheet := [[[],[],[],[(0,29757903568980),(7,115182096431018)],[],[],[],[(0,29757903568980),(7,115182096431018)]],[[],[(0,1611982593730786),(7,6180022534080488),(11,3614494872188723)],[],[(3,0)],[],[(0,20548464930492),(7,97991535069506)],[],[(3,0)]],[[],[],[],[(0,29757903568980),(7,115182096431018)],[],[],[],[(0,29757903568980),(7,115182096431018)]],[[],[(0,20548464930492),(7,97991535069506)],[],[(3,0)],[],[(0,20548464930492),(7,97991535069506)],[],[(3,0)]],[[],[],[],[(0,29757903568980),(7,115182096431018)],[],[],[],[(0,29757903568980),(7,115182096431018)]],[[],[(0,20548464930492),(7,97991535069506)],[],[(3,0)],[],[(0,20548464930492),(7,97991535069506)],[],[(3,0)]],[[],[],[],[(0,29757903568980),(7,115182096431018)],[],[],[],[(0,29757903568980),(7,115182096431018)]],[[],[(0,20548464930492),(7,97991535069506)],[],[(3,0)],[],[(0,20548464930492),(7,97991535069506)],[],[]],[[],[],[],[(0,10874332376410),(7,47175667623588)],[],[],[],[(0,10874332376410),(7,47175667623588)]],[[],[(0,7037066277040),(7,40012933722958)],[],[(3,0)],[],[(0,7037066277040),(7,40012933722958)],[],[(3,0)]],[[],[],[],[(0,10874332376410),(7,47175667623588)],[],[],[],[(0,10874332376410),(7,47175667623588)]],[[],[(0,7037066277040),(7,40012933722958)],[],[(3,0)],[],[(0,7037066277040),(7,40012933722958)],[],[]]]
def cap1D18 : Sheet := [[[(2,5195183470231760555),(5,2781961602144446010),(9,646211733528469774),(13,7639218994095323657)],[(0,9503146109610230351),(5,5121546388497645248),(6,85626327134163597336),(13,242231255067728527061)],[(2,10310211675358270),(9,19968037372129037),(13,22924250952512690)],[(0,68840307839266),(13,418859692160732)],[(2,50613225903632852),(5,33911289332282895),(9,29536984764084250)],[(0,867421259331113926),(5,3017029843645167536),(6,2717161278523026529),(13,154470218500692005)],[(2,92492987628576),(9,167807012371422)],[(0,7757259473170300),(5,6597531195858974),(9,5398009330970723)]],[[(2,50613225903632852),(5,33911289332282895),(9,29536984764084250)],[(0,284130482524348),(5,601256898260699),(6,380612619214950)],[(2,92492987628576),(9,167807012371422)],[(0,38492643934713685),(5,20427673968766118),(9,47232482096520194)],[(2,50613225903632852),(5,33911289332282895),(9,29536984764084250)],[(0,18690331409521122),(5,64899622999355231),(6,57146945591123644)],[(2,92492987628576),(9,167807012371422)],[(0,331710044302110),(5,421089955697888)]],[[(2,50613225903632852),(5,33911289332282895),(9,29536984764084250)],[(0,441380288384400),(5,702558769465739),(6,298060942149858)],[(2,92492987628576),(9,167807012371422)],[(0,15220865515202782),(5,635080381189193),(9,31038454103608022)],[(2,50613225903632852),(5,33911289332282895),(9,29536984764084250)],[(0,18690331409521122),(5,64899622999355231),(6,57146945591123644)],[(2,92492987628576),(9,167807012371422)],[(0,331710044302110),(5,421089955697888)]],[[(2,50613225903632852),(5,33911289332282895),(9,29536984764084250)],[(0,18690331409521122),(5,64899622999355231),(6,57146945591123644)],[(2,92492987628576),(9,167807012371422)],[(0,331710044302110),(5,421089955697888)],[(2,50613225903632852),(5,33911289332282895),(9,29536984764084250)],[(0,18690331409521122),(5,64899622999355231),(6,57146945591123644)],[(2,92492987628576),(9,167807012371422)],[(0,331710044302110),(5,421089955697888)]],[[(2,48527307560243930),(5,33587406769432984),(9,28743385670323083)],[(0,1940488721334542),(5,2614185664422419),(6,651325614243036)],[(2,129590716778878),(9,246809283221120)],[(0,202486302097732),(9,453813697902266)],[(2,48527307560243930),(5,33587406769432984),(9,28743385670323083)],[(0,12441644159194678),(5,42001896616212004),(6,35756159224593315)],[(2,129590716778878),(9,246809283221120)],[(0,215040853092082),(5,277459146907916)]],[[(2,48527307560243930),(5,33587406769432984),(9,28743385670323083)],[(0,12441644159194678),(5,42001896616212004),(6,35756159224593315)],[(2,129590716778878),(9,246809283221120)],[(0,215040853092082),(5,277459146907916)],[(2,48527307560243930),(5,33587406769432984),(9,28743385670323083)],[(0,12441644159194678),(5,42001896616212004),(6,35756159224593315)],[(2,129590716778878),(9,246809283221120)],[(0,215040853092082),(5,277459146907916)]],[[(2,13001115290463294),(5,10702870669127203),(9,8373314040409500)],[(0,18535238430801124),(5,54342466738293953),(6,37595794830904920)],[(2,175637909971318),(9,448862090028680)],[(0,56157903568980),(5,78762096431018)],[(2,13001115290463294),(5,10702870669127203),(9,8373314040409500)],[(0,18535238430801124),(5,54342466738293953),(6,37595794830904920)],[(2,175637909971318),(9,448862090028680)],[(0,56157903568980),(5,78762096431018)]],[[],[],[(1,147056896281263981),(2,1245500134994905356),(9,3709409268723830660)],[],[(2,0)],[],[(2,0)],[]],[[(2,3106193918628377),(5,1843389332099280),(9,2848466749272340)],[(0,295942323815606),(5,403022708496979),(6,75034967687412)],[(2,18548864575150),(9,39501135424848)],[(0,885421827095842),(5,169349680320626),(9,1872948492583529)],[(2,3106193918628377),(5,1843389332099280),(9,2848466749272340)],[(0,6192956908868234),(5,19104170233068777),(6,14365372858062986)],[(2,18548864575150),(9,39501135424848)],[(0,6558110792136),(5,8921889207862)]],[[(2,3106193918628377),(5,1843389332099280),(9,2848466749272340)],[(0,6192956908868234),(5,19104170233068777),(6,14365372858062986)],[(2,18548864575150),(9,39501135424848)],[(0,6558110792136),(5,8921889207862)],[(2,3106193918628377),(5,1843389332099280),(9,2848466749272340)],[(0,6192956908868234),(5,19104170233068777),(6,14365372858062986)],[(2,18548864575150),(9,39501135424848)],[(0,6558110792136),(5,8921889207862)]],[[(2,1657571315448633),(5,1164764432554994),(9,1741764251996370)],[],[(2,26223396773890),(9,73176603226108)],[],[(2,1657571315448633),(5,1164764432554994),(9,1741764251996370)],[],[(2,26223396773890),(9,73176603226108)],[]],[[],[],[],[],[(2,0)],[],[(2,0)],[]]]
def cap1D19 : Sheet := [[[(1,202247617473041051),(4,307507184951045892),(8,2812797575913054)],[],[(1,183040409042462),(4,279234590957536)],[(3,191759526384202043),(4,1048028864083659378),(11,2666803309532138576)],[(1,127876785619086668),(4,102776780078116011),(8,592844834302797318)],[],[(1,132372657792530),(4,382387342207468)],[(4,121941125718490),(11,338758874281508)]],[[(1,15589449406061937),(4,22407861494640104),(8,2122089099297956)],[],[(1,61013469680820),(4,90736530319178)],[],[(1,19416019528143886),(4,10421153410087144),(8,102223427061768967)],[],[(1,54338401524218),(4,155461598475780)],[]],[[(1,61013469680820),(4,90736530319178)],[],[(1,61013469680820),(4,90736530319178)],[],[(1,54338401524218),(4,155461598475780)],[],[(1,54338401524218),(4,155461598475780)],[]]]
def cap1D20 : Sheet := [[[(1,189092963116649160277),(5,1089489719147709595757),(6,3785542661698140564970),(13,5085696996737500678992)],[],[(1,17716699463886119481),(5,2892185510939108299481),(6,10079586665304454770248),(13,21347323646592550810786)],[],[(1,7467235573913803),(6,43279442654500430),(13,45970221771585764)],[],[(1,11568412355874523),(6,115408729593250964),(13,255783758050874510)],[]],[[(1,479355568695902),(6,2590644431304096)],[],[(1,479355568695902),(6,2590644431304096)],[],[(2,0)],[],[(2,0)],[]],[[],[],[],[],[(1,61013469680820),(6,248186530319178)],[],[(1,61013469680820),(6,248186530319178)],[]],[[],[],[],[],[(1,61013469680820),(6,248186530319178)],[],[(1,61013469680820),(6,248186530319178)],[]],[[(1,16305267978930),(6,84154732021068)],[],[(1,16305267978930),(6,84154732021068)],[],[(2,0)],[],[(2,0)],[]],[[(1,16305267978930),(6,84154732021068)],[],[(1,16305267978930),(6,84154732021068)],[],[(2,0)],[],[(2,0)],[]],[[],[],[],[],[(1,61013469680820),(6,248186530319178)],[],[(1,61013469680820),(6,248186530319178)],[]],[[],[],[],[],[(1,61013469680820),(6,248186530319178)],[],[(1,61013469680820),(6,248186530319178)],[]],[[(1,16305267978930),(6,84154732021068)],[],[(1,16305267978930),(6,84154732021068)],[],[(2,0)],[],[(2,0)],[]],[[(1,16305267978930),(6,84154732021068)],[],[(1,16305267978930),(6,84154732021068)],[],[(2,0)],[],[],[]]]
def cap1D21 : Sheet := [[[(1,85985207429501852),(4,137664111896456588),(7,190583530709138874),(12,471679549964902682)],[(3,22303851502727253260),(4,9711511103928546439),(8,20534062717279709982),(12,6064800976064490315)],[(1,361879594862356),(4,968552020425770),(7,724968384711871)],[(3,42085476410728494),(4,23133692648370997),(8,35257930940900506)],[(1,38000680066496179),(8,22075914083840110),(12,152035505849663708)],[(3,13800326840578),(8,36299673159420)],[(1,239163072849820270),(4,225670266776177922),(8,142676660374001805)],[(3,28959884237266),(8,53840115762732)]],[[(1,4104525798822052),(4,8221960857013208),(7,4753113344164737)],[(3,42085476410728494),(4,23133692648370997),(8,35257930940900506)],[(1,15481052650789703),(4,55166086258208666),(7,48254001091001628)],[(3,42085476410728494),(4,23133692648370997),(8,35257930940900506)],[(1,205899336615294550),(4,147295632435484462),(8,203231030949220985)],[(3,28959884237266),(8,53840115762732)],[(1,111751110021198),(4,144408889978800)],[(3,28959884237266),(8,53840115762732)]],[[(1,4952135243882892),(4,7726953530194478),(7,2981511225922627)],[(3,42085476410728494),(4,23133692648370997),(8,35257930940900506)],[(1,15481052650789703),(4,55166086258208666),(7,48254001091001628)],[(3,42085476410728494),(4,23133692648370997),(8,35257930940900506)],[(1,172635600380768830),(4,68920998094791002),(8,263785401524440165)],[(3,28959884237266),(8,53840115762732)],[(1,111751110021198),(4,144408889978800)],[(3,28959884237266),(8,53840115762732)]],[[(1,15481052650789703),(4,55166086258208666),(7,48254001091001628)],[(3,42085476410728494),(4,23133692648370997),(8,35257930940900506)],[(1,15481052650789703),(4,55166086258208666),(7,48254001091001628)],[(3,42085476410728494),(4,23133692648370997),(8,35257930940900506)],[(1,111751110021198),(4,144408889978800)],[(3,28959884237266),(8,53840115762732)],[(1,111751110021198),(4,144408889978800)],[(3,28959884237266),(8,53840115762732)]],[[(1,596751038064576),(4,803549578152860),(7,182099383782561)],[(3,5039982813027899),(4,2874204121906310),(8,4306513065065788)],[(1,15499702896585335),(4,53640389257099154),(7,45387447846315508)],[(3,5039982813027899),(4,2874204121906310),(8,4306513065065788)],[(1,151219026017885130),(4,33280470563842442),(8,287952503418272425)],[(3,54338401524218),(8,105761598475780)],[(1,108886016460946),(4,142873983539052)],[(3,54338401524218),(8,105761598475780)]],[[(1,15499702896585335),(4,53640389257099154),(7,45387447846315508)],[(3,5039982813027899),(4,2874204121906310),(8,4306513065065788)],[(1,15499702896585335),(4,53640389257099154),(7,45387447846315508)],[(3,5039982813027899),(4,2874204121906310),(8,4306513065065788)],[(1,108886016460946),(4,142873983539052)],[(3,54338401524218),(8,105761598475780)],[(1,108886016460946),(4,142873983539052)],[(3,54338401524218),(8,105761598475780)]],[[(1,77942305559018195),(4,231897292645458068),(7,158726301795523734)],[(3,127668581651237456),(4,89308305032689697),(8,122468413316072844)],[(1,77942305559018195),(4,231897292645458068),(7,158726301795523734)],[(3,127668581651237456),(4,89308305032689697),(8,122468413316072844)],[(1,119063469680820),(4,169461530319178)],[(3,5967096100616),(8,15460903899382)],[(1,119063469680820),(4,169461530319178)],[(3,5967096100616),(8,15460903899382)]],[[],[],[],[(3,0)],[],[],[],[(3,0)]]]
def cap1D22 : Sheet := [[[],[(0,418864593984152462),(5,620940476341509416),(9,27030429674338119)],[],[(0,521890734726012896),(5,274904358612500654),(9,2723710406661486447)],[],[(0,636897275291472),(5,959602724708526)],[],[(0,571972461171370),(5,1642927538828628)]],[[],[(0,636897275291472),(5,959602724708526)],[],[(0,571972461171370),(5,1642927538828628)],[],[(0,636897275291472),(5,959602724708526)],[(5,2538828628),(46,571972461171370)],[(0,571972461171370),(5,1642927538828628)]]]
def cap1D23 : Sheet := [[[],[],[],[],[],[],[],[]],[[],[(0,84234630406468),(7,444945369593530)],[],[(3,0)],[],[(0,84234630406468),(7,444945369593530)],[],[(3,0)]],[[],[],[],[],[],[],[],[]],[[],[(0,84234630406468),(7,444945369593530)],[],[(3,0)],[],[(0,84234630406468),(7,444945369593530)],[],[(3,0)]],[[],[],[],[],[],[],[],[]],[[],[(0,84234630406468),(7,444945369593530)],[],[(3,0)],[],[(0,84234630406468),(7,444945369593530)],[],[(3,0)]],[[],[],[],[],[],[],[],[]]]
def cap1D24 : Sheet := [[[(2,1021202130398409876923),(5,432227993660596628060),(9,1025408455025068993196),(13,159390556715924501817)],[(0,112269897335811328877),(5,178733010722699155294),(6,250459559297721015260),(13,620259366743768500565)],[(2,21468623754730),(9,48806376245268)],[(0,111600712492923765),(9,68306037561995600),(13,435086249945080632)],[(2,2112812563871444960),(5,1039824352201964439),(9,2010158183926590598)],[(0,416896838478279050),(5,1105435355356946139),(6,818002606164774808)],[(2,243908864575150),(9,455391135424848)],[(0,1765259775833312232),(5,1726939274937837494),(9,972638949228850271)]],[[(2,21468623754730),(9,48806376245268)],[(0,551322897492649820),(9,212074299329207708),(13,2560659703178142469)],[(2,21468623754730),(9,48806376245268)],[(0,21468623754730),(9,456843876245268)],[(2,243908864575150),(9,455391135424848)],[(0,1330683529527798876),(5,1400103868586285742),(9,488283801885915379)],[(2,243908864575150),(9,455391135424848)],[(0,679196129016116),(9,3926603870983882)]],[[(2,2112812563871444960),(5,1039824352201964439),(9,2010158183926590598)],[(0,1046300322359838890),(5,2085642857161968475),(6,1189745220478192632)],[(2,243908864575150),(9,455391135424848)],[(0,3063012858770472073),(5,2355948455934727190),(9,2792752285294800734)],[(2,2112812563871444960),(5,1039824352201964439),(9,2010158183926590598)],[(0,1056435545334295220),(5,3810424506118615155),(6,3337787848547089622)],[(2,243908864575150),(9,455391135424848)],[(0,490407048171366),(5,636392951828632)]],[[(2,243908864575150),(9,455391135424848)],[(0,2193860366159445361),(5,1810803136127776078),(9,1715516497712778558)],[(2,243908864575150),(9,455391135424848)],[(0,18862397765096),(9,121440727234902)],[(2,243908864575150),(9,455391135424848)],[(0,1363359082884536),(5,1707840917115462)],[(2,243908864575150),(9,455391135424848)],[(0,453788864575150),(5,1108251135424848)]],[[(2,2112812563871444960),(5,1039824352201964439),(9,2010158183926590598)],[(0,19668858871298744),(5,30631484431406947),(6,11616956697294306)],[(2,243908864575150),(9,455391135424848)],[(0,1297753082937159840),(5,629009180996889695),(9,1820113336065950462)],[(2,2112812563871444960),(5,1039824352201964439),(9,2010158183926590598)],[(0,1056435545334295220),(5,3810424506118615155),(6,3337787848547089622)],[(2,243908864575150),(9,455391135424848)],[(0,490407048171366),(5,636392951828632)]],[[(2,243908864575150),(9,455391135424848)],[(0,863176836631646484),(5,410699267541490335),(9,1227232695826863178)],[(2,243908864575150),(9,455391135424848)],[(0,527997327950090),(9,3845602672049908)],[(2,243908864575150),(9,455391135424848)],[(0,1363359082884536),(5,1707840917115462)],[(2,243908864575150),(9,455391135424848)],[(0,453788864575150),(5,1108251135424848)]],[[(2,2112812563871444960),(5,1039824352201964439),(9,2010158183926590598)],[(0,1056435545334295220),(5,3810424506118615155),(6,3337787848547089622)],[(2,243908864575150),(9,455391135424848)],[(0,490407048171366),(5,636392951828632)],[(2,2112812563871444960),(5,1039824352201964439),(9,2010158183926590598)],[(0,1056435545334295220),(5,3810424506118615155),(6,3337787848547089622)],[(2,243908864575150),(9,455391135424848)],[(0,490407048171366),(5,636392951828632)]],[[(2,243908864575150),(9,455391135424848)],[(0,1363359082884536),(5,1707840917115462)],[(2,243908864575150),(9,455391135424848)],[(0,453788864575150),(5,1108251135424848)],[(2,243908864575150),(9,455391135424848)],[(0,1363359082884536),(5,1707840917115462)],[(2,243908864575150),(9,455391135424848)],[(0,453788864575150),(5,1108251135424848)]],[[(2,2020732494022235126),(5,1035540218916788052),(9,1965112587060976819)],[(0,1362788120270248076),(5,1835187150058120867),(6,405750729671631054)],[(2,571972461171370),(9,1118227538828628)],[(0,2290916181126810304),(5,757106947786084175),(9,3977961171087105518)],[(2,2020732494022235126),(5,1035540218916788052),(9,1965112587060976819)],[(0,2117415431057614436),(5,7408342366833949522),(6,6274361302108436039)],[(2,571972461171370),(9,1118227538828628)],[(0,955614296165062),(5,1259285703834936)]],[[(2,571972461171370),(9,1118227538828628)],[(0,1421763688515783592),(5,320487120875285455),(9,2792199890608930950)],[(2,571972461171370),(9,1118227538828628)],[(0,226198963708538),(9,1902551036291460)],[(2,571972461171370),(9,1118227538828628)],[(0,2651118765236060),(5,3375181234763938)],[(2,571972461171370),(9,1118227538828628)],[(0,1096672461171370),(5,2750377538828628)]],[[(2,2020732494022235126),(5,1035540218916788052),(9,1965112587060976819)],[(0,2117415431057614436),(5,7408342366833949522),(6,6274361302108436039)],[(2,571972461171370),(9,1118227538828628)],[(0,955614296165062),(5,1259285703834936)],[(2,2020732494022235126),(5,1035540218916788052),(9,1965112587060976819)],[(0,2117415431057614436),(5,7408342366833949522),(6,6274361302108436039)],[(2,571972461171370),(9,1118227538828628)],[(0,955614296165062),(5,1259285703834936)]],[[(2,571972461171370),(9,1118227538828628)],[(0,2651118765236060),(5,3375181234763938)],[(2,571972461171370),(9,1118227538828628)],[(0,1735571079449422),(5,4362028920550576)],[(2,571972461171370),(9,1118227538828628)],[(0,2651118765236060),(5,3375181234763938)],[(2,571972461171370),(9,1118227538828628)],[(0,1096672461171370),(5,2750377538828628)]],[[(2,528940672815041050),(5,338450674981105631),(9,584281152203853316)],[(0,1069414901690887440),(5,3203471847929744271),(6,2191855950379368286)],[(2,787696584430498),(9,2045603415569500)],[(0,1255297275291472),(5,1793502724708526)],[(2,528940672815041050),(5,338450674981105631),(9,584281152203853316)],[(0,1069414901690887440),(5,3203471847929744271),(6,2191855950379368286)],[(2,787696584430498),(9,2045603415569500)],[(0,1255297275291472),(5,1793502724708526)]],[[(2,787696584430498),(9,2045603415569500)],[(0,1147435213661908),(5,1592164786338090)],[(2,787696584430498),(9,2045603415569500)],[(0,68966137076858),(5,208558862923140)],[(2,787696584430498),(9,2045603415569500)],[(0,1147435213661908),(5,1592164786338090)],[(2,787696584430498),(9,2045603415569500)],[(0,262442369204356),(5,758557630795642)]],[[],[],[],[],[(2,0)],[],[(2,0)],[]],[[],[],[],[],[(2,0)],[],[],[]]]
def cap1D25 : Sheet := [[[(1,11448846476527258587),(4,16845619640545608686),(8,909303082927132724)],[],[(1,845007252986140),(4,1268767747013858)],[],[(1,7096331437577476668),(4,3057055713208129701),(8,38464368049214393628)],[],[(1,3030078601449398),(4,8689321398550600)],[]],[[(1,845007252986140),(4,1268767747013858)],[],[(1,845007252986140),(4,1268767747013858)],[],[(1,3030078601449398),(4,8689321398550600)],[],[(1,3030078601449398),(4,8689321398550600)],[]],[[(1,744338283800922),(4,1214836716199076)],[],[(1,744338283800922),(4,1214836716199076)],[],[(1,2627402724708526),(4,8473597275291472)],[],[(1,2627402724708526),(4,8473597275291472)],[]],[[],[(0,270373842893318),(11,6689226157106680)],[],[(3,0)],[],[(0,270373842893318),(11,6689226157106680)],[],[]]]
def cap1D26 : Sheet := [[[(1,7573870087460),(5,31643797690651),(54,66250815226082221886)],[],[(1,7573870087460),(5,31643797690651),(54,66250815226082221886)],[],[(1,1002986140),(54,3472467747013858)],[],[(1,1002986140),(54,3472467747013858)],[]],[[(1,7573870087460),(5,31643797690651),(54,66250815226082221886)],[],[(1,7573870087460),(5,31643797690651),(54,66250815226082221886)],[],[(1,1002986140),(54,3472467747013858)],[],[(1,1002986140),(54,3472467747013858)],[]],[[(1,2241302854837882),(6,11764297145162116)],[],[(1,2241302854837882),(6,11764297145162116)],[],[(2,0)],[],[(2,0)],[]],[[(1,2241302854837882),(6,11764297145162116)],[],[(1,2241302854837882),(6,11764297145162116)],[],[(2,0)],[],[(2,0)],[]],[[(1,7573870087460),(5,31643797690651),(54,66250815226082221886)],[],[(1,7573870087460),(5,31643797690651),(54,66250815226082221886)],[],[(1,1002986140),(54,3472467747013858)],[],[(1,1002986140),(54,3472467747013858)],[]],[[(1,7573870087460),(5,31643797690651),(54,66250815226082221886)],[],[(1,7573870087460),(5,31643797690651),(54,66250815226082221886)],[],[(1,1002986140),(54,3472467747013858)],[],[(1,1002986140),(54,3472467747013858)],[]],[[(1,2241302854837882),(6,11764297145162116)],[],[(1,2241302854837882),(6,11764297145162116)],[],[(2,0)],[],[(2,0)],[]],[[(1,2241302854837882),(6,11764297145162116)],[],[(1,2241302854837882),(6,11764297145162116)],[],[(2,0)],[],[],[]],[[],[],[],[],[],[],[],[]],[[],[],[],[],[],[],[],[]],[[(1,1838626978097010),(6,11548573021902988)],[],[(1,1838626978097010),(6,11548573021902988)],[],[(2,0)],[],[(2,0)],[]],[[(1,1838626978097010),(6,11548573021902988)],[],[(1,1838626978097010),(6,11548573021902988)],[],[(2,0)],[],[],[]]]
def cap1D27 : Sheet := [[[(1,7751373723452352396),(4,10602073817482172570),(7,1778215959065475031)],[(3,83229104871754687768),(4,26132126380714334984),(8,126773690247530977245)],[(1,59842439012024463986),(4,189824498092624659002),(7,142200316995350877009)],[(3,83229104871754687768),(4,26132126380714334984),(8,126773690247530977245)],[(1,31800221282225021700),(4,19370095616594148708),(8,46227903001180829589)],[(3,2627402724708526),(8,5698347275291472)],[(1,1397198283800922),(4,1933101716199076)],[(3,2627402724708526),(8,5698347275291472)]],[[(1,59842439012024463986),(4,189824498092624659002),(7,142200316995350877009)],[(3,83229104871754687768),(4,26132126380714334984),(8,126773690247530977245)],[(1,59842439012024463986),(4,189824498092624659002),(7,142200316995350877009)],[(3,83229104871754687768),(4,26132126380714334984),(8,126773690247530977245)],[(1,1397198283800922),(4,1933101716199076)],[(3,2627402724708526),(8,5698347275291472)],[(1,1397198283800922),(4,1933101716199076)],[(3,2627402724708526),(8,5698347275291472)]],[[(1,19722891659951563014),(4,10400297410728408270),(8,32653865029320028713)],[(3,2627402724708526),(8,5698347275291472)],[(1,12833256680902548),(4,17205443319097450)],[(3,2627402724708526),(8,5698347275291472)],[(1,591581809958636),(8,4876418190041362)],[(3,2627402724708526),(8,5698347275291472)],[(1,5402652724708526),(4,14024097275291472)],[(3,2627402724708526),(8,5698347275291472)]],[[(1,12833256680902548),(4,17205443319097450)],[(3,2627402724708526),(8,5698347275291472)],[(1,12833256680902548),(4,17205443319097450)],[(3,2627402724708526),(8,5698347275291472)],[(1,5402652724708526),(4,14024097275291472)],[(3,2627402724708526),(8,5698347275291472)],[(1,5402652724708526),(4,14024097275291472)],[(3,2627402724708526),(8,5698347275291472)]],[[],[],[],[],[],[(3,485226900),(56,1324896389773098)],[],[(3,485226900),(56,1324896389773098)]],[[],[],[],[(3,0)],[],[],[],[(3,0)]],[[],[(3,485226900),(56,1324896389773098)],[],[(3,485226900),(56,1324896389773098)],[],[(3,485226900),(56,1324896389773098)],[],[(3,485226900),(56,1324896389773098)]],[[],[],[],[(3,0)],[],[],[],[]]]
def cap1D28 : Sheet := [[[(2,13139356586750684631),(5,103545079207023904218),(6,131312060106225411148)],[],[(2,13139356586750684631),(5,103545079207023904218),(6,131312060106225411148)],[],[(5,1560413283800922),(6,2316686716199076)],[],[(5,1560413283800922),(6,2316686716199076)],[]],[[(2,13139356586750684631),(5,103545079207023904218),(6,131312060106225411148)],[],[(2,13139356586750684631),(5,103545079207023904218),(6,131312060106225411148)],[],[(5,1560413283800922),(6,2316686716199076)],[],[(5,1560413283800922),(6,2316686716199076)],[]],[[],[(0,19860244401664142630),(5,27665074280359462742),(9,3951039717976394625)],[],[(0,363568076364432844160),(5,57525388049705797997),(9,2208284780485861357840)],[],[(0,714254801418276),(5,1048705198581722)],[],[(0,15799720707689626),(5,44925779292310372)]],[[],[(0,714254801418276),(5,1048705198581722)],[],[(0,15799720707689626),(5,44925779292310372)],[],[(0,714254801418276),(5,1048705198581722)],[],[(0,15799720707689626),(5,44925779292310372)]],[[],[(0,7865398096281802),(5,12539451903718196)],[],[(0,3418536716199076),(5,10946763283800922)],[],[(0,7865398096281802),(5,12539451903718196)],[],[(0,3418536716199076),(5,10946763283800922)]],[[],[],[],[],[(2,0)],[],[],[]]]
def cap1D29 : Sheet := [[[],[(0,8391272778160562417),(4,82645781924389126282),(19,2386737591497450311298)],[],[(0,714254801418276),(7,2863989198581722)],[],[(0,8391272778160562417),(4,82645781924389126282),(19,2386737591497450311298)],[],[(0,714254801418276),(7,2863989198581722)]],[[],[(0,57129639767848881836),(7,280752779967936925418),(11,21045548014214192743)],[],[(3,0)],[],[(0,602381063347120),(7,3037848936652878)],[],[(3,0)]],[[],[(0,8391272778160562417),(4,82645781924389126282),(19,2386737591497450311298)],[],[(0,714254801418276),(7,2863989198581722)],[],[(0,8391272778160562417),(4,82645781924389126282),(19,2386737591497450311298)],[],[(0,714254801418276),(7,2863989198581722)]],[[],[(0,602381063347120),(7,3037848936652878)],[],[(3,0)],[],[(0,602381063347120),(7,3037848936652878)],[],[(3,0)]],[[],[(0,8391272778160562417),(4,82645781924389126282),(19,2386737591497450311298)],[],[(0,714254801418276),(7,2863989198581722)],[],[(0,8391272778160562417),(4,82645781924389126282),(19,2386737591497450311298)],[],[(0,714254801418276),(7,2863989198581722)]],[[],[(0,602381063347120),(7,3037848936652878)],[],[(3,0)],[],[(0,602381063347120),(7,3037848936652878)],[],[(3,0)]],[[],[(0,8391272778160562417),(4,82645781924389126282),(19,2386737591497450311298)],[],[(0,714254801418276),(7,2863989198581722)],[],[(0,8391272778160562417),(4,82645781924389126282),(19,2386737591497450311298)],[],[(0,714254801418276),(7,2863989198581722)]],[[],[(0,602381063347120),(7,3037848936652878)],[],[(3,0)],[],[(0,602381063347120),(7,3037848936652878)],[],[]],[[],[(0,8628389380771516736),(4,56515322886342202425),(19,2277683305732886280836)],[],[(0,444598096281802),(19,35230501903718196)],[],[(0,8628389380771516736),(4,56515322886342202425),(19,2277683305732886280836)],[],[(0,444598096281802),(19,35230501903718196)]],[[],[(0,9922047424049100),(7,59618252575950898)],[],[(3,0)],[],[(0,9922047424049100),(7,59618252575950898)],[],[(3,0)]],[[],[(0,8628389380771516736),(4,56515322886342202425),(19,2277683305732886280836)],[],[(0,444598096281802),(19,35230501903718196)],[],[(0,8628389380771516736),(4,56515322886342202425),(19,2277683305732886280836)],[],[(0,444598096281802),(19,35230501903718196)]],[[],[(0,9922047424049100),(7,59618252575950898)],[],[(3,0)],[],[(0,9922047424049100),(7,59618252575950898)],[],[]],[[],[(3,1903718196),(60,24516898096281802)],[],[(3,1903718196),(60,24516898096281802)],[],[(3,1903718196),(60,24516898096281802)],[],[(3,1903718196),(60,24516898096281802)]],[[],[],[],[(3,0)],[],[],[],[]]]
def cap1D30 : Sheet := [[[],[],[],[],[],[],[],[]],[[(1,559252792),(62,89943899440747206)],[],[(1,559252792),(62,89943899440747206)],[],[(2,0)],[],[],[]]]
def cap1D31 : Sheet := [[[],[],[],[],[],[(0,28535434420225),(3,623512669201960),(64,34473945166851896377812)],[],[(0,28535434420225),(3,623512669201960),(64,34473945166851896377812)]],[[],[],[],[(3,0)],[],[],[],[(3,0)]],[[],[(3,336116350),(64,20699599663883648)],[],[(3,336116350),(64,20699599663883648)],[],[(3,336116350),(64,20699599663883648)],[],[(3,336116350),(64,20699599663883648)]],[[],[],[],[(3,0)],[],[],[],[]]]
def cap1D32 : Sheet := [[[],[(0,13000501063087015527348),(5,17959217829223978826394),(6,2674180734389005646255)],[],[(0,7650357084344287306908),(5,6859054945899451360564),(9,7780302521256261332525)],[(2,63916751582872),(5,217425647580829),(66,8663374140077600836296)],[(0,9874291483875348357670),(5,32338765851224065997986),(6,24058050753000585644341)],[(2,63916751582872),(5,217425647580829),(66,8663374140077600836296)],[(0,18430494663883648),(5,26037125336116350)]],[[],[(0,5195191350275447456520),(5,4601714746441820496762),(9,5454770858382732046715)],[],[(0,9715687165295336),(9,65540112834704662)],[(2,63916751582872),(5,217425647580829),(66,8663374140077600836296)],[(0,168473747198089282),(5,230820352801910716)],[(2,63916751582872),(5,217425647580829),(66,8663374140077600836296)],[(0,14319139753702900),(5,37559750246297098)]],[[],[(0,2740025616206607606132),(5,2344374546984189632960),(9,3129239195509202760905)],[],[(0,7677183073478046),(9,77536516926521952)],[],[(0,38160636939335518),(5,50317363060664480)],[],[(0,127360198096281802),(5,346046601903718196)]],[[],[(0,38160636939335518),(5,50317363060664480)],[],[(0,127360198096281802),(5,346046601903718196)],[],[(0,38160636939335518),(5,50317363060664480)],[],[(0,127360198096281802),(5,346046601903718196)]],[[],[(0,22322399738262462),(5,31874500261737536)],[],[(0,3473737462810592),(5,10769300037189406)],[],[(0,22322399738262462),(5,31874500261737536)],[],[(0,7243469917900966),(5,22401610082099032)]],[[],[],[],[],[(2,0)],[],[],[]]]
def cap1D33 : Sheet := [[[],[(3,9555752784449758171611),(4,41149503460852486190282),(7,42381458874997755638104)],[],[(0,1058307073961695192321),(4,34684648305555049845182),(7,52718229444383254962494)],[],[(3,9555752784449758171611),(4,41149503460852486190282),(7,42381458874997755638104)],[],[(4,18430494663883648),(7,26037125336116350)]],[[],[(0,1058307073961695192321),(4,34684648305555049845182),(7,52718229444383254962494)],[],[(0,1058307073961695192321),(4,34684648305555049845182),(7,52718229444383254962494)],[],[(4,18430494663883648),(7,26037125336116350)],[],[(4,18430494663883648),(7,26037125336116350)]],[[],[(0,24196929208187716761961),(4,225570680436968017656360),(7,397811901466944265581676)],[],[(0,168473747198089282),(7,618035352801910716)],[],[(0,24196929208187716761961),(4,225570680436968017656360),(7,397811901466944265581676)],[],[(0,168473747198089282),(7,618035352801910716)]],[[],[(0,5158268511159222805),(7,19898671044735061960),(11,8713200269105715232)],[],[(3,0)],[],[(0,1386971227545186),(7,6383431272454812)],[],[(3,0)]],[[],[(0,949734014433161066769),(4,12694748150385397323630),(11,49627501300981441609598)],[],[(0,274439047638860830985),(7,124343005209188938272),(11,2102002783251950230740)],[],[(0,949734014433161066769),(4,12694748150385397323630),(11,49627501300981441609598)],[],[(0,38160636939335518),(7,135775588060664480)]],[[],[(0,7677183073478046),(11,77536516926521952)],[],[(3,0)],[],[(0,1386971227545186),(7,5816155022454812)],[],[(3,0)]],[[],[(0,949734014433161066769),(4,12694748150385397323630),(11,49627501300981441609598)],[],[(0,38160636939335518),(7,135775588060664480)],[],[(0,949734014433161066769),(4,12694748150385397323630),(11,49627501300981441609598)],[],[(0,38160636939335518),(7,135775588060664480)]],[[],[(0,1386971227545186),(7,5816155022454812)],[],[(3,0)],[],[(0,1386971227545186),(7,5816155022454812)],[],[(3,0)]],[[],[(0,949734014433161066769),(4,12694748150385397323630),(11,49627501300981441609598)],[],[(0,38160636939335518),(7,135775588060664480)],[],[(0,949734014433161066769),(4,12694748150385397323630),(11,49627501300981441609598)],[],[(0,38160636939335518),(7,135775588060664480)]],[[],[(0,1386971227545186),(7,5816155022454812)],[],[(3,0)],[],[(0,1386971227545186),(7,5816155022454812)],[],[(3,0)]],[[],[(0,949734014433161066769),(4,12694748150385397323630),(11,49627501300981441609598)],[],[(0,38160636939335518),(7,135775588060664480)],[],[(0,949734014433161066769),(4,12694748150385397323630),(11,49627501300981441609598)],[],[(0,38160636939335518),(7,135775588060664480)]],[[],[(0,1386971227545186),(7,5816155022454812)],[],[(3,0)],[],[(0,1386971227545186),(7,5816155022454812)],[],[]],[[],[(0,1149473793758218268315),(4,7803046786210168499056),(7,15717177233731613232626)],[],[(0,22322399738262462),(7,88846650261737536)],[],[(0,1149473793758218268315),(4,7803046786210168499056),(7,15717177233731613232626)],[],[(0,22322399738262462),(7,88846650261737536)]],[[],[(0,15374924812641276),(7,75878325187358722)],[],[(3,0)],[],[(0,15374924812641276),(7,75878325187358722)],[],[(3,0)]],[[],[(0,1149473793758218268315),(4,7803046786210168499056),(7,15717177233731613232626)],[],[(0,22322399738262462),(7,88846650261737536)],[],[(0,1149473793758218268315),(4,7803046786210168499056),(7,15717177233731613232626)],[],[(0,22322399738262462),(7,88846650261737536)]],[[],[(0,15374924812641276),(7,75878325187358722)],[],[(3,0)],[],[(0,15374924812641276),(7,75878325187358722)],[],[]],[[],[],[],[],[],[],[],[]],[[],[(0,2876949887020090),(11,139797950112979908)],[],[(3,0)],[],[(0,2876949887020090),(11,139797950112979908)],[],[]]]
def cap1D34 : Sheet := [[[],[],[],[],[],[],[],[]],[[],[],[],[],[],[],[],[]],[[(1,184535346),(70,241700549815464652)],[],[(1,184535346),(70,241700549815464652)],[],[(2,0)],[],[(2,0)],[]],[[(1,184535346),(70,241700549815464652)],[],[(1,184535346),(70,241700549815464652)],[],[(2,0)],[],[],[]]]
def cap1D35 : Sheet := [[[(1,32541375529619773068304),(4,46064007364019244415800),(7,5841814332460982515893)],[(3,114098658020836),(4,44292887638431),(72,33524923219558454340730)],[(1,20666140131088136500575),(4,70648946455798280155204),(7,51669782123313583344218)],[(3,114098658020836),(4,44292887638431),(72,33524923219558454340730)],[(1,12703973934374621420912),(4,14702700289866462321197),(8,8241007546158916257888)],[(3,261737536),(72,119126149738262462)],[(1,13895432537189406),(4,20287857462810592)],[(3,261737536),(72,119126149738262462)]],[[(1,20666140131088136500575),(4,70648946455798280155204),(7,51669782123313583344218)],[(3,114098658020836),(4,44292887638431),(72,33524923219558454340730)],[(1,20666140131088136500575),(4,70648946455798280155204),(7,51669782123313583344218)],[(3,114098658020836),(4,44292887638431),(72,33524923219558454340730)],[(1,13895432537189406),(4,20287857462810592)],[(3,261737536),(72,119126149738262462)],[(1,13895432537189406),(4,20287857462810592)],[(3,261737536),(72,119126149738262462)]],[[(1,12268006279805625794276),(4,14266732635297466694561),(8,7606574809996907511160)],[(3,261737536),(72,119126149738262462)],[(1,252055000630808230),(4,357498099369191768)],[(3,261737536),(72,119126149738262462)],[(1,6861943272974750079844),(4,2224939518619778754773),(8,33756629785605471165380)],[(3,261737536),(72,119126149738262462)],[(1,108762450261737536),(4,290042599738262462)],[(3,261737536),(72,119126149738262462)]],[[(1,252055000630808230),(4,357498099369191768)],[(3,261737536),(72,119126149738262462)],[(1,252055000630808230),(4,357498099369191768)],[(3,261737536),(72,119126149738262462)],[(1,108762450261737536),(4,290042599738262462)],[(3,261737536),(72,119126149738262462)],[(1,108762450261737536),(4,290042599738262462)],[(3,261737536),(72,119126149738262462)]],[[],[],[],[],[],[(3,187358722),(72,112178674812641276)],[],[(3,187358722),(72,112178674812641276)]],[[],[],[],[(3,0)],[],[],[],[(3,0)]],[[],[(3,187358722),(72,112178674812641276)],[],[(3,187358722),(72,112178674812641276)],[],[(3,187358722),(72,112178674812641276)],[],[(3,187358722),(72,112178674812641276)]],[[],[],[],[(3,0)],[],[],[],[]]]
def cap1D36 : Sheet := [[[(5,97477307297891),(6,126072029082656),(74,10807934237150663619450)],[],[(5,97477307297891),(6,126072029082656),(74,10807934237150663619450)],[],[(5,130405186701823),(6,68583050891148),(74,56837177342661762407026)],[],[(5,130405186701823),(6,68583050891148),(74,56837177342661762407026)],[]],[[(5,97477307297891),(6,126072029082656),(74,10807934237150663619450)],[],[(5,97477307297891),(6,126072029082656),(74,10807934237150663619450)],[],[(5,130405186701823),(6,68583050891148),(74,56837177342661762407026)],[],[(5,130405186701823),(6,68583050891148),(74,56837177342661762407026)],[]],[[],[(0,92917159606112276264112),(5,112243348141060117023578),(9,45861495659427606712307)],[],[(0,6812979155211322),(9,53478470844788676)],[],[(0,389686649506655892),(5,550598350493344106)],[],[(0,67643729917900966),(5,188779850082099032)]],[[],[(0,389686649506655892),(5,550598350493344106)],[],[(0,67643729917900966),(5,188779850082099032)],[],[(0,389686649506655892),(5,550598350493344106)],[],[(0,67643729917900966),(5,188779850082099032)]],[[],[(0,8129228562372280),(5,12493921437627718)],[],[(0,12081649987603530),(5,38251900012396468)],[],[(0,8129228562372280),(5,12493921437627718)],[],[(0,12081649987603530),(5,38251900012396468)]],[[],[],[],[],[(2,0)],[],[],[]]]
def cap1D37 : Sheet := [[[],[(0,2898279510863425434290),(4,8688400244795682708507),(11,56372140698040891857200)],[],[(0,20509823658245046),(7,78759676341754952)],[],[(0,2898279510863425434290),(4,8688400244795682708507),(11,56372140698040891857200)],[],[(0,20509823658245046),(7,78759676341754952)]],[[],[(0,4762589561707894773462),(7,16264188338487469969043),(11,14299996096354635257492)],[],[(3,0)],[],[(0,5408816992279780),(7,25476935007720218)],[],[(3,0)]],[[],[(0,2898279510863425434290),(4,8688400244795682708507),(11,56372140698040891857200)],[],[(0,20509823658245046),(7,78759676341754952)],[],[(0,2898279510863425434290),(4,8688400244795682708507),(11,56372140698040891857200)],[],[(0,20509823658245046),(7,78759676341754952)]],[[],[(0,5408816992279780),(7,25476935007720218)],[],[(3,0)],[],[(0,5408816992279780),(7,25476935007720218)],[],[(3,0)]],[[],[(0,2898279510863425434290),(4,8688400244795682708507),(11,56372140698040891857200)],[],[(0,20509823658245046),(7,78759676341754952)],[],[(0,2898279510863425434290),(4,8688400244795682708507),(11,56372140698040891857200)],[],[(0,20509823658245046),(7,78759676341754952)]],[[],[(0,5408816992279780),(7,25476935007720218)],[],[(3,0)],[],[(0,5408816992279780),(7,25476935007720218)],[],[(3,0)]],[[],[(0,2898279510863425434290),(4,8688400244795682708507),(11,56372140698040891857200)],[],[(0,20509823658245046),(7,78759676341754952)],[],[(0,2898279510863425434290),(4,8688400244795682708507),(11,56372140698040891857200)],[],[(0,20509823658245046),(7,78759676341754952)]],[[],[(0,5408816992279780),(7,25476935007720218)],[],[(3,0)],[],[(0,5408816992279780),(7,25476935007720218)],[],[]],[[],[],[],[(0,56904599936605966),(7,245096700063394032)],[],[],[],[(0,56904599936605966),(7,245096700063394032)]],[[],[(0,74060599908989652),(7,415997700091010346)],[],[(3,0)],[],[(0,74060599908989652),(7,415997700091010346)],[],[(3,0)]],[[],[],[],[(0,56904599936605966),(7,245096700063394032)],[],[],[],[(0,56904599936605966),(7,245096700063394032)]],[[],[(0,74060599908989652),(7,415997700091010346)],[],[(3,0)],[],[(0,74060599908989652),(7,415997700091010346)],[],[]],[[],[],[],[],[],[],[],[]],[[],[],[],[(3,0)],[],[],[],[]]]
def cap1Proof : List Sheet := [cap1D0,cap1D1,cap1D2,cap1D3,cap1D4,cap1D5,cap1D6,cap1D7,cap1D8,cap1D9,cap1D10,cap1D11,cap1D12,cap1D13,cap1D14,cap1D15,cap1D16,cap1D17,cap1D18,cap1D19,cap1D20,cap1D21,cap1D22,cap1D23,cap1D24,cap1D25,cap1D26,cap1D27,cap1D28,cap1D29,cap1D30,cap1D31,cap1D32,cap1D33,cap1D34,cap1D35,cap1D36,cap1D37]
theorem cap1Len : cap1Proof.length = 38 := by decide +kernel
theorem cap1OK : forced (C ++ B) (search 34884237267 100000000000 [cap1] cap1Proof) = true := by decide +kernel

end WidthTwo
end

-- Ceiling0Data.lean
section

namespace WidthTwo
open Ch
set_option maxHeartbeats 200000000
set_option maxRecDepth 100000

def ceiling0D0 : Sheet := [[[],[],[],[(3,0)],[],[],[],[]]]
def ceiling0D1 : Sheet := [[[],[(0,9988097222),(5,15352298148)],[],[(0,16964957222),(5,53715833520)],[],[(0,9988097222),(5,15352298148)],[],[(0,16964957222),(5,53715833520)]],[[(1,64898),(6,211586276859)],[],[(1,64898),(6,211586276859)],[],[(2,0)],[],[],[]]]
def ceiling0D2 : Sheet := [[[],[],[],[(0,3329365740),(7,14340831944)],[],[],[],[(0,3329365740),(7,14340831944)]],[[],[(0,6499667222),(7,36510925834)],[],[(3,0)],[],[(0,6499667222),(7,36510925834)],[],[(3,0)]],[[],[],[],[(0,3329365740),(7,14340831944)],[],[],[],[(0,3329365740),(7,14340831944)]],[[],[(0,6499667222),(7,36510925834)],[],[(3,0)],[],[(0,6499667222),(7,36510925834)],[],[]]]
def ceiling0D3 : Sheet := [[[(2,322264773695699),(5,198290500704332),(9,279928468914766)],[(0,6746665731416542),(5,9187719074499999),(6,1735812880083456)],[(2,16964957222),(9,36046938148)],[(0,17511486959319571010),(5,1995824462411491010),(9,39220230549393783381)],[(2,322264773695699),(5,198290500704332),(9,279928468914766)],[(0,65117547303880769820),(5,200033316494022294820),(6,150392050692667699145)],[(2,16964957222),(9,36046938148)],[(0,89941881486),(5,122101886116)]],[[(2,322264773695699),(5,198290500704332),(9,279928468914766)],[(0,65117547303880769820),(5,200033316494022294820),(6,150392050692667699145)],[(2,16964957222),(9,36046938148)],[(0,89941881486),(5,122101886116)],[(2,322264773695699),(5,198290500704332),(9,279928468914766)],[(0,65117547303880769820),(5,200033316494022294820),(6,150392050692667699145)],[(2,16964957222),(9,36046938148)],[(0,89941881486),(5,122101886116)]],[[(2,3622932647179849),(5,2629131090385416),(9,3589669153990132)],[],[(2,23941817222),(9,66741578148)],[],[(2,3622932647179849),(5,2629131090385416),(9,3589669153990132)],[],[(2,23941817222),(9,66741578148)],[]],[[],[],[],[],[(2,0)],[],[(2,0)],[]]]
def ceiling0D4 : Sheet := [[[(1,65607595685028834820),(4,94674128860236916820),(8,8402343702694912145)],[],[(1,55571180280),(4,82781901206)],[],[(1,81909722001617131248),(4,47634069928886139248),(8,423415723788071611673)],[],[(1,49534856578),(4,141827515652)],[]],[[(1,55571180280),(4,82781901206)],[],[(1,55571180280),(4,82781901206)],[],[(1,49534856578),(4,141827515652)],[],[(1,49534856578),(4,141827515652)],[(4,13476527222),(11,49534856578)]]]
def ceiling0D5 : Sheet := [[[],[],[],[],[(1,1792635220),(6,7305589838)],[],[(1,1792635220),(6,7305589838)],[]],[[],[],[],[],[(1,1792635220),(6,7305589838)],[],[(1,1792635220),(6,7305589838)],[]],[[(1,74155909254),(6,383912858348)],[],[(1,74155909254),(6,383912858348)],[],[(2,0)],[],[(2,0)],[]],[[(1,74155909254),(6,383912858348)],[],[(1,74155909254),(6,383912858348)],[],[(2,0)],[],[(2,0)],[]],[[],[],[],[],[(1,1792635220),(6,7305589838)],[],[(1,1792635220),(6,7305589838)],[]],[[],[],[],[],[(1,1792635220),(6,7305589838)],[],[(1,1792635220),(6,7305589838)],[]],[[(1,74155909254),(6,383912858348)],[],[(1,74155909254),(6,383912858348)],[],[(2,0)],[],[(2,0)],[]]]
def ceiling0D6 : Sheet := [[[(1,85672635211744976131018492),(4,137001475380451234914698924),(7,182487695947750767234555431),(12,450890205209123478523537049)],[(3,1079974975392654780092992699),(4,468098885024552743744742699),(8,1010091382704404154003445520),(12,272047469188871282015174678)],[(1,29145249459300743820),(4,77769765818885249999),(7,58036812838428006178)],[(3,1730202537142487775202),(4,940233304530373465202),(8,1471890331975680723677)],[(1,116000074649757499999),(8,75340304538636339716),(12,447545783605579160282)],[(3,12842179638),(8,33182169452)],[(1,833740842369353306639),(4,789576212079223577154),(8,494256945701320309236)],[(3,52791153148),(8,98235521396)]],[[(1,7780099679224235658),(4,15562589859384749999),(7,8969592183097014340)],[(3,1730202537142487775202),(4,940233304530373465202),(8,1471890331975680723677)],[(1,26793332278298515926),(4,95524086094936012499),(7,83511585809672121572)],[(3,1730202537142487775202),(4,940233304530373465202),(8,1471890331975680723677)],[(1,2156045639332016739919),(4,1555718196787195101464),(8,2110860372590479737710)],[(3,52791153148),(8,98235521396)],[(1,509432285950),(4,658746970580)],[(3,52791153148),(8,98235521396)]],[[(1,309469832613694346746),(4,482742569987196749999),(7,185735394215406903252)],[(3,1730202537142487775202),(4,940233304530373465202),(8,1471890331975680723677)],[(1,26793332278298515926),(4,95524086094936012499),(7,83511585809672121572)],[(3,1730202537142487775202),(4,940233304530373465202),(8,1471890331975680723677)],[(1,1810868751555973559919),(4,742707757336719471464),(8,2738949908076998547710)],[(3,52791153148),(8,98235521396)],[(1,509432285950),(4,658746970580)],[(3,52791153148),(8,98235521396)]],[[(1,26793332278298515926),(4,95524086094936012499),(7,83511585809672121572)],[(3,1730202537142487775202),(4,940233304530373465202),(8,1471890331975680723677)],[(1,26793332278298515926),(4,95524086094936012499),(7,83511585809672121572)],[(3,1730202537142487775202),(4,940233304530373465202),(8,1471890331975680723677)],[(1,509432285950),(4,658746970580)],[(3,52791153148),(8,98235521396)],[(1,509432285950),(4,658746970580)],[(3,52791153148),(8,98235521396)]],[[(1,335488149440504236746),(4,451919674614696749999),(7,102182472761097013252)],[(3,552501913923329258400),(4,311573741639572258400),(8,479485568986612471225)],[(1,8942655313744700308),(4,30962684655145337499),(7,26185494758745512190)],[(3,552501913923329258400),(4,311573741639572258400),(8,479485568986612471225)],[(1,1588342168407430379919),(4,372835284382332981464),(8,2989608672439928217710)],[(3,16511789382),(8,32163768798)],[(1,165469715316),(4,217256703526)],[(3,16511789382),(8,32163768798)]],[[(1,8942655313744700308),(4,30962684655145337499),(7,26185494758745512190)],[(3,552501913923329258400),(4,311573741639572258400),(8,479485568986612471225)],[(1,8942655313744700308),(4,30962684655145337499),(7,26185494758745512190)],[(3,552501913923329258400),(4,311573741639572258400),(8,479485568986612471225)],[(1,165469715316),(4,217256703526)],[(3,16511789382),(8,32163768798)],[(1,165469715316),(4,217256703526)],[(3,16511789382),(8,32163768798)]],[[(1,53985327810484647750),(4,160643386798580174999),(7,109872323993896677248)],[(3,873971422543761960312),(4,605629543065338390312),(8,852717828047702404537)],[(1,53985327810484647750),(4,160643386798580174999),(7,109872323993896677248)],[(3,873971422543761960312),(4,605629543065338390312),(8,852717828047702404537)],[(1,54291061090),(4,77313796553)],[(3,45352736914),(8,117568495812)],[(1,54291061090),(4,77313796553)],[(3,45352736914),(8,117568495812)]],[[],[],[],[(3,0)],[],[(0,2985878191093072499),(8,1114180646324033829296),(15,4397918301633362974110)],[],[(3,0)]]]
def ceiling0D7 : Sheet := [[[],[(0,181135637683571203124),(5,268303362596397489568),(9,11949597811197369805)],[],[(0,13267632915520468722),(5,6843921192756661222),(9,69551382978286051425)],[],[(0,581367760592),(5,875562821890)],[],[(0,521970979870),(5,1499018300796)]]]
def ceiling0D8 : Sheet := [[[],[(0,142392049090774374925433),(4,767347190017584413149565),(12,96640470890395162009314104),(19,400285579788178991011882114)],[],[(0,13783672042),(19,799045421512)],[],[(0,1950052128990529333624682),(4,18996196137511078629745316),(12,3546411805464035738900731547),(19,14305375542664720448790093123)],[],[(0,13783672042),(19,799045421512)]],[[],[(0,384587285452),(7,2029839437862)],[],[(3,0)],[],[(0,384587285452),(7,2029839437862)],[],[(3,0)]],[[],[(0,11028989812062672065364518),(4,163295273491084510655135480),(12,34687191402177680747338689449),(19,138976965369416550689255100349)],[],[(0,13783672042),(19,799045421512)],[],[(0,1452091426237751230291452),(4,35674382074376106785833546),(12,8279437645162033162811263324),(19,33033867375927939013698466974)],[],[(0,13783672042),(19,799045421512)]],[[],[(0,384587285452),(7,2029839437862)],[],[(3,0)],[],[(0,384587285452),(7,2029839437862)],[],[(3,0)]]]
def ceiling0Proof : List Sheet := [ceiling0D0,ceiling0D1,ceiling0D2,ceiling0D3,ceiling0D4,ceiling0D5,ceiling0D6,ceiling0D7,ceiling0D8]
theorem ceiling0Len : ceiling0Proof.length = 9 := by decide +kernel
theorem ceiling0OK : search 348843 1000000 [ceiling0] ceiling0Proof = [] := by decide +kernel

end WidthTwo
end

-- Repeat0Data.lean
section

namespace WidthTwo
open Ch
set_option maxHeartbeats 200000000
set_option maxRecDepth 100000

def repeat0D0 : Sheet := [[[],[],[],[(3,0)],[],[],[],[]]]
def repeat0D1 : Sheet := [[[],[(0,9988097222),(5,15352298148)],[],[(0,16964957222),(5,53715833520)],[],[(0,9988097222),(5,15352298148)],[],[(0,16964957222),(5,53715833520)]],[[],[],[],[],[(2,0)],[],[],[]]]
def repeat0D2 : Sheet := [[[],[],[],[(0,3329365740),(7,14340831944)],[],[],[],[(0,3329365740),(7,14340831944)]],[[],[(0,6499667222),(7,36510925834)],[],[(3,0)],[],[(0,6499667222),(7,36510925834)],[],[(3,0)]],[[],[],[],[(0,3329365740),(7,14340831944)],[],[],[],[(0,3329365740),(7,14340831944)]],[[],[(0,6499667222),(7,36510925834)],[],[(3,0)],[],[(0,6499667222),(7,36510925834)],[],[]],[[],[(3,3999),(8,5997898518)],[],[(3,3999),(8,5997898518)],[],[(3,3999),(8,5997898518)],[],[(3,3999),(8,5997898518)]],[[],[],[],[(3,0)],[],[],[],[]]]
def repeat0D3 : Sheet := [[[(2,322264773695699),(5,198290500704332),(9,279928468914766)],[(0,6746665731416542),(5,9187719074499999),(6,1735812880083456)],[(2,16964957222),(9,36046938148)],[(0,17511486959319571010),(5,1995824462411491010),(9,39220230549393783381)],[(2,322264773695699),(5,198290500704332),(9,279928468914766)],[(0,65117547303880769820),(5,200033316494022294820),(6,150392050692667699145)],[(2,16964957222),(9,36046938148)],[(0,89941881486),(5,122101886116)]],[[(2,322264773695699),(5,198290500704332),(9,279928468914766)],[(0,65117547303880769820),(5,200033316494022294820),(6,150392050692667699145)],[(2,16964957222),(9,36046938148)],[(0,89941881486),(5,122101886116)],[(2,322264773695699),(5,198290500704332),(9,279928468914766)],[(0,65117547303880769820),(5,200033316494022294820),(6,150392050692667699145)],[(2,16964957222),(9,36046938148)],[(0,89941881486),(5,122101886116)]],[[(2,3622932647179849),(5,2629131090385416),(9,3589669153990132)],[],[(2,23941817222),(9,66741578148)],[],[(2,3622932647179849),(5,2629131090385416),(9,3589669153990132)],[],[(2,23941817222),(9,66741578148)],[]],[[],[],[],[],[(2,0)],[],[(2,0)],[]],[[],[],[],[],[],[],[],[]],[[(1,9791),(10,183311348154)],[],[(1,9791),(10,183311348154)],[],[(2,0)],[],[],[]]]
def repeat0D4 : Sheet := [[[(1,65607595685028834820),(4,94674128860236916820),(8,8402343702694912145)],[],[(1,55571180280),(4,82781901206)],[],[(1,81909722001617131248),(4,47634069928886139248),(8,423415723788071611673)],[],[(1,49534856578),(4,141827515652)],[]],[[(1,55571180280),(4,82781901206)],[],[(1,55571180280),(4,82781901206)],[],[(1,49534856578),(4,141827515652)],[],[(1,49534856578),(4,141827515652)],[(4,13476527222),(11,49534856578)]],[[],[],[],[],[],[(0,11453068378572),(3,250094648222390),(12,1611544011305790096544)],[],[(0,11453068378572),(3,250094648222390),(12,1611544011305790096544)]],[[],[],[],[(3,0)],[],[],[],[(3,0)]],[[],[(3,35311),(12,253417639834)],[],[(3,35311),(12,253417639834)],[],[(3,35311),(12,253417639834)],[],[(3,35311),(12,253417639834)]],[[],[],[],[(3,0)],[],[],[],[]]]
def repeat0D5 : Sheet := [[[],[],[],[],[(1,1792635220),(6,7305589838)],[],[(1,1792635220),(6,7305589838)],[]],[[],[],[],[],[(1,1792635220),(6,7305589838)],[],[(1,1792635220),(6,7305589838)],[]],[[(1,74155909254),(6,383912858348)],[],[(1,74155909254),(6,383912858348)],[],[(2,0)],[],[(2,0)],[]],[[(1,74155909254),(6,383912858348)],[],[(1,74155909254),(6,383912858348)],[],[(2,0)],[],[(2,0)],[]],[[],[],[],[],[(1,1792635220),(6,7305589838)],[],[(1,1792635220),(6,7305589838)],[]],[[],[],[],[],[(1,1792635220),(6,7305589838)],[],[(1,1792635220),(6,7305589838)],[]],[[(1,74155909254),(6,383912858348)],[],[(1,74155909254),(6,383912858348)],[],[(2,0)],[],[(2,0)],[]],[[],[(0,242374685729232271218),(5,334572892261574499999),(6,50370797277342228780)],[],[(0,37337421005072924999),(5,32772537513923267926),(9,39007531230114507072)],[(2,51471432019113),(5,174549178706749),(14,809807334139808257724)],[(0,9304131686761651808),(5,30380273784085806249),(6,22608958768758766940)],[(2,51471432019113),(5,174549178706749),(14,809807334139808257724)],[(0,15049410864),(5,21223184506)]],[[],[(0,94562325602538749999),(5,81723067962229937530),(9,102614879027799312468)],[],[(0,641014040),(9,4391511922)],[(2,51471432019113),(5,174549178706749),(14,809807334139808257724)],[(0,103217572412),(5,141156695190)],[(2,51471432019113),(5,174549178706749),(14,809807334139808257724)],[(0,4382791842),(5,11486255842)]],[[],[(0,196437289744216124999),(5,162196480988990481342),(9,235806063770676893656)],[],[(0,6872350553),(9,71136498288)],[],[(0,187129126676),(5,246279013158)],[],[(0,156005655570),(5,423415856496)]],[[],[(0,187129126676),(5,246279013158)],[],[(0,156005655570),(5,423415856496)],[],[(0,187129126676),(5,246279013158)],[],[(0,156005655570),(5,423415856496)]],[[],[(0,82058944726),(5,116974927504)],[],[(0,50937287504),(5,158090584726)],[],[(0,82058944726),(5,116974927504)],[],[(0,33248604586),(5,102771674586)]],[[],[],[],[],[(2,0)],[],[],[]]]
def repeat0D6 : Sheet := [[[(1,85672635211744976131018492),(4,137001475380451234914698924),(7,182487695947750767234555431),(12,450890205209123478523537049)],[(3,1079974975392654780092992699),(4,468098885024552743744742699),(8,1010091382704404154003445520),(12,272047469188871282015174678)],[(1,29145249459300743820),(4,77769765818885249999),(7,58036812838428006178)],[(3,1730202537142487775202),(4,940233304530373465202),(8,1471890331975680723677)],[(1,116000074649757499999),(8,75340304538636339716),(12,447545783605579160282)],[(3,12842179638),(8,33182169452)],[(1,833740842369353306639),(4,789576212079223577154),(8,494256945701320309236)],[(3,52791153148),(8,98235521396)]],[[(1,7780099679224235658),(4,15562589859384749999),(7,8969592183097014340)],[(3,1730202537142487775202),(4,940233304530373465202),(8,1471890331975680723677)],[(1,26793332278298515926),(4,95524086094936012499),(7,83511585809672121572)],[(3,1730202537142487775202),(4,940233304530373465202),(8,1471890331975680723677)],[(1,2156045639332016739919),(4,1555718196787195101464),(8,2110860372590479737710)],[(3,52791153148),(8,98235521396)],[(1,509432285950),(4,658746970580)],[(3,52791153148),(8,98235521396)]],[[(1,309469832613694346746),(4,482742569987196749999),(7,185735394215406903252)],[(3,1730202537142487775202),(4,940233304530373465202),(8,1471890331975680723677)],[(1,26793332278298515926),(4,95524086094936012499),(7,83511585809672121572)],[(3,1730202537142487775202),(4,940233304530373465202),(8,1471890331975680723677)],[(1,1810868751555973559919),(4,742707757336719471464),(8,2738949908076998547710)],[(3,52791153148),(8,98235521396)],[(1,509432285950),(4,658746970580)],[(3,52791153148),(8,98235521396)]],[[(1,26793332278298515926),(4,95524086094936012499),(7,83511585809672121572)],[(3,1730202537142487775202),(4,940233304530373465202),(8,1471890331975680723677)],[(1,26793332278298515926),(4,95524086094936012499),(7,83511585809672121572)],[(3,1730202537142487775202),(4,940233304530373465202),(8,1471890331975680723677)],[(1,509432285950),(4,658746970580)],[(3,52791153148),(8,98235521396)],[(1,509432285950),(4,658746970580)],[(3,52791153148),(8,98235521396)]],[[(1,335488149440504236746),(4,451919674614696749999),(7,102182472761097013252)],[(3,552501913923329258400),(4,311573741639572258400),(8,479485568986612471225)],[(1,8942655313744700308),(4,30962684655145337499),(7,26185494758745512190)],[(3,552501913923329258400),(4,311573741639572258400),(8,479485568986612471225)],[(1,1588342168407430379919),(4,372835284382332981464),(8,2989608672439928217710)],[(3,16511789382),(8,32163768798)],[(1,165469715316),(4,217256703526)],[(3,16511789382),(8,32163768798)]],[[(1,8942655313744700308),(4,30962684655145337499),(7,26185494758745512190)],[(3,552501913923329258400),(4,311573741639572258400),(8,479485568986612471225)],[(1,8942655313744700308),(4,30962684655145337499),(7,26185494758745512190)],[(3,552501913923329258400),(4,311573741639572258400),(8,479485568986612471225)],[(1,165469715316),(4,217256703526)],[(3,16511789382),(8,32163768798)],[(1,165469715316),(4,217256703526)],[(3,16511789382),(8,32163768798)]],[[(1,53985327810484647750),(4,160643386798580174999),(7,109872323993896677248)],[(3,873971422543761960312),(4,605629543065338390312),(8,852717828047702404537)],[(1,53985327810484647750),(4,160643386798580174999),(7,109872323993896677248)],[(3,873971422543761960312),(4,605629543065338390312),(8,852717828047702404537)],[(1,54291061090),(4,77313796553)],[(3,45352736914),(8,117568495812)],[(1,54291061090),(4,77313796553)],[(3,45352736914),(8,117568495812)]],[[],[],[],[(3,0)],[],[(0,2985878191093072499),(8,1114180646324033829296),(15,4397918301633362974110)],[],[(3,0)]],[[],[(4,29753982375959293912),(7,49011616511004534374),(8,9238054292098059211)],[],[(0,3353294973683033128),(4,83315917356869616870),(7,129254186366945949999)],[],[(4,29753982375959293912),(7,49011616511004534374),(8,9238054292098059211)],[],[(4,45148623338),(7,63669144264)]],[[],[(0,3353294973683033128),(4,83315917356869616870),(7,129254186366945949999)],[],[(0,3353294973683033128),(4,83315917356869616870),(7,129254186366945949999)],[],[(4,45148623338),(7,63669144264)],[],[(4,45148623338),(7,63669144264)]],[[],[(0,2230312397596986108),(4,21292497416182778890),(7,37283024130305054999)],[],[(0,14745507038),(7,53979810292)],[],[(0,2230312397596986108),(4,21292497416182778890),(7,37283024130305054999)],[],[(0,14745507038),(7,53979810292)]],[[],[(0,21600215150985749402),(7,81005950010156908402),(11,40417595924791263085)],[],[(3,0)],[],[(0,13618988594),(7,62460297520)],[],[(3,0)]],[[],[(0,136107192766544754838),(4,2229404025397933120160),(11,8364997550475474624999)],[],[(0,43087410546),(11,379625984824)],[],[(0,136107192766544754838),(4,2229404025397933120160),(11,8364997550475474624999)],[],[(0,187129685024),(7,664342571506)]],[[],[(0,6872350553),(11,71136498288)],[],[(3,0)],[],[(0,68094245288),(7,284631289918)],[],[(3,0)]],[[],[(0,136107192766544754838),(4,2229404025397933120160),(11,8364997550475474624999)],[],[(0,187129685024),(7,664342571506)],[],[(0,136107192766544754838),(4,2229404025397933120160),(11,8364997550475474624999)],[],[(0,187129685024),(7,664342571506)]],[[],[(0,68094245288),(7,284631289918)],[],[(3,0)],[],[(0,68094245288),(7,284631289918)],[],[(3,0)]],[[],[(0,136107192766544754838),(4,2229404025397933120160),(11,8364997550475474624999)],[],[(0,187129685024),(7,664342571506)],[],[(0,136107192766544754838),(4,2229404025397933120160),(11,8364997550475474624999)],[],[(0,187129685024),(7,664342571506)]],[[],[(0,68094245288),(7,284631289918)],[],[(3,0)],[],[(0,68094245288),(7,284631289918)],[],[(3,0)]],[[],[(0,136107192766544754838),(4,2229404025397933120160),(11,8364997550475474624999)],[],[(0,187129685024),(7,664342571506)],[],[(0,136107192766544754838),(4,2229404025397933120160),(11,8364997550475474624999)],[],[(0,187129685024),(7,664342571506)]],[[],[(0,68094245288),(7,284631289918)],[],[(3,0)],[],[(0,68094245288),(7,284631289918)],[],[]],[[],[(0,1297318865110861856),(4,14532994683131939392),(11,79457537744873413749)],[],[(0,82059223900),(7,326006706678)],[],[(0,1297318865110861856),(4,14532994683131939392),(11,79457537744873413749)],[],[(0,82059223900),(7,326006706678)]],[[],[(0,113177253354),(7,556933421688)],[],[(3,0)],[],[(0,113177253354),(7,556933421688)],[],[(3,0)]],[[],[(0,1297318865110861856),(4,14532994683131939392),(11,79457537744873413749)],[],[(0,82059223900),(7,326006706678)],[],[(0,1297318865110861856),(4,14532994683131939392),(11,79457537744873413749)],[],[(0,82059223900),(7,326006706678)]],[[],[(0,113177253354),(7,556933421688)],[],[(3,0)],[],[(0,113177253354),(7,556933421688)],[],[]],[[],[],[],[],[],[],[],[]],[[],[(0,5559921668),(11,256484543620)],[],[(3,0)],[],[(0,5559921668),(11,256484543620)],[],[]]]
def repeat0D7 : Sheet := [[[],[(0,181135637683571203124),(5,268303362596397489568),(9,11949597811197369805)],[],[(0,13267632915520468722),(5,6843921192756661222),(9,69551382978286051425)],[],[(0,581367760592),(5,875562821890)],[],[(0,521970979870),(5,1499018300796)]],[[],[],[],[],[],[],[],[]],[[],[],[],[],[],[],[],[]],[[(1,1816),(18,277154327614)],[],[(1,1816),(18,277154327614)],[],[(2,0)],[],[(2,0)],[]],[[(1,1816),(18,277154327614)],[],[(1,1816),(18,277154327614)],[],[(2,0)],[],[],[]]]
def repeat0D8 : Sheet := [[[],[(0,142392049090774374925433),(4,767347190017584413149565),(12,96640470890395162009314104),(19,400285579788178991011882114)],[],[(0,13783672042),(19,799045421512)],[],[(0,1950052128990529333624682),(4,18996196137511078629745316),(12,3546411805464035738900731547),(19,14305375542664720448790093123)],[],[(0,13783672042),(19,799045421512)]],[[],[(0,384587285452),(7,2029839437862)],[],[(3,0)],[],[(0,384587285452),(7,2029839437862)],[],[(3,0)]],[[],[(0,11028989812062672065364518),(4,163295273491084510655135480),(12,34687191402177680747338689449),(19,138976965369416550689255100349)],[],[(0,13783672042),(19,799045421512)],[],[(0,1452091426237751230291452),(4,35674382074376106785833546),(12,8279437645162033162811263324),(19,33033867375927939013698466974)],[],[(0,13783672042),(19,799045421512)]],[[],[(0,384587285452),(7,2029839437862)],[],[(3,0)],[],[(0,384587285452),(7,2029839437862)],[],[(3,0)]],[[(1,912772506920833604448),(4,1292717808410656874999),(7,164041675440180020550)],[(3,412055397072528),(4,159505303789442),(20,14119068697243146938844)],[(1,3475876418887270007768),(4,11880499053968736374999),(7,8684429447784716117230)],[(3,412055397072528),(4,159505303789442),(20,14119068697243146938844)],[(1,17139327430802634874999),(4,19865332798622300502376),(8,11076113867608243122622)],[(3,41247),(20,2185643272404)],[(1,1019505633388),(4,1488896647278)],[(3,41247),(20,2185643272404)]],[[(1,3475876418887270007768),(4,11880499053968736374999),(7,8684429447784716117230)],[(3,412055397072528),(4,159505303789442),(20,14119068697243146938844)],[(1,3475876418887270007768),(4,11880499053968736374999),(7,8684429447784716117230)],[(3,412055397072528),(4,159505303789442),(20,14119068697243146938844)],[(1,1019505633388),(4,1488896647278)],[(3,41247),(20,2185643272404)],[(1,1019505633388),(4,1488896647278)],[(3,41247),(20,2185643272404)]],[[(1,12417172345579435624999),(4,14461642071971552124070),(8,7666117390817211750928)],[(3,41247),(20,2185643272404)],[(1,924600104494),(4,1311759803940)],[(3,41247),(20,2185643272404)],[(1,1737417482310966734374),(4,579717102265854358305),(8,8514569779845969094818)],[(3,41247),(20,2185643272404)],[(1,399012137258),(4,1064205154480)],[(3,41247),(20,2185643272404)]],[[(1,924600104494),(4,1311759803940)],[(3,41247),(20,2185643272404)],[(1,924600104494),(4,1311759803940)],[(3,41247),(20,2185643272404)],[(1,399012137258),(4,1064205154480)],[(3,41247),(20,2185643272404)],[(1,399012137258),(4,1064205154480)],[(3,41247),(20,2185643272404)]],[[],[],[],[],[],[(3,59055),(20,4116580572574)],[],[(3,59055),(20,4116580572574)]],[[],[],[],[(3,0)],[],[],[],[(3,0)]],[[],[(3,59055),(20,4116580572574)],[],[(3,59055),(20,4116580572574)],[],[(3,59055),(20,4116580572574)],[],[(3,59055),(20,4116580572574)]],[[],[],[],[(3,0)],[],[],[],[]]]
def repeat0D9 : Sheet := [[[(5,1407139830536135),(6,1815548076271447),(22,18398399583458419509634)],[],[(5,1407139830536135),(6,1815548076271447),(22,18398399583458419509634)],[],[(5,188356999441359),(6,98727954315543),(22,9576431421558229017542)],[],[(5,188356999441359),(6,98727954315543),(22,9576431421558229017542)],[]],[[(5,1407139830536135),(6,1815548076271447),(22,18398399583458419509634)],[],[(5,1407139830536135),(6,1815548076271447),(22,18398399583458419509634)],[],[(5,188356999441359),(6,98727954315543),(22,9576431421558229017542)],[],[(5,188356999441359),(6,98727954315543),(22,9576431421558229017542)],[]],[[],[(0,5202590443976754249999),(5,6280843940906519060888),(9,2573594230987727689110)],[],[(0,299642964512),(9,2354697060618)],[],[(0,357538890436),(5,505102941548)],[],[(0,12411505128),(5,34635527928)]],[[],[(0,357538890436),(5,505102941548)],[],[(0,12411505128),(5,34635527928)],[],[(0,357538890436),(5,505102941548)],[],[(0,12411505128),(5,34635527928)]],[[],[(0,626509359204),(5,962753118650)],[],[(0,23130731946),(5,73231462260)],[],[(0,626509359204),(5,962753118650)],[],[(0,23130731946),(5,73231462260)]],[[],[],[],[],[(2,0)],[],[],[]]]
def repeat0D10 : Sheet := [[[],[(0,295546844912705018),(4,892971456173316288),(11,5768984849080760915)],[],[(0,178772026830),(7,686367677386)],[],[(0,295546844912705018),(4,892971456173316288),(11,5768984849080760915)],[],[(0,178772026830),(7,686367677386)]],[[],[(0,23960857015510190624),(7,81562234979296054811),(11,72425537592372142062)],[],[(3,0)],[],[(0,39705441784),(7,186971636562)],[],[(3,0)]],[[],[(0,295546844912705018),(4,892971456173316288),(11,5768984849080760915)],[],[(0,178772026830),(7,686367677386)],[],[(0,295546844912705018),(4,892971456173316288),(11,5768984849080760915)],[],[(0,178772026830),(7,686367677386)]],[[],[(0,39705441784),(7,186971636562)],[],[(3,0)],[],[(0,39705441784),(7,186971636562)],[],[(3,0)]],[[],[(0,295546844912705018),(4,892971456173316288),(11,5768984849080760915)],[],[(0,178772026830),(7,686367677386)],[],[(0,295546844912705018),(4,892971456173316288),(11,5768984849080760915)],[],[(0,178772026830),(7,686367677386)]],[[],[(0,39705441784),(7,186971636562)],[],[(3,0)],[],[(0,39705441784),(7,186971636562)],[],[(3,0)]],[[],[(0,295546844912705018),(4,892971456173316288),(11,5768984849080760915)],[],[(0,178772026830),(7,686367677386)],[],[(0,295546844912705018),(4,892971456173316288),(11,5768984849080760915)],[],[(0,178772026830),(7,686367677386)]],[[],[(0,39705441784),(7,186971636562)],[],[(3,0)],[],[(0,39705441784),(7,186971636562)],[],[]],[[],[],[],[(0,626519685654),(7,2698017945100)],[],[],[],[(0,626519685654),(7,2698017945100)]],[[],[(0,815499201286),(7,4579385385180)],[],[(3,0)],[],[(0,815499201286),(7,4579385385180)],[],[(3,0)]],[[],[],[],[(0,626519685654),(7,2698017945100)],[],[],[],[(0,626519685654),(7,2698017945100)]],[[],[(0,815499201286),(7,4579385385180)],[],[(3,0)],[],[(0,815499201286),(7,4579385385180)],[],[]],[[],[],[],[],[],[],[],[]],[[],[],[],[(3,0)],[],[],[],[]]]
def repeat0Proof : List Sheet := [repeat0D0,repeat0D1,repeat0D2,repeat0D3,repeat0D4,repeat0D5,repeat0D6,repeat0D7,repeat0D8,repeat0D9,repeat0D10]
theorem repeat0Len : repeat0Proof.length = 11 := by decide +kernel
theorem repeat0OK : forced B (search 348843 1000000 [repeat0] repeat0Proof) = true := by decide +kernel

end WidthTwo
end

-- Force.lean
section






namespace WidthTwo
open Ch
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1500000

def trail : ℕ → Word
  | 0 => C
  | n+1 => trail n ++ B

def stem (m : ℕ) : Word := P :: trail m

@[simp] theorem length_C : C.length = 27 := rfl
@[simp] theorem length_B : B.length = 8 := rfl
@[simp] theorem length_trail (m : ℕ) : (trail m).length = 27 + 8*m := by
  induction m with
  | zero => rfl
  | succ m ih => rw [trail,List.length_append,ih,length_B]; omega
@[simp] theorem stem_succ (m : ℕ) : stem (m+1) = stem m ++ B := rfl
@[simp] theorem length_stem (m : ℕ) : (stem m).length = 28 + 8*m := by simp [stem]; omega
@[simp] theorem stem_ne (m : ℕ) : stem m ≠ [] := by simp [stem]

theorem search_prefix {A H : ℕ} {s : Cell} {a b : Word}
    (hw : Low A H (a++b)) (hs : s.atSeam A H a b) (os : List Sheet)
    (hl : os.length < b.length) :
    ∃ x ∈ search A H [s] os, x.w = s.w ++ b.take os.length := by
  let r := b.drop os.length
  have hr : r ≠ [] := by
    apply List.length_pos_iff.mp
    rw [List.length_drop]; omega
  let t := b.take os.length
  have ht : t.length = os.length := by simp [t,hl.le]
  have hg : Low A H (a++t++r) := by simpa [t,r,List.append_assoc] using hw
  have hm : s.atSeam A H a (t++r) := by simpa [t,r] using hs
  obtain ⟨x,hx,he,_⟩ := search_complete hg hr (show s ∈ [s] by simp) hm os ht
  exact ⟨x,hx,he⟩

theorem required_prefix {A H : ℕ} {s : Cell} {a b target : Word} {os : List Sheet}
    (hw : Low A H (a++b)) (hs : s.atSeam A H a b) (h₀ : s.w = [])
    (hl : os.length < b.length) (ht : target.length ≤ os.length)
    (hc : forced target (search A H [s] os) = true) :
    ∃ r, b = target ++ r := by
  obtain ⟨x,hx,he⟩ := search_prefix hw hs os hl
  simp only [forced,List.all_eq_true,decide_eq_true_eq] at hc
  have hk := hc x hx
  rw [he,h₀,List.nil_append,List.take_take,min_eq_left ht] at hk
  exact ⟨b.drop target.length,by exact (List.take_append_drop _ _).symm.trans (congrArg (fun x => x ++ b.drop target.length) hk)⟩

theorem force_cap0 {w : Word} (h : Low 34884238 100000000 w) (hn : Named w)
    (hlen : 57 ≤ w.length) : ∃ r, w = stem 0 ++ r := by
  obtain ⟨b,rfl,hc⟩ := hn
  have hs := h.initial ⟨b,rfl,hc⟩
  obtain ⟨r,hr⟩ := required_prefix (show Low _ _ ([P]++b) from h) hs rfl
    (os:=cap0Proof) (by rw [cap0Len]; simp at hlen; omega)
    (by rw [length_C,cap0Len]; omega) cap0OK
  exact ⟨r,by rw [hr]; rfl⟩

theorem force_cap1 {w : Word} (h : Low 34884237267 100000000000 w) (hn : Named w)
    (hlen : 57 ≤ w.length) : ∃ r, w = stem 1 ++ r := by
  obtain ⟨b,rfl,hc⟩ := hn
  have hs := h.initial ⟨b,rfl,hc⟩
  obtain ⟨r,hr⟩ := required_prefix (show Low _ _ ([P]++b) from h) hs rfl
    (os:=cap1Proof) (by rw [cap1Len]; simp at hlen; omega)
    (by rw [List.length_append,length_C,length_B,cap1Len]; omega) cap1OK
  exact ⟨r,by rw [hr]; rfl⟩

theorem force_B {a b : Word} (h : Low 348843 1000000 (a++b))
    {p q x y : ℕ} (hv : run a [1] = [p,q]) (hu : run (dual true b) [1] = [x,y])
    (hp : 0 < p) (hlo : 76695*p ≤ 100000*q) (hhi : 100000*q ≤ 76715*p)
    (hz : 64688*x < 100000*y) (hl : 11 < b.length) :
    ∃ r, b = B ++ r :=
  required_prefix h (h.midStart hv hu hp hlo hhi hz) rfl
    (os:=repeat0Proof) (by rwa [repeat0Len]) (by rw [length_B,repeat0Len]; omega) repeat0OK

theorem force_ceiling {a b : Word} (h : Low 348843 1000000 (a++b))
    {p q x y : ℕ} (hv : run a [1] = [p,q]) (hu : run (dual true b) [1] = [x,y])
    (hp : 0 < p) (hlo : 76695*p ≤ 100000*q) (hhi : 100000*q ≤ 76715*p)
    (hl : 9 < b.length) : 1000*y < 649*x := by
  have hx : 0 < x := by
    have hh := h.ind.valid.suffix_pos
    rw [hu] at hh
    exact hh 0 le_rfl (by simp)
  by_contra hh
  have hz : 64899*x < 100000*y := by omega
  obtain ⟨d,hd,_⟩ := search_prefix h (h.midStart hv hu hp hlo hhi hz) ceiling0Proof
    (by rwa [ceiling0Len])
  rw [show midStart 64899 = ceiling0 from rfl, ceiling0OK] at hd
  contradiction

theorem cap_ceiling {b : Word} (h : Low 348843 1000000 (stem 0 ++ b))
    {x y : ℕ} (hu : run (dual true b) [1] = [x,y]) : 1000*y < 649*x := by
  let a := (stem 0).take 22
  let z := (stem 0).drop 22
  have e : stem 0 = a++z := by simp [a,z]
  have hh : Low 348843 1000000 (a++(z++b)) := by rwa [← List.append_assoc,← e]
  have hcut := hh.cut_lt 1
  have ht := seam_total h.ind.valid
  rw [hu,show run (stem 0) [1] = [1998180,1449492] by decide +kernel] at ht
  have hN : total (a++(z++b)) = 1998180*x + 1449492*y := by
    rw [← List.append_assoc,← e,← ht]
    simp [dot]
  have ha : run a [1] = [74208,51720,13932] := by decide +kernel
  have hmass : cut a (z++b) 1 = 1335744*x + 890496*y := by
    unfold cut
    rw [dual_append,run_append,hu,ha]
    change mass [74208,51720,13932] (run [P,R,M,P,L,L] [x,y]) 1 = _
    simp [mass,step,rise]
    ring
  rw [hN,hmass,min_eq_right (by omega)] at hcut
  omega

end WidthTwo
end

-- WidthLimit.lean
section


/-! # Width-two strips. Exact algebra of the two periodic transfer maps. -/
noncomputable section
namespace WidthTwo
open Filter Topology
open Function

theorem f_strict : StrictMonoOn f (Set.Ici 0) := by
  intro x hx y hy hxy
  change 0 ≤ x at hx
  change 0 ≤ y at hy
  unfold f
  apply (div_lt_div_iff₀ (by positivity) (by positivity)).mpr
  linarith

theorem g_strict : StrictMonoOn g (Set.Ici 0) := by
  intro x hx y hy hxy
  change 0 ≤ x at hx
  change 0 ≤ y at hy
  unfold g
  apply (div_lt_div_iff₀ (by positivity) (by positivity)).mpr
  linarith

theorem h_strict : StrictAntiOn h (Set.Ici 0) := by
  intro x hx y hy hxy
  change 0 ≤ x at hx
  change 0 ≤ y at hy
  unfold h
  apply (div_lt_div_iff₀ (by positivity) (by positivity)).mpr
  linarith

theorem sqrt433_window :
    (20808652046684811630770901522103352932:ℝ)/10^36 < Real.sqrt 433 ∧
    Real.sqrt 433 < (20808652046684811630770901522103352933:ℝ)/10^36 := by
  constructor
  · exact (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
  · exact (Real.sqrt_lt (by norm_num) (by norm_num)).mpr (by norm_num)

theorem xStar_window : (64728:ℝ)/100000 < xStar ∧ xStar < (64729:ℝ)/100000 := by
  unfold xStar
  obtain ⟨hl,hu⟩ := sqrt433_window
  constructor <;> linarith

theorem D_window :
    (348842372639174805616431:ℝ)/10^24 < D ∧
    D < (348842372639174805616432:ℝ)/10^24 := by
  unfold D
  obtain ⟨hl,hu⟩ := sqrt433_window
  constructor <;> linarith

theorem xStar_pos : 0 < xStar := by linarith [xStar_window.1]
theorem beta_nonneg : 0 ≤ beta := by norm_num [beta]
theorem beta_strict : beta < xStar := by unfold beta; linarith [xStar_window.1]

theorem xStar_eq : 32*xStar^2+21*xStar-27 = 0 := by
  unfold xStar
  linarith only [Real.sq_sqrt (show 0 ≤ (433:ℝ) by norm_num)]

theorem f_fix : f xStar = xStar := by
  unfold f
  apply (div_eq_iff (by linarith [xStar_pos] : (42:ℝ)+32*xStar ≠ 0)).mpr
  linarith only [xStar_eq]

theorem h_fixed : h xStar = D := by
  unfold h
  apply (div_eq_iff (by linarith [xStar_pos] : (1998180:ℝ)+1449492*xStar ≠ 0)).mpr
  unfold D xStar
  linarith only [Real.sq_sqrt (show 0 ≤ (433:ℝ) by norm_num)]

theorem D_irrational : Irrational D := by
  have hs : Irrational (Real.sqrt 433) := by norm_num
  have hm := hs.natCast_mul (m := 3105) (by decide)
  have hsub := hm.natCast_sub 10999528681
  have hd := hsub.div_natCast (m := 31531330288) (by decide)
  norm_num only [Nat.cast_ofNat] at hd
  exact hd

theorem q_next (m : ℕ) : q (m+1) = g (q m) := iterate_succ_apply' _ _ _

theorem q_tail (m : ℕ) :
    (76695:ℝ)/100000 ≤ q (m+1) ∧ q (m+1) ≤ (76715:ℝ)/100000 := by
  induction m with
  | zero => norm_num [q, g]
  | succ m ih =>
    rw [q_next (m+1)]
    have hn : 0 ≤ q (m+1) := by linarith [ih.1]
    constructor
    · exact le_trans (by norm_num [g] : (76695:ℝ)/100000 ≤ g (76695/100000))
        (g_strict.monotoneOn (by norm_num) hn ih.1)
    · exact le_trans (g_strict.monotoneOn hn (by norm_num) ih.2)
        (by norm_num [g] : g (76715/100000) ≤ (76715:ℝ)/100000)

theorem q_late (m : ℕ) : (76695:ℝ)/100000 ≤ q (m+1) := (q_tail m).1

theorem q_all (m : ℕ) : (72540:ℝ)/100000 ≤ q m ∧ q m ≤ 76715/100000 := by
  cases m with
  | zero => norm_num [q]
  | succ m => exact ⟨le_trans (by norm_num) (q_late m),(q_tail m).2⟩

theorem f_nonneg {z : ℝ} (hz : 0 ≤ z) : 0 ≤ f z := by unfold f; positivity

theorem iter_nonneg (m : ℕ) {z : ℝ} (hz : 0 ≤ z) : 0 ≤ (f^[m]) z := by
  induction m with
  | zero => exact hz
  | succ m ih => rw [iterate_succ_apply']; exact f_nonneg ih

theorem iter_strict (m : ℕ) : StrictMonoOn (f^[m]) (Set.Ici 0) := by
  intro x hx y hy hxy
  induction m with
  | zero => exact hxy
  | succ m ih =>
    rw [iterate_succ_apply',iterate_succ_apply']
    exact f_strict (iter_nonneg _ hx) (iter_nonneg _ hy) ih

theorem iter_fixed (m : ℕ) : (f^[m]) xStar = xStar := by
  induction m with
  | zero => rfl
  | succ m ih => rw [iterate_succ_apply',ih,f_fix]

theorem iter_beta (m : ℕ) : beta ≤ (f^[m]) beta ∧ (f^[m]) beta < xStar := by
  constructor
  · induction m with
    | zero => exact le_rfl
    | succ m ih =>
      rw [iterate_succ_apply']
      exact (show beta ≤ f beta by norm_num [f,beta]).trans
        (f_strict.monotoneOn beta_nonneg (iter_nonneg _ beta_nonneg) ih)
  · exact (iter_strict m beta_nonneg xStar_pos.le beta_strict).trans_eq (iter_fixed m)

theorem step_beta (m : ℕ) : f beta ≤ (f^[m+1]) beta := by
  rw [iterate_succ_apply']
  exact f_strict.monotoneOn beta_nonneg (iter_nonneg _ beta_nonneg) (iter_beta m).1

theorem h_iter_beta (m : ℕ) : h ((f^[m+1]) beta) ≤ h (f beta) :=
  h_strict.antitoneOn (f_nonneg beta_nonneg) (iter_nonneg _ beta_nonneg) (step_beta m)

theorem h_iter_above (m : ℕ) : D < h ((f^[m]) beta) := by
  rw [← h_fixed]
  exact h_strict (iter_nonneg _ beta_nonneg) xStar_pos.le (iter_beta m).2

theorem f_contraction {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) :
    f y - f x ≤ (y-x)/98 := by
  have hy := hx.trans hxy
  have hd : 0 < (42+32*x)*(42+32*y) := by positivity
  have he : (f y - f x)*((42+32*x)*(42+32*y)) = 18*(y-x) := by
    unfold f; field_simp; ring
  apply le_of_mul_le_mul_right _ hd
  rw [he]
  have hl : (42:ℝ)^2 ≤ (42+32*x)*(42+32*y) := by nlinarith
  linarith only [mul_le_mul_of_nonneg_left hl (sub_nonneg.mpr hxy)]

theorem iter_rate (z : ℝ) (hz : 0 ≤ z) (hz' : z ≤ xStar) (m : ℕ) :
    0 ≤ xStar-(f^[m]) z ∧ xStar-(f^[m]) z ≤ (1/98)^m*(xStar-z) := by
  have hu (n : ℕ) : (f^[n]) z ≤ xStar :=
    ((iter_strict n).monotoneOn hz xStar_pos.le hz').trans_eq (iter_fixed n)
  refine ⟨sub_nonneg.mpr (hu m),?_⟩
  induction m with
  | zero => simp
  | succ m ih =>
    have he := f_contraction (iter_nonneg m hz) (hu m)
    rw [f_fix] at he
    rw [iterate_succ_apply',pow_succ]
    linarith

theorem iter_tendsto (z : ℝ) (hz : 0 ≤ z) (hz' : z ≤ xStar) :
    Tendsto (fun m : ℕ => (f^[m]) z) atTop (𝓝 xStar) := by
  have hl : Tendsto (fun n : ℕ => (1/98:ℝ)^n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have lo : Tendsto (fun n : ℕ => xStar-(1/98:ℝ)^n*(xStar-z)) atTop (𝓝 xStar) := by
    simpa using (tendsto_const_nhds (x := xStar)).sub (hl.mul_const (xStar-z))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le lo tendsto_const_nhds ?_ ?_
  · intro m; exact sub_le_comm.mp (iter_rate z hz hz' m).2
  · intro m; exact sub_nonneg.mp (iter_rate z hz hz' m).1

theorem h_beta_lim : Tendsto (fun m : ℕ => h ((f^[m]) beta)) atTop (𝓝 D) := by
  have hn : 1998180+1449492*xStar ≠ 0 := by linarith [xStar_pos]
  have hc : ContinuousAt h xStar := by unfold h; fun_prop
  rw [← h_fixed]
  exact hc.tendsto.comp (iter_tendsto beta beta_nonneg beta_strict.le)




end WidthTwo
end
end

-- Slope.lean
section




namespace WidthTwo
open Ch
open Function
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1500000

theorem ratio_ge_iff {a b p q : ℕ} (hb : 0 < b) (hp : 0 < p) :
    (a : ℝ)/b ≤ (q : ℝ)/p ↔ a*p ≤ b*q := by
  rw [div_le_div_iff₀ (by exact_mod_cast hb) (by exact_mod_cast hp), Nat.mul_comm b q]
  norm_cast

theorem ratio_gt_iff {a b p q : ℕ} (hb : 0 < b) (hp : 0 < p) :
    (a : ℝ)/b < (q : ℝ)/p ↔ a*p < b*q := by
  rw [div_lt_div_iff₀ (by exact_mod_cast hb) (by exact_mod_cast hp), Nat.mul_comm b q]
  norm_cast

theorem ratio_bounded {a b p q : ℕ} (hb : 0 < b) (hp : 0 < p) :
    (q : ℝ)/p ≤ (a : ℝ)/b ↔ b*q ≤ a*p := by
  rw [div_le_div_iff₀ (by exact_mod_cast hp) (by exact_mod_cast hb),Nat.mul_comm b q]
  norm_cast

theorem q_advance {p r : ℕ} (hp : 0 < p) :
    (↑(32*p+21*r) : ℝ) / ↑(42*p+27*r) = g ((r:ℝ)/p) := by
  have hp' : 0 < (p:ℝ) := by exact_mod_cast hp
  unfold g
  push_cast
  field_simp

theorem z_back {p r : ℕ} (hp : 0 < p) :
    (↑(27*p+21*r) : ℝ) / ↑(42*p+32*r) = f ((r:ℝ)/p) := by
  have hp' : 0 < (p:ℝ) := by exact_mod_cast hp
  unfold f
  push_cast
  field_simp

theorem stem_counts (m : ℕ) :
    ∃ p r : ℕ, run (stem m) [1] = [p,r] ∧ 0 < p ∧ 0 < r ∧ (r:ℝ)/p = q m := by
  induction m with
  | zero =>
    exact ⟨1998180,1449492,by decide +kernel,by decide,by decide,by norm_num [q]⟩
  | succ m ih =>
    obtain ⟨p,r,he,hp,hr,hq⟩ := ih
    exact ⟨42*p+27*r,32*p+21*r,by rw [stem_succ,run_append,he,advance_B],
      by omega,by omega,by rw [q_advance hp,hq,q_next]⟩

theorem counts_window {m p r : ℕ} (hp : 0 < p) (hq : (r:ℝ)/p = q m) :
    72540*p ≤ 100000*r ∧ 100000*r ≤ 76715*p := by
  obtain ⟨hl,hh⟩ := q_all m
  rw [← hq] at hl hh
  constructor
  · exact (ratio_ge_iff (by decide : 0 < 100000) hp (a:=72540)).mp (by simpa using hl)
  exact (ratio_bounded (by decide : 0 < 100000) hp (a:=76715)).mp (by simpa using hh)

theorem counts_late {m p r : ℕ} (hp : 0 < p) (hq : (r:ℝ)/p = q (m+1)) :
    76695*p ≤ 100000*r := by
  have ht := q_late m
  rw [← hq] at ht
  exact (ratio_ge_iff (by decide : 0 < 100000) hp (a:=76695)).mp (by simpa using ht)

theorem stem_suffix {m : ℕ} {b : Word} (hw : Valid (stem m ++ b)) :
    ∃ x y : ℕ, run (dual true b) [1] = [x,y] ∧ 0 < x ∧ 0 < y := by
  obtain ⟨p,r,he,_⟩ := stem_counts m
  exact hw.suffix_pos.two (by rw [hw.seam,he];rfl)

theorem trail_back (m x y : ℕ) (hx : 0 < x) (hy : 0 < y) :
    ∃ a b : ℕ, run (dual true (trail m)) [x,y] = [a,b] ∧ 0 < a ∧ 0 < b ∧
      (a:ℝ)/(a+b) = h ((f^[m]) ((y:ℝ)/x)) := by
  induction m generalizing x y with
  | zero =>
    refine ⟨697050*x+505644*y,1301130*x+943848*y,back_C x y,by omega,by omega,?_⟩
    have hx' : 0 < (x:ℝ) := by exact_mod_cast hx
    simp only [iterate_zero_apply,h]
    push_cast
    field_simp
    ring
  | succ m ih =>
    obtain ⟨a,b,he,ha,hb,hr⟩ := ih (42*x+32*y) (27*x+21*y) (by omega) (by omega)
    rw [z_back hx] at hr
    exact ⟨a,b,by rw [trail,dual_append,run_append,back_B,he],ha,hb,by rw [iterate_succ_apply];exact hr⟩

/-- Exact first-rank lower bound for every possible completion of the stem. -/
theorem stem_endpoint {m x y : ℕ} {b : Word} (hw : Valid (stem m++b))
    (hu : run (dual true b) [1] = [x,y]) (hx : 0 < x) (hy : 0 < y) :
    minority (total (stem m ++ b)) (cut [P] (trail m ++ b) 1) =
      h ((f^[m]) ((y:ℝ)/x)) := by
  obtain ⟨p,r,he,hp,hr,hh⟩ := trail_back m x y hx hy
  have hs : run (dual true (trail m ++ b)) [1] = [p,r] := by
    rw [dual_append,run_append,hu,he]
  have ht : total (stem m++b) = p+r := by
    have hn := seam_total (a:=[P]) (b:=trail m++b) hw
    rw [hs] at hn
    change total ([P]++(trail m++b)) = _
    rw [← hn]
    simp [dot,step,rise]
  have hc : cut [P] (trail m ++ b) 1 = p := by
    unfold cut
    rw [hs]
    simp [mass,step,rise]
  have hlt : h ((f^[m]) ((y:ℝ)/x)) < 1/2 := by
    have hp₀ := iter_nonneg m (show (0:ℝ) ≤ y/x by positivity)
    exact lt_of_le_of_lt (h_strict.antitoneOn (show (0:ℝ) ≤ 0 from le_rfl) hp₀ hp₀) (by norm_num [h])
  have hpr : p < r := by
    rw [← hh] at hlt
    rw [div_lt_div_iff₀ (by positivity) (by norm_num)] at hlt
    have h₁ : (p:ℝ) < r := by linarith
    exact_mod_cast h₁
  unfold minority
  rw [ht,hc,min_eq_left (by omega),Nat.cast_add]
  exact hh

theorem stem_lower {m x y : ℕ} {b : Word} (hw : Valid (stem m++b))
    (hu : run (dual true b) [1] = [x,y]) (hx : 0 < x) (hy : 0 < y) :
    h ((f^[m]) ((y:ℝ)/x)) ≤ balance (stem m++b) := by
  rw [← stem_endpoint hw hu hx hy]
  exact minority_le [P] (trail m++b) 1

theorem stem_monotone (m : ℕ) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (hst : s < t) :
    h ((f^[m]) t) < h ((f^[m]) s) :=
  h_strict (iter_nonneg m hs) (iter_nonneg m ht) (iter_strict m hs ht hst)

theorem entrance {m x y : ℕ} {b : Word} (hw : Valid (stem m++b))
    (hu : run (dual true b) [1] = [x,y]) (hx : 0 < x) (hy : 0 < y)
    {t : ℝ} (ht : 0 ≤ t) (hb : balance (stem m++b) ≤ h ((f^[m]) t)) :
    t ≤ (y:ℝ)/x := by
  by_contra! hh
  exact not_lt_of_ge (le_trans (stem_lower hw hu hx hy) hb)
    (stem_monotone m (by positivity) ht hh)

end WidthTwo
end

-- Budget.lean
section


namespace WidthTwo
open Ch Function
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1500000

noncomputable def budget (m : ℕ) := h ((f^[m]) beta)

theorem budget_step (m : ℕ) : budget (m+1) < budget m := by
  unfold budget
  rw [iterate_succ_apply]
  exact stem_monotone m beta_nonneg (f_nonneg beta_nonneg) (by norm_num [beta,f])

theorem budget_small (m : ℕ) : budget m < (348843:ℝ)/1000000 := by
  induction m with
  | zero => norm_num [budget,beta,h]
  | succ m ih => exact lt_trans (budget_step m) ih

theorem Low.from_budget {w : Word} {m : ℕ} (hw : Indecomp w) (hb : balance w ≤ budget m) :
    Low 348843 1000000 w :=
  ⟨by decide,by decide,hw,by simpa using lt_of_le_of_lt hb (budget_small m)⟩

/-- For every block index, every sufficiently good word of the given
length begins with the same cap and that many complete blocks. -/
theorem forced_stem {w : Word} (hw : Indecomp w) (hn : Named w) (m : ℕ)
    (hl : 57+16*m ≤ w.length) (hb : balance w ≤ budget m) : ∃ t, w = stem m ++ t := by
  induction m with
  | zero =>
    have ht : budget 0 < (34884238:ℝ) / 100000000 := by norm_num [budget,beta,h]
    exact force_cap0 ⟨by decide,by decide,hw,by simpa using lt_of_le_of_lt hb ht⟩ hn (by omega)
  | succ m ih =>
    cases m with
    | zero =>
      have ht : budget 1 < (34884237267:ℝ) / 100000000000 := by norm_num [budget,beta,h,f]
      exact force_cap1 ⟨by decide,by decide,hw,by simpa using lt_of_le_of_lt hb ht⟩ hn (by omega)
    | succ m =>
      obtain ⟨t,he⟩ := ih (by omega) (le_trans hb (budget_step _).le)
      subst w
      obtain ⟨p,r,hv,hp,_,hq⟩ := stem_counts (m+1)
      obtain ⟨x,y,hu,hx,hy⟩ := stem_suffix hw.valid
      have hf : f beta ≤ (y:ℝ)/x := entrance hw.valid hu hx hy (f_nonneg beta_nonneg)
        (by rw [← iterate_succ_apply];exact hb)
      have hz : 64688*x < 100000*y :=
        (ratio_gt_iff (by decide : 0 < 100000) hx).mp
          (lt_of_lt_of_le (by norm_num [f,beta]) hf)
      rw [List.length_append,length_stem] at hl
      obtain ⟨z,hz'⟩ := force_B (Low.from_budget hw hb) hv hu hp (counts_late hp hq)
        (counts_window hp hq).2 hz (by omega)
      exact ⟨z, by rw [hz',stem_succ (m+1),List.append_assoc]⟩

def windowSpan : Span := ⟨[100000,72540],[100000,76715]⟩
def centerStart := Cell.start 348843 1000000 [] windowSpan 0
  [guardZ 56499 100000, ⟨Span.same [1,0],Span.same [0,1],649,1000⟩]

theorem central_seed {m : ℕ} {b : Word} (hw : Indecomp (stem m ++ b))
    (hlen : 9 < b.length) (hb : balance (stem m ++ b) ≤ budget m) :
    centerStart.atSeam 348843 1000000 (stem m) b := by
  have hi := Low.from_budget hw hb
  obtain ⟨p,r,hv,hp,_,hq⟩ := stem_counts m
  obtain ⟨x,y,hu,hx,hy⟩ := stem_suffix hw.valid
  obtain ⟨hlo,hhi⟩ := counts_window hp hq
  have h₁ := entrance hw.valid hu hx hy beta_nonneg hb
  have hz : 56499*x < 100000*y :=
    (ratio_gt_iff (by decide : 0 < 100000) hx).mp (lt_of_lt_of_le (by norm_num [beta]) h₁)
  have htop : 1000*y < 649*x := by
    cases m with
    | zero => exact cap_ceiling hi hu
    | succ m => exact force_ceiling hi hv hu hp (counts_late hp hq) hhi hlen
  have hm := hi.middle_median hv hhi
  rw [hu] at hm
  unfold Cell.atSeam
  rw [hv,hu]
  have hmixed := Mix.segment (by decide : 72540 < 76715) (by decide : 0 < 100000) hp hlo hhi
  have hweight := hmixed.weight_positive hp
  apply start_matches [] hm rfl hmixed
  intro z hz'
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz'
  rcases hz' with rfl|rfl
  · exact guardZ_holds hz hweight
  exact guardZrev_holds htop hweight

theorem centered {m k : ℕ} {w : Word} (hw : Indecomp w) (hn : Named w)
    (hlen : w.length = 56 + 16*m + k) (hk : 0 < k)
    (hb : balance w ≤ budget m) :
    ∃ b, w = stem m ++ b ∧ centerStart.atSeam 348843 1000000 (stem m) b := by
  obtain ⟨b,rfl⟩ := forced_stem hw hn m (by omega) hb
  rw [List.length_append,length_stem] at hlen
  exact ⟨b,rfl,central_seed hw (by omega) hb⟩

theorem center_pass {m k : ℕ} {w : Word} (hw : Indecomp w) (hn : Named w)
    (hlen : w.length = 56+16*m+k) (hk : 0 < k)
    (hb : balance w ≤ budget m) {l r : List Sheet} (hdepth : l.length+r.length = k)
    {p : Word → Word → Bool → Bool}
    (hpass : pairsPass (search 348843 1000000 [centerStart] l)
        (search 348843 1000000 [centerStart] r) p = true) :
    ∃ (s : Bool) (c d : Word), w = (stem m++c) ++ dual s (stem m++d) ∧ p c d s = true := by
  have hi := Low.from_budget hw hb
  obtain ⟨s,hs⟩ := hi.normalDual
  have hr := centered (hw.dualWord s) hs (m:=m) (k:=k) (by simpa using hlen) hk
    (by rwa [balance_dual hw])
  exact ⟨s,joined_pass hi (stem_ne _) (stem_ne _) (centered hw hn hlen hk hb) hr
    rfl rfl (by rw [length_stem]; omega) hpass⟩

end WidthTwo
end

-- Eliminate.lean
section


namespace WidthTwo
open Ch
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1500000

/-- Data in the template table. The rational separator is a checking hint. -/
structure Template where
  k : ℕ
  w : Word
  swap : Bool
  mat : Block
  floor : ℕ
  deriving Repr, Inhabited, DecidableEq

def full (m : ℕ) (s : Bool) (c : Word) : Word := (stem m ++ c) ++ dual s (stem m)

def Template.word (T : Template) (m : ℕ) := full m T.swap T.w
def Template.dualWord (T : Template) (m : ℕ) := dual T.swap (T.word m)
def Template.family (T : Template) (m : ℕ) : List Word :=
  if T.w = dual T.swap T.w then [T.word m] else [T.word m, T.dualWord m]

noncomputable def Template.threshold (T : Template) : ℝ := (T.floor : ℝ)/1000000

theorem dual_full (m : ℕ) (s : Bool) (c : Word) :
    dual s (full m s c) = full m s (dual s c) := by
  simp [full,List.append_assoc]

theorem full_halves (m : ℕ) (s : Bool) (a b : Word) :
    (stem m++a) ++ dual s (stem m++b) = full m s (a++dual s b) := by
  simp [full,List.append_assoc]

def tooSmall (d : ℕ) (v : V) : Bool :=
  decide (1000000 * (v[1]?.getD 0) < d * (v[0]?.getD 0))

def failsEnd (d : ℕ) (s : Bool) (w : Word) : Bool :=
  let x := (windowSpan.along w).orientBy s
  tooSmall d x.lo && tooSmall d x.hi

def keepCenter (T : Template) (a b : Word) (s : Bool) : Bool :=
  let c := a ++ dual s b
  decide (s=T.swap ∧ (c=T.w ∨ c=dual T.swap T.w)) ||
  failsEnd T.floor s c || failsEnd T.floor s (dual s c)

/-- Strict endpoint bounds interpolate even when there is no common
orientation of the other endpoint. -/
theorem tooSmall_mixed {d l r t : ℕ} {x : Span} {p q : ℕ}
    (hm : Mix l r t x [p,q]) (hp : 0 < p)
    (hl : tooSmall d x.lo = true) (hr : tooSmall d x.hi = true) :
    1000000*q < d*p := by
  simp only [tooSmall,decide_eq_true_eq] at hl hr
  have h₀ := hm.eqn 0
  have h₁ := hm.eqn 1
  simp [val] at h₀ h₁
  have hwt := hm.weight_positive hp
  have hs : l*(1000000*(x.lo[1]?.getD 0)) + r*(1000000*(x.hi[1]?.getD 0)) <
      l*(d*(x.lo[0]?.getD 0)) + r*(d*(x.hi[0]?.getD 0)) := by
    by_cases h : l = 0
    · exact Nat.add_lt_add_of_le_of_lt (Nat.mul_le_mul_left l hl.le)
        (Nat.mul_lt_mul_of_pos_left hr (by omega))
    exact Nat.add_lt_add_of_lt_of_le (Nat.mul_lt_mul_of_pos_left hl (by omega))
      (Nat.mul_le_mul_left r hr.le)
  suffices hh : t*(1000000*q) < t*(d*p) by
    by_contra! hn
    exact not_lt_of_ge (Nat.mul_le_mul_left t hn) hh
  rw [mul_left_comm t 1000000, mul_left_comm t d, ← h₀, ← h₁]
  nlinarith

theorem endCounts (m : ℕ) (s : Bool) (w : Word) :
    run (dual true (dual s w ++ dual s (stem m))) [1] =
    orient s (run w (run (stem m) [1])) := by
  have hh := dual_twice s (stem m ++ w)
  rwa [dual_append s,run_append (stem m)] at hh

theorem no_failEnd {m : ℕ} {s : Bool} {w : Word} {T : Template}
    (hi : Indecomp (full m s w))
    (hb : balance (full m s w) ≤ h ((f^[m]) T.threshold)) :
    failsEnd T.floor s (dual s w) = false := by
  by_contra hf
  have he : failsEnd T.floor s (dual s w) = true := by simpa using hf
  have hw : Valid (stem m ++ (w ++ dual s (stem m))) := by
    simpa only [full,List.append_assoc] using hi.valid
  obtain ⟨p,r,hv,hp,_,hq⟩ := stem_counts m
  obtain ⟨x,y,hu,hx,hy⟩ := stem_suffix hw
  have hz := entrance hw hu hx hy (show 0 ≤ T.threshold by unfold Template.threshold; positivity)
    (by simpa only [full,List.append_assoc] using hb)
  have hmin : T.floor*x ≤ 1000000*y := (ratio_ge_iff (by decide : 0 < 1000000) hx).mp
    (by simpa only [Template.threshold,Nat.cast_ofNat] using hz)
  have hz₁ := endCounts m s (dual s w)
  rw [dual_dual,hv,hu] at hz₁
  obtain ⟨hlo,hhi⟩ := counts_window hp hq
  have hm := Mix.segment (by decide : 72540 < 76715) (by decide : 0 < 100000) hp hlo hhi
  have hu' := (hm.along (dual s w)).orientBy s
  rw [← hz₁] at hu'
  simp only [failsEnd,Bool.and_eq_true] at he
  exact (not_lt_of_ge hmin) (tooSmall_mixed hu' hx he.1 he.2)

theorem keepCenter_sound {T : Template} {m : ℕ} {s : Bool} {a b : Word}
    (hi : Indecomp ((stem m++a) ++ dual s (stem m++b)))
    (hb : balance ((stem m++a) ++ dual s (stem m++b)) ≤ h ((f^[m]) T.threshold))
    (hk : keepCenter T a b s = true) :
    (stem m++a) ++ dual s (stem m++b) ∈ T.family m := by
  rw [full_halves] at hi hb ⊢
  have hleft := no_failEnd hi hb
  have hdi := hi.dualWord s
  have hdb : balance (dual s (full m s (a++dual s b))) ≤ h ((f^[m]) T.threshold) := by
    rw [balance_dual hi]; exact hb
  rw [dual_full] at hdi hdb
  have hr := no_failEnd hdi hdb
  rw [dual_dual] at hr
  simp only [keepCenter,hleft,hr,Bool.or_false,decide_eq_true_eq] at hk
  obtain ⟨rfl,hc⟩ := hk
  unfold Template.family Template.dualWord Template.word
  split
  next h =>
    rcases hc with hc|hc
    · simp [hc]
    · rw [hc,← h]; simp
  next =>
    rw [dual_full]
    rcases hc with hc|hc <;> simp [hc]

def centeredOK (T : Template) (l r : List Sheet) :=
  decide (0 < T.k ∧ l.length+r.length = T.k ∧ 565000 ≤ T.floor) &&
  pairsPass (search 348843 1000000 [centerStart] l)
    (search 348843 1000000 [centerStart] r) (keepCenter T)

theorem centered_only {T : Template} {l r : List Sheet}
    (hc : centeredOK T l r = true) {m : ℕ} {w : Word} (hi : Indecomp w)
    (hn : w.length = 56 + 16*m + T.k)
    (hb : balance w ≤ h ((f^[m]) T.threshold)) : w ∈ T.family m ∨ reflect w ∈ T.family m := by
  simp only [centeredOK,Bool.and_eq_true,decide_eq_true_eq] at hc
  have hz : beta ≤ T.threshold := by
    have hf : (565000:ℝ) ≤ T.floor := by exact_mod_cast hc.1.2.2
    unfold beta Template.threshold
    linarith
  have h₀ := le_trans beta_nonneg hz
  have hbudget : h ((f^[m]) T.threshold) ≤ budget m := by
    exact h_strict.antitoneOn (iter_nonneg m beta_nonneg) (iter_nonneg m h₀)
      ((iter_strict m).monotoneOn beta_nonneg h₀ hz)
  have hpass : ∀ z, Indecomp z → z.length = 56 + 16*m + T.k →
      balance z ≤ h ((f^[m]) T.threshold) → Named z → z ∈ T.family m := by
    intro z hzi hzl hzb hzn
    obtain ⟨s,a,b,he,hk⟩ := center_pass hzi hzn hzl hc.1.1 (le_trans hzb hbudget)
      hc.1.2.1 hc.2
    subst z
    exact keepCenter_sound hzi hzb hk
  rcases (Low.from_budget hi (le_trans hb hbudget)).normal with h|h
  · exact Or.inl (hpass w hi hn hb h)
  exact Or.inr (hpass _ hi.reflectWord (by simpa using hn) (by rwa [balance_reflect hi]) h)

end WidthTwo
end

-- Shape.lean
section

namespace WidthTwo
open Ch
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1500000

/-- A strip fragment has the prescribed end sizes and contains no
internal bottleneck. The choice of the input counts does not matter. -/
structure Shape (d e : ℕ) (w : Word) : Prop where
  first : 0 < d
  last : 0 < e
  endSize : ∀ v : V, v.length = d → (run w v).length = e
  inside : ∀ v : V, v.length = d → ∀ a b, w = a++b → a ≠ [] → b ≠ [] → 2 ≤ (run a v).length

variable {d e k : ℕ} {w z : Word} {v : V}

theorem Shape.nonempty (h : Shape d e w) (hv : v.length = d) :
    ∀ a b, w = a++b → 0 < (run a v).length := by
  intro a b he
  by_cases ha : a=[]
  · subst a; simpa [hv] using h.first
  by_cases hb : b=[]
  · subst b; rw [List.append_nil] at he
    rw [← he,h.endSize v hv]
    exact h.last
  have hh := h.inside v hv a b he ha hb
  omega

theorem Shape.link (h : Shape d e w) (g : Shape e k z) (hk : 2 ≤ e) : Shape d k (w++z) := by
  refine ⟨h.first,g.last,?_,?_⟩
  · intro v hv
    rw [run_append]; exact g.endSize _ (h.endSize v hv)
  intro v hv a b he ha hb
  rcases le_total a.length w.length with hle|hle
  · obtain ⟨r,hr,_⟩ := align he.symm hle
    by_cases hh : r=[]
    · subst r; rw [List.append_nil] at hr
      rw [← hr,h.endSize _ hv]; exact hk
    exact h.inside v hv a r hr ha hh
  obtain ⟨r,hr,ht⟩ := align he hle
  rw [hr,run_append]
  by_cases hh : r=[]
  · rw [hh,run_nil,h.endSize _ hv]; exact hk
  exact g.inside _ (h.endSize v hv) r b ht hh hb

theorem Shape.rev (h : Shape d e w) : Shape e d (dual true w) := by
  let u := List.replicate d 1
  have hu : u.length=d := List.length_replicate
  refine ⟨h.last,h.first,?_,?_⟩
  · intro v hv
    rw [dim_rev (v:=u) (h.nonempty hu) ((h.endSize u hu).trans hv.symm),hu]
  intro v hv a b he ha hb
  have hw : w = dual true b ++ dual true a := by
    simpa only [dual_dual,dual_append] using congrArg (dual true) he
  have hn : dual true a ≠ [] := by simpa [← List.length_pos_iff] using ha
  have hm : dual true b ≠ [] := by simpa [← List.length_pos_iff] using hb
  have hs := h.inside u hu _ _ hw hm hn
  have h₁ : ∀ l r, dual true a = l ++ r → 0 < (run l (run (dual true b) u)).length :=
    fun l r eq => by
      simpa only [run_append] using (h.nonempty hu (dual true b++l) r (by rw [hw,eq,List.append_assoc]))
  have h₂ := h.endSize u hu
  rw [hw,run_append] at h₂
  have hd := dim_rev h₁ (h₂.trans hv.symm)
  rw [dual_dual] at hd
  rwa [hd]

theorem Shape.mirror (h : Shape d e w) : Shape d e (reflect w) := by
  refine ⟨h.first,h.last,?_,?_⟩
  · intro v hv
    have he := run_reflect w v.reverse
    rw [List.reverse_reverse] at he
    rw [he,List.length_reverse]; exact h.endSize _ (by simpa using hv)
  intro v hv a b he ha hb
  have hh := h.inside v.reverse (by simpa using hv) _ _ (from_end he)
    (by simpa [← List.length_pos_iff] using ha) (by simpa [← List.length_pos_iff] using hb)
  simpa [run_reflect] using hh

theorem Shape.dualWord (h : Shape d e w) (s : Bool) : Shape e d (dual s w) := by
  cases s
  · simpa using h.rev.mirror
  exact h.rev

def goodShape (w : Word) : Bool :=
  decide ((run w [1,1]).length = 2) &&
  (List.range (w.length+1)).all fun n => decide (2 ≤ (run (w.take n) [1,1]).length)

theorem shape_of_check {w : Word} (h : goodShape w = true) : Shape 2 2 w := by
  simp only [goodShape,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,List.mem_range] at h
  refine ⟨by decide,by decide,?_,?_⟩
  · intro v hv
    exact (run_dim w (u:=[1,1]) hv).trans h.1
  rintro v hv a b rfl _ _
  have hh := h.2 a.length (by rw [List.length_append]; omega)
  rw [run_dim a (u:=[1,1]) hv]
  simpa using hh

theorem P_shape : Shape 1 2 [P] := by
  refine ⟨by decide,by decide,?_,?_⟩
  · intro v hv
    rw [run_cons,run_nil,dims,hv]; rfl
  intro v hv a b he ha hb
  have hlen := congrArg List.length he
  rw [List.length_append] at hlen
  have hx := List.length_pos_iff.mpr ha
  have hy := List.length_pos_iff.mpr hb
  simp at hlen
  omega

theorem C_shape : Shape 2 2 C := shape_of_check (by decide +kernel)
theorem B_shape : Shape 2 2 B := shape_of_check (by decide +kernel)
theorem stem_shape (m : ℕ) : Shape 1 2 (stem m) := by
  induction m with
  | zero => exact P_shape.link C_shape le_rfl
  | succ m ih => exact ih.link B_shape le_rfl

theorem full_indecomp (m : ℕ) (s : Bool) {w : Word} (h : Shape 2 2 w) :
    Indecomp (full m s w) := by
  have hs := ((stem_shape m).link h le_rfl).link ((stem_shape m).dualWord s) le_rfl
  refine ⟨?_,hs.endSize [1] rfl,hs.inside [1] rfl⟩
  simp only [full,List.length_append,length_dual,length_stem]
  omega

end WidthTwo
end

-- Rectangle.lean
section

namespace WidthTwo
open Ch
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1500000

/-- Clearing the denominator converts either desired tail bound to a linear
inequality in each side separately. The same tail is used at all four corners. -/
def Plane (left : Bool) (m n : ℕ) : Prop :=
  if left then 100000*m ≤ 34884*n else 100000*n ≤ 100000*m + 34884*n

instance planeDecidable (left : Bool) (m n : ℕ) : Decidable (Plane left m n) := by
  unfold Plane
  infer_instance

def Can (e : Bool) (i : ℕ) (u v : V) := Plane e (mass u v i) (dot u v)

def quadrant (e : Bool) (v u : Span) (i : ℕ) : Bool :=
  decide (Plane e (mass v.lo u.lo i) (dot v.lo u.lo)) &&
  decide (Plane e (mass v.lo u.hi i) (dot v.lo u.hi)) &&
  decide (Plane e (mass v.hi u.lo i) (dot v.hi u.lo)) &&
  decide (Plane e (mass v.hi u.hi i) (dot v.hi u.hi))

def rectangle (x y : Span) (w : Word) : Bool :=
  (List.range w.length).all fun k =>
    let v := x.along (w.take (k+1))
    let u := y.along (dual true (w.drop (k+1)))
    (List.range v.lo.length).all fun i => quadrant true v u i || quadrant false v u i

def Safe (v u : V) : Prop := ∀ i, 100000 * min (mass v u i) (dot v u - mass v u i) ≤ 34884 * dot v u

def Clean (v u : V) (w : Word) : Prop :=
  ∀ a b : Word, w = a++b → a ≠ [] → Safe (run a v) (run (dual true b) u)

variable {l r t l' r' t' : ℕ} {x y : Span} {v u : V} {w z : Word} {i : ℕ} {e : Bool}

theorem Can.comm (h : Can e i v u) : Can e i u v := by
  unfold Can; rw [mass_comm,dot_comm]; exact h

theorem Can.interp (hm : Mix l r t x v) (hl : Can e i x.lo u)
    (hr : Can e i x.hi u) : Can e i v u := by
  have hd := hm.dot u
  unfold Span.cost at hd
  have hb := hm.mass u i
  cases e <;> simp only [Can,Plane,Bool.false_eq_true,↓reduceIte] at hl hr ⊢
  · apply Nat.le_of_mul_le_mul_left _ hm.pos
    nlinarith only [Nat.mul_le_mul_left l hl, Nat.mul_le_mul_left r hr, hd,hb]
  · apply Nat.le_of_mul_le_mul_left _ hm.pos
    nlinarith only [Nat.mul_le_mul_left l hl, Nat.mul_le_mul_left r hr, hd,hb]

theorem quadrant_sound (hx : Mix l r t x v) (hy : Mix l' r' t' y u)
    (hc : quadrant e x y i = true) : Can e i v u := by
  simp only [quadrant,Bool.and_eq_true,decide_eq_true_eq] at hc
  obtain ⟨⟨⟨haa,hab⟩,hba⟩,hbb⟩ := hc
  exact Can.interp hx
    (Can.interp hy (Can.comm haa) (Can.comm hab)).comm
    (Can.interp hy (Can.comm hba) (Can.comm hbb)).comm

theorem rectangle_sound (hx : Mix l r t x v) (hy : Mix l' r' t' y u)
    (hrc : rectangle x y w = true) : Clean v u w := by
  intro a b he ha i
  by_cases hi : i < (run a v).length
  · obtain ⟨k,hk⟩ : ∃ k, a.length = k+1 := ⟨a.length-1, by
      have := List.length_pos_iff.mpr ha; omega⟩
    have hkw : k < w.length := by rw [he,List.length_append]; omega
    simp only [rectangle,List.all_eq_true,List.mem_range,Bool.or_eq_true] at hrc
    have hc := hrc k hkw
    have ht : w.take (k+1) = a := by rw [← hk,he]; simp
    have hd : w.drop (k+1) = b := by rw [← hk,he]; simp
    rw [ht,hd] at hc
    have h₁ := hx.along a
    have h₂ := hy.along (dual true b)
    have hh : i < (x.along a).lo.length := by rw [h₁.size.1]; exact hi
    rcases hc i hh with h|h
    · have hf := quadrant_sound h₁ h₂ h
      simp only [Can,Plane,↓reduceIte] at hf
      exact le_trans (Nat.mul_le_mul_left _ (min_le_left _ _)) hf
    have hf := quadrant_sound h₁ h₂ h
    simp only [Can,Plane,Bool.false_eq_true,↓reduceIte] at hf
    omega
  rw [← below_nat,below_high _ _ (by omega),Nat.sub_self,min_zero,mul_zero]
  omega

theorem Clean.join (h₁ : Clean v (run (dual true z) u) w)
    (h₂ : Clean (run w v) u z) : Clean v u (w++z) := by
  intro a b he ha
  rcases le_or_gt a.length w.length with hle|hle
  · obtain ⟨r,hr,hb⟩ := align he.symm hle
    rw [hb,dual_append,run_append]
    exact h₁ a r hr ha
  obtain ⟨r,hr,hz⟩ := align he hle.le
  have hn : r ≠ [] := by intro h; simp [hr,h] at hle
  rw [hr,run_append]
  exact h₂ r b hz hn

def zSpan : Span := ⟨[10000,5650],[10000,6473]⟩

theorem rectC : rectangle (Span.same [1,1]) zSpan C = true := by decide +kernel
theorem rectB : rectangle windowSpan zSpan B = true := by decide +kernel

def ZBand (x y : ℕ) := 0 < x ∧ 5650*x ≤ 10000*y ∧ 10000*y ≤ 6473*x

theorem ZBand.backB {x y : ℕ} (hz : ZBand x y) : ZBand (42*x+32*y) (27*x+21*y) := by
  unfold ZBand at hz ⊢; omega

theorem ZBand.mixed {x y : ℕ} (hz : ZBand x y) :
    ∃ l r t, Mix l r t zSpan [x,y] := by
  exact ⟨_,_,_,Mix.segment (by decide : 5650 < 6473)
    (by decide : 0 < 10000) hz.1 hz.2.1 hz.2.2⟩

theorem stem_mixed (m : ℕ) : ∃ l r t, Mix l r t windowSpan (run (stem m) [1]) := by
  obtain ⟨p,r,he,hp,_,hq⟩ := stem_counts m
  rw [he]
  have hw := counts_window hp hq
  exact ⟨_,_,_,Mix.segment (by decide : 72540 < 76715)
    (by decide : 0 < 100000) hp hw.1 hw.2⟩

theorem trail_clean (m : ℕ) {x y : ℕ} (hz : ZBand x y) : Clean [1,1] [x,y] (trail m) := by
  induction m generalizing x y with
  | zero =>
    obtain ⟨_,_,_,h⟩ := hz.mixed
    exact rectangle_sound (Mix.one _) h rectC
  | succ m ih =>
    obtain ⟨_,_,_,h⟩ := hz.mixed
    obtain ⟨_,_,_,h₁⟩ := stem_mixed m
    rw [trail]
    apply Clean.join
    · rw [back_B]; exact ih hz.backB
    exact rectangle_sound h₁ h rectB

end WidthTwo
end

-- Upper.lean
section


namespace WidthTwo
open Ch
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1800000

theorem safe_implies {a b : Word} (hv : Valid (a++b))
    (hc : Safe (run a [1]) (run (dual true b) [1])) (i : ℕ) :
    minority (total (a++b)) (cut a b i) ≤ (34884:ℝ)/100000 := by
  have hh := hc i
  rw [seam_total hv] at hh
  have hp := (minority_bound (A:=34884) (H:=100000) (t:=cut a b i) hv.total_pos (by decide)).mpr hh
  simpa using hp

theorem deterministic {a b : Word} (hw : Valid (a++b)) {i : ℕ}
    (h : (run a [1]).length ≤ i) : minority (total (a++b)) (cut a b i) = 0 := by
  unfold cut minority
  rw [← below_nat,below_high _ _ (by omega),seam_total hw]
  simp

theorem minor_dual {a b : Word} (hw : Valid (a++b)) (s : Bool) (i : ℕ) :
    ∃ j, minority (total (a++b)) (cut a b i) =
      minority (total (a++b)) (cut (dual s b) (dual s a) j) := by
  cases s
  · let n := (run a [1]).length
    refine ⟨n-i,?_⟩
    have hh : run (dual false b) [1] = (run (dual true b) [1]).reverse := by
      rw [← run_reflect_one,reflect_dual]; rfl
    have hd := dual_twice false a
    have he : cut a b i + cut (dual false b) (dual false a) (n-i) = total (a++b) := by
      unfold cut
      rw [hh,hd,show orient false (run a [1]) = (run a [1]).reverse by rfl,
        mass_comm _ _ (n-i),← seam_total hw]
      by_cases hi : i ≤ n
      · have hx := mass_reverse _ _ hw.seam.symm (n-i)
        rw [show (run a [1]).length - (n-i) = i by omega] at hx
        exact (Nat.add_comm _ _).trans hx
      have hn : n-i = 0 := by omega
      rw [hn,show ∀ x y,mass x y 0=0 from fun _ _ => rfl,add_zero,← below_nat,below_high]
      omega
    unfold minority
    have hm : min (cut a b i) (total (a++b)-cut a b i) =
        min (cut (dual false b) (dual false a) (n-i))
          (total (a++b)-cut (dual false b) (dual false a) (n-i)) := by omega
    rw [hm]
  refine ⟨i,?_⟩
  unfold cut
  rw [dual_dual,mass_comm]

theorem stem_upper {m x y : ℕ} {b : Word} {z : ℝ}
    (hw : Valid (stem m++b)) (hu : run (dual true b) [1] = [x,y]) (hz : ZBand x y)
    (hs : h ((f^[m]) ((y:ℝ)/x)) ≤ z) (hlo : (34884:ℝ)/100000 ≤ z)
    (a c : Word) (he : stem m = a++c) (i : ℕ) :
    minority (total (stem m++b)) (cut a (c++b) i) ≤ z := by
  have h₀ : 0 ≤ z := by linarith
  have ht : stem m++b = a++(c++b) := by rw [he,List.append_assoc]
  have hv : Valid (a++(c++b)) := ht ▸ hw
  cases a with
  | nil =>
    cases i with
    | zero => simpa [cut,mass,minority] using h₀
    | succ i =>
      rw [ht,deterministic hv (by simp)]
      exact h₀
  | cons d a =>
    change P::trail m = d::(a++c) at he
    obtain ⟨hd,hc⟩ := List.cons.inj he
    subst d
    by_cases ha : a = []
    · subst a
      rw [List.nil_append] at hc
      rcases lt_trichotomy i 1 with hi|hi|hi
      · have h : i=0 := by omega
        simpa [h,cut,mass,minority] using h₀
      · have hy : 0 < y := by unfold ZBand at hz; omega
        rw [hi,← hc,stem_endpoint hw hu hz.1 hy]
        exact hs
      rw [ht,deterministic hv (show 2 ≤ i from hi)]
      exact h₀
    have hclean := trail_clean m hz a c hc ha
    have hs' : Safe (run (P::a) [1]) (run (dual true (c++b)) [1]) := by
      rw [dual_append,run_append,hu]
      exact hclean
    rw [ht]
    exact le_trans (safe_implies hv hs' i) hlo

theorem stem_lowbound {m x y : ℕ} (hz : ZBand x y) :
    (34884:ℝ)/100000 ≤ h ((f^[m]) ((y:ℝ)/x)) := by
  have hh : (y:ℝ)/x ≤ 6473/10000 := by
    simpa using (ratio_bounded (by decide : 0 < 10000) hz.1 (a:=6473)).mpr hz.2.2
  have h₀ : 0 ≤ (y:ℝ)/x := by positivity
  have ht : (f^[m]) ((y:ℝ)/x) ≤ 6473/10000 := by
    induction m with
    | zero => exact hh
    | succ m ih =>
      rw [Function.iterate_succ_apply']
      exact le_trans (f_strict.monotoneOn (iter_nonneg m h₀) (by norm_num) ih)
        (by norm_num [f])
  exact le_trans (by norm_num [h] : (34884:ℝ)/100000 ≤ h (6473/10000))
    (h_strict.antitoneOn (iter_nonneg m h₀) (by norm_num) ht)

def AtEnd (m : ℕ) (s : Bool) (w : Word) (z : ℝ) : Prop :=
  ∃ x y : ℕ, run (dual true (w++dual s (stem m))) [1] = [x,y] ∧
    ZBand x y ∧ (y:ℝ)/x = z

theorem AtEnd.lower {m : ℕ} {s : Bool} {w : Word} {z : ℝ}
    (ha : AtEnd m s w z) (hi : Indecomp (full m s w)) :
    h ((f^[m]) z) ≤ balance (full m s w) := by
  obtain ⟨x,y,hu,hz,rfl⟩ := ha
  unfold full at hi ⊢
  rw [List.append_assoc] at hi ⊢
  exact stem_lower hi.valid hu hz.1 (by unfold ZBand at hz; omega)

theorem AtEnd.upper {m : ℕ} {s : Bool} {w : Word} {z d : ℝ}
    (ha : AtEnd m s w z) (hi : Indecomp (full m s w))
    (hs : h ((f^[m]) z) ≤ d) {a b : Word} (he : full m s w = a++b)
    (hlen : a.length ≤ (stem m).length) (i : ℕ) :
    minority (total (full m s w)) (cut a b i) ≤ d := by
  obtain ⟨x,y,hu,hz,rfl⟩ := ha
  unfold full at hi he ⊢
  rw [List.append_assoc] at hi he ⊢
  obtain ⟨c,hc,rfl⟩ := align he.symm hlen
  exact stem_upper hi.valid hu hz hs (le_trans (stem_lowbound hz) hs) a c hc i

theorem full_balance {m : ℕ} {s : Bool} {w : Word} {p r : ℝ}
    (hi : Indecomp (full m s w)) (ha : AtEnd m s w p) (hb : AtEnd m s (dual s w) r)
    (hcenter : rectangle windowSpan (windowSpan.orientBy s) w = true) :
    balance (full m s w) = max (h ((f^[m]) p)) (h ((f^[m]) r)) := by
  have hd := hi.dualWord s
  rw [dual_full] at hd
  have hb' := hb.lower hd
  rw [← dual_full,balance_dual hi] at hb'
  apply le_antisymm _ (max_le (ha.lower hi) hb')
  apply balance_le
  intro a b he i
  by_cases h₁ : a.length ≤ (stem m).length
  · exact ha.upper hi (le_max_left _ _) he h₁ i
  by_cases h₂ : b.length ≤ (stem m).length
  · have hev : Valid (a++b) := he ▸ hi.valid
    obtain ⟨j,hj⟩ := minor_dual hev s i
    have hr : full m s (dual s w) = dual s b ++ dual s a := by rw [← dual_full,he,dual_append]
    rw [he,hj,← he,← total_dual_true hi.valid]
    have same : total (dual true (full m s w)) = total (full m s (dual s w)) := by
      rw [← dual_full]
      cases s
      · simpa using (total_reflect hi.dualTrue).symm
      rfl
    rw [same]
    exact hb.upper hd (le_max_right _ _) hr (by simpa using h₂) j
  have hw : full m s w = stem m ++ (w ++ dual s (stem m)) := List.append_assoc _ _ _
  obtain ⟨i₁,hi₁,hi₂⟩ := align (hw.symm.trans he) (by omega)
  have hlen : i₁.length ≤ w.length := by
    have hr := congrArg List.length hi₂
    simp only [List.length_append,length_dual] at hr
    omega
  obtain ⟨i₂,hw',hb₂⟩ := align hi₂.symm hlen
  have hne : i₁ ≠ [] := by intro heq; simp [hi₁,heq] at h₁
  obtain ⟨_,_,_,hm⟩ := stem_mixed m
  have hc := rectangle_sound hm (hm.orientBy s) hcenter i₁ i₂ hw' hne
  have hh : Safe (run a [1]) (run (dual true b) [1]) := by
    rw [hi₁,hb₂,run_append,dual_append,run_append,dual_twice]
    exact hc
  obtain ⟨x,y,_,hz,hp⟩ := ha
  have hlow : (34884:ℝ)/100000 ≤ h ((f^[m]) p) := by rw [← hp]; exact stem_lowbound hz
  rw [he]
  exact le_trans (safe_implies (he ▸ hi.valid) hh i) (le_trans hlow (le_max_left _ _))

end WidthTwo
end

-- Template.lean
section

namespace WidthTwo
open Ch
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 3000000

def lin (a b p r : ℕ) := a*p+b*r
def Block.top (M : Block) := lin M.a M.b
def Block.bottom (M : Block) := lin M.c M.d

noncomputable def Block.score (M : Block) (q : ℝ) :=
  ((M.c:ℝ)+M.d*q)/((M.a:ℝ)+M.b*q)

noncomputable def Template.value (T : Template) (m : ℕ) :=
  h ((f^[m]) (T.mat.score (q m)))

theorem linear_window {a b c d p r lo hi : ℕ}
    (hr₁ : lo*p ≤ 100000*r) (hr₂ : 100000*r ≤ hi*p)
    (hlo : a*100000+b*lo ≤ c*100000+d*lo)
    (hhi : a*100000+b*hi ≤ c*100000+d*hi) :
    a*p+b*r ≤ c*p+d*r := by
  rcases le_total b d with hs|hs
  · have h₁ := Nat.mul_le_mul_left p hlo
    have h₂ := Nat.mul_le_mul hs hr₁
    have h₃ : b*(100000*r) + d*(lo*p) ≤ d*(100000*r) + b*(lo*p) := by
      nlinarith only [Nat.mul_le_mul_left (d-b) hr₁, Nat.sub_add_cancel hs,
        congrArg (· * (100000*r)) (Nat.sub_add_cancel hs),
        congrArg (· * (lo*p)) (Nat.sub_add_cancel hs)]
    nlinarith only [h₁,h₃]
  have h₁ := Nat.mul_le_mul_left p hhi
  have h₃ : d*(hi*p) + b*(100000*r) ≤ b*(hi*p) + d*(100000*r) := by
    nlinarith only [Nat.mul_le_mul_left (b-d) hr₂, Nat.sub_add_cancel hs,
      congrArg (· * (100000*r)) (Nat.sub_add_cancel hs),
      congrArg (· * (hi*p)) (Nat.sub_add_cancel hs)]
  nlinarith only [h₁,h₃]

def Block.endTest (M : Block) (d e a i : ℕ) : Bool :=
  decide (d * M.top 100000 i ≤ 1000000 * M.bottom 100000 i ∧
    e * M.bottom 100000 i ≤ a * M.top 100000 i)

def Block.check (M : Block) (d e a : ℕ) : Bool :=
  decide (0 < M.a) && M.endTest d e a 72540 && M.endTest d e a 76715

theorem Block.endTest_ok {M : Block} {d e a p r : ℕ} (ht : M.check d e a = true)
    (hp : 0 < p) (hr₁ : 72540*p ≤ 100000*r) (hr₂ : 100000*r ≤ 76715*p) :
    0 < M.top p r ∧ d*M.top p r ≤ 1000000*M.bottom p r ∧ e*M.bottom p r ≤ a*M.top p r := by
  simp only [Block.check,Block.endTest, Bool.and_eq_true,decide_eq_true_eq,Block.top,Block.bottom,
    lin,Nat.mul_add,← Nat.mul_assoc] at ht ⊢
  obtain ⟨⟨ha,hl₁,hl₂⟩,hh₁,hh₂⟩ := ht
  exact ⟨by positivity,linear_window hr₁ hr₂ hl₁ hh₁,linear_window hr₁ hr₂ hl₂ hh₂⟩

theorem Block.ratio (M : Block) {p r : ℕ} (hp : 0 < p) (hx : 0 < M.top p r) :
    (M.bottom p r : ℝ)/M.top p r = M.score ((r:ℝ)/p) := by
  have hp' : 0 < (p:ℝ) := by exact_mod_cast hp
  have hx' : 0 < (M.a:ℝ)*p+M.b*r := by exact_mod_cast hx
  unfold Block.score Block.top Block.bottom lin
  push_cast
  rw [show (M.c : ℝ) + M.d * ((r:ℝ)/p) = (M.c*p + M.d*r)/p by field_simp,
    show (M.a:ℝ) + M.b * ((r:ℝ)/p) = (M.a*p + M.b*r)/p by field_simp]
  field_simp

theorem Block.ordered {M : Block} (ha : 0 < M.a) (hb : M.c ≤ M.b) {z : ℝ} (hz : 0 ≤ z) :
    M.score z ≤ M.transpose.score z := by
  have ha' : 0 < (M.a:ℝ) := by exact_mod_cast ha
  have hh : (M.c:ℝ) ≤ M.b := by exact_mod_cast hb
  simp only [Block.score,Block.transpose]
  exact div_le_div₀ (by positivity) (by linarith) (by positivity)
    (by nlinarith [mul_le_mul_of_nonneg_right hh hz])

theorem end_from_block {s : Bool} {w : Word} {M : Block} {d e a : ℕ}
    (ha : aligned w s M = true) (ht : M.check d e a = true) (hd : 565000 ≤ d)
    (he : 0 < e) (hu : (a:ℝ)/e ≤ 6473/10000) (m : ℕ) :
    AtEnd m s (dual s w) (M.score (q m)) ∧
      (d:ℝ)/1000000 ≤ M.score (q m) ∧ M.score (q m) ≤ (a:ℝ)/e := by
  obtain ⟨p,r,hv,hp,_,hq⟩ := stem_counts m
  obtain ⟨hl,hh⟩ := counts_window hp hq
  obtain ⟨hx,h₁,h₂⟩ := Block.endTest_ok ht hp hl hh
  have heq : (M.bottom p r : ℝ) / M.top p r = M.score (q m) := by rw [M.ratio hp hx,hq]
  have hlow : (d:ℝ)/1000000 ≤ M.score (q m) := by
    rw [← heq]
    simpa using (ratio_ge_iff (by decide : 0 < 1000000) hx).mpr h₁
  have htop : M.score (q m) ≤ (a:ℝ)/e := by
    rw [← heq]
    exact (ratio_bounded he hx).mpr h₂
  refine ⟨⟨M.top p r,M.bottom p r,?_,⟨hx,?_,?_⟩,heq⟩,hlow,htop⟩
  · rw [endCounts,hv,aligned_formula ha]; rfl
  · have hb := le_trans (Nat.mul_le_mul_right (M.top p r) hd) h₁
    omega
  · apply (ratio_bounded (by decide : 0 < 10000) hx (a:=6473)).mp
    rw [heq]
    simpa using le_trans htop hu

def Template.good (T : Template) :=
  decide (T.w.length = T.k ∧ 565000 ≤ T.floor ∧ T.mat.c ≤ T.mat.b) &&
  goodShape T.w && aligned T.w T.swap T.mat &&
  aligned (dual T.swap T.w) T.swap T.mat.transpose &&
  T.mat.check T.floor 60080 38865 && T.mat.transpose.check T.floor 10000 6473 &&
  rectangle windowSpan (windowSpan.orientBy T.swap) T.w

theorem Template.properties {T : Template} (hgood : T.good = true) (m : ℕ) :
    (T.word m).length = 56 + 16*m + T.k ∧ Indecomp (T.word m) ∧
    balance (T.word m) = T.value m ∧
    T.threshold ≤ T.mat.score (q m) ∧ T.mat.score (q m) ≤ f beta ∧
    beta ≤ T.mat.score (q m) ∧ T.value m ≤ h ((f^[m]) T.threshold) := by
  simp only [Template.good,Bool.and_eq_true,decide_eq_true_eq] at hgood
  obtain ⟨⟨⟨⟨⟨⟨⟨hlen,hd,hord⟩,hshape⟩,hal⟩,har⟩,hcheck⟩,hcheck'⟩,hrect⟩ := hgood
  have hi := full_indecomp m T.swap (shape_of_check hshape)
  have hap : 0 < T.mat.a := by
    simp only [Block.check,Bool.and_eq_true,decide_eq_true_eq] at hcheck
    exact hcheck.1.1
  obtain ⟨h₁,hlo,hhi⟩ := end_from_block hal hcheck hd (by decide) (by norm_num) m
  obtain ⟨h₂,hlo',_⟩ := end_from_block har hcheck' hd (by decide) (by norm_num) m
  rw [dual_dual] at h₂
  have hb : beta ≤ T.threshold := by
    have hh : (565000:ℝ) ≤ T.floor := by exact_mod_cast hd
    unfold beta Template.threshold
    linarith
  have hlow : T.threshold ≤ T.mat.score (q m) := by simpa [Template.threshold] using hlo
  have h₀ := le_trans beta_nonneg hb
  have hh := le_trans h₀ hlow
  have hq : 0 ≤ q m := by linarith [(q_all m).1]
  have ho := Block.ordered hap hord hq
  have hstep : h ((f^[m]) (T.mat.transpose.score (q m))) ≤ h ((f^[m]) (T.mat.score (q m))) :=
    h_strict.antitoneOn (iter_nonneg m hh) (iter_nonneg m (le_trans hh ho))
      ((iter_strict m).monotoneOn hh (le_trans hh ho) ho)
  refine ⟨?_,hi,?_,hlow,?_,le_trans hb hlow,?_⟩
  · simp only [Template.word,full,List.length_append,length_dual,length_stem,hlen]; omega
  · exact (full_balance hi h₂ h₁ hrect).trans (max_eq_right hstep)
  · exact hhi.trans (by norm_num [f,beta])
  exact h_strict.antitoneOn (iter_nonneg m h₀) (iter_nonneg m hh)
    ((iter_strict m).monotoneOn h₀ hh hlow)

theorem Template.sandwich {T : Template} (hgood : T.good = true) (m : ℕ) :
    D < T.value m ∧ T.value m ≤ budget m := by
  obtain ⟨_,_,_,_,hh,hlo,_⟩ := T.properties hgood m
  have hz := le_trans beta_nonneg hlo
  have hf := (iter_beta 1).2
  change f beta < xStar at hf
  constructor
  · rw [← h_fixed,← iter_fixed m]
    exact stem_monotone m hz xStar_pos.le (lt_of_le_of_lt hh hf)
  exact h_strict.antitoneOn (iter_nonneg m beta_nonneg) (iter_nonneg m hz)
    ((iter_strict m).monotoneOn beta_nonneg hz hlo)

theorem Template.classified {T : Template} {l r : List Sheet} (hgood : T.good = true)
    (hcert : centeredOK T l r = true) (m : ℕ) :
    Classified (56 + 16*m + T.k) (T.value m) (T.family m) := by
  obtain ⟨hlen,hi,hb,_,_,_,ht⟩ := T.properties hgood m
  have hd : balance (T.dualWord m) = T.value m := (balance_dual hi _).trans hb
  refine ⟨?_,?_,?_⟩
  · unfold Template.family; split <;> simp
  · intro w hw
    have hs : w=T.word m ∨ w=T.dualWord m := by
      unfold Template.family at hw
      split at hw <;> simp_all
    rcases hs with rfl|rfl
    · exact ⟨hlen,hi,hb⟩
    exact ⟨by simpa [Template.dualWord] using hlen, hi.dualWord T.swap,hd⟩
  intro w hw hwi hwb
  exact centered_only hcert hwi hw (le_trans hwb ht)

end WidthTwo
end

-- TemplateData.lean
section

namespace WidthTwo
open Ch
set_option maxHeartbeats 200000000
set_option maxRecDepth 100000
def coreD0 : Sheet := [[[],[],[],[(3,0)],[],[],[],[]]]
def coreD1 : Sheet := [[[],[(0,9446985755),(5,15352298148)],[],[(0,8211922877),(5,26587361026)],[],[(0,9446985755),(5,15352298148)],[],[(0,8211922877),(5,26587361026)]],[[],[],[],[],[(2,0)],[],[],[]]]
def coreD2 : Sheet := [[[],[(0,7762005994803),(4,45506375211505),(9,5152341276423237877674)],[],[(0,399),(9,85503880202)],[],[(0,7762005994803),(4,45506375211505),(9,5152341276423237877674)],[],[(0,399),(9,85503880202)]],[[],[(0,11917111511),(7,72480740202)],[],[(3,0)],[],[(0,11917111511),(7,72480740202)],[],[(3,0)]],[[],[(0,7762005994803),(4,45506375211505),(9,5152341276423237877674)],[],[(0,399),(9,85503880202)],[],[(0,7762005994803),(4,45506375211505),(9,5152341276423237877674)],[],[(0,399),(9,85503880202)]],[[],[(0,11917111511),(7,72480740202)],[],[(3,0)],[],[(0,11917111511),(7,72480740202)],[],[]],[[],[],[],[],[],[],[],[]],[[],[],[],[(3,0)],[],[],[],[]]]
def coreD3 : Sheet := [[[],[],[],[],[],[],[],[]],[[],[],[],[],[],[],[],[]],[[(1,69496),(10,579407229794)],[],[(1,69496),(10,579407229794)],[],[(2,0)],[],[(2,0)],[]],[[(1,69496),(10,579407229794)],[],[(1,69496),(10,579407229794)],[],[(2,0)],[],[],[]],[[],[],[],[],[],[],[],[]],[[],[],[],[],[(2,0)],[],[],[]]]
def coreD4 : Sheet := [[[(1,3912540136156547562),(4,5781915653190599999),(7,1065383605399602436)],[(3,1869104742857868),(4,578313531328905),(12,3827528332858204233249)],[(1,53739064149105715798),(4,167597946636394599999),(7,117486960929772434200)],[(3,1869104742857868),(4,578313531328905),(12,3827528332858204233249)],[(1,26984791006769858368),(4,30206212292698633368),(8,17667659861315918066)],[(3,9999),(12,28641776782)],[(1,6764841780),(4,9704071780)],[(3,9999),(12,28641776782)]],[[(1,53739064149105715798),(4,167597946636394599999),(7,117486960929772434200)],[(3,1869104742857868),(4,578313531328905),(12,3827528332858204233249)],[(1,53739064149105715798),(4,167597946636394599999),(7,117486960929772434200)],[(3,1869104742857868),(4,578313531328905),(12,3827528332858204233249)],[(1,6764841780),(4,9704071780)],[(3,9999),(12,28641776782)],[(1,6764841780),(4,9704071780)],[(3,9999),(12,28641776782)]],[[(1,77004606169309575106),(4,86668870027095900106),(8,48447797190947754200)],[(3,9999),(12,28641776782)],[(1,122967677470),(4,171611309863)],[(3,9999),(12,28641776782)],[(1,17452764446),(8,96945087267)],[(3,9999),(12,28641776782)],[(1,52771365958),(4,139045553565)],[(3,9999),(12,28641776782)]],[[(1,122967677470),(4,171611309863)],[(3,9999),(12,28641776782)],[(1,122967677470),(4,171611309863)],[(3,9999),(12,28641776782)],[(1,52771365958),(4,139045553565)],[(3,9999),(12,28641776782)],[(1,52771365958),(4,139045553565)],[(3,9999),(12,28641776782)]],[[],[],[],[],[],[],[],[]],[[],[],[],[(3,0)],[],[],[],[(3,0)]],[[],[],[],[],[],[],[],[]],[[],[],[],[(3,0)],[],[],[],[]],[[],[],[],[],[],[],[],[]],[[],[],[],[(3,0)],[],[],[],[(3,0)]],[[],[],[],[],[],[],[],[]],[[],[],[],[(3,0)],[],[],[],[]],[[],[],[],[],[],[],[],[]],[[],[],[],[(3,0)],[],[],[],[]]]
def coreD5 : Sheet := [[[(5,2455571199),(6,3726945580)],[],[(5,2455571199),(6,3726945580)],[],[(5,2455571199),(6,3726945580)],[],[(5,2455571199),(6,3726945580)],[]],[[(5,2455571199),(6,3726945580)],[],[(5,2455571199),(6,3726945580)],[],[(5,2455571199),(6,3726945580)],[],[(5,2455571199),(6,3726945580)],[]],[[(5,2455571199),(6,3726945580)],[],[(5,2455571199),(6,3726945580)],[],[(5,2455571199),(6,3726945580)],[],[(5,2455571199),(6,3726945580)],[]],[[(5,2455571199),(6,3726945580)],[],[(5,2455571199),(6,3726945580)],[],[(5,2455571199),(6,3726945580)],[],[(5,2455571199),(6,3726945580)],[]],[[],[(0,154676812407756799999),(5,205788492670276102396),(9,40715301140982097602)],[],[(0,41617013951),(9,305722269952)],[],[(0,61403670668),(5,88218559585)],[],[(0,160064400900),(5,451568993293)]],[[],[(0,61403670668),(5,88218559585)],[],[(0,160064400900),(5,451568993293)],[],[(0,61403670668),(5,88218559585)],[],[(0,160064400900),(5,451568993293)]],[[(5,36498),(14,163877153293)],[],[(5,36498),(14,163877153293)],[],[(5,36498),(14,163877153293)],[],[(5,36498),(14,163877153293)],[]],[[(5,36498),(14,163877153293)],[],[(5,36498),(14,163877153293)],[],[(5,36498),(14,163877153293)],[],[(5,36498),(14,163877153293)],[]],[[(1,4748933385),(6,26642616858)],[],[(1,4748933385),(6,26642616858)],[],[(2,0)],[],[(2,0)],[]],[[(1,4748933385),(6,26642616858)],[],[(1,4748933385),(6,26642616858)],[],[(2,0)],[],[],[]],[[],[(0,161740886250),(5,252326520608)],[],[(0,27518855028),(5,87847967028)],[],[(0,161740886250),(5,252326520608)],[],[(0,27518855028),(5,87847967028)]],[[],[],[],[],[(2,0)],[],[],[]],[[],[(0,361855913425471417602),(5,529327281234882999999),(6,100547513001411582396)],[],[(0,59075236516636479999),(5,56442974586879960798),(9,53728711345452959200)],[],[(0,15669848134885784432),(5,47410625257863519999),(6,32800147388973795566)],[],[(0,14854869886),(5,21042814017)]],[[],[(0,149609496925102199999),(5,142015482696986017396),(9,138901727301860032602)],[],[(0,46678028195),(9,315169255708)],[],[(0,101758515077),(5,140074472256)],[],[(0,3447871180),(5,9080782380)]],[[],[(0,15669848134885784432),(5,47410625257863519999),(6,32800147388973795566)],[],[(0,14854869886),(5,21042814017)],[],[(0,15669848134885784432),(5,47410625257863519999),(6,32800147388973795566)],[],[(0,14854869886),(5,21042814017)]],[[],[(0,101758515077),(5,140074472256)],[],[(0,3447871180),(5,9080782380)],[],[(0,101758515077),(5,140074472256)],[],[(0,3447871180),(5,9080782380)]],[[],[(0,310747427651270399999),(5,289479242772688727190),(9,305283148233085872808)],[],[(0,27663293951),(9,279675989952)],[],[(0,184211012006),(5,244655678757)],[],[(0,153087540900),(5,418545853293)]],[[],[(0,184211012006),(5,244655678757)],[],[(0,153087540900),(5,418545853293)],[],[(0,184211012006),(5,244655678757)],[],[(0,153087540900),(5,418545853293)]],[[],[],[],[],[],[],[],[]],[[],[],[],[],[],[],[],[]],[[],[],[],[],[(2,0)],[],[(2,0)],[]],[[],[],[],[],[(2,0)],[],[],[]],[[],[(0,161740886250),(5,232326520608)],[],[(0,26123483028),(5,81243339028)],[],[(0,161740886250),(5,232326520608)],[],[(0,26123483028),(5,81243339028)]],[[],[],[],[],[(2,0)],[],[],[]],[[],[],[],[],[],[],[],[]],[[],[],[],[],[],[],[],[]],[[],[],[],[],[(2,0)],[],[(2,0)],[]],[[],[],[],[],[(2,0)],[],[],[]],[[],[],[],[],[],[],[],[]],[[],[],[],[],[(2,0)],[],[],[]]]
def coreD6 : Sheet := [[[],[],[],[(0,184327567151),(7,717849233902)],[],[],[],[(0,184327567151),(7,717849233902)]],[[],[(0,78277306170451791227),(7,320385186653406891227),(11,142060891784129252808)],[],[(3,0)],[],[(0,25281902540),(7,122273887326)],[],[(3,0)]],[[],[],[],[(0,184327567151),(7,717849233902)],[],[],[],[(0,184327567151),(7,717849233902)]],[[],[(0,25281902540),(7,122273887326)],[],[(3,0)],[],[(0,25281902540),(7,122273887326)],[],[(3,0)]],[[],[],[],[(0,184327567151),(7,717849233902)],[],[],[],[(0,184327567151),(7,717849233902)]],[[],[(0,25281902540),(7,122273887326)],[],[(3,0)],[],[(0,25281902540),(7,122273887326)],[],[(3,0)]],[[],[],[],[(0,184327567151),(7,717849233902)],[],[],[],[(0,184327567151),(7,717849233902)]],[[],[(0,25281902540),(7,122273887326)],[],[(3,0)],[],[(0,25281902540),(7,122273887326)],[],[]],[[],[],[],[(0,80928720697),(7,352760037876)],[],[],[],[(0,80928720697),(7,352760037876)]],[[],[(0,103939386948),(7,599040278485)],[],[(3,0)],[],[(0,103939386948),(7,599040278485)],[],[(3,0)]],[[],[],[],[(0,80928720697),(7,352760037876)],[],[],[],[(0,80928720697),(7,352760037876)]],[[],[(0,103939386948),(7,599040278485)],[],[(3,0)],[],[(0,103939386948),(7,599040278485)],[],[]],[[],[],[],[],[],[],[],[]],[[],[],[],[(3,0)],[],[],[],[]],[[],[(4,47884392810859531030),(7,76460949949528319999),(8,11500683766140248968)],[],[(4,44646177470),(7,63043009863)],[],[(4,47884392810859531030),(7,76460949949528319999),(8,11500683766140248968)],[],[(4,44646177470),(7,63043009863)]],[[],[(4,44646177470),(7,63043009863)],[],[(4,44646177470),(7,63043009863)],[],[(4,44646177470),(7,63043009863)],[],[(4,44646177470),(7,63043009863)]],[[],[(4,47884392810859531030),(7,76460949949528319999),(8,11500683766140248968)],[],[(4,44646177470),(7,63043009863)],[],[(4,47884392810859531030),(7,76460949949528319999),(8,11500683766140248968)],[],[(4,44646177470),(7,63043009863)]],[[],[(4,44646177470),(7,63043009863)],[],[(4,44646177470),(7,63043009863)],[],[(4,44646177470),(7,63043009863)],[],[(4,44646177470),(7,63043009863)]],[[],[(0,3644863935748275132),(4,32486521547229812866),(7,57933408518143871999)],[],[(0,101962434602),(7,374070891781)],[],[(0,3644863935748275132),(4,32486521547229812866),(7,57933408518143871999)],[],[(0,101962434602),(7,374070891781)]],[[],[(0,17469612229949827571),(7,69218245470177155571),(11,26617775205283188090)],[],[(3,0)],[],[(0,13367765660),(7,61919186053)],[],[(3,0)]],[[],[(0,3644863935748275132),(4,32486521547229812866),(7,57933408518143871999)],[],[(0,101962434602),(7,374070891781)],[],[(0,3644863935748275132),(4,32486521547229812866),(7,57933408518143871999)],[],[(0,101962434602),(7,374070891781)]],[[],[(0,13367765660),(7,61919186053)],[],[(3,0)],[],[(0,13367765660),(7,61919186053)],[],[(3,0)]],[[],[(4,47884392810859531030),(7,76460949949528319999),(8,11500683766140248968)],[],[(4,44646177470),(7,63043009863)],[],[(4,47884392810859531030),(7,76460949949528319999),(8,11500683766140248968)],[],[(4,44646177470),(7,63043009863)]],[[],[(4,44646177470),(7,63043009863)],[],[(4,44646177470),(7,63043009863)],[],[(4,44646177470),(7,63043009863)],[],[(4,44646177470),(7,63043009863)]],[[],[(4,47884392810859531030),(7,76460949949528319999),(8,11500683766140248968)],[],[(4,44646177470),(7,63043009863)],[],[(4,47884392810859531030),(7,76460949949528319999),(8,11500683766140248968)],[],[(4,44646177470),(7,63043009863)]],[[],[(4,44646177470),(7,63043009863)],[],[(4,44646177470),(7,63043009863)],[],[(4,44646177470),(7,63043009863)],[],[(4,44646177470),(7,63043009863)]],[[],[(0,3644863935748275132),(4,32486521547229812866),(7,57933408518143871999)],[],[(0,101962434602),(7,374070891781)],[],[(0,3644863935748275132),(4,32486521547229812866),(7,57933408518143871999)],[],[(0,101962434602),(7,374070891781)]],[[],[(0,13367765660),(7,61919186053)],[],[(3,0)],[],[(0,13367765660),(7,61919186053)],[],[(3,0)]],[[],[(0,3644863935748275132),(4,32486521547229812866),(7,57933408518143871999)],[],[(0,101962434602),(7,374070891781)],[],[(0,3644863935748275132),(4,32486521547229812866),(7,57933408518143871999)],[],[(0,101962434602),(7,374070891781)]],[[],[(0,13367765660),(7,61919186053)],[],[(3,0)],[],[(0,13367765660),(7,61919186053)],[],[]],[[],[(0,49576961315679533142),(4,659150543669759626856),(11,2609699798969097439999)],[],[(0,8651939806275307075),(7,5852726212890624575),(11,62066485119188130102)],[],[(0,49576961315679533142),(4,659150543669759626856),(11,2609699798969097439999)],[],[(0,184327567151),(7,657849233902)]],[[],[(0,27663293951),(11,279675989952)],[],[(3,0)],[],[(0,26677274540),(7,112878515326)],[],[(3,0)]],[[],[(0,49576961315679533142),(4,659150543669759626856),(11,2609699798969097439999)],[],[(0,184327567151),(7,657849233902)],[],[(0,49576961315679533142),(4,659150543669759626856),(11,2609699798969097439999)],[],[(0,184327567151),(7,657849233902)]],[[],[(0,26677274540),(7,112878515326)],[],[(3,0)],[],[(0,26677274540),(7,112878515326)],[],[(3,0)]],[[],[(0,49576961315679533142),(4,659150543669759626856),(11,2609699798969097439999)],[],[(0,184327567151),(7,657849233902)],[],[(0,49576961315679533142),(4,659150543669759626856),(11,2609699798969097439999)],[],[(0,184327567151),(7,657849233902)]],[[],[(0,26677274540),(7,112878515326)],[],[(3,0)],[],[(0,26677274540),(7,112878515326)],[],[(3,0)]],[[],[(0,49576961315679533142),(4,659150543669759626856),(11,2609699798969097439999)],[],[(0,184327567151),(7,657849233902)],[],[(0,49576961315679533142),(4,659150543669759626856),(11,2609699798969097439999)],[],[(0,184327567151),(7,657849233902)]],[[],[(0,26677274540),(7,112878515326)],[],[(3,0)],[],[(0,26677274540),(7,112878515326)],[],[]],[[],[(4,200760761598),(7,302885891170)],[],[(4,200760761598),(7,302885891170)],[],[(4,200760761598),(7,302885891170)],[],[(4,200760761598),(7,302885891170)]],[[],[(4,200760761598),(7,302885891170)],[],[(4,200760761598),(7,302885891170)],[],[(4,200760761598),(7,302885891170)],[],[(4,200760761598),(7,302885891170)]],[[],[(4,200760761598),(7,302885891170)],[],[(4,200760761598),(7,302885891170)],[],[(4,200760761598),(7,302885891170)],[],[(4,200760761598),(7,302885891170)]],[[],[(4,200760761598),(7,302885891170)],[],[(4,200760761598),(7,302885891170)],[],[(4,200760761598),(7,302885891170)],[],[(4,200760761598),(7,302885891170)]],[[],[(4,36290948689),(7,53478525082)],[],[(4,36290948689),(7,53478525082)],[],[(4,36290948689),(7,53478525082)],[],[(4,36290948689),(7,53478525082)]],[[],[(0,6541619461),(7,35697806022)],[],[(3,0)],[],[(0,6541619461),(7,35697806022)],[],[(3,0)]],[[],[(4,36290948689),(7,53478525082)],[],[(4,36290948689),(7,53478525082)],[],[(4,36290948689),(7,53478525082)],[],[(4,36290948689),(7,53478525082)]],[[],[(0,6541619461),(7,35697806022)],[],[(3,0)],[],[(0,6541619461),(7,35697806022)],[],[]],[[(1,116501051086104799999),(4,161749432794291403530),(8,18861014643049296468)],[],[(1,12832209357),(4,18634615076)],[],[(1,14835907227),(8,99207258048)],[],[(1,258921556723),(4,731436244330)],[]],[[(1,12832209357),(4,18634615076)],[],[(1,12832209357),(4,18634615076)],[],[(1,258921556723),(4,731436244330)],[],[(1,258921556723),(4,731436244330)],[]],[[(1,129823774738),(4,204645064310)],[],[(1,129823774738),(4,204645064310)],[],[(1,111714145483),(4,356065113090)],[],[(1,111714145483),(4,356065113090)],[]],[[],[],[],[(3,0)],[],[],[],[]],[[],[(0,118259043806351451872),(4,1053499504368417648126),(11,6195001794885328399999)],[],[(0,80928720697),(7,322760037876)],[],[(0,118259043806351451872),(4,1053499504368417648126),(11,6195001794885328399999)],[],[(0,80928720697),(7,322760037876)]],[[],[(0,110916246948),(7,552063418485)],[],[(3,0)],[],[(0,110916246948),(7,552063418485)],[],[(3,0)]],[[],[(0,118259043806351451872),(4,1053499504368417648126),(11,6195001794885328399999)],[],[(0,80928720697),(7,322760037876)],[],[(0,118259043806351451872),(4,1053499504368417648126),(11,6195001794885328399999)],[],[(0,80928720697),(7,322760037876)]],[[],[(0,110916246948),(7,552063418485)],[],[(3,0)],[],[(0,110916246948),(7,552063418485)],[],[]],[[],[],[],[],[],[],[],[]],[[],[(0,10366174535),(11,508099084038)],[],[(3,0)],[],[(0,10366174535),(11,508099084038)],[],[]],[[(1,477289301040570799870),(4,700725368451744599999),(7,131471688570333600128)],[],[(1,788126461581767049716),(4,2411788100192703999999),(7,1676804717169299950282)],[],[(1,2523262218750364799999),(4,2568058922857973631160),(8,2044560992752622568838)],[],[(1,71623976784),(4,101944729177)],[]],[[(1,788126461581767049716),(4,2411788100192703999999),(7,1676804717169299950282)],[],[(1,788126461581767049716),(4,2411788100192703999999),(7,1676804717169299950282)],[],[(1,71623976784),(4,101944729177)],[],[(1,71623976784),(4,101944729177)],[]],[[(1,1741721515343534399999),(4,1774060588024990190902),(8,1406585332959948409096)],[],[(1,326484707626),(4,451760254377)],[],[(1,16231279227),(8,101811886048)],[],[(1,138968145483),(4,366065113090)],[]],[[(1,326484707626),(4,451760254377)],[],[(1,326484707626),(4,451760254377)],[],[(1,138968145483),(4,366065113090)],[],[(1,138968145483),(4,366065113090)],[]],[[],[],[],[],[],[],[],[]],[[],[],[],[(3,0)],[],[],[],[(3,0)]],[[],[],[],[],[],[],[],[]],[[],[],[],[(3,0)],[],[],[],[]],[[(1,192036162387340799999),(4,196012450638401350128),(8,153721934633454849870)],[],[(1,294849531328),(4,393796862865)],[],[(1,49521219841),(8,451096038732)],[],[(1,24630111466),(4,67416683466)],[]],[[(1,294849531328),(4,393796862865)],[],[(1,294849531328),(4,393796862865)],[],[(1,24630111466),(4,67416683466)],[],[(1,24630111466),(4,67416683466)],[]],[[(1,259356265572),(4,374490844716)],[],[(1,259356265572),(4,374490844716)],[],[(1,210807848913),(4,654860816520)],[],[(1,210807848913),(4,654860816520)],[]],[[],[],[],[(3,0)],[],[],[],[]],[[],[],[],[],[],[],[],[]],[[],[],[],[(3,0)],[],[],[],[(3,0)]],[[],[],[],[],[],[],[],[]],[[],[],[],[(3,0)],[],[],[],[]],[[],[],[],[],[],[],[],[]],[[],[],[],[(3,0)],[],[],[],[]]]
def coreD7 : Sheet := [[[(2,25962187039005132287823144799999),(5,14261287811522108876219466399999),(9,7270157887666588999705529303436),(13,30051308030006098236840154496562)],[(0,57722759980322403184273341103436),(5,62039142646623188552617178503436),(6,458032691882625678732774470696562),(13,1249615440632524647020157484696562)],[(2,728644026250944453799),(9,1539637410033720117023),(13,1303471777515174576250)],[(0,86689419415),(13,518681864488)],[(2,9210207122873914541860),(5,6264060211411990724257),(9,5478941619317388780215)],[(0,310827227173840392860),(5,1004590389974591199999),(6,836929750933662907138)],[(2,171182908633),(9,316102917750)],[(0,7227420032231999999),(5,6713289956056308106),(9,4188554441582691892)]],[[(2,9210207122873914541860),(5,6264060211411990724257),(9,5478941619317388780215)],[(0,228252145317649356468),(5,518651368991178299999),(6,341122031810659093530)],[(2,171182908633),(9,316102917750)],[(0,357787373393191319999),(5,225824624015896024592),(9,384929468188260255406)],[(2,9210207122873914541860),(5,6264060211411990724257),(9,5478941619317388780215)],[(0,310827227173840392860),(5,1004590389974591199999),(6,836929750933662907138)],[(2,171182908633),(9,316102917750)],[(0,823465347938),(5,1051127563405)]],[[(2,9210207122873914541860),(5,6264060211411990724257),(9,5478941619317388780215)],[(0,380663588404689872980),(5,646046318692230599999),(6,295597703118767527018)],[(2,171182908633),(9,316102917750)],[(0,1134945599442082559999),(5,202120692629710559170),(9,2078371233967818680828)],[(2,9210207122873914541860),(5,6264060211411990724257),(9,5478941619317388780215)],[(0,310827227173840392860),(5,1004590389974591199999),(6,836929750933662907138)],[(2,171182908633),(9,316102917750)],[(0,823465347938),(5,1051127563405)]],[[(2,9210207122873914541860),(5,6264060211411990724257),(9,5478941619317388780215)],[(0,310827227173840392860),(5,1004590389974591199999),(6,836929750933662907138)],[(2,171182908633),(9,316102917750)],[(0,823465347938),(5,1051127563405)],[(2,9210207122873914541860),(5,6264060211411990724257),(9,5478941619317388780215)],[(0,310827227173840392860),(5,1004590389974591199999),(6,836929750933662907138)],[(2,171182908633),(9,316102917750)],[(0,823465347938),(5,1051127563405)]],[[(2,8831793123106103447344),(5,6202068717394770848942),(9,5333300717343803046091)],[(0,1259323605754119958942),(5,1801672436188670399999),(6,520747434873390641056)],[(2,319895691511),(9,619876677352)],[(0,252511195258),(9,562646198935)],[(2,8831793123106103447344),(5,6202068717394770848942),(9,5333300717343803046091)],[(0,1857508568246349686366),(5,5850589330429839599999),(6,4706533067498255713632)],[(2,319895691511),(9,619876677352)],[(0,800995222182),(5,1038798405256)]],[[(2,8831793123106103447344),(5,6202068717394770848942),(9,5333300717343803046091)],[(0,1857508568246349686366),(5,5850589330429839599999),(6,4706533067498255713632)],[(2,319895691511),(9,619876677352)],[(0,800995222182),(5,1038798405256)],[(2,8831793123106103447344),(5,6202068717394770848942),(9,5333300717343803046091)],[(0,1857508568246349686366),(5,5850589330429839599999),(6,4706533067498255713632)],[(2,319895691511),(9,619876677352)],[(0,800995222182),(5,1038798405256)]],[[(2,7098817546100576529280),(5,5920195000534628367682),(9,4667149223955005629595)],[(0,202800727161368447018),(5,560293623032778799999),(6,362435649461625752980)],[(2,216992048487),(9,563583184756)],[(0,698091579158),(5,982504912660)],[(2,7098817546100576529280),(5,5920195000534628367682),(9,4667149223955005629595)],[(0,202800727161368447018),(5,560293623032778799999),(6,362435649461625752980)],[(2,216992048487),(9,563583184756)],[(0,698091579158),(5,982504912660)]],[[],[],[(1,4688450085584008629448),(2,38630640648594095397388),(9,114832618559682921907631)],[],[(2,0)],[],[(2,0)],[]],[[(2,681587426118644674560),(5,406295720534709102560),(9,642497245601417693572)],[(0,1153357759487326592808),(5,1665205916300648999999),(6,378000447197322407190)],[(2,5499108799),(9,11898541542)],[(0,995639807805184959999),(5,324481947439736821572),(9,1879574130297252018426)],[(2,681587426118644674560),(5,406295720534709102560),(9,642497245601417693572)],[(0,183514418385627167396),(5,531973030217671679999),(6,376139675318709052602)],[(2,5499108799),(9,11898541542)],[(0,146716968982),(5,200362186161)]],[[(2,681587426118644674560),(5,406295720534709102560),(9,642497245601417693572)],[(0,183514418385627167396),(5,531973030217671679999),(6,376139675318709052602)],[(2,5499108799),(9,11898541542)],[(0,146716968982),(5,200362186161)],[(2,681587426118644674560),(5,406295720534709102560),(9,642497245601417693572)],[(0,183514418385627167396),(5,531973030217671679999),(6,376139675318709052602)],[(2,5499108799),(9,11898541542)],[(0,146716968982),(5,200362186161)]],[[(2,5452566084365516516369),(5,3847002094089797673972),(9,5895753929764376634156)],[],[(2,194521922731),(9,550962742702)],[],[(2,5452566084365516516369),(5,3847002094089797673972),(9,5895753929764376634156)],[],[(2,194521922731),(9,550962742702)],[]],[[],[],[],[],[(2,0)],[],[(2,0)],[]],[[],[],[],[],[],[],[],[]],[[],[],[],[],[],[],[],[]],[[],[],[],[],[(2,0)],[],[(2,0)],[]],[[],[],[],[],[(2,0)],[],[],[]],[[],[],[],[],[],[],[],[]],[[],[],[],[],[(2,0)],[],[],[]],[[],[],[],[],[(1,296461357713),(6,1165384689250)],[],[(1,296461357713),(6,1165384689250)],[]],[[],[],[],[],[(1,296461357713),(6,1165384689250)],[],[(1,296461357713),(6,1165384689250)],[]],[[(1,23588737827029977315),(6,108243662435182355838),(10,20309268073587543263)],[],[(1,40311165763),(6,198298902942)],[],[(2,0)],[],[(2,0)],[]],[[(1,40311165763),(6,198298902942)],[],[(1,40311165763),(6,198298902942)],[],[(2,0)],[],[(2,0)],[]],[[],[],[],[],[(1,296461357713),(6,1165384689250)],[],[(1,296461357713),(6,1165384689250)],[]],[[],[],[],[],[(1,296461357713),(6,1165384689250)],[],[(1,296461357713),(6,1165384689250)],[]],[[(1,40311165763),(6,198298902942)],[],[(1,40311165763),(6,198298902942)],[],[(2,0)],[],[(2,0)],[]],[[(1,40311165763),(6,198298902942)],[],[(1,40311165763),(6,198298902942)],[],[(2,0)],[],[],[]],[[],[],[],[],[],[],[],[]],[[],[],[],[],[],[],[],[]],[[(1,83031281531),(6,486094248282)],[],[(1,83031281531),(6,486094248282)],[],[(2,0)],[],[(2,0)],[]],[[(1,83031281531),(6,486094248282)],[],[(1,83031281531),(6,486094248282)],[],[(2,0)],[],[],[]],[[],[],[],[],[],[],[],[]],[[],[],[],[],[(2,0)],[],[],[]],[[],[],[],[],[],[],[],[]],[[],[],[],[],[],[],[],[]],[[],[],[],[],[(2,0)],[],[(2,0)],[]],[[],[],[],[],[(2,0)],[],[],[]],[[(5,482854221692247448376),(6,760614202504766799999),(9,101194851853929251622)],[],[(5,482854221692247448376),(6,760614202504766799999),(9,101194851853929251622)],[],[(5,71888085280),(6,101707837673)],[],[(5,71888085280),(6,101707837673)],[]],[[(5,482854221692247448376),(6,760614202504766799999),(9,101194851853929251622)],[],[(5,482854221692247448376),(6,760614202504766799999),(9,101194851853929251622)],[],[(5,71888085280),(6,101707837673)],[],[(5,71888085280),(6,101707837673)],[]],[[(5,71888085280),(6,101707837673)],[],[(5,71888085280),(6,101707837673)],[],[(5,71888085280),(6,101707837673)],[],[(5,71888085280),(6,101707837673)],[]],[[(5,71888085280),(6,101707837673)],[],[(5,71888085280),(6,101707837673)],[],[(5,71888085280),(6,101707837673)],[],[(5,71888085280),(6,101707837673)],[]],[[(5,482854221692247448376),(6,760614202504766799999),(9,101194851853929251622)],[],[(5,482854221692247448376),(6,760614202504766799999),(9,101194851853929251622)],[],[(5,71888085280),(6,101707837673)],[],[(5,71888085280),(6,101707837673)],[]],[[(5,482854221692247448376),(6,760614202504766799999),(9,101194851853929251622)],[],[(5,482854221692247448376),(6,760614202504766799999),(9,101194851853929251622)],[],[(5,71888085280),(6,101707837673)],[],[(5,71888085280),(6,101707837673)],[]],[[(5,71888085280),(6,101707837673)],[],[(5,71888085280),(6,101707837673)],[],[(5,71888085280),(6,101707837673)],[],[(5,71888085280),(6,101707837673)],[]],[[(5,71888085280),(6,101707837673)],[],[(5,71888085280),(6,101707837673)],[],[(5,71888085280),(6,101707837673)],[],[(5,71888085280),(6,101707837673)],[]],[[(5,327805250106),(6,450575796857)],[],[(5,327805250106),(6,450575796857)],[],[(5,327805250106),(6,450575796857)],[],[(5,327805250106),(6,450575796857)],[]],[[(5,327805250106),(6,450575796857)],[],[(5,327805250106),(6,450575796857)],[],[(5,327805250106),(6,450575796857)],[],[(5,327805250106),(6,450575796857)],[]],[[(1,826266961024994380099),(6,3543560608175788648630),(10,765992216752490471543)],[],[(1,106796851531),(6,499582678282)],[],[(2,0)],[],[(2,0)],[]],[[(1,106796851531),(6,499582678282)],[],[(1,106796851531),(6,499582678282)],[],[(2,0)],[],[(2,0)],[]],[[(5,327805250106),(6,450575796857)],[],[(5,327805250106),(6,450575796857)],[],[(5,327805250106),(6,450575796857)],[],[(5,327805250106),(6,450575796857)],[]],[[(5,327805250106),(6,450575796857)],[],[(5,327805250106),(6,450575796857)],[],[(5,327805250106),(6,450575796857)],[],[(5,327805250106),(6,450575796857)],[]],[[(1,106796851531),(6,499582678282)],[],[(1,106796851531),(6,499582678282)],[],[(2,0)],[],[(2,0)],[]],[[(1,106796851531),(6,499582678282)],[],[(1,106796851531),(6,499582678282)],[],[(2,0)],[],[],[]],[[(5,107982386882),(6,163077723406)],[],[(5,107982386882),(6,163077723406)],[],[(5,107982386882),(6,163077723406)],[],[(5,107982386882),(6,163077723406)],[]],[[(5,107982386882),(6,163077723406)],[],[(5,107982386882),(6,163077723406)],[],[(5,107982386882),(6,163077723406)],[],[(5,107982386882),(6,163077723406)],[]],[[(5,107982386882),(6,163077723406)],[],[(5,107982386882),(6,163077723406)],[],[(5,107982386882),(6,163077723406)],[],[(5,107982386882),(6,163077723406)],[]],[[(5,107982386882),(6,163077723406)],[],[(5,107982386882),(6,163077723406)],[],[(5,107982386882),(6,163077723406)],[],[(5,107982386882),(6,163077723406)],[]],[[],[(0,3477498800086225599999),(5,4756296912615097075130),(9,686356547342971324868)],[],[(0,115078105236),(9,801758560197)],[],[(0,479351827240),(5,693251825528)],[],[(0,3351887660),(5,9464041900)]],[[],[(0,479351827240),(5,693251825528)],[],[(0,3351887660),(5,9464041900)],[],[(0,479351827240),(5,693251825528)],[],[(0,3351887660),(5,9464041900)]],[[(5,97437328116),(6,143756592902)],[],[(5,97437328116),(6,143756592902)],[],[(5,97437328116),(6,143756592902)],[],[(5,97437328116),(6,143756592902)],[]],[[(5,97437328116),(6,143756592902)],[],[(5,97437328116),(6,143756592902)],[],[(5,97437328116),(6,143756592902)],[],[(5,97437328116),(6,143756592902)],[]],[[(1,178100437307),(6,979859338416)],[],[(1,178100437307),(6,979859338416)],[],[(2,0)],[],[(2,0)],[]],[[(1,178100437307),(6,979859338416)],[],[(1,178100437307),(6,979859338416)],[],[(2,0)],[],[],[]],[[],[(0,421388435728),(5,661616649230)],[],[(0,361022566112),(5,1151370061326)],[],[(0,421388435728),(5,661616649230)],[],[(0,361022566112),(5,1151370061326)]],[[],[],[],[],[(2,0)],[],[],[]],[[(1,134515881643474747216),(5,887881876126943902782),(10,4217583928652874599999)],[],[(1,134515881643474747216),(5,887881876126943902782),(10,4217583928652874599999)],[],[(1,328986018069484799999),(6,740641848414429225542),(10,1114845733233098974456)],[],[(1,295587505998),(6,1060986837535)],[]],[[(1,134515881643474747216),(5,887881876126943902782),(10,4217583928652874599999)],[],[(1,134515881643474747216),(5,887881876126943902782),(10,4217583928652874599999)],[],[(1,295587505998),(6,1060986837535)],[],[(1,295587505998),(6,1060986837535)],[]],[[(1,144243881822773599999),(6,155852155877475196778),(10,1095142887900361203220)],[],[(1,106505567626),(6,454783394377)],[],[(2,0)],[],[(2,0)],[]],[[(1,106505567626),(6,454783394377)],[],[(1,106505567626),(6,454783394377)],[],[(2,0)],[],[(2,0)],[]],[[(1,134515881643474747216),(5,887881876126943902782),(10,4217583928652874599999)],[],[(1,134515881643474747216),(5,887881876126943902782),(10,4217583928652874599999)],[],[(1,295587505998),(6,1060986837535)],[],[(1,295587505998),(6,1060986837535)],[]],[[(1,134515881643474747216),(5,887881876126943902782),(10,4217583928652874599999)],[],[(1,134515881643474747216),(5,887881876126943902782),(10,4217583928652874599999)],[],[(1,295587505998),(6,1060986837535)],[],[(1,295587505998),(6,1060986837535)],[]],[[(1,106505567626),(6,454783394377)],[],[(1,106505567626),(6,454783394377)],[],[(2,0)],[],[(2,0)],[]],[[(1,106505567626),(6,454783394377)],[],[(1,106505567626),(6,454783394377)],[],[(2,0)],[],[],[]],[[(1,414101851926239916778),(5,2561994341797903883220),(6,5346357543322125199999)],[],[(1,414101851926239916778),(5,2561994341797903883220),(6,5346357543322125199999)],[],[(1,260094240242),(6,1041680819386)],[],[(1,260094240242),(6,1041680819386)],[]],[[(1,414101851926239916778),(5,2561994341797903883220),(6,5346357543322125199999)],[],[(1,414101851926239916778),(5,2561994341797903883220),(6,5346357543322125199999)],[],[(1,260094240242),(6,1041680819386)],[],[(1,260094240242),(6,1041680819386)],[]],[[(1,177517869497),(6,890260770606)],[],[(1,177517869497),(6,890260770606)],[],[(2,0)],[],[(2,0)],[]],[[(1,177517869497),(6,890260770606)],[],[(1,177517869497),(6,890260770606)],[],[(2,0)],[],[],[]],[[],[],[],[],[],[],[],[]],[[],[],[],[],[(2,0)],[],[],[]],[[],[(0,95846830235061166246),(5,140515656644687799999),(6,26485691172683533752)],[],[(0,1600794383107679199999),(5,1592928206060630993840),(9,1354575192021944806158)],[],[(0,523892180065188511288),(5,1596201329356789899999),(6,1107660352009501713710)],[],[(0,58094293222),(5,82536585615)]],[[],[(0,2192790104342527999999),(5,2178969273170000968892),(9,1865296647785493031106)],[],[(0,63703631692),(9,412114342976)],[],[(0,530001737782),(5,731909198891)],[],[(0,75054975002),(5,197694890871)]],[[],[(0,523892180065188511288),(5,1596201329356789899999),(6,1107660352009501713710)],[],[(0,58094293222),(5,82536585615)],[],[(0,523892180065188511288),(5,1596201329356789899999),(6,1107660352009501713710)],[],[(0,58094293222),(5,82536585615)]],[[],[(0,530001737782),(5,731909198891)],[],[(0,75054975002),(5,197694890871)],[],[(0,530001737782),(5,731909198891)],[],[(0,75054975002),(5,197694890871)]],[[],[(0,147998930308712199999),(5,146510266777342493762),(9,127680363940887056236)],[],[(0,76466068938),(9,730772028685)],[],[(0,59882567916),(5,79806567702)],[],[(0,399388655570),(5,1092712687963)]],[[],[(0,59882567916),(5,79806567702)],[],[(0,399388655570),(5,1092712687963)],[],[(0,59882567916),(5,79806567702)],[],[(0,399388655570),(5,1092712687963)]],[[],[],[],[],[],[],[],[]],[[],[],[],[],[],[],[],[]],[[],[],[],[],[(2,0)],[],[(2,0)],[]],[[],[],[],[],[(2,0)],[],[],[]],[[],[(0,210548575911),(5,303408682662)],[],[(0,341425264058),(5,1061077511665)],[],[(0,210548575911),(5,303408682662)],[],[(0,341425264058),(5,1061077511665)]],[[],[],[],[],[(2,0)],[],[],[]],[[],[],[],[],[],[],[],[]],[[],[],[],[],[],[],[],[]],[[],[],[],[],[(2,0)],[],[(2,0)],[]],[[],[],[],[],[(2,0)],[],[],[]],[[],[],[],[],[],[],[],[]],[[],[],[],[],[(2,0)],[],[],[]]]
def core0 : List Sheet := []
def core1 : List Sheet := [coreD0]
def core2 : List Sheet := [coreD0,coreD1]
def core3 : List Sheet := [coreD0,coreD1,coreD2]
def core4 : List Sheet := [coreD0,coreD1,coreD2,coreD3]
def core5 : List Sheet := [coreD0,coreD1,coreD2,coreD3,coreD4]
def core6 : List Sheet := [coreD0,coreD1,coreD2,coreD3,coreD4,coreD5]
def core7 : List Sheet := [coreD0,coreD1,coreD2,coreD3,coreD4,coreD5,coreD6]
def core8 : List Sheet := [coreD0,coreD1,coreD2,coreD3,coreD4,coreD5,coreD6,coreD7]
def T1 : Template := ⟨1,[R],false,⟨1,1,1,0⟩,565882⟩
def T2 : Template := ⟨2,[R,L],true,⟨2,1,1,1⟩,633081⟩
def T3 : Template := ⟨3,[R,L,R],false,⟨3,2,2,1⟩,610270⟩
def T4 : Template := ⟨4,[R,L,R,L],true,⟨5,3,3,2⟩,620216⟩
def T5 : Template := ⟨5,[R,L,R,L,R],false,⟨8,5,5,3⟩,616897⟩
def T6 : Template := ⟨6,[R,L,R,L,R,L],true,⟨13,8,8,5⟩,618352⟩
def T7 : Template := ⟨7,[R,L,P,R,M,L,R],false,⟨25,16,16,10⟩,635060⟩
def T8 : Template := ⟨8,[R,L,R,L,R,L,R,L],true,⟨34,21,21,13⟩,618080⟩
def T9 : Template := ⟨9,[R,L,P,M,R,P,M,L,R],false,⟨65,42,42,27⟩,645061⟩
def T10 : Template := ⟨10,[R,L,P,M,R,P,L,M,R,L],true,⟨116,75,74,48⟩,638591⟩
def T11 : Template := ⟨11,[R,L,P,R,M,L,P,R,M,L,R],false,⟨207,132,132,84⟩,637248⟩
def T12 : Template := ⟨12,[R,L,P,M,R,P,M,L,P,M,R,L],true,⟨302,195,195,126⟩,645841⟩
def T13 : Template := ⟨13,[R,L,P,M,R,P,L,M,R,P,M,L,R],false,⟨538,348,348,225⟩,646744⟩
def T14 : Template := ⟨14,[R,L,P,R,M,L,P,M,R,P,L,M,R,L],true,⟨962,614,614,392⟩,638311⟩
def T15 : Template := ⟨15,[R,L,P,M,R,P,L,R,L,M,R,P,M,L,R],false,⟨1745,1128,1128,729⟩,646371⟩
def T16 : Template := ⟨16,[R,L,P,M,R,P,L,M,R,P,M,L,P,M,R,L],true,⟨2500,1617,1614,1044⟩,645612⟩
def template : ℕ → Template
  | 1 => T1
  | 2 => T2
  | 3 => T3
  | 4 => T4
  | 5 => T5
  | 6 => T6
  | 7 => T7
  | 8 => T8
  | 9 => T9
  | 10 => T10
  | 11 => T11
  | 12 => T12
  | 13 => T13
  | 14 => T14
  | 15 => T15
  | 16 => T16
  | _ => T1
end WidthTwo
end

-- CheckT1.lean
section

namespace WidthTwo
open Ch
set_option maxHeartbeats 200000000
set_option maxRecDepth 100000
theorem goodT1 : T1.good = true := by decide +kernel
theorem okT1 : centeredOK T1 core0 core1 = true := by decide +kernel
theorem classifiedT1 (m : ℕ) :
    Classified (56 + 16*m + 1) (T1.value m) (T1.family m) :=
  Template.classified goodT1 okT1 m

end WidthTwo
end

-- CheckT2.lean
section

namespace WidthTwo
open Ch
set_option maxHeartbeats 200000000
set_option maxRecDepth 100000
theorem goodT2 : T2.good = true := by decide +kernel
theorem okT2 : centeredOK T2 core1 core1 = true := by decide +kernel
theorem classifiedT2 (m : ℕ) :
    Classified (56 + 16*m + 2) (T2.value m) (T2.family m) :=
  Template.classified goodT2 okT2 m

end WidthTwo
end

-- CheckT3.lean
section

namespace WidthTwo
open Ch
set_option maxHeartbeats 200000000
set_option maxRecDepth 100000
theorem goodT3 : T3.good = true := by decide +kernel
theorem okT3 : centeredOK T3 core1 core2 = true := by decide +kernel
theorem classifiedT3 (m : ℕ) :
    Classified (56 + 16*m + 3) (T3.value m) (T3.family m) :=
  Template.classified goodT3 okT3 m

end WidthTwo
end

-- CheckT4.lean
section

namespace WidthTwo
open Ch
set_option maxHeartbeats 200000000
set_option maxRecDepth 100000
theorem goodT4 : T4.good = true := by decide +kernel
theorem okT4 : centeredOK T4 core2 core2 = true := by decide +kernel
theorem classifiedT4 (m : ℕ) :
    Classified (56 + 16*m + 4) (T4.value m) (T4.family m) :=
  Template.classified goodT4 okT4 m

end WidthTwo
end

-- CheckT5.lean
section

namespace WidthTwo
open Ch
set_option maxHeartbeats 200000000
set_option maxRecDepth 100000
theorem goodT5 : T5.good = true := by decide +kernel
theorem okT5 : centeredOK T5 core2 core3 = true := by decide +kernel
theorem classifiedT5 (m : ℕ) :
    Classified (56 + 16*m + 5) (T5.value m) (T5.family m) :=
  Template.classified goodT5 okT5 m

end WidthTwo
end

-- CheckT6.lean
section

namespace WidthTwo
open Ch
set_option maxHeartbeats 200000000
set_option maxRecDepth 100000
theorem goodT6 : T6.good = true := by decide +kernel
theorem okT6 : centeredOK T6 core3 core3 = true := by decide +kernel
theorem classifiedT6 (m : ℕ) :
    Classified (56 + 16*m + 6) (T6.value m) (T6.family m) :=
  Template.classified goodT6 okT6 m

end WidthTwo
end

-- CheckT7.lean
section

namespace WidthTwo
open Ch
set_option maxHeartbeats 200000000
set_option maxRecDepth 100000
theorem goodT7 : T7.good = true := by decide +kernel
theorem okT7 : centeredOK T7 core3 core4 = true := by decide +kernel
theorem classifiedT7 (m : ℕ) :
    Classified (56 + 16*m + 7) (T7.value m) (T7.family m) :=
  Template.classified goodT7 okT7 m

end WidthTwo
end

-- CheckT8.lean
section

namespace WidthTwo
open Ch
set_option maxHeartbeats 200000000
set_option maxRecDepth 100000
theorem goodT8 : T8.good = true := by decide +kernel
theorem okT8 : centeredOK T8 core4 core4 = true := by decide +kernel
theorem classifiedT8 (m : ℕ) :
    Classified (56 + 16*m + 8) (T8.value m) (T8.family m) :=
  Template.classified goodT8 okT8 m

end WidthTwo
end

-- CheckT9.lean
section

namespace WidthTwo
open Ch
set_option maxHeartbeats 200000000
set_option maxRecDepth 100000
theorem goodT9 : T9.good = true := by decide +kernel
theorem okT9 : centeredOK T9 core4 core5 = true := by decide +kernel
theorem classifiedT9 (m : ℕ) :
    Classified (56 + 16*m + 9) (T9.value m) (T9.family m) :=
  Template.classified goodT9 okT9 m

end WidthTwo
end

-- CheckT10.lean
section

namespace WidthTwo
open Ch
set_option maxHeartbeats 200000000
set_option maxRecDepth 100000
theorem goodT10 : T10.good = true := by decide +kernel
theorem okT10 : centeredOK T10 core5 core5 = true := by decide +kernel
theorem classifiedT10 (m : ℕ) :
    Classified (56 + 16*m + 10) (T10.value m) (T10.family m) :=
  Template.classified goodT10 okT10 m

end WidthTwo
end

-- CheckT11.lean
section

namespace WidthTwo
open Ch
set_option maxHeartbeats 200000000
set_option maxRecDepth 100000
theorem goodT11 : T11.good = true := by decide +kernel
theorem okT11 : centeredOK T11 core5 core6 = true := by decide +kernel
theorem classifiedT11 (m : ℕ) :
    Classified (56 + 16*m + 11) (T11.value m) (T11.family m) :=
  Template.classified goodT11 okT11 m

end WidthTwo
end

-- CheckT12.lean
section

namespace WidthTwo
open Ch
set_option maxHeartbeats 200000000
set_option maxRecDepth 100000
theorem goodT12 : T12.good = true := by decide +kernel
theorem okT12 : centeredOK T12 core6 core6 = true := by decide +kernel
theorem classifiedT12 (m : ℕ) :
    Classified (56 + 16*m + 12) (T12.value m) (T12.family m) :=
  Template.classified goodT12 okT12 m

end WidthTwo
end

-- CheckT13.lean
section

namespace WidthTwo
open Ch
set_option maxHeartbeats 200000000
set_option maxRecDepth 100000
theorem goodT13 : T13.good = true := by decide +kernel
theorem okT13 : centeredOK T13 core6 core7 = true := by decide +kernel
theorem classifiedT13 (m : ℕ) :
    Classified (56 + 16*m + 13) (T13.value m) (T13.family m) :=
  Template.classified goodT13 okT13 m

end WidthTwo
end

-- CheckT14.lean
section

namespace WidthTwo
open Ch
set_option maxHeartbeats 200000000
set_option maxRecDepth 100000
theorem goodT14 : T14.good = true := by decide +kernel
theorem okT14 : centeredOK T14 core7 core7 = true := by decide +kernel
theorem classifiedT14 (m : ℕ) :
    Classified (56 + 16*m + 14) (T14.value m) (T14.family m) :=
  Template.classified goodT14 okT14 m

end WidthTwo
end

-- CheckT15.lean
section

namespace WidthTwo
open Ch
set_option maxHeartbeats 200000000
set_option maxRecDepth 100000
theorem goodT15 : T15.good = true := by decide +kernel
theorem okT15 : centeredOK T15 core7 core8 = true := by decide +kernel
theorem classifiedT15 (m : ℕ) :
    Classified (56 + 16*m + 15) (T15.value m) (T15.family m) :=
  Template.classified goodT15 okT15 m

end WidthTwo
end

-- CheckT16.lean
section

namespace WidthTwo
open Ch
set_option maxHeartbeats 200000000
set_option maxRecDepth 100000
theorem goodT16 : T16.good = true := by decide +kernel
theorem okT16 : centeredOK T16 core8 core8 = true := by decide +kernel
theorem classifiedT16 (m : ℕ) :
    Classified (56 + 16*m + 16) (T16.value m) (T16.family m) :=
  Template.classified goodT16 okT16 m

end WidthTwo
end

-- LargeCertified.lean
section
















namespace WidthTwo
open Ch
set_option maxHeartbeats 200000000
set_option maxRecDepth 100000
theorem template_good (k : ℕ) (hl : 1 ≤ k) (hu : k ≤ 16) : (template k).good = true := by
  interval_cases k
  · exact goodT1
  · exact goodT2
  · exact goodT3
  · exact goodT4
  · exact goodT5
  · exact goodT6
  · exact goodT7
  · exact goodT8
  · exact goodT9
  · exact goodT10
  · exact goodT11
  · exact goodT12
  · exact goodT13
  · exact goodT14
  · exact goodT15
  · exact goodT16
theorem large_minima (m k : ℕ) (hl : 1 ≤ k) (hu : k ≤ 16) :
    Classified (56 + 16*m + k) ((template k).value m) ((template k).family m) := by
  interval_cases k
  · exact classifiedT1 m
  · exact classifiedT2 m
  · exact classifiedT3 m
  · exact classifiedT4 m
  · exact classifiedT5 m
  · exact classifiedT6 m
  · exact classifiedT7 m
  · exact classifiedT8 m
  · exact classifiedT9 m
  · exact classifiedT10 m
  · exact classifiedT11 m
  · exact classifiedT12 m
  · exact classifiedT13 m
  · exact classifiedT14 m
  · exact classifiedT15 m
  · exact classifiedT16 m

end WidthTwo
end

-- AllOrders.lean
section



namespace WidthTwo
open Ch Filter Topology
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 3000000

def cycleNo (n : ℕ) := (n-57)/16
def residue (n : ℕ) := (n-57)%16+1

noncomputable def mu (n : ℕ) : ℝ :=
  if n ≤ 56 then (smallEntry n).value else (template (residue n)).value (cycleNo n)

def winners (n : ℕ) : List Word :=
  if n ≤ 56 then (smallEntry n).winners else (template (residue n)).family (cycleNo n)

theorem large_split {n : ℕ} (hn : 57 ≤ n) :
    n = 56 + 16*cycleNo n + residue n ∧ 1 ≤ residue n ∧ residue n ≤ 16 := by
  unfold cycleNo residue
  omega

theorem all_minima (n : ℕ) (hn : 2 ≤ n) : Classified n (mu n) (winners n) := by
  unfold mu winners
  by_cases hs : n ≤ 56
  · rw [ite_eq_left hs,ite_eq_left hs]; exact small_minima n hn hs
  rw [ite_eq_right hs,ite_eq_right hs]
  obtain ⟨he,hl,hu⟩ := large_split (show 57 ≤ n by omega)
  have h := large_minima (cycleNo n) (residue n) hl hu
  rwa [←he] at h

theorem mu_formula (m k : ℕ) (hl : 1 ≤ k) (hu : k ≤ 16) :
    mu (56+16*m+k) = (template k).value m := by
  unfold mu cycleNo residue
  rw [ite_eq_right (by omega),show (56+16*m+k-57)/16=m by omega,
    show (56+16*m+k-57)%16+1=k by omega]

theorem mu_lower {w : Word} (hi : Indecomp w) : mu w.length ≤ balance w :=
  (all_minima _ hi.1).minimum.2 (show balance w ∈ {r : ℝ | ∃ z : Word, z.length = w.length ∧
    Indecomp z ∧ balance z = r} from ⟨w,rfl,hi,rfl⟩)

def smallGap : Bool :=
  (List.range 57).all fun n =>
    let e := smallEntry n
    decide (n=3 ∨ n<2 ∨ (0<e.b ∧ 15348247*e.b ≤ e.a*43997656))

theorem smallGapChecked : smallGap = true := by decide +kernel

theorem mu_small_gap {n : ℕ} (hl : 2 ≤ n) (hu : n ≤ 56) (hne : n ≠ 3) :
    (15348247:ℝ)/43997656 ≤ mu n := by
  have h := smallGapChecked
  simp only [smallGap,List.all_eq_true,List.mem_range,decide_eq_true_eq] at h
  obtain ⟨hb,he⟩ := ((h n (by omega)).resolve_left hne).resolve_left (by omega)
  unfold mu
  rw [ite_eq_left hu]
  unfold Entry.value
  rw [div_le_div_iff₀ (by norm_num) (by exact_mod_cast hb)]
  exact_mod_cast he

theorem mu_strict {n : ℕ} (hl : 2 ≤ n) (hne : n ≠ 3) : D < mu n := by
  by_cases hu : n ≤ 56
  · exact lt_of_lt_of_le (lt_trans D_window.2 (by norm_num)) (mu_small_gap hl hu hne)
  obtain ⟨he,h₁,h₂⟩ := large_split (n:=n) (by omega)
  unfold mu
  rw [ite_eq_right hu]
  exact ((template (residue n)).sandwich (template_good _ h₁ h₂) _).1

def atomicScores : Set ℝ :=
  {z | ∃ w : Word, Indecomp w ∧ w.length ≠ 3 ∧ z = balance w}

theorem strict_atomic {z : ℝ} (hz : z ∈ atomicScores) : D < z := by
  obtain ⟨w,hi,hn,rfl⟩ := hz
  exact lt_of_lt_of_le (mu_strict hi.1 hn) (mu_lower hi)

theorem atomic_sharp : IsGLB atomicScores D := by
  refine ⟨fun _ hz => (strict_atomic hz).le,?_⟩
  intro z hz
  by_contra! h
  obtain ⟨m,hm⟩ := (h_beta_lim.eventually (gt_mem_nhds h)).exists
  have hs := all_minima (56+16*m+1) (by omega)
  have hL := hs.minimum.1
  obtain ⟨w,hw,hi,hv⟩ := hL
  have h₀ := hz (show mu (56+16*m+1) ∈ atomicScores from ⟨w,hi,by omega,hv.symm⟩)
  rw [mu_formula m 1 (by decide) (by decide)] at h₀
  have h₁ := ((template 1).sandwich (template_good _ le_rfl (by decide)) m).2
  exact (not_lt_of_ge (le_trans h₀ h₁)) hm



end WidthTwo
end

-- Atomic.lean
section



namespace WidthTwo.Orders
open Ch
noncomputable section
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 2300000

def indecomposableScores (n : ℕ) : Set ℝ :=
  {z | ∃ A : Poset, Fintype.card A.carrier = n ∧ WidthExactlyTwo A.carrier ∧
    ¬Separated A.carrier ∧ delta A.carrier = z}

theorem indecomposableScores_eq (n : ℕ) (hn : 2 ≤ n) :
    indecomposableScores n =
      {z | ∃ w : Word, w.length=n ∧ Indecomp w ∧ balance w=z} := by
  ext z
  constructor
  · rintro ⟨A,hl,hw,ha,rfl⟩
    obtain ⟨C⟩ := has_labeling hw.1
    exact ⟨C.strip,C.length.trans hl,C.atomic.mpr ⟨hl.symm ▸ hn,ha⟩,C.balance_eq.symm⟩
  rintro ⟨w,hl,hi,rfl⟩
  exact ⟨realize w hi.valid,(realized_card _ _).trans hl,(realized_atom w hi).1,
    (realized_atom w hi).2,realized_delta _ _⟩

/-- The minimum is over all finite width-two posets with no nontrivial
ordinal cut. The objective is computed directly on their linear extensions. -/
theorem minimum_all_orders (n : ℕ) (hn : 2 ≤ n) :
    IsLeast (indecomposableScores n) (mu n) := by
  rw [indecomposableScores_eq n hn];exact (all_minima n hn).minimum

def representative (n : ℕ) (hn : 2 ≤ n) (w : Word) (hw : w ∈ winners n) :=
  realize w ((all_minima n hn).wins _ hw).2.1.valid

theorem representative_spec (n : ℕ) (hn : 2 ≤ n) (w : Word) (hw : w ∈ winners n) :
    let A := representative n hn w hw
    Fintype.card A.carrier = n ∧ WidthExactlyTwo A.carrier ∧
      ¬Separated A.carrier ∧ delta A.carrier = mu n := by
  obtain ⟨hL,hi,hb⟩ := (all_minima n hn).wins w hw
  exact ⟨(realized_card w hi.valid).trans hL,(realized_atom w hi).1,
    (realized_atom w hi).2,(realized_delta w hi.valid).trans hb⟩

variable {α : Type} [PartialOrder α] [Fintype α]

theorem classified_at (C : Labeling α) {n : ℕ} (hl : Fintype.card α = n)
    (hn : 2 ≤ n) (ha : ¬Separated α) :
    delta α = mu n ↔ C.strip ∈ winners n ∨ reflect C.strip ∈ winners n := by
  rw [C.balance_eq]
  exact (all_minima n hn).iff (C.length.trans hl) (C.atomic.mpr ⟨hl.symm ▸ hn,ha⟩)

/-- Ordinary isomorphism is used. No identification of a poset with its
dual is built into this statement. Every displayed representative exists. -/
theorem classified_isomorphism (n : ℕ) (hn : 2 ≤ n) (hl : Fintype.card α = n)
    (hw : WidthExactlyTwo α) (ha : ¬Separated α) :
    delta α = mu n ↔ ∃ w : Word, ∃ hm : w ∈ winners n,
      Nonempty (α ≃o (representative n hn w hm).carrier) := by
  obtain ⟨C⟩ := has_labeling hw.1
  have hiff (w : Word) (hm : w ∈ winners n) :
      Nonempty (α ≃o (representative n hn w hm).carrier) ↔
      C.strip = w ∨ C.strip = reflect w := by
    have hi := ((all_minima n hn).wins w hm).2.1
    unfold representative
    rw [Labeling.iso_iff C (canonical w hi.valid) (realized_atom w hi).2,realized]
  rw [classified_at C hl hn ha]
  constructor
  · rintro (h|h)
    · exact ⟨_,h,(hiff _ h).mpr (Or.inl rfl)⟩
    exact ⟨_,h,(hiff _ h).mpr (Or.inr (reflect_reflect _).symm)⟩
  rintro ⟨w,hm,he⟩
  rcases (hiff _ hm).mp he with h|h
  · exact Or.inl (h.symm ▸ hm)
  right;rw [h,reflect_reflect];exact hm

theorem representative_iso (n : ℕ) (hn : 2 ≤ n)
    {u v : Word} (hu : u ∈ winners n) (hv : v ∈ winners n) :
    Nonempty ((representative n hn u hu).carrier ≃o (representative n hn v hv).carrier) ↔
    u=v ∨ u=reflect v := by
  have hi := ((all_minima n hn).wins u hu).2.1
  have hj := ((all_minima n hn).wins v hv).2.1
  unfold representative
  rw [Labeling.iso_iff (canonical u hi.valid) (canonical v hj.valid)
    (realized_atom v hj).2,realized,realized]

def atomRange : Set ℝ :=
  {z | ∃ n, 2 ≤ n ∧ n ≠ 3 ∧ z ∈ indecomposableScores n}

theorem atomRange_eq : atomRange = atomicScores := by
  ext z
  constructor
  · rintro ⟨n,hn,hne,hm⟩
    rw [indecomposableScores_eq n hn] at hm
    obtain ⟨w,hl,hi,rfl⟩ := hm
    exact ⟨w,hi,by omega,rfl⟩
  rintro ⟨w,hi,hne,rfl⟩
  refine ⟨_,hi.1,hne,?_⟩
  rw [indecomposableScores_eq _ hi.1]
  exact ⟨w,rfl,hi,rfl⟩

theorem atom_infimum : IsGLB atomRange D ∧ D ∉ atomRange := by
  rw [atomRange_eq]
  exact ⟨atomic_sharp,fun h => lt_irrefl _ (strict_atomic h)⟩




end
end WidthTwo.Orders
end

-- RecordSmall.lean
section

namespace WidthTwo
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 200000000
set_option maxRecDepth 100000

/-- Record value and uniqueness of the eligible order attaining it. -/
structure Record (n t : ℕ) : Prop where
  lo : 2 ≤ t
  hi : t ≤ n
  ne : t ≠ 3
  large : n < t+t
  single : (winners t).length=1
  beats : ∀ i, 2≤ i → i≤n → i≠3 → i≠t → mu t < mu i

def smallLeader (n : ℕ) :=
  if n<4 then 2 else if n<5 then 4 else if n<6 then 5 else if n<8 then 6 else
  if n<9 then 8 else if n<10 then 9 else if n<17 then 10 else if n<20 then 17 else
  if n<21 then 20 else if n<25 then 21 else if n<29 then 25 else if n<33 then 29 else
  if n<34 then 33 else if n<41 then 34 else 41

def recordSmallAt (n : ℕ) : Bool :=
  let t := smallLeader n
  let r := smallEntry t
  decide (2 ≤ t ∧ t ≤ n ∧ t ≠ 3 ∧ n<t+t ∧ r.winners.length=1 ∧ 0<r.b) &&
    (List.range (n+1)).all fun i =>
      let s := smallEntry i
      decide (i<2 ∨ i=3 ∨ i=t ∨ (0<s.b ∧ r.a*s.b < s.a*r.b))

theorem recordSmallChecked :
    (List.range 57).all (fun n => decide (n<2) || recordSmallAt n) = true := by decide +kernel

theorem record_small {n : ℕ} (hl : 2≤n) (hu : n≤56) : Record n (smallLeader n) := by
  have h := recordSmallChecked
  simp only [List.all_eq_true,List.mem_range,Bool.or_eq_true,decide_eq_true_eq] at h
  have hs := (h n (by omega)).resolve_left (by omega)
  simp only [recordSmallAt,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,List.mem_range] at hs
  obtain ⟨⟨h₁,h₂,h₃,h₄,h₅,hb⟩,hm⟩ := hs
  have ht : smallLeader n ≤ 56 := by omega
  refine ⟨h₁,h₂,h₃,h₄,by rwa [winners,ite_eq_left ht],?_⟩
  intro i hi hn he hd
  obtain ⟨hb',hh⟩ := (((hm i (by omega)).resolve_left (by omega)).resolve_left he).resolve_left hd
  unfold mu
  rw [ite_eq_left ht,ite_eq_left (show i≤56 by omega)]
  unfold Entry.value
  rw [div_lt_div_iff₀ (by exact_mod_cast hb) (by exact_mod_cast hb')]
  exact_mod_cast hh

end WidthTwo
end

-- RecordBlock.lean
section

namespace WidthTwo
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 200000000
set_option maxRecDepth 100000

/-- Two endpoint tests on a fractional-linear map control its whole range. -/
theorem affine_strict {a b c d lo hi z : ℝ} (hl : lo ≤ z) (hu : z ≤ hi)
    (h₁ : a+b*lo < c+d*lo) (h₂ : a+b*hi < c+d*hi) : a+b*z < c+d*z := by
  rcases le_total b d with h|h
  · nlinarith only [h₁,mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr hl)]
  nlinarith only [h₂,mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr hu)]

theorem Block.top_pos {M : Block} (ha : 0 < M.a) {p : ℕ} (hp : 0 < p) (r : ℕ) :
    0 < M.top p r := by unfold Block.top lin;positivity

theorem Block.low_window {M : Block} (ha : 0<M.a) {lo hi z x : ℝ}
    (h₀ : 0 ≤ lo) (hl : lo ≤ z) (hu : z ≤ hi)
    (h₁ : x < M.score lo) (h₂ : x < M.score hi) : x < M.score z := by
  have hz := le_trans h₀ hl
  have hh := le_trans hz hu
  have ha' : 0 < (M.a:ℝ) := by exact_mod_cast ha
  unfold Block.score at h₁ h₂ ⊢
  rw [lt_div_iff₀ (by positivity),mul_add,←mul_assoc] at h₁ h₂ ⊢
  exact affine_strict hl hu h₁ h₂

theorem Block.high_window {M : Block} (ha : 0<M.a) {lo hi z x : ℝ}
    (h₀ : 0 ≤ lo) (hl : lo ≤ z) (hu : z ≤ hi)
    (h₁ : M.score lo < x) (h₂ : M.score hi < x) : M.score z < x := by
  have hz := le_trans h₀ hl
  have hh := le_trans hz hu
  have ha' : 0 < (M.a:ℝ) := by exact_mod_cast ha
  unfold Block.score at h₁ h₂ ⊢
  rw [div_lt_iff₀ (by positivity),mul_add,←mul_assoc] at h₁ h₂ ⊢
  exact affine_strict hl hu h₁ h₂

def belowScore (M N : Block) (p r t : ℕ) : Prop :=
  M.bottom p r * N.top p t < N.bottom p t * M.top p r

instance (M N : Block) (p r t : ℕ) : Decidable (belowScore M N p r t) := by
  unfold belowScore;infer_instance

theorem belowScore.sound {M N : Block} {p r t : ℕ} (h : belowScore M N p r t)
    (hp : 0<p) (ha : 0<M.a) (hb : 0<N.a) :
    M.score ((r:ℝ)/p) < N.score ((t:ℝ)/p) := by
  have hx := Block.top_pos ha hp r
  have hy := Block.top_pos hb hp t
  rw [← M.ratio hp hx,← N.ratio hp hy,
    div_lt_div_iff₀ (by exact_mod_cast hx) (by exact_mod_cast hy)]
  unfold belowScore at h;exact_mod_cast h

def dominates (M N : Block) (p l u : ℕ) :=
  decide (0<p ∧ 0<M.a ∧ 0<N.a ∧ belowScore M N p l l ∧ belowScore M N p l u ∧
    belowScore M N p u l ∧ belowScore M N p u u)

theorem dominates_sound {M N : Block} {p l u : ℕ} {z : ℝ}
    (h : dominates M N p l u = true) (hl : (l:ℝ)/p ≤ z) (hu : z ≤ (u:ℝ)/p) :
    M.score z < N.score z := by
  simp only [dominates,decide_eq_true_eq] at h
  obtain ⟨hp,ha,hb,hll,hlu,hul,huu⟩ := h
  exact Block.high_window ha (by positivity) hl hu
    (Block.low_window hb (by positivity) hl hu (hll.sound hp ha hb) (hlu.sound hp ha hb))
    (Block.low_window hb (by positivity) hl hu (hul.sound hp ha hb) (huu.sound hp ha hb))

def blockLeader (early : Bool) (k : ℕ) :=
  if k<2 then 1 else if k<7 then 2 else if k<9 then (if early then 7 else 2)
  else if k<12 then 9 else if k<13 then 12 else 13

def compareEarly (early : Bool) (M N : Block) :=
  if early then dominates M N 1998180 1449492 1449492
  else dominates M N 100000 76695 76715

def blockRecordAt (early : Bool) (k : ℕ) :=
  let j := blockLeader early k
  let T := template j
  decide (1 ≤ j ∧ j≤k ∧ T.w = dual T.swap T.w) &&
    (List.range (k+1)).all fun i => decide (i=0 ∨ i=j) ||
      compareEarly early (template i).mat T.mat

theorem blockRecordChecked : (List.range 17).all (fun k =>
  decide (k=0) || (decide (565882≤(template k).floor) &&
    blockRecordAt true k && blockRecordAt false k)) = true := by decide +kernel

theorem recordAt_both {k : ℕ} (hl : 1≤k) (hu : k≤16) :
    565882 ≤ (template k).floor ∧ ∀ e, blockRecordAt e k = true := by
  have h := blockRecordChecked
  simp only [List.all_eq_true,List.mem_range,Bool.or_eq_true,Bool.and_eq_true,
    decide_eq_true_eq] at h
  obtain ⟨⟨ha,hm⟩,ht⟩ := (h k (by omega)).resolve_left (by omega)
  exact ⟨ha,by rintro (_|_);exact ht;exact hm⟩

theorem compareEarly_sound (m : ℕ) {M N : Block} (hc : compareEarly (decide (m=0)) M N = true) :
    M.score (q m) < N.score (q m) := by
  cases m with
  | zero =>
    change dominates M N 1998180 1449492 1449492 = true at hc
    exact dominates_sound hc (by norm_num [q]) (by norm_num [q])
  | succ m =>
    change dominates M N 100000 76695 76715 = true at hc
    exact dominates_sound hc (by simpa using q_late m) (by simpa using (q_all (m+1)).2)

theorem score_lb (m : ℕ) {k : ℕ} (hl : 1≤k) (hu : k≤16) :
    (565882:ℝ)/1000000 ≤ (template k).mat.score (q m) := by
  have ht : (565882:ℝ) ≤ (template k).floor := by exact_mod_cast (recordAt_both hl hu).1
  have hh := ((template k).properties (template_good _ hl hu) m).2.2.2.1
  unfold Template.threshold at hh
  linarith

theorem score_nn (m : ℕ) {k : ℕ} (hl : 1≤k) (hu : k≤16) :
    0 ≤ (template k).mat.score (q m) := by linarith [score_lb m hl hu]

theorem before_41 (m : ℕ) {k : ℕ} (hl : 1≤k) (hu : k≤16) :
    (template k).value m < (15348247:ℝ)/43997656 := by
  cases m with
  | zero =>
    have hh := h_strict.antitoneOn (show (0:ℝ) ≤ 565882/1000000 by norm_num)
      (score_nn 0 hl hu) (score_lb 0 hl hu)
    exact lt_of_le_of_lt hh (by norm_num [h])
  | succ m =>
    have ht := ((template k).sandwich (template_good _ hl hu) (m+1)).2
    exact lt_of_le_of_lt (ht.trans (h_iter_beta m)) (by norm_num [h,f,beta])

theorem block_bounds (m : ℕ) {k : ℕ} (hl : 1≤k) (hu : k≤16) :
    budget (m+1) ≤ (template k).value m ∧ (template k).value m < budget m := by
  have hh := ((template k).properties (template_good _ hl hu) m).2.2.2.2.1
  have hn := score_nn m hl hu
  constructor
  · unfold budget
    rw [Function.iterate_succ_apply]
    exact h_strict.antitoneOn (iter_nonneg _ hn) (iter_nonneg _ (f_nonneg beta_nonneg))
      ((iter_strict m).monotoneOn hn (f_nonneg beta_nonneg) hh)
  exact stem_monotone m beta_nonneg hn (lt_of_lt_of_le (by norm_num [beta]) (score_lb m hl hu))

theorem block_precedes {m l i j : ℕ} (hm : l < m)
    (hi : 1≤ i) (hi' : i≤16) (hj : 1≤j) (hj' : j≤16) :
    (template i).value m < (template j).value l := by
  have hh : Antitone budget := (strictAnti_nat_of_succ_lt budget_step).antitone
  exact lt_of_lt_of_le (block_bounds m hi hi').2
    (le_trans (hh (show l+1 ≤ m by omega)) (block_bounds l hj hj').1)

theorem winners_formula (m k : ℕ) (hl : 1 ≤ k) (hu : k ≤ 16) :
    winners (56+16*m+k) = (template k).family m := by
  unfold winners cycleNo residue
  rw [ite_eq_right (by omega),show (56+16*m+k-57)/16=m by omega,
    show (56+16*m+k-57)%16+1=k by omega]

theorem record_block (m : ℕ) {k : ℕ} (hl : 1≤k) (hu : k≤16) :
    Record (56+16*m+k) (56+16*m+blockLeader (decide (m=0)) k) := by
  let j := blockLeader (decide (m=0)) k
  have h := (recordAt_both hl hu).2 (decide (m=0))
  simp only [blockRecordAt,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,
    List.mem_range,Bool.or_eq_true] at h
  obtain ⟨⟨hj,hjk,hself⟩,ht⟩ := h
  change 1≤j at hj
  change j≤k at hjk
  have hj' : j≤16 := by omega
  change Record _ (56+16*m+j)
  refine ⟨by omega,by omega,by omega,by omega,?_,?_⟩
  · rw [winners_formula _ _ hj hj',Template.family,ite_eq_left hself]
    rfl
  intro i hi hin hne hd
  rw [mu_formula _ _ hj hj']
  by_cases hs : i≤56
  · exact lt_of_lt_of_le (before_41 m hj hj') (mu_small_gap hi hs hne)
  obtain ⟨he,h₁,h₂⟩ := large_split (n:=i) (by omega)
  have hmu : mu i = (template (residue i)).value (cycleNo i) := by
    unfold mu; rw [ite_eq_right hs]
  rw [hmu]
  by_cases hc : cycleNo i < m
  · exact block_precedes hc hj hj' h₁ h₂
  have hm : cycleNo i = m := by omega
  have h₀ : residue i ≤ k := by omega
  have h₃ : residue i ≠ j := by omega
  have hc' := (ht (residue i) (by omega)).resolve_left (by change ¬(residue i=0 ∨ residue i=j);omega)
  rw [hm]
  exact stem_monotone m (score_nn _ h₁ h₂) (score_nn _ hj hj') (compareEarly_sound m hc')

def recordOrder (n : ℕ) :=
  if n≤56 then smallLeader n
  else 56+16*cycleNo n+blockLeader (decide (cycleNo n = 0)) (residue n)

noncomputable def nu (n : ℕ) := mu (recordOrder n)

theorem record_all {n : ℕ} (hn : 2≤n) : Record n (recordOrder n) := by
  unfold recordOrder
  by_cases hs : n≤56
  · rw [ite_eq_left hs];exact record_small hn hs
  rw [ite_eq_right hs]
  obtain ⟨he,hl,hu⟩ := large_split (n:=n) (by omega)
  have h := record_block (cycleNo n) hl hu
  rwa [←he] at h


end WidthTwo
end

-- Types.lean
section



namespace WidthTwo
open Ch
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 200000000
set_option maxRecDepth 100000

def doubleSmall (n : ℕ) := decide (n ∈ [18,24,27,32,42,48,54])
def doubleLarge (k : ℕ) := decide (k=10 ∨ k=16)
def doubled (n : ℕ) := if n≤56 then doubleSmall n else doubleLarge (residue n)

def dualRelated (u v : Word) : Prop := dual false u=v ∨ dual true u=v
instance (u v : Word) : Decidable (dualRelated u v) := by unfold dualRelated;infer_instance

def typeCheck : Bool → List Word → Bool
  | false,[x] => decide (dualRelated x x)
  | true,[x,y] => decide (x≠y ∧ x≠reflect y ∧ dualRelated x y)
  | _,_ => false

theorem smallTypeChecked :
    (List.range 57).all (fun n => decide (n<2) || typeCheck (doubleSmall n) (smallEntry n).winners)
      = true := by decide +kernel

theorem largeTypeChecked :
    (List.range 17).all (fun k =>
      let T := template k
      decide (k=0 ∨ doubleLarge k = decide (T.w ≠ dual T.swap T.w))) = true := by decide +kernel

theorem full_not_reflect (m : ℕ) (s : Bool) (u v : Word) :
    full m s u ≠ reflect (full m s v) := by
  have h (l : ℕ) : ∃ w, stem l = P::L::w := by
    induction l with
    | zero => exact ⟨_,rfl⟩
    | succ l ih =>
      obtain ⟨w,hw⟩ := ih
      exact ⟨w++B,by rw [stem_succ,hw];rfl⟩
  obtain ⟨w,hw⟩ := h m
  simp [full,hw,Ch.reflect]

theorem full_inj (m : ℕ) (s : Bool) : Function.Injective (full m s) := by
  intro u v h
  exact List.append_cancel_left (List.append_cancel_right h)

theorem full_dual (m : ℕ) (s : Bool) (u : Word) :
    dualRelated (full m s u) (full m s (dual s u)) := by
  cases s
  · exact Or.inl (dual_full _ _ _)
  exact Or.inr (dual_full _ _ _)

theorem type_family (T : Template) (m : ℕ) :
    typeCheck (decide (T.w ≠ dual T.swap T.w)) (T.family m) = true := by
  by_cases hh : T.w = dual T.swap T.w
  · have he := full_dual m T.swap T.w
    rw [←hh] at he
    rw [Template.family,ite_eq_left hh,decide_eq_false (not_not.mpr hh),typeCheck,
      decide_eq_true_eq]
    exact he
  rw [Template.family,ite_eq_right hh,decide_eq_true hh,Template.dualWord,Template.word,
    dual_full,typeCheck,decide_eq_true_eq]
  exact ⟨fun h => hh (full_inj _ _ h),full_not_reflect _ _ _ _,full_dual _ _ _⟩

theorem type_check (n : ℕ) (hn : 2≤n) : typeCheck (doubled n) (winners n) = true := by
  unfold doubled winners
  by_cases hu : n≤56
  · rw [ite_eq_left hu,ite_eq_left hu]
    have h := smallTypeChecked
    simp only [List.all_eq_true,List.mem_range,Bool.or_eq_true,decide_eq_true_eq] at h
    exact (h n (by omega)).resolve_left (by omega)
  rw [ite_eq_right hu,ite_eq_right hu]
  obtain ⟨_,h₁,h₂⟩ := large_split (n:=n) (by omega)
  have h := largeTypeChecked
  simp only [List.all_eq_true,List.mem_range,decide_eq_true_eq] at h
  rw [(h (residue n) (by omega)).resolve_left (by omega)]
  exact type_family _ _

namespace Orders

theorem iso_dual {u v : Word} (hu : Indecomp u) (hv : Indecomp v) (h : dualRelated u v) :
    Nonempty ((realize u hu.valid).carrierᵒᵈ ≃o (realize v hv.valid).carrier) := by
  let C := canonical u hu.valid
  let D := canonical v hv.valid
  have hu' : C.strip=u := realized _ _
  have hv' : D.strip=v := realized _ _
  have hs := C.strip_rev (by rw [hu'];exact hu)
  rw [hu'] at hs
  rw [Labeling.iso_iff C.rev D (realized_atom v hv).2,hs,hv']
  rcases h with he|he
  · exact Or.inl he
  right
  rw [←he,reflect_dual]
  rfl

theorem one_type (n : ℕ) (hn : 2≤n) (hs : doubled n=false) :
    ∃ w : Word, ∃ hw : w ∈ winners n,
      winners n=[w] ∧ Nonempty ((representative n hn w hw).carrierᵒᵈ ≃o
        (representative n hn w hw).carrier) := by
  have h := type_check n hn
  rw [hs] at h
  obtain ⟨xs,he⟩ : ∃ xs : List Word, winners n = xs := ⟨_,rfl⟩
  cases xs with
  | nil => rw [he] at h;contradiction
  | cons w ws =>
    cases ws with
    | nil =>
      have hw : w ∈ winners n := by simp [he]
      rw [he,typeCheck,decide_eq_true_eq] at h
      have hi := ((all_minima n hn).wins w hw).2.1
      exact ⟨w,hw,he,iso_dual hi hi h⟩
    | cons v vs => rw [he] at h;contradiction

theorem two_types (n : ℕ) (hn : 2≤n) (hs : doubled n=true) :
    ∃ u v : Word, ∃ hu : u ∈ winners n, ∃ hv : v ∈ winners n,
      winners n=[u,v] ∧
      ¬Nonempty ((representative n hn u hu).carrier ≃o (representative n hn v hv).carrier) ∧
      Nonempty ((representative n hn u hu).carrierᵒᵈ ≃o (representative n hn v hv).carrier) := by
  have h := type_check n hn
  rw [hs] at h
  obtain ⟨xs,he⟩ : ∃ xs : List Word, winners n = xs := ⟨_,rfl⟩
  cases xs with
  | nil => rw [he] at h;contradiction
  | cons u us =>
    cases us with
    | nil => rw [he] at h;contradiction
    | cons v vs =>
      cases vs with
      | nil =>
        have hu : u∈winners n := by simp [he]
        have hv : v∈winners n := by simp [he]
        rw [he,typeCheck,decide_eq_true_eq] at h
        have hi := ((all_minima n hn).wins u hu).2.1
        have hj := ((all_minima n hn).wins v hv).2.1
        exact ⟨u,v,hu,hv,he,fun h' => ((representative_iso n hn hu hv).mp h').elim h.1 h.2.1,
          iso_dual hi hj h.2.2⟩
      | cons => rw [he] at h;contradiction



end Orders
end WidthTwo
end

-- SmallPeak.lean
section

namespace WidthTwo
open Ch Paths
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 200000000
set_option maxRecDepth 100000

/-- The listed coordinates are one-based cross-chain indices. The two
eighteen-point words have different internal maximizing pairs. -/
def peakList (n : ℕ) (w : Word) : List (ℕ × ℕ) :=
  let f := (smallEntry n).winners.head? = some w
  let left := (!doubleSmall n) || (decide f == decide (n ≠ 18 ∧ n ≠ 42 ∧ n ≠ 54))
  let right := (!doubleSmall n) || !left
  (if left then [(1,1)] else []) ++
    (if n=8 then [(3,2)] else if n=9 then [(3,2),(3,3)]
       else if n=18 then (if f then [(4,3)] else [(7,6)]) else []) ++
    (if right then [(Paths.bot w, Orders.rightSum w)] else [])

def peakOK (n : ℕ) (w : Word) : Bool :=
  let e := smallEntry n
  (List.range (n+1)).all (fun t =>
    let a := w.take t
    let b := w.drop t
    (List.range (states a)).all (fun i =>
      let m := cut a b i
      let x := Paths.bot a+i
      decide ((min m (total w - m))*e.b=e.a*total w ↔ (x,t+1-x) ∈ peakList n w)))

theorem peakOK_sound {n : ℕ} {w : Word} (hu : n≤56) (hw : Valid w)
    (hb : 0 < (smallEntry n).b) (hc : peakOK n w = true)
    (t i : ℕ) (ht : t≤n) (hi : i<states (w.take t)) :
    minority (total w) (cut (w.take t) (w.drop t) i) = mu n ↔
      (Paths.bot (w.take t)+i,t+1-(Paths.bot (w.take t)+i)) ∈ peakList n w := by
  simp only [peakOK,List.all_eq_true,List.mem_range,decide_eq_true_eq] at hc
  rw [mu,ite_eq_left hu,minority,Entry.value,div_eq_div_iff (by exact_mod_cast hw.total_pos.ne')
    (by exact_mod_cast hb.ne')]
  exact_mod_cast hc t (by omega) i hi

def InteriorPair (w : Word) (a b : ℕ) : Prop :=
  let u := w.take (a+b-1)
  bot u < a ∧ a < bot u + states u

instance (w : Word) (a b : ℕ) : Decidable (InteriorPair w a b) := by
  unfold InteriorPair;infer_instance

def listedOK (n : ℕ) (w : Word) :=
  (peakList n w).all fun p => decide (InteriorPair w p.1 p.2)

def peaksAt (n : ℕ) := decide (0<(smallEntry n).b) &&
  (smallEntry n).winners.all (fun w => peakOK n w && listedOK n w)

theorem peaks2 : peaksAt 2 = true := by decide +kernel
theorem peaks3 : peaksAt 3 = true := by decide +kernel
theorem peaks4 : peaksAt 4 = true := by decide +kernel
theorem peaks5 : peaksAt 5 = true := by decide +kernel
theorem peaks6 : peaksAt 6 = true := by decide +kernel
theorem peaks7 : peaksAt 7 = true := by decide +kernel
theorem peaks8 : peaksAt 8 = true := by decide +kernel
theorem peaks9 : peaksAt 9 = true := by decide +kernel
theorem peaks10 : peaksAt 10 = true := by decide +kernel
theorem peaks11 : peaksAt 11 = true := by decide +kernel
theorem peaks12 : peaksAt 12 = true := by decide +kernel
theorem peaks13 : peaksAt 13 = true := by decide +kernel
theorem peaks14 : peaksAt 14 = true := by decide +kernel
theorem peaks15 : peaksAt 15 = true := by decide +kernel
theorem peaks16 : peaksAt 16 = true := by decide +kernel
theorem peaks17 : peaksAt 17 = true := by decide +kernel
theorem peaks18 : peaksAt 18 = true := by decide +kernel
theorem peaks19 : peaksAt 19 = true := by decide +kernel
theorem peaks20 : peaksAt 20 = true := by decide +kernel
theorem peaks21 : peaksAt 21 = true := by decide +kernel
theorem peaks22 : peaksAt 22 = true := by decide +kernel
theorem peaks23 : peaksAt 23 = true := by decide +kernel
theorem peaks24 : peaksAt 24 = true := by decide +kernel
theorem peaks25 : peaksAt 25 = true := by decide +kernel
theorem peaks26 : peaksAt 26 = true := by decide +kernel
theorem peaks27 : peaksAt 27 = true := by decide +kernel
theorem peaks28 : peaksAt 28 = true := by decide +kernel
theorem peaks29 : peaksAt 29 = true := by decide +kernel
theorem peaks30 : peaksAt 30 = true := by decide +kernel
theorem peaks31 : peaksAt 31 = true := by decide +kernel
theorem peaks32 : peaksAt 32 = true := by decide +kernel
theorem peaks33 : peaksAt 33 = true := by decide +kernel
theorem peaks34 : peaksAt 34 = true := by decide +kernel
theorem peaks35 : peaksAt 35 = true := by decide +kernel
theorem peaks36 : peaksAt 36 = true := by decide +kernel
theorem peaks37 : peaksAt 37 = true := by decide +kernel
theorem peaks38 : peaksAt 38 = true := by decide +kernel
theorem peaks39 : peaksAt 39 = true := by decide +kernel
theorem peaks40 : peaksAt 40 = true := by decide +kernel
theorem peaks41 : peaksAt 41 = true := by decide +kernel
theorem peaks42 : peaksAt 42 = true := by decide +kernel
theorem peaks43 : peaksAt 43 = true := by decide +kernel
theorem peaks44 : peaksAt 44 = true := by decide +kernel
theorem peaks45 : peaksAt 45 = true := by decide +kernel
theorem peaks46 : peaksAt 46 = true := by decide +kernel
theorem peaks47 : peaksAt 47 = true := by decide +kernel
theorem peaks48 : peaksAt 48 = true := by decide +kernel
theorem peaks49 : peaksAt 49 = true := by decide +kernel
theorem peaks50 : peaksAt 50 = true := by decide +kernel
theorem peaks51 : peaksAt 51 = true := by decide +kernel
theorem peaks52 : peaksAt 52 = true := by decide +kernel
theorem peaks53 : peaksAt 53 = true := by decide +kernel
theorem peaks54 : peaksAt 54 = true := by decide +kernel
theorem peaks55 : peaksAt 55 = true := by decide +kernel
theorem peaks56 : peaksAt 56 = true := by decide +kernel

theorem small_peaks_all (n : ℕ) (hl : 2≤n) (hu : n≤56) : peaksAt n = true := by
  interval_cases n
  · exact peaks2
  · exact peaks3
  · exact peaks4
  · exact peaks5
  · exact peaks6
  · exact peaks7
  · exact peaks8
  · exact peaks9
  · exact peaks10
  · exact peaks11
  · exact peaks12
  · exact peaks13
  · exact peaks14
  · exact peaks15
  · exact peaks16
  · exact peaks17
  · exact peaks18
  · exact peaks19
  · exact peaks20
  · exact peaks21
  · exact peaks22
  · exact peaks23
  · exact peaks24
  · exact peaks25
  · exact peaks26
  · exact peaks27
  · exact peaks28
  · exact peaks29
  · exact peaks30
  · exact peaks31
  · exact peaks32
  · exact peaks33
  · exact peaks34
  · exact peaks35
  · exact peaks36
  · exact peaks37
  · exact peaks38
  · exact peaks39
  · exact peaks40
  · exact peaks41
  · exact peaks42
  · exact peaks43
  · exact peaks44
  · exact peaks45
  · exact peaks46
  · exact peaks47
  · exact peaks48
  · exact peaks49
  · exact peaks50
  · exact peaks51
  · exact peaks52
  · exact peaks53
  · exact peaks54
  · exact peaks55
  · exact peaks56

theorem small_peaks {n : ℕ} (hl : 2≤n) (hu : n≤56) {w : Word} (hw : w∈winners n)
    (t i : ℕ) (ht : t≤n) (hi : i<states (w.take t)) :
    minority (total w) (cut (w.take t) (w.drop t) i) = balance w ↔
      (bot (w.take t)+i,t+1-(bot (w.take t)+i)) ∈ peakList n w := by
  obtain ⟨_,hI,hv⟩ := (all_minima n hl).wins w hw
  have hh := small_peaks_all n hl hu
  simp only [peaksAt,List.all_eq_true,Bool.and_eq_true,decide_eq_true_eq] at hh
  rw [winners,ite_eq_left hu] at hw
  rw [hv]
  exact peakOK_sound hu hI.valid hh.1 (hh.2 _ hw).1 t i ht hi


end WidthTwo
end

-- LargePeak.lean
section

namespace WidthTwo
open Ch
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 3000000

def InnerBound (w : Word) : Prop :=
  ∀ a b : Word, w=a++b → 2≤a.length → 2≤b.length → ∀ i,
    minority (total w) (cut a b i) ≤ (34884:ℝ)/100000

theorem AtEnd.inside {m : ℕ} {s : Bool} {w : Word} {z : ℝ}
    (ha : AtEnd m s w z) (hi : Indecomp (full m s w))
    {a b : Word} (he : full m s w = a++b) (ha' : 2≤a.length)
    (hlen : a.length ≤ (stem m).length) (i : ℕ) :
    minority (total (full m s w)) (cut a b i) ≤ (34884:ℝ)/100000 := by
  obtain ⟨x,y,hu,hz,rfl⟩ := ha
  unfold full at hi he ⊢
  rw [List.append_assoc] at hi he ⊢
  obtain ⟨c,hc,rfl⟩ := align he.symm hlen
  cases a with
  | nil => simp at ha'
  | cons d a =>
    change P::trail m = d::(a++c) at hc
    obtain ⟨hd,hc'⟩ := List.cons.inj hc
    subst d
    have hn : a≠[] := by intro h;simp [h] at ha'
    have hh := trail_clean m hz a c hc' hn
    rw [he]
    apply safe_implies (he ▸ hi.valid)
    rw [dual_append,run_append,hu]
    exact hh

theorem total_dual {w : Word} (hi : Indecomp w) (s : Bool) : total (dual s w)=total w := by
  cases s
  · simpa using (total_reflect hi.dualTrue).trans (total_dual_true hi.valid)
  exact total_dual_true hi.valid

theorem InnerBound.dual_of {w : Word} (hw : Indecomp w) (h : InnerBound w) (s : Bool) :
    InnerBound (dual s w) := by
  intro a b he ha hb i
  have hv : Valid (a++b) := he ▸ (hw.dualWord s).valid
  obtain ⟨j,hj⟩ := minor_dual hv s i
  have he' : w = dual s b ++ dual s a := by rw [←dual_append,←he,dual_dual]
  rw [he,hj,←he,total_dual hw]
  exact h _ _ he' (by simpa using hb) (by simpa using ha) j

theorem inner_bound {m : ℕ} {s : Bool} {w : Word} {p r : ℝ}
    (hi : Indecomp (full m s w)) (ha : AtEnd m s w p) (hb : AtEnd m s (dual s w) r)
    (hcenter : rectangle windowSpan (windowSpan.orientBy s) w = true) :
    InnerBound (full m s w) := by
  intro a b he ha' hb' i
  by_cases h₁ : a.length ≤ (stem m).length
  · exact ha.inside hi he ha' h₁ i
  by_cases h₂ : b.length ≤ (stem m).length
  · have hd := hi.dualWord s
    rw [dual_full] at hd
    have hev : Valid (a++b) := he ▸ hi.valid
    obtain ⟨j,hj⟩ := minor_dual hev s i
    have hr : full m s (dual s w) = dual s b ++ dual s a := by rw [← dual_full,he,dual_append]
    rw [he,hj,← he,← total_dual hi s,dual_full]
    exact hb.inside hd hr (by simpa using hb') (by simpa using h₂) j
  have hw : full m s w = stem m ++ (w ++ dual s (stem m)) := List.append_assoc _ _ _
  obtain ⟨i₁,hi₁,hi₂⟩ := align (hw.symm.trans he) (by omega)
  have hlen : i₁.length ≤ w.length := by
    have hr := congrArg List.length hi₂
    simp only [List.length_append,length_dual] at hr
    omega
  obtain ⟨i₂,hw',hb₂⟩ := align hi₂.symm hlen
  have hne : i₁ ≠ [] := by intro heq; simp [hi₁,heq] at h₁
  obtain ⟨_,_,_,hm⟩ := stem_mixed m
  have hc := rectangle_sound hm (hm.orientBy s) hcenter i₁ i₂ hw' hne
  have hh : Safe (run a [1]) (run (dual true b) [1]) := by
    rw [hi₁,hb₂,run_append,dual_append,run_append,dual_twice]
    exact hc
  rw [he]
  exact safe_implies (he ▸ hi.valid) hh i

theorem Template.at_ends {T : Template} (hgood : T.good = true) (m : ℕ) :
    AtEnd m T.swap T.w (T.mat.transpose.score (q m)) ∧
    AtEnd m T.swap (dual T.swap T.w) (T.mat.score (q m)) ∧
    rectangle windowSpan (windowSpan.orientBy T.swap) T.w = true ∧ 0<T.mat.a ∧ T.mat.c≤T.mat.b := by
  simp only [Template.good,Bool.and_eq_true,decide_eq_true_eq] at hgood
  obtain ⟨⟨⟨⟨⟨⟨⟨hlen,hd,hord⟩,hshape⟩,hal⟩,har⟩,hcheck⟩,hcheck'⟩,hrect⟩ := hgood
  obtain ⟨h₁,_,_⟩ := end_from_block hal hcheck hd (by decide) (by norm_num) m
  obtain ⟨h₂,_,_⟩ := end_from_block har hcheck' hd (by decide) (by norm_num) m
  rw [dual_dual] at h₂
  simp only [Block.check,Bool.and_eq_true,decide_eq_true_eq] at hcheck
  exact ⟨h₂,h₁,hrect,hcheck.1.1,hord⟩

theorem Template.inside {T : Template} (hgood : T.good = true) (m : ℕ)
    {w : Word} (hw : w∈T.family m) : InnerBound w := by
  obtain ⟨ha,hb,hc,_⟩ := Template.at_ends hgood m
  have hi := (T.properties hgood m).2.1
  have h₁ := inner_bound hi ha hb hc
  have h₂ := h₁.dual_of hi T.swap
  unfold Template.family at hw
  split at hw
  · rw [List.mem_singleton] at hw;rw [hw];exact h₁
  rw [List.mem_cons,List.mem_singleton] at hw
  rcases hw with rfl|rfl
  · exact h₁
  exact h₂

theorem large_peaks_only_endpoints {n : ℕ} (hn : 57≤n) {w : Word} (hw : w∈winners n)
    {a b : Word} (he : w=a++b) (ha : 2≤a.length) (hb : 2≤b.length) (i : ℕ) :
    minority (total w) (cut a b i) < balance w := by
  have hm := ((all_minima n (by omega)).wins w hw).2.2
  obtain ⟨_,hl,hu⟩ := large_split hn
  rw [winners,ite_eq_right (by omega)] at hw
  rw [hm]
  exact lt_of_le_of_lt (Template.inside (template_good _ hl hu) _ hw _ _ he ha hb i)
    (lt_trans (lt_trans (by norm_num) D_window.1) (mu_strict (by omega) (by omega)))


end WidthTwo
end

-- Endpoints.lean
section

namespace WidthTwo
open Ch Paths
noncomputable section
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 2400000

def frontRate (w : Word) := minority (total w) (cut (w.take 1) (w.drop 1) 1)
def backRate (w : Word) := minority (total w) (cut (w.take (w.length-1)) (w.drop (w.length-1)) 1)

theorem first_P {b : Word} : frontRate (P::b) = minority (total (P::b)) (cut [P] b 1) := rfl

theorem front_reflect {w : Word} (hi : Indecomp w) : frontRate (reflect w) = frontRate w := by
  obtain ⟨b,rfl,_⟩ := hi.first
  have hv : Valid ([P]++b) := hi.valid
  obtain ⟨x,y,he⟩ := two_iff.mp hv.seam
  have ht : total (P::b)=x+y := by
    have hh := (seam_total hv).symm
    rw [he] at hh
    simpa [dot,step,rise] using hh
  have hb : run (dual true (reflect b)) [1] = [y,x] := by
    have hh : dual true (reflect b)=reflect (dual true b) := by simp
    rw [hh,run_reflect_one,he];rfl
  unfold frontRate
  rw [total_reflect hi,ht,reflect_cons]
  change minority (x+y) (cut [P] (reflect b) 1) = minority (x+y) (cut [P] b 1)
  unfold cut minority
  rw [hb,he]
  simp [mass,step,rise,min_comm]

theorem last_M {w : Word} (hi : Indecomp w) : ∃ a, w=a++[M] := by
  obtain ⟨b,hb,_⟩ := hi.dualTrue.first
  refine ⟨dual true b,?_⟩
  have hh := congrArg (dual true) hb
  rw [dual_dual,dual_cons] at hh
  exact hh

theorem back_M (a : Word) :
    backRate (a++[M]) = minority (total (a++[M])) (cut a [M] 1) := by
  unfold backRate
  rw [show (a++[M]).length-1=a.length by simp,List.take_left,List.drop_left]

theorem front_reverse {w : Word} (hi : Indecomp w) (s : Bool) : frontRate (dual s w)=backRate w := by
  have hh : frontRate (dual true w)=backRate w := by
    obtain ⟨a,rfl⟩ := last_M hi
    rw [back_M]
    unfold frontRate
    rw [total_dual_true hi.valid,dual_append]
    change minority _ (cut [P] (dual true a) 1)=_
    unfold cut
    rw [dual_dual,mass_comm]
    rfl
  cases s
  · simpa using (front_reflect hi.dualTrue).trans hh
  exact hh

theorem back_reverse {w : Word} (hi : Indecomp w) (s : Bool) : backRate (dual s w)=frontRate w := by
  rw [←front_reverse (hi.dualWord s) s,dual_dual]

theorem AtEnd.front {m : ℕ} {s : Bool} {w : Word} {z : ℝ} (ha : AtEnd m s w z)
    (hi : Indecomp (full m s w)) : frontRate (full m s w) = h ((f^[m]) z) := by
  obtain ⟨x,y,hu,hz,rfl⟩ := ha
  unfold full at hi ⊢
  rw [List.append_assoc] at hi ⊢
  exact stem_endpoint hi.valid hu hz.1 (by unfold ZBand at hz;omega)

theorem Block.ordered_strict {M : Block} (ha : 0<M.a) (hb : M.c<M.b)
    {z : ℝ} (hz : 0≤z) : M.score z < M.transpose.score z := by
  have h₁ : (0:ℝ)<M.a := by exact_mod_cast ha
  have h₂ : (M.c:ℝ)<M.b := by exact_mod_cast hb
  unfold Block.score Block.transpose
  apply lt_of_lt_of_le (div_lt_div_of_pos_right
    (show (M.c:ℝ)+M.d*z < M.b+M.d*z by linarith) (by positivity))
  exact div_le_div_of_nonneg_left (by positivity) (by positivity)
    (by linarith [mul_le_mul_of_nonneg_right h₂.le hz])

theorem Block.transpose_of_equal {M : Block} (h : M.b=M.c) : M.transpose=M := by
  cases M with
  | mk a b c d =>
    change b=c at h
    subst c
    rfl

theorem matrix_type_checked :
    (List.range 17).all (fun k =>
      let M := (template k).mat
      decide (k=0 ∨ (doubleLarge k = true ↔ M.c < M.b))) = true := by decide +kernel

def PeakProfile (double : Bool) (w : Word) : Prop :=
  if double then
    (frontRate w < balance w ∧ backRate w = balance w) ∨
    (frontRate w = balance w ∧ backRate w < balance w)
  else frontRate w=balance w ∧ backRate w=balance w

theorem PeakProfile.dual_word {w : Word} {d : Bool} (hp : PeakProfile d w) (hi : Indecomp w)
    (s : Bool) : PeakProfile d (dual s w) := by
  unfold PeakProfile at hp ⊢
  rw [front_reverse hi,back_reverse hi,balance_dual hi]
  cases d <;> simp only [Bool.false_eq_true,↓reduceIte] at hp ⊢ <;> tauto

theorem template_profile (k m : ℕ) (hl : 1≤k) (hu : k≤16) :
    PeakProfile (doubleLarge k) ((template k).word m) := by
  let T := template k
  have good : T.good=true := template_good _ hl hu
  obtain ⟨ha,hb,hc,h₁,h₂⟩ := Template.at_ends good m
  obtain ⟨_,hi,he,_⟩ := Template.properties good m
  have hf : frontRate (T.word m)=h ((f^[m]) (T.mat.transpose.score (q m))) := ha.front hi
  have hr : backRate (T.word m)=T.value m := by
    rw [←front_reverse hi T.swap,Template.word,dual_full]
    have hd := hi.dualWord T.swap
    rw [Template.word,dual_full] at hd
    exact hb.front hd
  have ht := matrix_type_checked
  simp only [List.all_eq_true,List.mem_range,decide_eq_true_eq] at ht
  have hh : doubleLarge k = true ↔ T.mat.c<T.mat.b := (ht k (by omega)).resolve_left (by omega)
  change PeakProfile _ (T.word m)
  unfold PeakProfile
  rw [hf,hr,he]
  split
  next hd =>
    have ha' : T.mat.score (q m) < T.mat.transpose.score (q m) :=
      Block.ordered_strict h₁ (hh.mp hd) (by linarith [(q_all m).1])
    have hn : 0 ≤ T.mat.score (q m) := score_nn m hl hu
    exact Or.inl ⟨stem_monotone m hn (le_trans hn ha'.le) ha',rfl⟩
  next hd =>
    have he' : T.mat.b=T.mat.c := le_antisymm (le_of_not_gt (mt hh.mpr hd)) h₂
    have ht' : T.mat.transpose=T.mat := Block.transpose_of_equal he'
    rw [ht']
    exact ⟨rfl,rfl⟩

theorem large_profile {n : ℕ} (hn : 57≤n) {w : Word} (hw : w∈winners n) :
    PeakProfile (doubled n) w := by
  obtain ⟨_,hl,hu⟩ := large_split hn
  rw [winners,ite_eq_right (by omega)] at hw
  rw [doubled,ite_eq_right (by omega)]
  have hh := template_profile _ (cycleNo n) hl hu
  have hi := ((template _).properties (template_good _ hl hu) (cycleNo n)).2.1
  unfold Template.family at hw
  split at hw
  · rw [List.mem_singleton] at hw;rw [hw];exact hh
  rw [List.mem_cons,List.mem_singleton] at hw
  rcases hw with rfl|rfl
  · exact hh
  exact hh.dual_word hi _

namespace Orders.Labeling
variable {α : Type} [PartialOrder α] [Fintype α]

theorem first_pair (C : Labeling α) (hi : Indecomp C.strip) (i : Fin C.p) (j : Fin C.q)
    (h₁ : i.val=0) (h₂ : j.val=0) :
    chance (C.e (.inl i)) (C.e (.inr j)) = frontRate C.strip := by
  obtain ⟨b,hb,_⟩ := hi.first
  rw [←C.chance_equal,Frame.chance_yx,hb,first_P,←hb]
  exact Frame.chance_cut (a:=[P]) (b:=b) hb i j 1 (by simp [h₁,h₂]) (by simp [bot,Ch.left,h₁])

theorem last_pair (C : Labeling α) (hi : Indecomp C.strip) (i : Fin C.p) (j : Fin C.q)
    (h₁ : i.val+1=C.p) (h₂ : j.val+1=C.q) :
    chance (C.e (.inl i)) (C.e (.inr j)) = backRate C.strip := by
  obtain ⟨a,ha⟩ := last_M hi
  have hl : C.strip.length=C.p+C.q := C.frame.corridor.length_word
  have hb := C.sides.1
  rw [ha,List.length_append,List.length_singleton] at hl
  rw [ha,bot_append,bot_singleton] at hb
  change bot a+1=C.p at hb
  rw [←C.chance_equal,Frame.chance_yx,ha,back_M,←ha]
  exact Frame.chance_cut ha i j 1 (by omega) (by omega)

end Orders.Labeling

end
end WidthTwo
end

-- Ordinal.lean
section


/-! An ordinal sum multiplies the number of extensions and takes the
maximum of the balances. This holds for arbitrary valid strips. -/
namespace WidthTwo
open Ch Paths
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1800000
variable {a b w : Word}

theorem Valid.finish (h : Valid w) : run w [1] = [total w] := by
  obtain ⟨n,hn⟩ := List.length_eq_one_iff.mp h.1
  unfold total
  rw [hn]
  rfl

theorem Valid.restart (ha : Valid a) (b : Word) : states (a++b) = states b := by
  unfold states
  rw [run_append]
  exact run_dim b ha.1

theorem Valid.leftPart (h : Valid (a++b)) (hs : states a = 1) : Valid a :=
  ⟨hs,fun x y he => h.2 x (y++b) (by rw [he,List.append_assoc])⟩

theorem Valid.rightPart (h : Valid (a++b)) (hs : states a = 1) : Valid b := by
  have ha := h.leftPart hs
  refine ⟨(ha.restart b).symm.trans h.1,?_⟩
  intro x y he
  change 0 < states x
  rw [← ha.restart x]
  exact h.2 (a++x) y (by rw [he,List.append_assoc])

theorem Valid.append (ha : Valid a) (hb : Valid b) : Valid (a++b) := by
  refine ⟨(ha.restart b).trans hb.1,?_⟩
  intro x y he
  rcases le_total x.length a.length with hl|hl
  · obtain ⟨z,hz,_⟩ := align he.symm hl
    exact ha.2 _ _ hz
  obtain ⟨z,rfl,hz⟩ := align he hl
  change 0 < states (a++z)
  rw [ha.restart]
  exact hb.2 _ _ hz

theorem total_append (ha : Valid a) (hb : Valid b) :
    total (a++b) = total a * total b := by
  rw [← seam_total (ha.append hb),ha.finish,hb.rev.finish,total_dual_true hb]
  simp [dot]

theorem Mix.scaleOne (n : ℕ) : Mix n 0 1 (Span.same [1]) [n] := by
  refine ⟨by decide,⟨rfl,rfl⟩,?_⟩
  intro i
  by_cases hi : i=0
  · subst i;simp [Span.same]
  have hh (j : ℕ) : val [j] i = 0 := val_out (by simp;omega)
  simp [Span.same,hh]

theorem scale_mass (n : ℕ) (z : Word) (v : V) (i : ℕ) :
    mass (run z [n]) v i = n*mass (run z [1]) v i := by
  simpa [Span.along,Span.same] using (((Mix.scaleOne n).along z).mass v i).symm

theorem cut_append_left (hb : Valid b) (x y : Word) (i : ℕ) :
    cut x (y++b) i = total b * cut x y i := by
  unfold cut
  rw [dual_append,run_append,hb.rev.finish,total_dual_true hb,mass_comm,scale_mass,mass_comm]

theorem cut_append_right (ha : Valid a) (x y : Word) (i : ℕ) :
    cut (a++x) y i = total a * cut x y i := by
  unfold cut
  rw [run_append,ha.finish,scale_mass]

theorem minority_mul (m n t : ℕ) (hm : 0 < m) :
    minority (m*n) (m*t) = minority n t := by
  have he : min (m*t) (m*n-m*t) = m*min t (n-t) := by
    rw [←Nat.mul_sub]
    rcases le_total t (n-t) with h|h
    · rw [min_eq_left (Nat.mul_le_mul_left m h),min_eq_left h]
    rw [min_eq_right (Nat.mul_le_mul_left m h),min_eq_right h]
  unfold minority
  rw [he,Nat.cast_mul,Nat.cast_mul]
  exact mul_div_mul_left _ _ (by exact_mod_cast hm.ne')

theorem minority_append_left (hb : Valid b) {x y : Word} (ha : Valid (x++y)) (i : ℕ) :
    minority (total ((x++y)++b)) (cut x (y++b) i) = minority (total (x++y)) (cut x y i) := by
  rw [total_append ha hb,Nat.mul_comm (total (x++y)),cut_append_left hb,minority_mul _ _ _ hb.total_pos]

theorem minority_append_right (ha : Valid a) {x y : Word} (hb : Valid (x++y)) (i : ℕ) :
    minority (total (a++(x++y))) (cut (a++x) y i) = minority (total (x++y)) (cut x y i) := by
  rw [total_append ha hb,cut_append_right ha,minority_mul _ _ _ ha.total_pos]

theorem balance_append (ha : Valid a) (hb : Valid b) :
    balance (a++b) = max (balance a) (balance b) := by
  apply le_antisymm
  · apply balance_le
    intro x y he i
    rcases le_total x.length a.length with hl|hl
    · obtain ⟨z,rfl,rfl⟩ := align he.symm hl
      rw [minority_append_left hb ha]
      exact le_max_of_le_left (minority_le _ _ _)
    obtain ⟨z,rfl,rfl⟩ := align he hl
    rw [minority_append_right ha hb]
    exact le_max_of_le_right (minority_le _ _ _)
  apply max_le
  · apply balance_le
    rintro x y rfl i
    rw [←minority_append_left hb ha, List.append_assoc]
    exact minority_le _ _ _
  apply balance_le
  rintro x y rfl i
  rw [←minority_append_right ha hb,←List.append_assoc]
  exact minority_le _ _ _

/-- A nonempty indecomposable ordinal block, allowing a singleton. -/
def Atom (w : Word) : Prop := Valid w ∧ 0 < w.length ∧
  ∀ a b : Word, w=a++b → a ≠ [] → b ≠ [] → 2 ≤ states a

theorem Atom.indecomp (h : Atom w) (hl : 2 ≤ w.length) : Indecomp w :=
  ⟨hl,h.1.1,h.2.2⟩

theorem Indecomp.atom (h : Indecomp w) : Atom w :=
  ⟨h.valid,lt_of_lt_of_le (by decide) h.1,h.2.2⟩

theorem Atom.internal (h : Atom w) {t : ℕ} (ht : 0<t) (hn : t<w.length) :
    2 ≤ states (w.take t) :=
  h.2.2 (w.take t) (w.drop t) (List.take_append_drop _ _).symm
    (by rw [←List.length_pos_iff,List.length_take];omega)
    (by rw [←List.length_pos_iff,List.length_drop];omega)

theorem Valid.atom_or_split (h : Valid w) (hn : w ≠ []) :
    Atom w ∨ ∃ a b : Word, w = a++b ∧ a ≠ [] ∧ b ≠ [] ∧ Valid a ∧ Valid b := by
  by_cases hs : Atom w
  · exact Or.inl hs
  right
  have hh : ¬∀ a b : Word, w=a++b → a ≠ [] → b ≠ [] → 2 ≤ states a :=
    fun ht => hs ⟨h,List.length_pos_iff.mpr hn,ht⟩
  push Not at hh
  obtain ⟨a,b,rfl,ha,hb,hc⟩ := hh
  have hp : 0<states a := h.2 _ _ rfl
  exact ⟨a,b,rfl,ha,hb,h.leftPart (by omega),h.rightPart (by omega)⟩

def Components (w : Word) (xs : List Word) : Prop :=
  xs.flatten = w ∧ ∀ x ∈ xs, Atom x

theorem Valid.components {w : Word} (h : Valid w) : ∃ xs, Components w xs := by
  suffices ∀ n : ℕ, ∀ u : Word, u.length ≤ n → Valid u → ∃ xs, Components u xs from
    this w.length w le_rfl h
  intro n
  induction n with
  | zero =>
    intro u hl _
    have he := List.length_eq_zero_iff.mp (show u.length=0 by omega)
    exact ⟨[],by simp [Components,he]⟩
  | succ n ih =>
    intro u hl hv
    by_cases hn : u=[]
    · exact ⟨[],by simp [Components,hn]⟩
    rcases hv.atom_or_split hn with hi|⟨a,b,rfl,ha,hb,hx,hy⟩
    · exact ⟨[u],by simp [Components,hi]⟩
    have h₁ := List.length_pos_iff.mpr ha
    have h₂ := List.length_pos_iff.mpr hb
    rw [List.length_append] at hl
    obtain ⟨xs,hxs,hU⟩ := ih a (by omega) hx
    obtain ⟨ys,hys,hV⟩ := ih b (by omega) hy
    refine ⟨xs++ys,by simp [hxs,hys],?_⟩
    intro x xmem
    exact (List.mem_append.mp xmem).elim (hU x) (hV x)

theorem valid_nil : Valid [] := by
  refine ⟨rfl,?_⟩
  intro a b he
  have h := List.append_eq_nil_iff.mp he.symm
  rw [h.1];decide

theorem valid_flatten {xs : List Word} (h : ∀ x ∈ xs, Atom x) : Valid xs.flatten := by
  induction xs with
  | nil => exact valid_nil
  | cons x xs ih =>
    rw [List.flatten_cons]
    exact (h x (by simp)).1.append (ih (fun z hz => h z (by simp [hz])))

theorem balance_nonneg (w : Word) : 0 ≤ balance w := by
  have h := minority_le [] w 0
  simpa [minority,cut,mass] using h

theorem balance_nil : balance [] = 0 := by
  refine le_antisymm (balance_le ?_) (balance_nonneg _)
  intro a b he i
  obtain ⟨rfl,rfl⟩ := List.append_eq_nil_iff.mp he.symm
  cases i <;> simp [minority,total,cut,mass]

theorem Components.bound {xs : List Word} (h : Components w xs) {z : ℝ} (hz : 0 ≤ z) :
    balance w ≤ z ↔ ∀ x ∈ xs, balance x ≤ z := by
  obtain ⟨rfl,h⟩ := h
  induction xs with
  | nil => simp [balance_nil,hz]
  | cons x xs ih =>
    have ha := h x (by simp)
    have hs := fun y hy => h y (List.mem_cons_of_mem _ hy)
    rw [List.flatten_cons,balance_append ha.1 (valid_flatten hs),max_le_iff,ih hs]
    simp

theorem Components.le {xs : List Word} (h : Components w xs) {x : Word} (hx : x ∈ xs) :
    balance x ≤ balance w := (h.bound (balance_nonneg w)).mp le_rfl x hx

theorem Components.unique {xs ys : List Word} (h : Components w xs)
    (k : Components w ys) : xs=ys := by
  have he : xs.flatten = ys.flatten := h.1.trans k.1.symm
  have hx := h.2
  have hy := k.2
  clear h k
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => rfl
    | cons y ys =>
      have hp := (hy y (by simp)).2.1
      have := congrArg List.length he
      simp only [List.flatten_cons,List.length_append,List.flatten_nil,List.length_nil] at this
      omega
  | cons x xs ih =>
    have ha := hx x (by simp)
    cases ys with
    | nil =>
      have hp := ha.2.1
      have := congrArg List.length he
      simp only [List.flatten_cons,List.length_append,List.flatten_nil,List.length_nil] at this
      omega
    | cons y ys =>
      have hb := hy y (by simp)
      rw [List.flatten_cons,List.flatten_cons] at he
      have aux (u v l r : Word) (hu : Atom u) (hv : Atom v) (he : u++l=v++r)
          (hl : u.length≤v.length) : u=v := by
        obtain ⟨z,rfl,_⟩ := align he hl
        by_cases hn : z=[]
        · simp [hn]
        have hh := hv.2.2 u z rfl (List.length_pos_iff.mp hu.2.1) hn
        have hlen : states u=1 := hu.1.1
        omega
      have heq : x=y := (le_total x.length y.length).elim
        (aux _ _ _ _ ha hb he) (fun hl => (aux _ _ _ _ hb ha he.symm hl).symm)
      subst y
      congr 1
      apply ih
      all_goals first
        | exact List.append_cancel_left he
        | exact fun z hz => hx z (List.mem_cons_of_mem _ hz)
        | exact fun z hz => hy z (List.mem_cons_of_mem _ hz)

end WidthTwo
end

-- Ranks.lean
section



namespace WidthTwo.Orders
open Ch Paths Finset
open scoped Classical
set_option maxHeartbeats 2200000
set_option linter.unusedSimpArgs false
variable {p q : ℕ}

namespace Frame
def Before (a b : ℕ) : Label p q → Prop :=
  Sum.elim (fun i => i.val<a) (fun j => j.val<b)

theorem before_cut {P : Frame p q} {t : ℕ} (hn : t ≤ p+q)
    (hs : P.corridor.x t + P.corridor.y t = t) :
    ∀ x y, Before (P.corridor.x t) (P.corridor.y t) x →
      ¬Before (P.corridor.x t) (P.corridor.y t) y → P.rel x y := by
  let a := P.corridor.x t
  let b := P.corridor.y t
  change a+b=t at hs
  have ha : a≤p := (floor_bounds P.xy (t:=t) (by omega)).2.1
  have hb : b≤q := (floor_bounds P.yx (t:=t) (by omega)).2.1
  intro x y hx hy
  cases x with
  | inl i =>
    change i.val<a at hx
    cases y with
    | inl j =>
      change ¬j.val<a at hy
      exact show i≤j by omega
    | inr j =>
      change ¬j.val<b at hy
      let u : Fin p := ⟨a-1,by omega⟩
      let v : Fin q := ⟨b,by omega⟩
      have hc : P.xy u v := by
        rw [crosses P.left,show u.val+v.val+1=t by dsimp [u,v];omega]
        change u.val < a
        dsimp [u];omega
      exact P.left (show i.val ≤ a-1 by omega) (show b ≤ j.val by omega) hc
  | inr j =>
    change j.val<b at hx
    cases y with
    | inl i =>
      change ¬i.val<a at hy
      let u : Fin q := ⟨b-1,by omega⟩
      let v : Fin p := ⟨a,by omega⟩
      have hc : P.yx u v := by
        rw [crosses P.right,show u.val+v.val+1=t by dsimp [u,v];omega]
        change u.val < b
        dsimp [u];omega
      exact P.right (show j.val ≤ b-1 by omega) (show a ≤ i.val by omega) hc
    | inr i =>
      change ¬i.val<b at hy
      exact show j≤ i by omega

theorem cut_before {P : Frame p q} {I : Label p q → Prop}
    (hI : ∀ x y, I x → ¬I y → P.rel x y) :
    ∃ a b : ℕ, a≤p ∧ b≤q ∧ (∀ u, I u ↔ Before a b u) ∧
      P.corridor.x (a+b) + P.corridor.y (a+b) = a+b := by
  have hX (i j : Fin p) (hle : i≤j) (h : I (.inl j)) : I (.inl i) := by
    by_contra hn
    have hh : j≤ i := hI _ _ h hn
    exact hn ((le_antisymm hh hle) ▸ h)
  have hY (i j : Fin q) (hle : i≤j) (h : I (.inr j)) : I (.inr i) := by
    by_contra hn
    have hh : j≤ i := hI _ _ h hn
    exact hn ((le_antisymm hh hle) ▸ h)
  obtain ⟨a,ha,hax⟩ := initial_naturals (fun i => I (.inl i)) hX
  obtain ⟨b,hb,hby⟩ := initial_naturals (fun j => I (.inr j)) hY
  have hlu : a ≤ P.corridor.x (a+b) := by
    by_cases he : b=q
    · have hh := (gate_floor P.xy (a+b)).1
      change a ≤ floorAt P.xy (a+b);omega
    by_cases hz : a=0
    · omega
    let i : Fin p := ⟨a-1,by omega⟩
    let j : Fin q := ⟨b,by omega⟩
    have hc : P.xy i j := hI _ _ ((hax i).mpr (by dsimp [i];omega))
      (mt (hby j).mp (by simp [j]))
    rw [crosses P.left,show i.val+j.val+1=a+b by dsimp [i,j];omega] at hc
    change a ≤ floorAt P.xy (a+b)
    dsimp [i] at hc;omega
  have hlv : b ≤ P.corridor.y (a+b) := by
    by_cases he : a=p
    · have hh := (gate_floor P.yx (a+b)).1
      change b ≤ floorAt P.yx (a+b);omega
    by_cases hz : b=0
    · omega
    let i : Fin q := ⟨b-1,by omega⟩
    let j : Fin p := ⟨a,by omega⟩
    have hc : P.yx i j := hI _ _ ((hby i).mpr (by dsimp [i];omega))
      (mt (hax j).mp (by simp [j]))
    rw [crosses P.right,show i.val+j.val+1=a+b by dsimp [i,j];omega] at hc
    change b ≤ floorAt P.yx (a+b)
    dsimp [i] at hc;omega
  exact ⟨a,b,ha,hb,(by rintro (i|j);exact hax i;exact hby j),
    le_antisymm (P.corridor.fits _ (by omega)) (Nat.add_le_add hlu hlv)⟩
end Frame

/-- A cut of prescribed order, including the empty and entire initial
segments. This definition uses the order relation only. -/
def OrdinalRank (α : Type) [PartialOrder α] (t : ℕ) :=
  ∃ I : Finset α, I.card=t ∧ ∀ x ∈ I, ∀ y ∉ I, x≤y

def Consecutive (α : Type) [PartialOrder α] (i j : ℕ) : Prop :=
  i<j ∧ OrdinalRank α i ∧ OrdinalRank α j ∧
    ∀ t, i<t → t<j → ¬OrdinalRank α t

/-- The indecomposable summands are precisely the successive differences
of ordinal initial segments. In width at most two the only order-three
indecomposable has one strict pair. -/
def Pagoda (α : Type) [PartialOrder α] : Prop :=
  ∀ i j, Consecutive α i j → j-i=1 ∨ j-i=3

variable {α : Type} [PartialOrder α] [Fintype α]

theorem ordinalRank_bound {t : ℕ} (h : OrdinalRank α t) : t ≤ Fintype.card α := by
  obtain ⟨I,rfl,_⟩ := h
  exact I.card_le_univ

namespace Labeling

def indexMap {a b p q : ℕ} (ha : a≤p) (hb : b≤q) : Label a b → Label p q :=
  Sum.map (Fin.castLE ha) (Fin.castLE hb)

theorem index_inj {a b p q : ℕ} {ha : a≤p} {hb : b≤q} : Function.Injective (indexMap ha hb) := by
  rintro (i|j) (k|l) h <;> simp [indexMap] at h ⊢
  · exact Fin.ext (congrArg Fin.val h)
  exact Fin.ext (congrArg Fin.val h)

theorem index_image {a b p q : ℕ} {ha : a≤p} {hb : b≤q}
    (u : Label p q) : Frame.Before a b u ↔ ∃ i, indexMap ha hb i = u := by
  cases u with
  | inl i =>
    constructor
    · intro h;exact ⟨.inl ⟨i.val,h⟩,rfl⟩
    rintro ⟨(k|l),h⟩ <;> simp [indexMap] at h
    subst i;exact k.isLt
  | inr j =>
    constructor
    · intro h;exact ⟨.inr ⟨j.val,h⟩,rfl⟩
    rintro ⟨(k|l),h⟩ <;> simp [indexMap] at h
    subst j;exact l.isLt

omit [Fintype α] in
theorem initial_card (C : Labeling α) {a b : ℕ} (ha : a≤C.p) (hb : b≤C.q)
    (I : Finset α) (hI : ∀ u, C.e u ∈ I ↔ Frame.Before a b u) : I.card=a+b := by
  have he : (univ : Finset (Label a b)).card = I.card := by
    apply card_bij (fun i _ => C.e (indexMap ha hb i))
    · intro i _;rw [hI];exact (index_image (ha:=ha) (hb:=hb) _).mpr ⟨i,rfl⟩
    · exact fun _ _ _ _ he => index_inj (C.e.injective he)
    intro x hx
    obtain ⟨u,rfl⟩ := C.e.surjective x
    obtain ⟨i,rfl⟩ := (index_image (ha:=ha) (hb:=hb) u).mp ((hI u).mp hx)
    exact ⟨i,mem_univ _,rfl⟩
  simpa [Label] using he.symm

theorem ordinalRank_iff (C : Labeling α) {t : ℕ} (ht : t≤C.strip.length) :
    OrdinalRank α t ↔ states (C.strip.take t) = 1 := by
  have hn : t≤C.p+C.q := by rwa [← C.card,← C.length]
  have hc := (C.frame.corridor.limits hn).2.2
  change states (C.strip.take t) + C.frame.corridor.x t + C.frame.corridor.y t = t+1 at hc
  constructor
  · rintro ⟨I,hcI,hI⟩
    have hh (u v : Label C.p C.q) (hu : C.e u ∈ I) (hv : C.e v ∉ I) :
        C.frame.rel u v := (C.lab_rel _ _).mpr (hI _ hu _ hv)
    obtain ⟨a,b,ha,hb,he,hg⟩ := Frame.cut_before hh
    have ht' : a+b=t := (C.initial_card ha hb I he).symm.trans hcI
    rw [ht'] at hg
    omega
  intro hs
  let a := C.frame.corridor.x t
  let b := C.frame.corridor.y t
  have ha : a≤C.p := (floor_bounds C.frame.xy hn).2.1
  have hb : b≤C.q := (floor_bounds C.frame.yx (t:=t) (by omega)).2.1
  have hab : a+b=t := by dsimp [a,b];omega
  let I := univ.filter (fun x => Frame.Before a b (C.e.symm x))
  have hI (u : Label C.p C.q) : C.e u ∈ I ↔ Frame.Before a b u := by simp [I]
  refine ⟨I,(C.initial_card ha hb I hI).trans hab,?_⟩
  intro x hx y hy
  obtain ⟨u,rfl⟩ := C.e.surjective x
  obtain ⟨v,rfl⟩ := C.e.surjective y
  exact (C.lab_rel _ _).mp (Frame.before_cut (P:=C.frame) hn hab _ _
    ((hI u).mp hx) (mt (hI v).mpr hy))

end Labeling
end WidthTwo.Orders
end

-- Gaps.lean
section

namespace WidthTwo
open Ch Paths
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 2600000

def Gap (w : Word) (i j : ℕ) : Prop :=
  i<j ∧ j≤w.length ∧ states (w.take i) = 1 ∧ states (w.take j)=1 ∧
    ∀ t, i<t → t<j → states (w.take t) ≠ 1

theorem take_follow (a b : Word) (k : ℕ) :
    (a++b).take (a.length+k) = a ++ b.take k := by
  induction a with
  | nil => simp
  | cons c a ih =>
    simp only [List.length_cons,Nat.succ_add,List.cons_append,List.take_succ_cons,ih]

theorem states_after {a : Word} (ha : Valid a) (b : Word) {t : ℕ} (ht : a.length ≤ t) :
    states ((a++b).take t) = states (b.take (t-a.length)) := by
  conv => lhs; rw [show t = a.length + (t-a.length) by omega]
  rw [take_follow,ha.restart]

theorem gap_cons {x : Word} (hx : Atom x) (w : Word) (i j : ℕ) :
    Gap (x++w) i j ↔
    (i=0 ∧ j=x.length) ∨ ∃ u v, i=x.length+u ∧ j=x.length+v ∧ Gap w u v := by
  have hp := hx.2.1
  have full : states ((x++w).take x.length) = 1 := by rw [List.take_left];exact hx.1.1
  have internal (t : ℕ) (h₀ : 0<t) (ht : t<x.length) :
      states ((x++w).take t) ≠ 1 := by
    rw [List.take_append_of_le_length ht.le]
    have := hx.internal h₀ ht
    omega
  constructor
  · rintro ⟨hl,hu,hi,hj,hg⟩
    rw [List.length_append] at hu
    by_cases hm : i<x.length
    · left
      have hi₀ : i=0 := by by_contra hh; exact internal i (by omega) hm hi
      have hjL : x.length ≤ j := by by_contra! hh;exact internal j (by omega) hh hj
      have hjR : j≤x.length := by by_contra! hh;exact hg _ hm hh full
      exact ⟨hi₀,by omega⟩
    right
    rw [states_after hx.1 w (show x.length≤ i by omega)] at hi
    rw [states_after hx.1 w (show x.length≤j by omega)] at hj
    refine ⟨i-x.length,j-x.length,by omega,by omega,by omega,by omega,hi,hj,?_⟩
    intro t ht₁ ht₂ ht
    apply hg (x.length+t) (by omega) (by omega)
    rw [take_follow,hx.1.restart,ht]
  rintro (⟨rfl,rfl⟩|⟨u,v,rfl,rfl,hl,hu,hi,hj,hg⟩)
  · exact ⟨hp,by simp,rfl,full,internal⟩
  refine ⟨by omega,by rw [List.length_append];omega,?_,?_,?_⟩
  · rw [take_follow,hx.1.restart,hi]
  · rw [take_follow,hx.1.restart,hj]
  intro t ht₁ ht₂
  rw [states_after hx.1 w (by omega)]
  exact hg _ (by omega) (by omega)

theorem Components.gaps {w : Word} {xs : List Word} (h : Components w xs) (n : ℕ) :
    (∃ i j, Gap w i j ∧ j-i=n) ↔ ∃ x ∈ xs, x.length=n := by
  obtain ⟨rfl,h⟩ := h
  induction xs with
  | nil =>
    constructor
    · rintro ⟨i,j,⟨hh,hu,_⟩,_⟩
      simp at hu
      omega
    simp
  | cons x xs ih =>
    have hx := h x (by simp)
    have hs : ∀ y ∈ xs, Atom y := fun y hy => h _ (List.mem_cons_of_mem _ hy)
    rw [List.flatten_cons]
    constructor
    · rintro ⟨i,j,hg,he⟩
      rcases (gap_cons hx _ _ _).mp hg with (⟨rfl,rfl⟩|⟨u,v,rfl,rfl,hg'⟩)
      · exact ⟨x,by simp,by omega⟩
      obtain ⟨y,hy,hl⟩ := (ih hs).mp ⟨u,v,hg',by omega⟩
      exact ⟨y,List.mem_cons_of_mem _ hy,hl⟩
    rintro ⟨y,hy,hl⟩
    rcases List.mem_cons.mp hy with he|he
    · subst y
      exact ⟨0,x.length,(gap_cons hx _ _ _).mpr (Or.inl ⟨rfl,rfl⟩),by omega⟩
    obtain ⟨u,v,hg,he⟩ := (ih hs).mpr ⟨_,he,hl⟩
    exact ⟨x.length+u,x.length+v,(gap_cons hx _ _ _).mpr
      (Or.inr ⟨_,_,rfl,rfl,hg⟩),by omega⟩

def Essential (w : Word) := 2 ≤ w.length ∧ w.length ≠ 3

namespace Orders.Labeling
variable {α : Type} [PartialOrder α] [Fintype α]

theorem consecutive_iff (C : Labeling α) (i j : ℕ) :
    Consecutive α i j ↔ Gap C.strip i j := by
  constructor
  · rintro ⟨hl,hi,hj,hg⟩
    have hu : j ≤ C.strip.length := by rw [C.length]; exact ordinalRank_bound hj
    exact ⟨hl,hu,(C.ordinalRank_iff (by omega)).mp hi,(C.ordinalRank_iff hu).mp hj,
      fun t h₁ h₂ he => hg t h₁ h₂ ((C.ordinalRank_iff (by omega)).mpr he)⟩
  rintro ⟨hl,hu,hi,hj,hg⟩
  exact ⟨hl,(C.ordinalRank_iff (by omega)).mpr hi,(C.ordinalRank_iff hu).mpr hj,
    fun t h₁ h₂ he => hg t h₁ h₂ ((C.ordinalRank_iff (by omega)).mp he)⟩

theorem nonpagoda_iff (C : Labeling α) {xs : List Word} (h : Components C.strip xs) :
    ¬ Pagoda α ↔ ∃ x ∈ xs, Essential x := by
  constructor
  · intro hn
    unfold Pagoda at hn
    push Not at hn
    obtain ⟨i,j,hg,h₁,h₃⟩ := hn
    obtain ⟨x,hx,hl⟩ := (h.gaps (j-i)).mp ⟨_,_,(C.consecutive_iff _ _).mp hg,rfl⟩
    have := hg.1
    exact ⟨_,hx,by unfold Essential;omega⟩
  rintro ⟨x,hx,hl,hne⟩ hp
  obtain ⟨i,j,hg,he⟩ := (h.gaps x.length).mpr ⟨_,hx,rfl⟩
  have hh := hp i j ((C.consecutive_iff _ _).mpr hg)
  omega

theorem width_of_gap (C : Labeling α) {i j : ℕ} (hg : Gap C.strip i j)
    (hl : 2 ≤ j-i) : WidthExactlyTwo α := by
  apply C.exact_iff.mpr
  intro hh
  have hn : i+1≤C.p+C.q := by
    have h := hg.2.1
    rw [C.length,C.card] at h;omega
  have hh' := Frame.full_sum hh hn
  have hc := (C.frame.corridor.limits hn).2.2
  apply hg.2.2.2.2 (i+1) (by omega) (by omega)
  change states (C.frame.corridor.word.take (i+1)) = 1
  omega

theorem width_of_nonpagoda (C : Labeling α) (hn : ¬Pagoda α) : WidthExactlyTwo α := by
  unfold Pagoda at hn
  push Not at hn
  obtain ⟨i,j,hg,h₁,h₃⟩ := hn
  have := hg.1
  exact C.width_of_gap ((C.consecutive_iff _ _).mp hg) (by omega)

end Orders.Labeling
end WidthTwo
end

-- Sums.lean
section


/-! A direct realization of word concatenation as an ordinal sum.
This is also used to count unlabelled minimizers. -/
namespace WidthTwo.Orders
open Ch Paths Finset
open scoped Classical
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 2500000
noncomputable section
variable {α β γ A B G : Type} [PartialOrder α] [PartialOrder β] [PartialOrder γ]
  [PartialOrder A] [PartialOrder B] [PartialOrder G]

/-- An explicit isomorphism to an ordinal sum with specified summands. -/
structure SumOrder (α β γ : Type) [PartialOrder α] [PartialOrder β] [PartialOrder γ] where
  e : α ⊕ β ≃ γ
  ll : ∀ x y : α, e (.inl x) ≤ e (.inl y) ↔ x≤y
  rr : ∀ x y : β, e (.inr x) ≤ e (.inr y) ↔ x≤y
  lr : ∀ x y, e (.inl x) < e (.inr y)

theorem SumOrder.congr (S : SumOrder α β γ) (T : SumOrder A B G)
    (f : α ≃o A) (g : β ≃o B) : Nonempty (γ ≃o G) := by
  let e := Equiv.sumCongr f.toEquiv g.toEquiv
  have hh (i j : α ⊕ β) : T.e (e i) ≤ T.e (e j) ↔ S.e i ≤ S.e j := by
    cases i with
    | inl x =>
      cases j with
      | inl y => exact (T.ll (f x) (f y)).trans (f.le_iff_le.trans (S.ll _ _).symm)
      | inr y => exact iff_of_true (T.lr (f x) (g y)).le (S.lr _ _).le
    | inr x =>
      cases j with
      | inl y => exact iff_of_false (not_le_of_gt (T.lr (f y) (g x))) (not_le_of_gt (S.lr _ _))
      | inr y => exact (T.rr (g x) (g y)).trans (g.le_iff_le.trans (S.rr _ _).symm)
  refine ⟨⟨S.e.symm.trans (e.trans T.e),?_⟩⟩
  intro x y
  change T.e (e (S.e.symm x)) ≤ T.e (e (S.e.symm y)) ↔ x ≤ y
  rw [hh,S.e.apply_symm_apply,S.e.apply_symm_apply]

theorem sum_order_of [Fintype α] [Fintype β] [Fintype γ]
    (f : α → γ) (g : β → γ) (hf : ∀ x y, f x ≤ f y ↔ x≤y)
    (hg : ∀ x y, g x ≤ g y ↔ x≤y) (hfg : ∀ x y, f x < g y)
    (hc : Fintype.card α + Fintype.card β = Fintype.card γ) :
    Nonempty (SumOrder α β γ) := by
  let u : α ⊕ β → γ := Sum.elim f g
  have hi : Function.Injective u := by
    rintro (x|x) (y|y) h
    · exact congrArg Sum.inl (le_antisymm ((hf x y).mp h.le) ((hf y x).mp h.ge))
    · exact ((hfg x y).ne h).elim
    · exact ((hfg y x).ne h.symm).elim
    exact congrArg Sum.inr (le_antisymm ((hg x y).mp h.le) ((hg y x).mp h.ge))
  let e : α ⊕ β ≃ γ := Fintype.equivOfCardEq (by rw [Fintype.card_sum,hc])
  have hs : Function.Surjective (e.symm ∘ u) := Finite.surjective_of_injective (e.symm.injective.comp hi)
  have surj : Function.Surjective u := by
    intro z
    obtain ⟨x,hx⟩ := hs (e.symm z)
    exact ⟨x,e.symm.injective hx⟩
  exact ⟨⟨Equiv.ofBijective u ⟨hi,surj⟩,hf,hg,hfg⟩⟩

namespace Labeling
variable {a b c : Word}

theorem counts (C : Labeling α) (he : C.strip = a++b++c) :
    bot a+bot b+bot c=C.p ∧ rightSum a+rightSum b+rightSum c=C.q := by
  have h := C.sides
  rw [he,bot_append,bot_append,rightSum_append,rightSum_append] at h
  exact h

def localX (C : Labeling α) (he : C.strip = a++b++c) (i : Fin (bot b)) : Fin C.p :=
  ⟨bot a+i.val,by have := (C.counts he).1;omega⟩

def localY (C : Labeling α) (he : C.strip = a++b++c) (j : Fin (rightSum b)) : Fin C.q :=
  ⟨rightSum a+j.val,by have := (C.counts he).2;omega⟩

def offset (C : Labeling α) (he : C.strip = a++b++c) :
    Label (bot b) (rightSum b) → Label C.p C.q := Sum.map (C.localX he) (C.localY he)

def segment (C : Labeling α) (he : C.strip = a++b++c) (hb : Valid b)
    (x : (realize b hb).carrier) : α :=
  C.e (C.offset he (Points.name (P:=(asCorridor b hb).frame) x))

theorem offset_xy (C : Labeling α) (he : C.strip=a++b++c) (ha : Valid a) (hb : Valid b)
    (i : Fin (bot b)) (j : Fin (rightSum b)) :
    C.frame.xy (C.localX he i) (C.localY he j) ↔ (asCorridor b hb).frame.xy i j := by
  rw [C.xcuts]
  change bot a+i.val < bot (C.strip.take (bot a+i.val+(rightSum a+j.val)+1)) ↔
    i.val < bot (b.take (i.val+j.val+1))
  have hx := endpoints ha
  have hy := endpoints hb
  rw [show bot a+i.val+(rightSum a+j.val)+1 = a.length+(i.val+j.val+1) by omega,
    he,List.append_assoc,take_follow,List.take_append_of_le_length (by omega),bot_append]
  omega

theorem offset_yx (C : Labeling α) (he : C.strip=a++b++c) (ha : Valid a) (hb : Valid b)
    (j : Fin (rightSum b)) (i : Fin (bot b)) :
    C.frame.yx (C.localY he j) (C.localX he i) ↔ (asCorridor b hb).frame.yx j i := by
  rw [C.ycuts]
  change rightSum a+j.val < rightSum (C.strip.take (rightSum a+j.val+(bot a+i.val)+1)) ↔
    j.val < rightSum (b.take (j.val+i.val+1))
  have hx := endpoints ha
  have hy := endpoints hb
  rw [show rightSum a+j.val+(bot a+i.val)+1 = a.length+(j.val+i.val+1) by omega,
    he,List.append_assoc,take_follow,List.take_append_of_le_length (by omega),rightSum_append]
  omega

theorem segment_rel (C : Labeling α) (he : C.strip=a++b++c) (ha : Valid a) (hb : Valid b) :
    ∀ x y, C.segment he hb x ≤ C.segment he hb y ↔ x≤y := by
  intro x y
  unfold segment
  rw [←C.lab_rel]
  change Points (asCorridor b hb).frame at x y
  change C.frame.rel (C.offset he x.name) (C.offset he y.name) ↔
    (asCorridor b hb).frame.rel x.name y.name
  obtain ⟨x⟩ := x
  obtain ⟨y⟩ := y
  cases x with
  | inl i =>
    cases y with
    | inl j => change bot a+i.val ≤ bot a+j.val ↔ i≤j;omega
    | inr j => exact C.offset_xy he ha hb i j
  | inr i =>
    cases y with
    | inl j => exact C.offset_yx he ha hb i j
    | inr j => change rightSum a+i.val ≤ rightSum a+j.val ↔ i≤j;omega

theorem seam_strict (C : Labeling α) (he : C.strip=a++b) (ha : Valid a)
    (i j : Label C.p C.q) (hi : Frame.Before (bot a) (rightSum a) i)
    (hj : ¬Frame.Before (bot a) (rightSum a) j) : C.e i < C.e j := by
  have ht : a.length≤C.p+C.q := by
    have hh : C.strip.length=C.p+C.q := C.frame.corridor.length_word
    rw [he,List.length_append] at hh;omega
  obtain ⟨hx,hy,_⟩ := C.frame.corridor.limits ht
  change bot (C.strip.take a.length)=_ at hx
  change rightSum (C.strip.take a.length)=_ at hy
  rw [he,List.take_left] at hx hy
  have hcut := Frame.before_cut (P:=C.frame) ht (by rw [←hx,←hy,endpoints ha])
  rw [←hx,←hy] at hcut
  apply lt_of_le_of_ne ((C.lab_rel _ _).mp (hcut _ _ hi hj))
  exact fun h => hj (C.e.injective h ▸ hi)

theorem sum_order [Fintype α] (C : Labeling α) (he : C.strip=a++b) (ha : Valid a) (hb : Valid b) :
    Nonempty (SumOrder (realize a ha).carrier (realize b hb).carrier α) := by
  have h₁ : C.strip=[]++a++b := he
  have h₂ : C.strip=a++b++[] := by rw [List.append_nil,he]
  apply sum_order_of (C.segment h₁ ha) (C.segment h₂ hb)
    (C.segment_rel h₁ valid_nil ha) (C.segment_rel h₂ ha hb)
  · intro x y
    apply C.seam_strict he ha
    · change Points (asCorridor a ha).frame at x
      obtain ⟨u|v⟩ := x
      · change bot [] + u.val < bot a
        simpa [bot] using u.isLt
      change rightSum [] + v.val < rightSum a
      simpa [rightSum] using v.isLt
    change Points (asCorridor b hb).frame at y
    obtain ⟨u|v⟩ := y
    · change ¬bot a+u.val < bot a;omega
    change ¬rightSum a+v.val < rightSum a;omega
  rw [realized_card,realized_card,←C.length,he,List.length_append]

end Labeling

theorem append_isomorphic {a b c d : Word} (ha : Valid a) (hb : Valid b)
    (hc : Valid c) (hd : Valid d)
    (hu : Nonempty ((realize a ha).carrier ≃o (realize c hc).carrier))
    (hv : Nonempty ((realize b hb).carrier ≃o (realize d hd).carrier)) :
    Nonempty ((realize (a++b) (ha.append hb)).carrier ≃o
      (realize (c++d) (hc.append hd)).carrier) := by
  obtain ⟨S⟩ := (canonical _ (ha.append hb)).sum_order (realized _ _) ha hb
  obtain ⟨T⟩ := (canonical _ (hc.append hd)).sum_order (realized _ _) hc hd
  obtain ⟨e⟩ := hu
  obtain ⟨f⟩ := hv
  exact S.congr T e f

end
end WidthTwo.Orders
end

-- NonPagoda.lean
section




namespace WidthTwo
open Ch
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 2800000

variable {w : Word} {xs : List Word} {n t : ℕ}

theorem third_below : (1:ℝ)/3 < D := lt_trans (by norm_num) D_window.1
theorem nu_strict (hn : 2≤n) : D < nu n := mu_strict (record_all hn).lo (record_all hn).ne

theorem nu_positive (hn : 2≤n) : 0 ≤ nu n :=
  le_trans (by norm_num) (le_trans third_below.le (nu_strict hn).le)

theorem Atom.three (hi : Atom w) (hl : w.length=3) : w=[P,L,M] ∨ w=[P,R,M] := by
  have ha := hi.indecomp (by omega)
  obtain ⟨b,rfl,hb⟩ := ha.first
  cases b with
  | nil => contradiction
  | cons c b =>
    have he : b.length=1 := by simpa using hl
    obtain ⟨d,rfl⟩ := List.length_eq_one_iff.mp he
    have h₁ := ha.2.1
    have h₂ := ha.2.2 [P,c] [d] rfl (by simp) (by simp)
    cases c <;> cases d <;> first
      | exact Or.inl rfl
      | exact Or.inr rfl
      | exact (absurd h₁ (by decide))
      | exact (absurd h₂ (by decide))

theorem Atom.value_three (hi : Atom w) (hl : w.length=3) : balance w = 1/3 := by
  have hh : mu 3 = 1/3 := by norm_num [mu,smallEntry,E3,Entry.value]
  rw [←hh, (all_minima 3 (by decide)).iff hl (hi.indecomp (by omega))]
  rcases hi.three hl with rfl|rfl <;> decide +kernel

theorem Atom.value_one (hi : Atom w) (hl : w.length=1) : balance w=0 := by
  apply le_antisymm _ (balance_nonneg _)
  apply balance_le
  intro a b he i
  subst w
  have hs : (run a [1]).length=1 := by
    by_cases ha : a=[]
    · rw [ha];rfl
    have hb : b=[] := by
      have hn := List.length_pos_iff.mpr ha
      rw [List.length_append] at hl
      exact List.length_eq_zero_iff.mp (by omega)
    rw [hb,List.append_nil] at hi
    exact hi.1.1
  by_cases ht : i=0
  · simp [ht,minority,cut,mass]
  have hc : cut a b i = total (a++b) := by
    unfold cut
    rw [←below_nat,below_high _ _ (by omega),seam_total hi.1]
  simp [minority,hc]

theorem Atom.small_value (hi : Atom w) (hn : ¬Essential w) : balance w ≤ 1/3 := by
  have hp := hi.2.1
  unfold Essential at hn
  by_cases hh : w.length=3
  · exact (hi.value_three hh).le
  rw [hi.value_one (by omega)];norm_num

theorem atom_L : Atom [L] := by
  have hv : Valid [L] := by
    refine ⟨rfl,?_⟩
    intro a b he
    cases a with
    | nil => decide
    | cons c a =>
      simp only [List.cons_append,List.cons.injEq,List.nil_eq_append_iff] at he
      obtain ⟨rfl,rfl,rfl⟩ := he
      decide
  refine ⟨hv,by decide,?_⟩
  intro a b he ha hb
  have h₁ := List.length_pos_iff.mpr ha
  have h₂ := List.length_pos_iff.mpr hb
  have := congrArg List.length he
  rw [List.length_append,List.length_singleton] at this
  omega

theorem length_at_most {x : Word} (h : x ∈ xs) : x.length ≤ xs.flatten.length := by
  obtain ⟨a,b,rfl⟩ := List.mem_iff_append.mp h
  simp only [List.flatten_append,List.flatten_cons,List.length_append]
  omega

theorem Components.length_le (h : Components w xs) {x : Word} (hx : x ∈ xs) : x.length≤w.length :=
  h.1 ▸ length_at_most hx

theorem Record.le (hr : Record n t) {x : Word} (hi : Atom x) (he : Essential x)
    (hl : x.length≤n) : mu t ≤ balance x := by
  apply le_trans _ (mu_lower (hi.indecomp he.1))
  by_cases h : x.length=t
  · rw [h]
  exact (hr.beats _ he.1 hl he.2 h).le

theorem Record.attains (hr : Record n t) {x : Word} (hi : Atom x) (he : Essential x)
    (hl : x.length≤n) (hh : balance x ≤ mu t) :
    x.length = t ∧ (x ∈ winners t ∨ reflect x ∈ winners t) := by
  have hx : x.length=t := by
    by_contra h
    exact not_lt_of_ge (le_trans (mu_lower (hi.indecomp he.1)) hh)
      (hr.beats _ he.1 hl he.2 h)
  exact ⟨hx,(all_minima t hr.lo).only _ hx (hi.indecomp he.1) hh⟩

def Tiny (xs : List Word) := ∀ x ∈ xs, x.length=1 ∨ x.length=3

/-- The special summand occupies a distinct position in the ordinal sum. -/
def Padded (t : ℕ) (xs : List Word) :=
  ∃ as bs : List Word, ∃ x : Word, xs=as++x::bs ∧ Tiny as ∧ Tiny bs ∧
    x.length=t ∧ (x∈winners t ∨ reflect x∈winners t)

theorem Components.lower (h : Components w xs) (hn : w.length=n) (hr : Record n t)
    (he : ∃ x∈xs, Essential x) : mu t ≤ balance w := by
  obtain ⟨x,hx,hE⟩ := he
  exact le_trans (hr.le (h.2 _ hx) hE (hn ▸ h.length_le hx)) (h.le hx)

theorem Components.eq_iff (h : Components w xs) (hn : w.length=n) (hr : Record n t)
    (he : ∃ x∈xs, Essential x) :
    balance w = mu t ↔ Padded t xs := by
  constructor
  · intro hb
    have win (x : Word) (hx : x∈xs) (hE : Essential x) :=
      hr.attains (h.2 _ hx) hE (show x.length ≤ n by rw [←hn];exact h.length_le hx)
        ((h.le hx).trans hb.le)
    obtain ⟨x,hx,hE⟩ := he
    obtain ⟨hl,hw⟩ := win x hx hE
    obtain ⟨a,b,hxs⟩ := List.mem_iff_append.mp hx
    have hn' := (congrArg List.length h.1).trans hn
    rw [hxs,List.flatten_append,List.flatten_cons,List.length_append,List.length_append] at hn'
    have hlarge := hr.large
    have small (z : Word) (hz : z∈xs) (hz' : z.length<t) : z.length=1 ∨ z.length=3 := by
      have hp := (h.2 z hz).2.1
      by_contra! hm
      have hh := (win z hz (by unfold Essential;omega)).1
      omega
    refine ⟨a,b,x,hxs,?_,?_,hl,hw⟩
    · intro z hz
      have := length_at_most hz
      exact small z (by rw [hxs];simp [hz]) (by omega)
    intro z hz
    have := length_at_most hz
    exact small z (by rw [hxs];simp [hz]) (by omega)
  rintro ⟨a,b,x,hxs,ha,hb,hl,hw⟩
  have hd := mu_strict hr.lo hr.ne
  have hlow := lt_trans third_below hd
  refine le_antisymm ((h.bound (by linarith)).mpr ?_) (h.lower hn hr he)
  intro z hz
  have hi := h.2 _ hz
  have small (hh : z.length=1 ∨ z.length=3) : balance z ≤ mu t :=
    le_trans (hi.small_value (by unfold Essential;omega)) hlow.le
  rw [hxs,List.mem_append,List.mem_cons] at hz
  rcases hz with hz|hz|hz
  · exact small (ha _ hz)
  · subst z
    exact (((all_minima t hr.lo).iff hl (hi.indecomp (by rw [hl];exact hr.lo))).mpr hw).le
  exact small (hb _ hz)

theorem padded_example (hr : Record n t) :
    ∃ w : Word, Valid w ∧ w.length=n ∧ balance w = mu t ∧
      ∃ xs : List Word, Components w xs ∧ ∃ x ∈ xs, Essential x := by
  obtain ⟨x,hx⟩ := List.exists_mem_of_ne_nil _ (all_minima _ hr.lo).existsWinner
  obtain ⟨hl,hi,hv⟩ := (all_minima _ hr.lo).wins x hx
  let ys : List Word := List.replicate (n-t) [L]
  have small (y : Word) (hy : y ∈ ys) : y=[L] := (List.mem_replicate.mp hy).2
  have ht : Tiny ys := by intro y hy; rw [small _ hy]; exact Or.inl rfl
  have hc : Components (x::ys).flatten (x::ys) := by
    refine ⟨rfl,?_⟩
    intro y hy
    rcases List.mem_cons.mp hy with rfl|hy
    · exact hi.atom
    rw [small _ hy];exact atom_L
  have hn : (x::ys).flatten.length=n := by
    have he (k : ℕ) : (List.replicate k [L]).flatten.length=k := by
      induction k with
      | zero => rfl
      | succ k ih => simp [List.replicate_succ,ih,Nat.add_comm]
    rw [List.flatten_cons,List.length_append,hl,show ys.flatten.length=n-t from he _]
    have := hr.hi;omega
  have hh : ∃ u ∈ x::ys, Essential u := ⟨x,by simp,by unfold Essential;rw [hl];exact ⟨hr.lo,hr.ne⟩⟩
  exact ⟨_,valid_flatten hc.2,hn,(hc.eq_iff hn hr hh).mpr
    ⟨[],ys,x,rfl,by simp [Tiny],ht,hl,Or.inl hx⟩,_,hc,hh⟩

namespace Orders
noncomputable section

def eligibleScores (n : ℕ) : Set ℝ :=
  {z | ∃ A : Poset, Fintype.card A.carrier=n ∧ WidthExactlyTwo A.carrier ∧
    ¬Pagoda A.carrier ∧ delta A.carrier=z}

theorem nonpagoda_minimum (hn : 2≤n) : IsLeast (eligibleScores n) (nu n) := by
  have hr := record_all hn
  constructor
  · obtain ⟨w,hv,hl,hb,ys,hys,he⟩ := padded_example hr
    let C := canonical w hv
    have hh : Components C.strip ys := by rw [show C.strip=w from realized w hv];exact hys
    have hnp := (C.nonpagoda_iff hh).mpr he
    exact ⟨realize w hv,(realized_card w hv).trans hl,C.width_of_nonpagoda hnp,hnp,
      (realized_delta w hv).trans hb⟩
  rintro z ⟨A,hL,hw,hP,rfl⟩
  obtain ⟨C⟩ := has_labeling hw.1
  obtain ⟨ys,hys⟩ := C.valid.components
  rw [C.balance_eq]
  exact hys.lower (C.length.trans hL) hr ((C.nonpagoda_iff hys).mp hP)

theorem nonpagoda_minimizers {α : Type} [PartialOrder α] [Fintype α]
    (C : Labeling α) (hL : Fintype.card α=n) (hn : 2≤n) (hP : ¬Pagoda α)
    {ys : List Word} (hys : Components C.strip ys) :
    delta α = nu n ↔ Padded (recordOrder n) ys := by
  rw [C.balance_eq]
  exact hys.eq_iff (C.length.trans hL) (record_all hn) ((C.nonpagoda_iff hys).mp hP)

def nonpagodaRange : Set ℝ := {z | ∃ n, 2≤n ∧ z ∈ eligibleScores n}

theorem strict_nonpagoda {z : ℝ} (hz : z ∈ nonpagodaRange) : D < z := by
  obtain ⟨n,hn,he⟩ := hz
  exact lt_of_lt_of_le (nu_strict hn) ((nonpagoda_minimum hn).2 he)

/-- The greatest lower bound over all finite width-two nonpagodas.
No finite member attains it. -/
theorem sharp_nonpagoda : IsGLB nonpagodaRange D ∧ D ∉ nonpagodaRange := by
  refine ⟨⟨fun _ hz => (strict_nonpagoda hz).le,?_⟩,fun hz => lt_irrefl _ (strict_nonpagoda hz)⟩
  intro r hr
  apply atomic_sharp.2
  rintro z ⟨x,hi,hne,rfl⟩
  have hc : Components (canonical x hi.valid).strip [x] := by
    rw [realized]
    simp [Components,hi.atom]
  have he : ¬Pagoda (realize x hi.valid).carrier :=
    ((canonical x hi.valid).nonpagoda_iff hc).mpr ⟨x,by simp,hi.1,hne⟩
  exact hr (show balance x ∈ nonpagodaRange from
    ⟨x.length,hi.1,realize x hi.valid,realized_card _ _,(realized_atom x hi).1,he,
      realized_delta _ _⟩)




end
end Orders
end WidthTwo
end

-- Patterns.lean
section


namespace WidthTwo
open Ch Orders
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 3000000
variable {x y : Word} {xs ys : List Word} {n t : ℕ}

/-- The sequence of sizes of the successive indecomposable summands. -/
def sizes (xs : List Word) := xs.map List.length

@[simp] theorem sizes_nil : sizes []=[] := rfl
@[simp] theorem sizes_cons (x : Word) (xs : List Word) :
    sizes (x::xs) = x.length::sizes xs := rfl
@[simp] theorem sizes_append (xs ys : List Word) :
    sizes (xs++ys) = sizes xs ++ sizes ys := List.map_append

theorem sizes_sum (xs : List Word) : (sizes xs).sum = xs.flatten.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [ih]

theorem sizes_of_gaps (hx : ∀ x ∈ xs, Atom x) (hy : ∀ y ∈ ys, Atom y)
    (he : ∀ i j, Gap xs.flatten i j ↔ Gap ys.flatten i j) : sizes xs=sizes ys := by
  have headgap (a : Word) (xs : List Word) (ha : Atom a) :
      Gap (a::xs).flatten 0 a.length :=
    (gap_cons ha xs.flatten 0 a.length).mpr (Or.inl ⟨rfl,rfl⟩)
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => rfl
    | cons y ys =>
      have h := (he _ _).mpr (headgap y ys (hy y (by simp)))
      have hh := h.1
      have hu : y.length≤0 := h.2.1
      omega
  | cons x xs ih =>
    have ha := hx x (by simp)
    cases ys with
    | nil =>
      have h := (he _ _).mp (headgap x xs ha)
      have hh := h.1
      have hu : x.length≤0 := h.2.1
      omega
    | cons y ys =>
      have hb := hy y (by simp)
      have hgap := (he _ _).mp (headgap x xs ha)
      have hl : x.length=y.length := by
        rcases (gap_cons hb ys.flatten _ _).mp hgap with h|⟨i,j,h,_⟩
        · exact h.2
        have := hb.2.1
        omega
      have shift (a : Word) (us : List Word) (h : Atom a) (i j : ℕ) :
          Gap (a::us).flatten (a.length+i) (a.length+j) ↔ Gap us.flatten i j := by
        rw [List.flatten_cons,gap_cons h]
        constructor
        · rintro (⟨hu,_⟩|⟨u,v,h₁,h₂,hg⟩)
          · have := h.2.1;omega
          have hx' : i=u := by omega
          have hy' : j=v := by omega
          rwa [hx',hy']
        exact fun hh => Or.inr ⟨_,_,rfl,rfl,hh⟩
      have hg (i j : ℕ) : Gap xs.flatten i j ↔ Gap ys.flatten i j := by
        rw [← shift x xs ha,←shift y ys hb,he,hl]
      rw [sizes_cons,sizes_cons,hl,ih (fun z hz => hx _ (List.mem_cons_of_mem _ hz))
        (fun z hz => hy _ (List.mem_cons_of_mem _ hz)) hg]

variable {α β : Type} [PartialOrder α] [PartialOrder β] [Fintype α] [Fintype β]

omit [Fintype α] in
theorem sizes_iso (C : Labeling α) (D : Labeling β)
    (h : Components C.strip xs) (k : Components D.strip ys)
    (e : α ≃o β) : sizes xs = sizes ys := by
  apply sizes_of_gaps h.2 k.2
  intro i j
  rw [h.1,k.1,← C.strip_relabel e,← (C.relabel e).consecutive_iff,←D.consecutive_iff]

theorem Atom.one (hi : Atom x) (hl : x.length=1) : x=[L] ∨ x=[R] := by
  obtain ⟨c,rfl⟩ := List.length_eq_one_iff.mp hl
  have h := hi.1.1
  cases c <;> first | exact Or.inl rfl | exact Or.inr rfl | exact absurd h (by decide)

def GoodSize (t : ℕ) (w : Word) :=
  w.length=1 ∨ w.length=3 ∨
    (w.length=t ∧ (w∈winners t ∨ reflect w∈winners t))

theorem Padded.good (hp : Padded t xs) (x : Word) (hx : x∈xs) : GoodSize t x := by
  obtain ⟨a,b,w,rfl,ha,hb,hl,hw⟩ := hp
  rcases List.mem_append.mp hx with hm|hm
  · exact (ha x hm).elim Or.inl (fun hh => Or.inr (Or.inl hh))
  rcases List.mem_cons.mp hm with h|h
  · subst x;exact Or.inr (Or.inr ⟨hl,hw⟩)
  exact (hb x h).elim Or.inl (fun hh => Or.inr (Or.inl hh))

theorem champions_same (h : Record n t)
    (hx : x∈winners t ∨ reflect x∈winners t) (hy : y∈winners t ∨ reflect y∈winners t) :
    x=y ∨ x=reflect y := by
  obtain ⟨w,hw⟩ := List.length_eq_one_iff.mp h.single
  rw [hw,List.mem_singleton,List.mem_singleton] at hx hy
  rcases hx with h₁|h₁ <;> rcases hy with h₂|h₂
  · exact Or.inl (h₁.trans h₂.symm)
  · exact Or.inr (h₁.trans h₂.symm)
  · right; rw [h₂,←h₁,reflect_reflect]
  left; simpa using congrArg reflect (h₁.trans h₂.symm)

theorem atom_sizes_iso (hr : Record n t) (hx : Atom x) (hy : Atom y)
    (gx : GoodSize t x) (gy : GoodSize t y) (he : x.length=y.length) :
    Nonempty ((realize x hx.1).carrier ≃o (realize y hy.1).carrier) := by
  have hh : x=y ∨ x=reflect y := by
    by_cases h₁ : x.length=1
    · rcases hx.one h₁ with rfl|rfl <;> rcases hy.one (he.symm.trans h₁) with rfl|rfl <;>
        first | exact Or.inl rfl | exact Or.inr rfl
    by_cases h₃ : x.length=3
    · rcases hx.three h₃ with rfl|rfl <;> rcases hy.three (he.symm.trans h₃) with rfl|rfl <;>
        first | exact Or.inl rfl | exact Or.inr rfl
    exact champions_same hr (((gx.resolve_left h₁).resolve_left h₃).2)
      (((gy.resolve_left (by omega)).resolve_left (by omega)).2)
  let C := canonical x hx.1
  let D := canonical y hy.1
  rcases hh with hh|hh
  · exact C.iso_of_eq D ((realized _ _).trans (hh.trans (realized _ _).symm))
  exact C.iso_of_eq D.swap (by rw [D.strip_swap];unfold C D;rw [realized,realized,hh])

theorem good_sizes_iso (hr : Record n t) (hx : ∀ x ∈ xs, Atom x) (hy : ∀ y ∈ ys, Atom y)
    (gx : ∀ x ∈ xs, GoodSize t x) (gy : ∀ y ∈ ys, GoodSize t y) (he : sizes xs=sizes ys) :
    Nonempty ((realize xs.flatten (valid_flatten hx)).carrier ≃o
      (realize ys.flatten (valid_flatten hy)).carrier) := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => exact ⟨OrderIso.refl _⟩
    | cons => contradiction
  | cons x xs ih =>
    cases ys with
    | nil => contradiction
    | cons y ys =>
      obtain ⟨hl,hs⟩ := List.cons.inj he
      have h₁ := hx x (by simp)
      have h₂ := hy y (by simp)
      have ha : ∀ z ∈ xs, Atom z := fun z hz => hx z (List.mem_cons_of_mem _ hz)
      have hb : ∀ z ∈ ys, Atom z := fun z hz => hy z (List.mem_cons_of_mem _ hz)
      have hsmall := ih ha hb (fun z hz => gx z (List.mem_cons_of_mem _ hz))
        (fun z hz => gy z (List.mem_cons_of_mem _ hz)) hs
      have hhead := atom_sizes_iso hr h₁ h₂ (gx x (by simp)) (gy y (by simp)) hl
      exact append_isomorphic h₁.1 (valid_flatten ha) h₂.1 (valid_flatten hb) hhead hsmall

omit [Fintype α] in
theorem padded_sizes_iff (hr : Record n t) (C : Labeling α) (D : Labeling β)
    (h : Components C.strip xs) (k : Components D.strip ys)
    (hp : Padded t xs) (hq : Padded t ys) :
    Nonempty (α ≃o β) ↔ sizes xs=sizes ys := by
  constructor
  · rintro ⟨e⟩;exact sizes_iso C D h k e
  intro he
  obtain ⟨f⟩ := C.iso_of_eq (canonical _ (valid_flatten h.2))
    (h.1.symm.trans (realized _ _).symm)
  obtain ⟨g⟩ := D.iso_of_eq (canonical _ (valid_flatten k.2))
    (k.1.symm.trans (realized _ _).symm)
  obtain ⟨e⟩ := good_sizes_iso hr h.2 k.2 hp.good hq.good he
  exact ⟨f.trans (e.trans g.symm)⟩

end WidthTwo
end

-- Placement.lean
section

/-! A count independent of the poset argument. A placement consists of the
number of three-point blocks, the position of the distinguished block,
and a subset giving the positions occupied by the three-point blocks. -/
namespace WidthTwo
open Finset
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 2200000

abbrev Placement (d : ℕ) :=
  Σ i : Fin (d/3+1), Fin (d-2*i.val+1) ×
    ↥((univ : Finset (Fin (d-2*i.val))).powersetCard i.val)

def multiplicity (d : ℕ) : ℕ :=
  ∑ i ∈ range (d/3+1), (d-2*i+1) * (d-2*i).choose i

theorem placement_count (d : ℕ) : Fintype.card (Placement d) = multiplicity d := by
  unfold Placement multiplicity
  rw [Fintype.card_sigma,← Fin.sum_univ_eq_sum_range]
  apply sum_congr rfl
  intro i _
  rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_coe,card_powersetCard,card_univ,
    Fintype.card_fin]

def TinySizes (a : List ℕ) := ∀ n∈a, n=1 ∨ n=3

def Pattern (d t : ℕ) (w : List ℕ) := ∃ a b : List ℕ,
  w=a++t::b ∧ TinySizes a ∧ TinySizes b ∧ (a++b).sum=d

namespace Placement
variable {m k d t : ℕ}

def pieces (s : Finset (Fin k)) : List ℕ :=
  List.ofFn (fun i => if i ∈ s then 3 else 1)

@[simp] theorem pieces_length (s : Finset (Fin k)) : (pieces s).length=k := by simp [pieces]

theorem pieces_tiny (s : Finset (Fin k)) : TinySizes (pieces s) := by
  intro n hn
  rw [pieces,List.mem_ofFn'] at hn
  obtain ⟨i,rfl⟩ := hn
  by_cases h : i ∈ s <;> simp [h]

theorem pieces_sum (s : Finset (Fin k)) : (pieces s).sum = k+2*s.card := by
  rw [pieces,List.sum_ofFn]
  calc
    _ = ∑ i : Fin k, (1 + if i ∈ s then (2:ℕ) else 0) := by
      apply sum_congr rfl
      intro i _
      by_cases h : i ∈ s <;> simp [h]
    _ = k+2*s.card := by
      rw [sum_add_distrib,← sum_filter]
      have hs : univ.filter (fun i => i ∈ s) = s := by ext i;simp
      rw [hs]
      simp [Nat.mul_comm]

theorem pieces_inj : Function.Injective (pieces (k:=k)) := by
  intro s r he
  unfold pieces at he
  have hh := List.ofFn_injective he
  ext i
  have hi := congrFun hh i
  by_cases hs : i∈s <;> by_cases hr : i∈r <;> simp_all

theorem pieces_surj {a : List ℕ} (ha : TinySizes a) :
    ∃ k, ∃ s : Finset (Fin k), pieces s=a := by
  let s := (univ : Finset (Fin a.length)).filter (fun i => a.get i=3)
  refine ⟨a.length,s,?_⟩
  have he : (fun i => if i∈s then (3:ℕ) else 1) = a.get := by
    funext i
    have hh := ha _ (List.get_mem a i)
    rcases hh with hh|hh <;> simp only [s,mem_filter,mem_univ,true_and,hh] <;> decide
  rw [pieces,he,List.ofFn_get]

def code (t : ℕ) {d : ℕ} (p : Placement d) : List ℕ :=
  let w := pieces p.2.2.val
  w.take p.2.1.val ++ t::w.drop p.2.1.val

theorem pattern (t : ℕ) (p : Placement d) : Pattern d t (code t p) := by
  obtain ⟨i,j,s⟩ := p
  have hc := (mem_powersetCard.mp s.2).2
  refine ⟨_,_,rfl,?_,?_,?_⟩
  · exact fun n hn => pieces_tiny s.val _ (List.mem_of_mem_take hn)
  · exact fun n hn => pieces_tiny s.val _ (List.mem_of_mem_drop hn)
  change ((pieces s.val).take j.val ++ (pieces s.val).drop j.val).sum=d
  rw [List.take_append_drop,pieces_sum,hc]
  omega

theorem unique_split {a b c e : List ℕ} (ht : t≠1 ∧ t≠3)
    (ha : TinySizes a) (hc : TinySizes c) (he : a++t::b=c++t::e) : a=c ∧ b=e := by
  induction a generalizing c with
  | nil =>
    cases c with
    | nil => exact ⟨rfl,(List.cons.inj he).2⟩
    | cons y c =>
      have hh := (List.cons.inj he).1
      have := hc y (by simp)
      omega
  | cons x a ih =>
    cases c with
    | nil =>
      have hh := (List.cons.inj he).1
      have := ha x (by simp)
      omega
    | cons y c =>
      obtain ⟨hxy,hs⟩ := List.cons.inj he
      obtain ⟨h₁,h₂⟩ := ih (fun n hn => ha n (List.mem_cons_of_mem _ hn))
        (fun n hn => hc n (List.mem_cons_of_mem _ hn)) hs
      exact ⟨by rw [hxy,h₁],h₂⟩

theorem code_inj (d : ℕ) (ht : t≠1 ∧ t≠3) : Function.Injective (code (d:=d) t) := by
  rintro ⟨i,j,s⟩ ⟨l,m,u⟩ he
  have hsmall (k : ℕ) (z : Finset (Fin k)) (n : ℕ) : TinySizes ((pieces z).take n) :=
    fun _ hz => pieces_tiny z _ (List.mem_of_mem_take hz)
  obtain ⟨h₁,h₂⟩ := unique_split ht (hsmall _ s.val j.val) (hsmall _ u.val m.val) he
  have h₃ : pieces s.val=pieces u.val := by
    conv => lhs;rw [←List.take_append_drop j.val (pieces s.val)]
    rw [h₁,h₂,List.take_append_drop]
  have hlen := congrArg List.length h₃
  rw [pieces_length,pieces_length] at hlen
  have hi : i=l := by omega
  subst l
  have hlen' := congrArg List.length h₁
  simp only [List.length_take,pieces_length] at hlen'
  have hj : j=m := by omega
  have hs : s=u := Subtype.ext (pieces_inj h₃)
  subst m u
  rfl

theorem code_exists {a b : List ℕ} {i : ℕ} (hi : i<d/3+1) (hk : d-2*i=k)
    (s : Finset (Fin k)) (hs : s.card=i) (he : pieces s=a++b) (t : ℕ) :
    ∃ p : Placement d, code t p=a++t::b := by
  subst k
  have hlen : a.length < d-2*i+1 := by
    have hh := congrArg List.length he
    rw [pieces_length,List.length_append] at hh
    omega
  have hm : s∈univ.powersetCard i := mem_powersetCard.mpr ⟨subset_univ _,hs⟩
  refine ⟨⟨⟨i,hi⟩,⟨a.length,hlen⟩,⟨s,hm⟩⟩,?_⟩
  change (pieces s).take a.length ++ t::(pieces s).drop a.length = _
  rw [he,List.take_left,List.drop_left]

theorem code_surj {w : List ℕ} (h : Pattern d t w) :
    ∃ p : Placement d, code t p = w := by
  obtain ⟨a,b,rfl,ha,hb,hs⟩ := h
  have ht : TinySizes (a++b) := by
    intro n hn
    exact (List.mem_append.mp hn).elim (ha n) (hb n)
  obtain ⟨k,s,he⟩ := pieces_surj ht
  have hm : k+2*s.card=d := by rw [←pieces_sum,he,hs]
  have hu : s.card≤k := by simpa using s.card_le_univ
  exact code_exists (i:=s.card) (by omega) (by omega) s rfl he _

end Placement
end WidthTwo
end

-- Multiplicity.lean
section


namespace WidthTwo
open Ch Orders
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 2500000
variable {n t : ℕ}

theorem tiny_sizes {xs : List Word} (h : Tiny xs) : TinySizes (sizes xs) := by
  intro m hm
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hm
  exact h x hx

theorem padded_pattern {w : Word} {xs : List Word} (h : Components w xs) (hl : w.length=n)
    (hP : Padded t xs) : Pattern (n-t) t (sizes xs) := by
  obtain ⟨a,b,x,rfl,ha,hb,hx,_⟩ := hP
  have hh := (sizes_sum (a++x::b)).trans ((congrArg List.length h.1).trans hl)
  simp only [sizes_append,sizes_cons,List.sum_append,List.sum_cons,hx] at hh ⊢
  exact ⟨_,_,rfl,tiny_sizes ha,tiny_sizes hb,by rw [List.sum_append];omega⟩

theorem atom_E : Atom [P,L,M] :=
  (((all_minima 3 (by decide)).wins [P,L,M] (by decide +kernel)).2.1).atom

def tinyBlock (m : ℕ) := if m=3 then [P,L,M] else [L]

theorem realize_tiny {a : List ℕ} (ha : TinySizes a) :
    Tiny (a.map tinyBlock) ∧ sizes (a.map tinyBlock)=a ∧ ∀ x ∈ a.map tinyBlock, Atom x := by
  refine ⟨?_,?_,?_⟩
  · intro w hw
    obtain ⟨k,hk,rfl⟩ := List.mem_map.mp hw
    unfold tinyBlock
    split <;> decide
  · induction a with
    | nil => rfl
    | cons k a ih =>
      have hh := ih (fun x hx => ha x (List.mem_cons_of_mem _ hx))
      have hk : (tinyBlock k).length=k := by
        rcases ha k (by simp) with rfl|rfl <;> rfl
      rw [List.map_cons,sizes_cons,hh,hk]
  intro w hw
  obtain ⟨k,hk,rfl⟩ := List.mem_map.mp hw
  unfold tinyBlock
  split
  · exact atom_E
  exact atom_L

theorem pattern_realized (hr : Record n t) {z : List ℕ} (h : Pattern (n-t) t z) :
    ∃ xs : List Word, (∀ x ∈ xs, Atom x) ∧ sizes xs=z ∧ Padded t xs ∧
      xs.flatten.length=n ∧ ∃ x∈xs, Essential x := by
  obtain ⟨a,b,rfl,ha,hb,hs⟩ := h
  obtain ⟨hta,hsa,hca⟩ := realize_tiny ha
  obtain ⟨htb,hsb,hcb⟩ := realize_tiny hb
  obtain ⟨x,hx⟩ := List.exists_mem_of_ne_nil _ (all_minima _ hr.lo).existsWinner
  obtain ⟨hl,hi,hv⟩ := (all_minima _ hr.lo).wins x hx
  let xs := a.map tinyBlock ++ x :: b.map tinyBlock
  have he : sizes xs = a++t::b := by simp [xs,hsa,hsb,hl]
  refine ⟨xs,?_,he,⟨_,_,x,rfl,hta,htb,hl,Or.inl hx⟩,?_,?_⟩
  · intro y hy
    rcases List.mem_append.mp hy with h|h
    · exact hca y h
    rcases List.mem_cons.mp h with rfl|h
    · exact hi.atom
    exact hcb y h
  · rw [← sizes_sum,he,List.sum_append,List.sum_cons]
    rw [List.sum_append] at hs
    have := hr.hi
    omega
  exact ⟨x,by simp [xs],by unfold Essential;rw [hl];exact ⟨hr.lo,hr.ne⟩⟩

namespace Orders
noncomputable section

def Optimal (n : ℕ) (A : Poset) :=
  Fintype.card A.carrier=n ∧ WidthExactlyTwo A.carrier ∧ ¬Pagoda A.carrier ∧ delta A.carrier=nu n

def Displays (A : Poset) (z : List ℕ) :=
  ∃ (C : Labeling A.carrier) (xs : List Word), Components C.strip xs ∧ sizes xs=z

theorem placement_optimal (hn : 2≤n) (p : Placement (n-recordOrder n)) :
    ∃ A : Poset, Optimal n A ∧ Displays A (p.code (recordOrder n)) := by
  have hr := record_all hn
  obtain ⟨xs,hx,he,hp,hl,hs⟩ := pattern_realized hr (Placement.pattern _ p)
  let hv := valid_flatten hx
  let C := canonical _ hv
  have hc : Components C.strip xs := ⟨(realized _ hv).symm,hx⟩
  have hP := (C.nonpagoda_iff hc).mpr hs
  have hn' := (realized_card _ hv).trans hl
  exact ⟨_,⟨hn',C.width_of_nonpagoda hP,hP,(nonpagoda_minimizers C hn' hn hP hc).mpr hp⟩,
    C,xs,hc,he⟩

theorem Optimal.display {A : Poset} (hn : 2≤n) (h : Optimal n A) :
    ∃ p : Placement (n-recordOrder n), Displays A (p.code (recordOrder n)) := by
  obtain ⟨hl,hw,hp,he⟩ := h
  obtain ⟨C⟩ := has_labeling hw.1
  obtain ⟨xs,hxs⟩ := C.valid.components
  have hh := (nonpagoda_minimizers C hl hn hp hxs).mp he
  obtain ⟨p,he⟩ := Placement.code_surj (padded_pattern hxs (C.length.trans hl) hh)
  exact ⟨p,C,xs,hxs,he.symm⟩

theorem displays_iff_iso {A B : Poset} (hn : 2≤n) (ha : Optimal n A) (hb : Optimal n B)
    {z u : List ℕ} (hz : Displays A z) (hu : Displays B u) :
    Nonempty (A.carrier ≃o B.carrier) ↔ z=u := by
  obtain ⟨C,xs,hx,rfl⟩ := hz
  obtain ⟨D,ys,hy,rfl⟩ := hu
  have hpx := (nonpagoda_minimizers C ha.1 hn ha.2.2.1 hx).mp ha.2.2.2
  have hpy := (nonpagoda_minimizers D hb.1 hn hb.2.2.1 hy).mp hb.2.2.2
  exact padded_sizes_iff (record_all hn) C D hx hy hpx hpy

/-- An enumeration with exactly the claimed cardinality. It is complete
and has no two ordinarily isomorphic entries. -/
theorem count_nonpagoda_types (n : ℕ) (hn : 2≤n) :
    ∃ E : Fin (multiplicity (n-recordOrder n)) → Poset,
      (∀ i, Optimal n (E i)) ∧
      (∀ i j, Nonempty ((E i).carrier ≃o (E j).carrier) → i=j) ∧
      (∀ A : Poset, Optimal n A → ∃ i, Nonempty (A.carrier ≃o (E i).carrier)) := by
  choose P hp hd using placement_optimal hn
  let e : Fin (multiplicity (n-recordOrder n)) ≃ Placement (n-recordOrder n) :=
    Fintype.equivOfCardEq (by rw [Fintype.card_fin,placement_count])
  refine ⟨fun i => P (e i),fun i => hp _,?_,?_⟩
  · intro i j h
    have hh := (displays_iff_iso hn (hp _) (hp _) (hd (e i)) (hd (e j))).mp h
    have hr := record_all hn
    exact e.injective (Placement.code_inj _ ⟨by have := hr.lo;omega,hr.ne⟩ hh)
  intro A ha
  obtain ⟨p,hp'⟩ := ha.display hn
  refine ⟨e.symm p,?_⟩
  change Nonempty (A.carrier ≃o (P (e (e.symm p))).carrier)
  rw [e.apply_symm_apply]
  exact (displays_iff_iso hn ha (hp p) hp' (hd p)).mpr rfl


end
end Orders
end WidthTwo
end

-- Ordinary.lean
section


/-! The three-point exceptional order without any labelling assumptions. -/
namespace WidthTwo.Orders
open Ch Paths Finset
open scoped Classical
noncomputable section
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 2300000

variable {α β : Type} [PartialOrder α] [PartialOrder β] [Fintype α] [Fintype β]

def OneStrictPair (α : Type) [PartialOrder α] :=
  ∃ x y : α, x<y ∧ ∀ u v : α, u<v → u=x ∧ v=y

omit [Fintype α] [Fintype β] in
theorem OneStrictPair.transport (e : α ≃o β) (h : OneStrictPair α) : OneStrictPair β := by
  obtain ⟨x,y,hx,hu⟩ := h
  refine ⟨e x,e y,e.lt_iff_lt.mpr hx,?_⟩
  intro u v huv
  obtain ⟨a,rfl⟩ := e.surjective u
  obtain ⟨b,rfl⟩ := e.surjective v
  obtain ⟨rfl,rfl⟩ := hu a b (e.lt_iff_lt.mp huv)
  exact ⟨rfl,rfl⟩

def EFrame : Frame 2 1 := {
  xy := fun _ _ => False
  yx := fun _ _ => False
  left := fun _ _ h => h
  right := fun _ _ h => h
  apart := fun _ _ h => h.elim
}

theorem EFrame_spec : (asCorridor [P,L,M] atom_E.1).frame = EFrame := by
  apply Frame.ext
  · change _ = (fun (_ : Fin 2) (_ : Fin 1) => False)
    funext i j
    apply propext
    change (i.val < bot ([P,L,M].take (i.val+j.val+1))) ↔ False
    fin_cases i <;> fin_cases j <;> decide
  change _ = (fun (_ : Fin 1) (_ : Fin 2) => False)
  funext i j
  apply propext
  change (i.val < rightSum ([P,L,M].take (i.val+j.val+1))) ↔ False
  fin_cases i; fin_cases j <;> decide

theorem EFrame_pair : OneStrictPair (Points EFrame) := by
  let x : Points EFrame := ⟨.inl 0⟩
  let y : Points EFrame := ⟨.inl 1⟩
  refine ⟨x,y,lt_iff_le_not_ge.mpr ⟨show (0:Fin 2)≤1 by decide,show ¬(1:Fin 2)≤0 by decide⟩,?_⟩
  rintro ⟨u⟩ ⟨v⟩ h
  rw [lt_iff_le_not_ge] at h
  change EFrame.rel u v ∧ ¬EFrame.rel v u at h
  cases u with
  | inl i =>
    cases v with
    | inl j =>
      change i≤j ∧ ¬j≤ i at h
      have hi : i=0 := by omega
      have hj : j=1 := by omega
      subst i j
      exact ⟨rfl,rfl⟩
    | inr => exact False.elim h.1
  | inr i =>
    cases v with
    | inl => exact False.elim h.1
    | inr j =>
      change i≤j ∧ ¬j≤ i at h
      omega

theorem three_exception {w : Word} (hi : Atom w) (hl : w.length=3) :
    OneStrictPair (realize w hi.1).carrier := by
  have hbase : OneStrictPair (realize [P,L,M] atom_E.1).carrier := by
    change OneStrictPair (Points (asCorridor [P,L,M] atom_E.1).frame)
    rw [EFrame_spec]
    exact EFrame_pair
  rcases hi.three hl with rfl|rfl
  · exact hbase
  obtain ⟨e⟩ := (canonical _ atom_E.1).iso_of_eq (canonical _ hi.1).swap
    (by rw [Labeling.strip_swap,realized,realized];rfl)
  exact OneStrictPair.transport e hbase



end
end WidthTwo.Orders
end

-- Direct.lean
section


/-! An independent recursive formulation of the excluded family. A summand
is either a singleton or a three-element order with one strict pair.
The ordinal sum is an actual bijection preserving both orders and putting
every element of the first summand below every element of the second. -/
namespace WidthTwo.Orders
open Ch Finset
open scoped Classical
noncomputable section
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 2400000

variable {α β : Type} [PartialOrder α] [Fintype α] [PartialOrder β] [Fintype β]

def TinyOrder (A : Poset) : Prop :=
  Fintype.card A.carrier=1 ∨ (Fintype.card A.carrier=3 ∧ OneStrictPair A.carrier)

inductive DirectPagoda : Poset → Prop where
  | empty (A : Poset) (h : Fintype.card A.carrier=0) : DirectPagoda A
  | add (A B C : Poset) (s : SumOrder A.carrier B.carrier C.carrier)
      (ha : TinyOrder A) (hb : DirectPagoda B) : DirectPagoda C

theorem trivial_iso (he : Fintype.card α = Fintype.card β) (hl : Fintype.card α≤1) :
    Nonempty (α ≃o β) := by
  let e : α ≃ β := Fintype.equivOfCardEq he
  have hs : (↑(univ : Finset α) : Set α).Subsingleton :=
    Finset.card_le_one_iff_subsingleton.mp (by rwa [card_univ])
  refine ⟨⟨e,?_⟩⟩
  intro x y
  have hxy := hs (show x∈(↑(univ : Finset α) : Set α) by simp)
    (show y∈(↑(univ : Finset α) : Set α) by simp)
  subst y
  exact iff_of_true le_rfl le_rfl

omit [PartialOrder α] in
theorem third_point (x y : α) (hxy : x≠y) (hc : Fintype.card α=3) :
    ∃ z : α, z≠x ∧ z≠y ∧ ∀ w : α, w=x ∨ w=y ∨ w=z := by
  let s := ((univ : Finset α).erase x).erase y
  have h : s.card=1 := by
    unfold s
    rw [card_erase_of_mem (mem_erase.mpr ⟨hxy.symm,mem_univ y⟩),
      card_erase_of_mem (mem_univ x),card_univ,hc]
  obtain ⟨z,hz⟩ := Finset.card_eq_one.mp h
  have hm : z∈s := by rw [hz];simp
  obtain ⟨hy,hx⟩ := mem_erase.mp hm
  refine ⟨z,(mem_erase.mp hx).1,hy,?_⟩
  intro w
  by_cases h₁ : w=x
  · exact Or.inl h₁
  by_cases h₂ : w=y
  · exact Or.inr (Or.inl h₂)
  have he : w∈s := mem_erase.mpr ⟨h₂,mem_erase.mpr ⟨h₁,mem_univ _⟩⟩
  rw [hz,mem_singleton] at he
  exact Or.inr (Or.inr he)

theorem strict_pair_iso (hα : Fintype.card α=3) (hβ : Fintype.card β=3)
    (h : OneStrictPair α) (k : OneStrictPair β) : Nonempty (α ≃o β) := by
  obtain ⟨x,y,hxy,hpair⟩ := h
  obtain ⟨u,v,huv,kpair⟩ := k
  obtain ⟨z,hzx,hzy,hcases⟩ := third_point x y hxy.ne hα
  obtain ⟨w,hwu,hwv,hcases'⟩ := third_point u v huv.ne hβ
  let f := fun a : α => if a=x then u else if a=y then v else w
  have hfx : f x=u := by simp [f]
  have hfy : f y=v := by simp [f,hxy.ne.symm]
  have hfz : f z=w := by simp [f,hzx,hzy]
  have hi : Function.Injective f := by
    intro a b he
    rcases hcases a with rfl|rfl|rfl <;> rcases hcases b with rfl|rfl|rfl <;>
      simp [hfx,hfy,hfz,huv.ne,huv.ne.symm,hwu,hwu.symm,hwv,hwv.symm] at he ⊢
  have hs : Function.Surjective f := by
    intro b
    rcases hcases' b with rfl|rfl|rfl
    · exact ⟨x,hfx⟩
    · exact ⟨y,hfy⟩
    exact ⟨z,hfz⟩
  refine ⟨⟨Equiv.ofBijective f ⟨hi,hs⟩,?_⟩⟩
  intro a b
  change f a ≤ f b ↔ a≤b
  rw [le_iff_eq_or_lt,le_iff_eq_or_lt,hi.eq_iff]
  constructor
  · rintro (he|hab)
    · exact Or.inl he
    right
    obtain ⟨hu,hv⟩ := kpair _ _ hab
    rw [hi (hu.trans hfx.symm),hi (hv.trans hfy.symm)]
    exact hxy
  rintro (he|hab)
  · exact Or.inl he
  right
  obtain ⟨rfl,rfl⟩ := hpair _ _ hab
  rw [hfx,hfy]
  exact huv

theorem tiny_represented {A : Poset} (h : TinyOrder A) :
    ∃ w : Word, ∃ ha : Atom w, (w.length=1 ∨ w.length=3) ∧
      Nonempty ((realize w ha.1).carrier ≃o A.carrier) := by
  rcases h with h|⟨h,k⟩
  · refine ⟨[L],atom_L,Or.inl rfl,trivial_iso ?_ ?_⟩ <;> rw [realized_card] <;> simp [h]
  exact ⟨[P,L,M],atom_E,Or.inr rfl,strict_pair_iso (realized_card _ _) h
    (three_exception atom_E rfl) k⟩

theorem DirectPagoda.represented {A : Poset} (h : DirectPagoda A) :
    ∃ xs : List Word, ∃ hc : ∀ x ∈ xs, Atom x, Tiny xs ∧
      Nonempty ((realize xs.flatten (valid_flatten hc)).carrier ≃o A.carrier) := by
  induction h with
  | empty A hh =>
    refine ⟨[],by simp,by simp [Tiny],trivial_iso ?_ ?_⟩ <;> rw [realized_card] <;> simp [hh]
  | add A B C s ha _ ih =>
    obtain ⟨x,hx,ht,⟨e⟩⟩ := tiny_represented ha
    obtain ⟨xs,hxs,hs,⟨f⟩⟩ := ih
    have hc : ∀ y ∈ x::xs, Atom y := by
      intro y hy
      rcases List.mem_cons.mp hy with rfl|hy
      · exact hx
      exact hxs y hy
    refine ⟨x::xs,hc,?_,?_⟩
    · intro y hy
      rcases List.mem_cons.mp hy with rfl|hy
      · exact ht
      exact hs y hy
    have hv := hx.1.append (valid_flatten hxs)
    obtain ⟨t⟩ := (canonical _ hv).sum_order (realized _ hv) hx.1 (valid_flatten hxs)
    exact t.congr s e f

theorem direct_of_components {xs : List Word} (A : Poset) (C : Labeling A.carrier)
    (hc : Components C.strip xs) (ht : Tiny xs) : DirectPagoda A := by
  induction xs generalizing A with
  | nil =>
    apply DirectPagoda.empty
    rw [← C.length,← hc.1];rfl
  | cons x xs ih =>
    have hx := hc.2 x (by simp)
    have hxs : ∀ y ∈ xs, Atom y := fun y hy => hc.2 _ (List.mem_cons_of_mem _ hy)
    have hv := valid_flatten hxs
    have hs : Components (canonical _ hv).strip xs := ⟨(realized _ hv).symm,hxs⟩
    have hsum : C.strip=x++xs.flatten := by rw [←hc.1,List.flatten_cons]
    obtain ⟨s⟩ := C.sum_order hsum hx.1 hv
    refine DirectPagoda.add (realize _ hx.1) (realize _ hv) A s ?_
      (ih _ (canonical _ hv) hs (fun y hy => ht y (List.mem_cons_of_mem _ hy)))
    rcases ht x (by simp) with h|h
    · exact Or.inl ((realized_card _ _).trans h)
    exact Or.inr ⟨(realized_card _ _).trans h,three_exception hx h⟩

theorem direct_iff (A : Poset) (hw : AtMostTwo A.carrier) :
    DirectPagoda A ↔ Pagoda A.carrier := by
  constructor
  · intro h
    obtain ⟨xs,hc,ht,⟨e⟩⟩ := h.represented
    let C := (canonical _ (valid_flatten hc)).relabel e
    have hs : Components C.strip xs := by
      unfold C
      rw [Labeling.strip_relabel,realized]
      exact ⟨rfl,hc⟩
    by_contra hP
    obtain ⟨x,hx,he⟩ := (C.nonpagoda_iff hs).mp hP
    have := ht x hx
    unfold Essential at he
    omega
  intro hp
  obtain ⟨C⟩ := has_labeling hw
  obtain ⟨xs,hc⟩ := C.valid.components
  apply direct_of_components A C hc
  intro x hx
  have hl := (hc.2 x hx).2.1
  by_contra! h
  exact (C.nonpagoda_iff hc).mpr ⟨x,hx,by unfold Essential;omega⟩ hp

def directScores (n : ℕ) : Set ℝ :=
  {z | ∃ A : Poset, Fintype.card A.carrier=n ∧ WidthExactlyTwo A.carrier ∧
    ¬DirectPagoda A ∧ delta A.carrier=z}

theorem directScores_eq (n : ℕ) : directScores n=eligibleScores n := by
  ext z
  constructor
  · rintro ⟨A,hl,hw,hp,rfl⟩
    exact ⟨A,hl,hw,mt (direct_iff A hw.1).mpr hp,rfl⟩
  rintro ⟨A,hl,hw,hp,rfl⟩
  exact ⟨A,hl,hw,mt (direct_iff A hw.1).mp hp,rfl⟩

theorem direct_minimum (n : ℕ) (hn : 2≤n) : IsLeast (directScores n) (nu n) := by
  rw [directScores_eq]
  exact nonpagoda_minimum hn

def directRange : Set ℝ := {z | ∃ n, 2≤n ∧ z∈directScores n}

theorem direct_sharp : IsGLB directRange D ∧ D ∉ directRange := by
  have he : directRange = nonpagodaRange := by
    ext z
    simp only [directRange,nonpagodaRange,Set.mem_ofPred_eq,directScores_eq]
  rw [he]
  exact sharp_nonpagoda




end
end WidthTwo.Orders
end

-- PointPeaks.lean
section



/-! The equalities at the maximum concern actual pairs of elements of a
minimizing order. Names X and Y follow any of the displayed representatives. -/
namespace WidthTwo
open Ch Paths
set_option maxHeartbeats 2300000
set_option linter.unusedSimpArgs false

theorem listed_interior {n : ℕ} (hl : 2≤n) (hu : n≤56) {w : Word} (hw : w∈winners n)
    {a b : ℕ} (hp : (a,b)∈peakList n w) : InteriorPair w a b := by
  have hh := small_peaks_all n hl hu
  simp only [peaksAt,listedOK,List.all_eq_true,Bool.and_eq_true,decide_eq_true_eq] at hh
  rw [winners,ite_eq_left hu] at hw
  exact (hh.2 _ hw).2 (a,b) hp

theorem mu_positive {n : ℕ} (hn : 2≤n) : 0 < mu n := by
  by_cases he : n=3
  · subst n;norm_num [mu,smallEntry,E3,Entry.value]
  exact lt_trans (by norm_num) (lt_trans third_below (mu_strict hn he))

namespace Orders
open Finset
open scoped Classical
noncomputable section
variable {α : Type} [PartialOrder α] [Fintype α]

theorem chance_le_zero {x y : α} (h : x≤y) : chance x y=0 := by
  have he : ((extensions α).filter fun R => R x y) = extensions α :=
    filter_true_of_mem (fun _ hR => (mem_extensions.mp hR).mono h)
  simp [chance,precedes,he,minority]

theorem chance_symm (x y : α) : chance x y = chance y x := by
  by_cases h : x=y
  · subst y;rfl
  rw [chance_pair _ _ h,chance_pair _ _ (Ne.symm h),min_comm]

namespace Labeling

theorem normalize_minimum {n : ℕ} (hn : 2≤n) (hl : Fintype.card α=n)
    (hw : WidthExactlyTwo α) (ha : ¬Separated α) (hm : delta α=mu n) :
    ∃ C : Labeling α, C.strip ∈ winners n := by
  obtain ⟨C⟩ := has_labeling hw.1
  rcases (classified_at C hl hn ha).mp hm with h|h
  · exact ⟨C,h⟩
  exact ⟨C.swap,by rw [C.strip_swap];exact h⟩

theorem same_side_zero (C : Labeling α) (x y : α) (h : C.side x=C.side y) :
    chance x y = 0 := by
  rcases C.coloring.total h with h|h
  · exact chance_le_zero h
  rw [chance_symm]
  exact chance_le_zero h

theorem interior_of_pos (C : Labeling α) (i : Fin C.p) (j : Fin C.q)
    (hp : 0<chance (C.e (.inl i)) (C.e (.inr j))) :
    InteriorPair C.strip (i.val+1) (j.val+1) := by
  have hx : ¬C.frame.xy i j := fun h => hp.ne' (chance_le_zero h)
  have hy : ¬C.frame.yx j i := fun h => hp.ne' ((chance_symm _ _).trans (chance_le_zero h))
  rw [C.xcuts] at hx
  rw [C.ycuts,Nat.add_comm j.val i.val] at hy
  let t := i.val+j.val+1
  have ht : t≤C.p+C.q := by dsimp [t];omega
  obtain ⟨h₁,h₂,h₃⟩ := C.frame.corridor.limits ht
  change bot (C.strip.take t) = _ at h₁
  change rightSum (C.strip.take t) = _ at h₂
  change states (C.strip.take t)+_+_=t+1 at h₃
  unfold InteriorPair
  rw [show i.val+1+(j.val+1)-1=t by unfold t;omega]
  dsimp only [t] at *
  omega

theorem chance_interior (C : Labeling α) (i : Fin C.p) (j : Fin C.q)
    (hp : InteriorPair C.strip (i.val+1) (j.val+1)) :
    ∃ t k : ℕ, t=i.val+j.val+1 ∧ k<states (C.strip.take t) ∧
      bot (C.strip.take t)+k=i.val+1 ∧
      chance (C.e (.inl i)) (C.e (.inr j)) =
        minority (total C.strip) (cut (C.strip.take t) (C.strip.drop t) k) := by
  let t := i.val+j.val+1
  have ht : t≤C.strip.length := by rw [C.length,C.card];dsimp [t];omega
  unfold InteriorPair at hp
  rw [show i.val+1+(j.val+1)-1=t by dsimp [t];omega] at hp
  let k := i.val+1-bot (C.strip.take t)
  have hk : bot (C.strip.take t)+k=i.val+1 := by dsimp [k];omega
  refine ⟨t,k,rfl,by omega,hk,?_⟩
  rw [←C.chance_equal,Frame.chance_yx]
  have he : C.frame.corridor.word=C.strip.take t++C.strip.drop t :=
    (List.take_append_drop t C.strip).symm
  exact Frame.chance_cut he i j k (by rw [List.length_take,min_eq_left ht]) hk

theorem finite_pair_maximum (C : Labeling α) {n : ℕ}
    (hl : 2≤n) (hu : n≤56) (hw : C.strip∈winners n) (i : Fin C.p) (j : Fin C.q) :
    chance (C.e (.inl i)) (C.e (.inr j)) = delta α ↔
      (i.val+1,j.val+1) ∈ peakList n C.strip := by
  obtain ⟨hL,_,hv⟩ := (all_minima n hl).wins C.strip hw
  have h (hi : InteriorPair C.strip (i.val+1) (j.val+1)) :
      chance (C.e (.inl i)) (C.e (.inr j)) = delta α ↔
      (i.val+1,j.val+1) ∈ peakList n C.strip := by
    obtain ⟨t,k,ht,hk,hb,he⟩ := C.chance_interior i j hi
    have hc := C.card
    have hl' := C.length
    rw [he,C.balance_eq,small_peaks hl hu hw t k (by omega) hk,hb,
      show t+1-(i.val+1)=j.val+1 by omega]
  constructor
  · intro hp
    have hh : 0<chance (C.e (.inl i)) (C.e (.inr j)) := by
      rw [hp,C.balance_eq,hv];exact mu_positive hl
    exact (h (C.interior_of_pos i j hh)).mp hp
  intro hp
  exact (h (listed_interior hl hu hw hp)).mpr hp

theorem large_pair_maximum (C : Labeling α) {n : ℕ}
    (hl : 57≤n) (hw : C.strip∈winners n) (i : Fin C.p) (j : Fin C.q) :
    chance (C.e (.inl i)) (C.e (.inr j)) = delta α ↔
      (i.val=0 ∧ j.val=0 ∧ frontRate C.strip=delta α) ∨
      (i.val+1=C.p ∧ j.val+1=C.q ∧ backRate C.strip=delta α) := by
  obtain ⟨hL,hi,hv⟩ := (all_minima n (by omega)).wins C.strip hw
  constructor
  · intro hp
    by_cases h : i.val=0 ∧ j.val=0
    · exact Or.inl ⟨h.1,h.2,(C.first_pair hi i j h.1 h.2).symm.trans hp⟩
    by_cases h' : i.val+1=C.p ∧ j.val+1=C.q
    · exact Or.inr ⟨h'.1,h'.2,(C.last_pair hi i j h'.1 h'.2).symm.trans hp⟩
    have hh : 0<chance (C.e (.inl i)) (C.e (.inr j)) := by
      rw [hp,C.balance_eq,hv];exact mu_positive (by omega)
    obtain ⟨t,k,ht,hk,hb,he⟩ := C.chance_interior i j (C.interior_of_pos i j hh)
    have hc := C.card
    have hl' := C.length
    have hl₁ : 2≤(C.strip.take t).length := by rw [List.length_take];omega
    have hl₂ : 2≤(C.strip.drop t).length := by rw [List.length_drop];omega
    have hlt := large_peaks_only_endpoints hl hw (List.take_append_drop t C.strip).symm hl₁ hl₂ k
    rw [←he,hp,C.balance_eq] at hlt
    exact (lt_irrefl _ hlt).elim
  rintro (⟨h₁,h₂,h⟩|⟨h₁,h₂,h⟩)
  · exact (C.first_pair hi i j h₁ h₂).trans h
  exact (C.last_pair hi i j h₁ h₂).trans h




end Labeling
end
end Orders
end WidthTwo
end

-- FirstSize.lean
section

namespace WidthTwo
open Ch Filter Topology
noncomputable section
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 200000000
set_option maxRecDepth 100000

def firstSizeChecks : Bool :=
  (List.range 41).all fun n =>
    let e := smallEntry n
    decide (n<2 ∨ n=3 ∨ (0<e.b ∧ 348843*e.b < e.a*1000000))

theorem firstSizeChecked : firstSizeChecks = true := by decide +kernel

theorem decimal_small {n : ℕ} (hl : 2≤n) (hu : n<41) (he : n≠3) : decimal < mu n := by
  have h := firstSizeChecked
  simp only [firstSizeChecks,List.all_eq_true,List.mem_range,decide_eq_true_eq] at h
  obtain ⟨hb,hg⟩ := ((h n hu).resolve_left (by omega)).resolve_left he
  rw [mu,ite_eq_left (by omega),Entry.value,decimal,
    div_lt_div_iff₀ (by norm_num) (by exact_mod_cast hb)]
  exact_mod_cast hg

theorem firstSizeWord {w : Word} (hi : Indecomp w) (hl : w.length=41)
    (hb : balance w≤decimal) : balance w=mu 41 := by
  rw [mu,ite_eq_left (by decide)]
  exact (smallOK_covered e41OK).2 w hl hi hb

theorem valid_components_empty {xs : List Word} (h : ∀ x ∈ xs, Atom x)
    (he : xs.flatten.length=0) : xs=[] := by
  cases xs with
  | nil => rfl
  | cons x xs =>
    have hh := (h x (by simp)).2.1
    rw [List.flatten_cons,List.length_append] at he
    omega

theorem Components.full {w x : Word} {xs : List Word} (hc : Components w xs)
    (hx : x∈xs) (hl : x.length=w.length) : w=x := by
  obtain ⟨a,b,rfl⟩ := List.mem_iff_append.mp hx
  have he := congrArg List.length hc.1
  simp only [List.flatten_append,List.flatten_cons,List.length_append] at he
  have ha : a=[] := valid_components_empty (fun z hz => hc.2 _ (by simp [hz])) (by omega)
  have hb : b=[] := valid_components_empty (fun z hz => hc.2 _ (by simp [hz])) (by omega)
  simpa [ha,hb] using hc.1.symm

namespace Orders
variable {α : Type} [PartialOrder α] [Fintype α]

theorem above_third (C : Labeling α) (h : (1:ℝ)/3 < delta α) : ¬Pagoda α := by
  obtain ⟨xs,hxs⟩ := C.valid.components
  rw [C.nonpagoda_iff hxs]
  by_contra! hn
  rw [C.balance_eq] at h
  exact not_le_of_gt h ((hxs.bound (by norm_num)).mpr
    (fun x hx => (hxs.2 _ hx).small_value (hn _ hx)))

theorem first_size (hw : WidthExactlyTwo α) (h₁ : (1:ℝ)/3<delta α) (h₂ : delta α≤decimal) :
    41≤Fintype.card α ∧ (Fintype.card α=41 → ¬Separated α ∧ delta α=mu 41) := by
  obtain ⟨C⟩ := has_labeling hw.1
  obtain ⟨xs,hxs⟩ := C.valid.components
  obtain ⟨x,hx,he⟩ := (C.nonpagoda_iff hxs).mp (above_third C h₁)
  have hi := (hxs.2 x hx).indecomp he.1
  have hh := hxs.length_le hx
  have hl := C.length
  rw [C.balance_eq] at h₂ ⊢
  have h₀ : 41≤x.length := by
    by_contra! hn
    exact not_lt_of_ge ((mu_lower hi).trans ((hxs.le hx).trans h₂))
      (decimal_small he.1 hn he.2)
  refine ⟨by omega,?_⟩
  intro hc
  have h' : C.strip=x := hxs.full hx (by omega)
  have hi' : Indecomp C.strip := by rwa [h']
  exact ⟨(C.atomic.mp hi').2,firstSizeWord hi' (by omega) h₂⟩

def firstType : Poset := representative 41 (by decide) E41.winners.head! (by decide +kernel)

theorem first_witness :
    Fintype.card firstType.carrier=41 ∧ WidthExactlyTwo firstType.carrier ∧
      (1:ℝ)/3 < delta firstType.carrier ∧ delta firstType.carrier < decimal ∧
      delta firstType.carrier=15348247/43997656 := by
  have hh := representative_spec 41 (by decide) E41.winners.head! (by decide +kernel)
  obtain ⟨hl,hw,_,hd⟩ := hh
  change delta firstType.carrier = mu 41 at hd
  have he : mu 41=(15348247:ℝ)/43997656 := by norm_num [mu,smallEntry,E41,Entry.value]
  rw [he] at hd
  exact ⟨hl,hw,by rw [hd];norm_num,by rw [hd];norm_num [decimal],hd⟩

theorem first_unique (hl : Fintype.card α=41) (hw : WidthExactlyTwo α)
    (h₁ : (1:ℝ)/3<delta α) (h₂ : delta α≤decimal) : Nonempty (α ≃o firstType.carrier) := by
  obtain ⟨ha,hv⟩ := (first_size hw h₁ h₂).2 hl
  obtain ⟨x,hx,he⟩ := (classified_isomorphism 41 (by decide) hl hw ha).mp hv
  have hw' : winners 41=[E41.winners.head!] := by decide +kernel
  have hh := hx
  rw [hw',List.mem_singleton] at hh
  subst x
  exact he

end Orders

theorem all_large_below {n : ℕ} (hn : 57≤n) : mu n < decimal := by
  obtain ⟨_,hl,hu⟩ := large_split hn
  rw [mu,ite_eq_right (by omega)]
  exact lt_of_le_of_lt ((template _).sandwich (template_good _ hl hu) _).2 (budget_small _)

theorem cycle_limit : Tendsto cycleNo atTop atTop := by
  apply tendsto_atTop.2
  intro m
  filter_upwards [eventually_ge_atTop (57+16*m)] with n hn
  unfold cycleNo;omega

theorem mu_limit : Tendsto mu atTop (𝓝 D) := by
  have hb : Tendsto (fun n => budget (cycleNo n)) atTop (𝓝 D) := h_beta_lim.comp cycle_limit
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' (tendsto_const_nhds (x:=D)) hb
  · filter_upwards [eventually_ge_atTop (57:ℕ)] with n hn
    exact (mu_strict (by omega) (by omega)).le
  filter_upwards [eventually_ge_atTop (57:ℕ)] with n hn
  obtain ⟨_,hl,hu⟩ := large_split hn
  rw [mu,ite_eq_right (by omega)]
  exact ((template _).sandwich (template_good _ hl hu) _).2

theorem nu_limit : Tendsto nu atTop (𝓝 D) := by
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' (tendsto_const_nhds (x:=D)) mu_limit
  · filter_upwards [eventually_ge_atTop (2:ℕ)] with n hn
    exact (nu_strict hn).le
  filter_upwards [eventually_ge_atTop (4:ℕ)] with n hn
  have hr := record_all (show 2≤n by omega)
  by_cases h : n=recordOrder n
  · exact (congrArg mu h).symm.le
  exact (hr.beats n (by omega) le_rfl (by omega) h).le






end
end WidthTwo
end

-- DecimalOrders.lean
section


/-! Exact spectrum of cardinalities below the literal decimal.
Ineligible small orders are excluded even with the upper endpoint included.
Qualifying orders through 56 each have one ordinary isomorphism type. -/
namespace WidthTwo
open Ch
noncomputable section
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

def DecimalOrder (n : ℕ) : Prop := n=41 ∨ n=44 ∨ n=47 ∨ n=50 ∨ n=53 ∨ 56≤n

instance (n : ℕ) : Decidable (DecimalOrder n) := by unfold DecimalOrder;infer_instance

def decimalCheck : Bool := (List.range 57).all fun n =>
  let e := smallEntry n
  decide (n<41 ∨ (0<e.b ∧ ((DecimalOrder n ∧ e.a*1000000<348843*e.b ∧ doubled n=false) ∨
      (¬DecimalOrder n ∧ 348843*e.b<e.a*1000000))))

theorem decimalCheck_ok : decimalCheck=true := by decide +kernel

theorem decimal_spec {n : ℕ} (hl : 41≤n) (hu : n≤56) :
    (DecimalOrder n ∧ mu n < decimal ∧ doubled n=false) ∨ (¬DecimalOrder n ∧ decimal < mu n) := by
  have h := decimalCheck_ok
  simp only [decimalCheck,List.all_eq_true,List.mem_range,decide_eq_true_eq] at h
  obtain ⟨hb,hh⟩ := (h n (by omega)).resolve_left (by omega)
  rw [mu,ite_eq_left hu,Entry.value,decimal]
  rcases hh with ⟨h,hv,hu'⟩ | ⟨h,hv⟩
  · left
    refine ⟨h,?_,hu'⟩
    rw [div_lt_div_iff₀ (by exact_mod_cast hb) (by norm_num)]
    exact_mod_cast hv
  right
  refine ⟨h,?_⟩
  rw [div_lt_div_iff₀ (by norm_num) (by exact_mod_cast hb)]
  exact_mod_cast hv

theorem DecimalOrder.low {n : ℕ} (hn : DecimalOrder n) : mu n<decimal := by
  by_cases hu : n≤56
  · have hl : 41≤n := by unfold DecimalOrder at hn;omega
    rcases decimal_spec hl hu with h|h
    · exact h.2.1
    exact (h.1 hn).elim
  exact all_large_below (by omega)

theorem decimal_covered {n : ℕ} (hn : DecimalOrder n) (hu : n≤56)
    {w : Word} (hw : w.length=n) (hi : Indecomp w) (hb : balance w ≤ decimal) :
    balance w=mu n := by
  rw [mu,ite_eq_left hu]
  rcases hn with rfl|rfl|rfl|rfl|rfl|hl
  · exact (smallOK_covered e41OK).2 w hw hi hb
  · exact (smallOK_covered e44OK).2 w hw hi hb
  · exact (smallOK_covered e47OK).2 w hw hi hb
  · exact (smallOK_covered e50OK).2 w hw hi hb
  · exact (smallOK_covered e53OK).2 w hw hi hb
  have he : n=56 := by omega
  rw [he] at hw ⊢
  exact (smallOK_covered e56OK).2 w hw hi hb

namespace Orders
variable {α β : Type} [PartialOrder α] [Fintype α] [PartialOrder β] [Fintype β]

theorem decimal_necessary {n : ℕ} (hl : Fintype.card α=n) (hw : WidthExactlyTwo α)
    (ha : ¬Separated α) (h₁ : (1:ℝ)/3 < delta α) (h₂ : delta α ≤ decimal) : DecimalOrder n := by
  have hlo := (first_size hw h₁ h₂).1
  rw [hl] at hlo
  by_cases hu : n≤56
  · rcases decimal_spec hlo hu with h|h
    · exact h.1
    have hm : delta α ∈ indecomposableScores n := ⟨⟨α,inferInstance,inferInstance⟩,hl,hw,ha,rfl⟩
    exact (not_lt_of_ge (((minimum_all_orders n (by omega)).2 hm).trans h₂) h.2).elim
  unfold DecimalOrder; omega

theorem decimal_orders (n : ℕ) :
    (∃ z ∈ indecomposableScores n, (1:ℝ)/3 < z ∧ z < decimal) ↔ DecimalOrder n := by
  constructor
  · rintro ⟨_,⟨A,hl,hw,ha,rfl⟩,h₁,h₂⟩
    exact decimal_necessary hl hw ha h₁ h₂.le
  intro h
  have hl : 41≤n := by unfold DecimalOrder at h;omega
  exact ⟨mu n,(minimum_all_orders n (by omega)).1,
    lt_trans third_below (mu_strict (by omega) (by omega)),h.low⟩

theorem decimal_small_minimal {n : ℕ} (hu : n≤56)
    (hl : Fintype.card α=n) (hw : WidthExactlyTwo α) (ha : ¬Separated α)
    (h₁ : (1:ℝ)/3 < delta α) (h₂ : delta α ≤ decimal) :
    delta α = mu n ∧ doubled n = false := by
  have hn := decimal_necessary hl hw ha h₁ h₂
  have hlow := (first_size hw h₁ h₂).1
  rw [hl] at hlow
  obtain ⟨C⟩ := has_labeling hw.1
  rw [C.balance_eq] at h₂ ⊢
  refine ⟨decimal_covered hn hu (C.length.trans hl) (C.atomic.mpr ⟨by omega,ha⟩) h₂,?_⟩
  rcases decimal_spec hlow hu with h|h
  · exact h.2.2
  exact (h.1 hn).elim

theorem decimal_unique {n : ℕ} (hu : n≤56)
    (hl : Fintype.card α=n) (hw : WidthExactlyTwo α) (ha : ¬Separated α)
    (h₁ : (1:ℝ)/3 < delta α) (h₂ : delta α ≤ decimal)
    (hl' : Fintype.card β=n) (hw' : WidthExactlyTwo β) (ha' : ¬Separated β)
    (h₁' : (1:ℝ)/3 < delta β) (h₂' : delta β ≤ decimal) :
    Nonempty (α ≃o β) := by
  obtain ⟨h,hd⟩ := decimal_small_minimal hu hl hw ha h₁ h₂
  have h' := (decimal_small_minimal hu hl' hw' ha' h₁' h₂').1
  have hlow := (first_size hw h₁ h₂).1
  have hn : 2≤n := by omega
  obtain ⟨x,hx,⟨ex⟩⟩ := (classified_isomorphism n hn hl hw ha).mp h
  obtain ⟨y,hy,⟨ey⟩⟩ := (classified_isomorphism n hn hl' hw' ha').mp h'
  obtain ⟨w,_,hs,_⟩ := one_type n hn hd
  have he : x=y := by
    have h₁x := hx
    have h₁y := hy
    rw [hs,List.mem_singleton] at h₁x h₁y
    exact h₁x.trans h₁y.symm
  subst y
  exact ⟨ex.trans ey.symm⟩



end Orders
end
end WidthTwo
end

-- SharpFamily.lean
section


/-! The matching sequence for the sharp constant, expressed as actual posets
with a prescribed strip. Repetition zero is included. -/
namespace WidthTwo.Orders
open Ch Filter Topology
noncomputable section

theorem reflected_mem (m : ℕ) :
    full m true [R,L] ∈ winners (58+16*m) := by
  rw [show 58+16*m=56+16*m+2 by omega,winners_formula m 2 (by decide) (by decide)]
  exact List.mem_cons_self

def reflectedOrder (m : ℕ) := representative (58+16*m) (by omega) _ (reflected_mem m)

theorem reflected_spec (m : ℕ) :
    let A := reflectedOrder m
    Fintype.card A.carrier=58+16*m ∧ WidthExactlyTwo A.carrier ∧
    ¬Separated A.carrier ∧ ¬DirectPagoda A ∧
    delta A.carrier=mu (58+16*m) ∧ D < delta A.carrier ∧ delta A.carrier < decimal ∧
    delta A.carrier=h ((f^[m]) ((1+q m)/(2+q m))) := by
  let A := reflectedOrder m
  have hs := representative_spec (58+16*m) (by omega) _ (reflected_mem m)
  have hw : WidthExactlyTwo A.carrier := hs.2.1
  have hd : delta A.carrier=mu (58+16*m) := hs.2.2.2
  have hl : D < delta A.carrier := by
    rw [hd]
    exact mu_strict (by omega) (by omega)
  obtain ⟨C⟩ := has_labeling hw.1
  have hnp : ¬ DirectPagoda A :=
    mt (direct_iff A hw.1).mp (above_third C (by linarith [D_window.1]))
  refine ⟨hs.1,hw,hs.2.2.1,hnp,hd,hl,hd.trans_lt (all_large_below (by omega)),?_⟩
  change delta A.carrier = _
  rw [hd,show 58+16*m=56+16*m+2 by omega,mu_formula m 2 (by decide) (by decide)]
  change h ((f^[m]) ((((1:ℕ):ℝ) + ((1:ℕ):ℝ)*q m) / (((2:ℕ):ℝ) + ((1:ℕ):ℝ)*q m))) = _
  norm_num

theorem reflected_limit :
    Tendsto (fun m => delta (reflectedOrder m).carrier) atTop (𝓝 D) := by
  have he : (fun m => delta (reflectedOrder m).carrier) = mu ∘ (fun m => 58+16*m) :=
    funext fun m => (reflected_spec m).2.2.2.2.1
  rw [he]
  apply mu_limit.comp
  apply tendsto_atTop.2
  intro n
  filter_upwards [eventually_ge_atTop n] with m hm
  change n ≤ 58+16*m
  omega

end
end WidthTwo.Orders
end

-- Dichotomy.lean
section

/-! The equality case at one third and the strict alternative, with the
recursive definition of a pagoda on ordinary finite orders. -/
namespace WidthTwo
open Paths
set_option maxHeartbeats 2200000

theorem states_of_singletons {xs : List Word}
    (hs : ∀ w ∈ xs, Valid w ∧ w.length=1) (t : ℕ) :
    states (xs.flatten.take t) = 1 := by
  induction xs generalizing t with
  | nil => simp only [List.flatten_nil,List.take_nil];rfl
  | cons w xs ih =>
    obtain ⟨hv,hl⟩ := hs w List.mem_cons_self
    cases t with
    | zero => rw [List.take_zero];rfl
    | succ t =>
      rw [List.flatten_cons,states_after hv _ (by omega)]
      exact ih (fun y hy => hs _ (List.mem_cons_of_mem _ hy)) _

namespace Orders
variable {α : Type} [PartialOrder α] [Fintype α]

omit [Fintype α] in
theorem Labeling.nonsingleton (C : Labeling α) (hw : WidthExactlyTwo α)
    {xs : List Word} (hc : Components C.strip xs) : ∃ x ∈ xs, 2≤x.length := by
  by_contra! hh
  apply (C.exact_iff.mp hw)
  intro i j
  rw [C.xcuts,C.ycuts,Nat.add_comm j.val i.val]
  let t := i.val+j.val+1
  have ht : t≤C.p+C.q := by dsimp [t];omega
  obtain ⟨h₁,h₂,h₃⟩ := C.frame.corridor.limits ht
  change bot (C.strip.take t) = _ at h₁
  change rightSum (C.strip.take t) = _ at h₂
  change states (C.strip.take t)+_+_=t+1 at h₃
  have hs : states (C.strip.take t) = 1 := by
    rw [←hc.1]
    apply states_of_singletons
    intro x hx
    exact ⟨(hc.2 _ hx).1,by have := (hc.2 _ hx).2.1; have := hh x hx;omega⟩
  dsimp only [t] at *
  omega

theorem width_two_gap (A : Poset) (hw : WidthExactlyTwo A.carrier) :
    (DirectPagoda A ∧ delta A.carrier = 1/3) ∨
    (¬DirectPagoda A ∧ D < delta A.carrier) := by
  obtain ⟨C⟩ := has_labeling hw.1
  obtain ⟨xs,hc⟩ := C.valid.components
  obtain ⟨x,hx,hsize⟩ := C.nonsingleton hw hc
  by_cases hp : DirectPagoda A
  · have hpg := (direct_iff A hw.1).mp hp
    have he : x.length=3 := by
      by_contra hn
      exact (C.nonpagoda_iff hc).mpr ⟨x,hx,hsize,hn⟩ hpg
    left
    refine ⟨hp,le_antisymm (le_of_not_gt fun ht => above_third C ht hpg) ?_⟩
    rw [C.balance_eq,←(hc.2 _ hx).value_three he]
    exact hc.le hx
  have hcard : 2≤Fintype.card A.carrier :=
    hsize.trans ((hc.length_le hx).trans_eq C.length)
  exact Or.inr ⟨hp,strict_nonpagoda
    ⟨_,hcard,A,rfl,hw,mt (direct_iff A hw.1).mpr hp,rfl⟩⟩

end Orders
end WidthTwo
end

-- Rate.lean
section

/-! Exact periodic asymptotics. An explicit uniform two-term error bound
for each residue implies the claimed big-O estimate. -/
namespace WidthTwo.Rate
open Filter Topology Function
noncomputable section
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 3500000
def yStar : ℝ := (-3*Real.sqrt 433-21)/64
def decay : ℝ := (21-Real.sqrt 433)/(21+Real.sqrt 433)
def cross (z : ℝ) := (xStar-z)/(z-yStar)
def K : ℝ := 670680*(xStar-yStar)/(1998180+1449492*xStar)^2
def H : ℝ := (1998180+1449492*yStar)/(1998180+1449492*xStar)
def qStar : ℝ := (32/27)*xStar
def seed : ℝ := (27/32)*(1449492/1998180)
def leading (k : ℕ) := K * cross ((template k).mat.score qStar)
def lipschitz (M : Block) := |(M.a:ℝ)*M.d - (M.b:ℝ)*M.c|
def error (k : ℕ) := 6*lipschitz (template k).mat+1

theorem y_eq : 32*yStar^2+21*yStar-27=0 := by
  unfold yStar
  nlinarith only [Real.sq_sqrt (show (0:ℝ)≤433 by norm_num)]

theorem y_window : -(131:ℝ)/100 < yStar ∧ yStar < -1 := by
  unfold yStar
  obtain ⟨h₁,h₂⟩ := sqrt433_window
  constructor <;> linarith

theorem separation : 0 < xStar-yStar ∧ xStar-yStar ≤ 2 := by
  obtain ⟨h₁,h₂⟩ := xStar_window
  obtain ⟨h₃,h₄⟩ := y_window
  constructor <;> linarith

theorem decay_window : 0 < decay ∧ decay < 1 := by
  unfold decay
  have h : 0 < Real.sqrt 433 := by positivity
  have hh : Real.sqrt 433 < 21 := by linarith [sqrt433_window.2]
  constructor
  · exact div_pos (sub_pos.mpr hh) (by positivity)
  apply (div_lt_iff₀ (by positivity)).mpr; linarith

theorem K_window : 0 < K ∧ K ≤ 1 := by
  unfold K
  have hx := xStar_pos
  have hs := separation.1
  constructor
  · positivity
  apply (div_le_iff₀ (by positivity)).mpr
  nlinarith [separation.2,sq_nonneg xStar]

theorem H_window : 0 < H ∧ H ≤ 1 := by
  unfold H
  have hx := xStar_pos
  have hp : 0 < 1998180+1449492*yStar := by linarith [y_window.1]
  constructor
  · positivity
  apply (div_le_iff₀ (by positivity)).mpr;linarith [y_window.2]

theorem cross_range {z : ℝ} (hz : 0≤z) (hu : z≤xStar) :
    0≤cross z ∧ cross z≤1 := by
  unfold cross
  have hy : 0<z-yStar := by linarith [y_window.2]
  exact ⟨div_nonneg (sub_nonneg.mpr hu) hy.le,
    (div_le_iff₀ hy).mpr (by linarith [y_window.2,xStar_window.2])⟩

theorem cross_fix {z : ℝ} (hz : 0≤z) : cross (f z) = decay*cross z := by
  have hx := xStar_eq
  have hy := y_eq
  have hf : 0 < 42+32*z := by positivity
  have he₁ : xStar - f z = (21-32*xStar)*(xStar-z)/(42+32*z) := by
    unfold f;field_simp;nlinarith only [hx]
  have he₂ : f z-yStar = (21-32*yStar)*(z-yStar)/(42+32*z) := by
    unfold f;field_simp;nlinarith only [hy]
  have hd : decay = (21-32*xStar)/(21-32*yStar) := by
    unfold decay xStar yStar
    have hs : 0<Real.sqrt 433 := by positivity
    have h₀ : 0 < 21-32*((-3*Real.sqrt 433-21)/64) := by linarith
    rw [div_eq_div_iff (by positivity) h₀.ne'];ring
  have h₁ : 0<21-32*yStar := by linarith [y_window.2]
  have h₂ : 0<z-yStar := by linarith [y_window.2]
  unfold cross
  rw [he₁,he₂,hd]
  field_simp

theorem cross_iter {z : ℝ} (hz : 0≤z) (m : ℕ) :
    cross ((f^[m]) z) = decay^m * cross z := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [iterate_succ_apply',cross_fix (iter_nonneg m hz),ih,pow_succ]
    ring

theorem h_difference {z : ℝ} (hz : 0≤z) (hu : z≤xStar) :
    h z - D = K * cross z / (1 + H * cross z) := by
  have hp : 0 < 1+H*cross z := by
    have hh := H_window.1
    have hc := (cross_range hz hu).1
    positivity
  have hx := xStar_pos
  have hy : 0<z-yStar := by linarith [y_window.2]
  rw [←h_fixed,eq_div_iff hp.ne']
  unfold h K H cross
  field_simp
  ring

theorem exact_formula {z : ℝ} (hz : 0≤z) (hu : z≤xStar) (m : ℕ) :
    h ((f^[m]) z) - D =
      K * decay^m * cross z / (1 + H*decay^m*cross z) := by
  have hh : (f^[m]) z ≤ xStar :=
    ((iter_strict m).monotoneOn hz xStar_pos.le hu).trans_eq (iter_fixed m)
  rw [h_difference (iter_nonneg _ hz) hh,cross_iter hz]
  ring

theorem q_conjugate (m : ℕ) : q m = (32/27)*((f^[m]) seed) := by
  induction m with
  | zero => norm_num [seed,q]
  | succ m ih =>
    rw [q_next,ih,iterate_succ_apply']
    have ht := iter_nonneg m (show 0 ≤ seed by norm_num [seed])
    unfold g f
    field_simp

theorem seed_range : 0 ≤ seed ∧ seed≤xStar := by
  unfold seed
  exact ⟨by norm_num,by linarith [xStar_window.1]⟩

theorem q_limit : Tendsto q atTop (𝓝 qStar) := by
  have he : q = fun m => (32/27)*((f^[m]) seed) := funext q_conjugate
  rw [he]
  exact (iter_tendsto seed seed_range.1 seed_range.2).const_mul ((32:ℝ)/27)

theorem qStar_pos : 0<qStar := by unfold qStar;have := xStar_pos;positivity
theorem q_nonneg (m : ℕ) : 0≤q m := by linarith [(q_all m).1]

theorem q_rate (m : ℕ) : |q m - qStar| ≤ 3*decay^m := by
  have hp := pow_pos decay_window.1 m
  have hc := (cross_range seed_range.1 seed_range.2).2
  let z := (f^[m]) seed
  have hz : 0 ≤ z := iter_nonneg m seed_range.1
  have hu : z ≤ xStar :=
    ((iter_strict m).monotoneOn seed_range.1 xStar_pos.le seed_range.2).trans_eq (iter_fixed m)
  have he : cross z = decay^m * cross seed := cross_iter seed_range.1 m
  have hh : cross z ≤ decay^m := he.trans_le (mul_le_of_le_one_right hp.le hc)
  have hy : 0 < z-yStar := by linarith [y_window.2]
  unfold cross at hh
  have hc' := (div_le_iff₀ hy).mp hh
  rw [q_conjugate,qStar]
  change |(32/27)*z - (32/27)*xStar| ≤ _
  rw [abs_of_nonpos (by linarith)]
  have h₁ : z-yStar ≤ 2 := by linarith [separation.2]
  linarith [mul_le_mul_of_nonneg_left h₁ hp.le]

theorem cross_lipschitz {x y : ℝ} (hx : 0≤x) (hy : 0≤y) :
    |cross x-cross y| ≤ 2*|x-y| := by
  have hu : 1 ≤ x-yStar := by linarith [y_window.2]
  have hv : 1 ≤ y-yStar := by linarith [y_window.2]
  have h₁ : 0<x-yStar := by linarith
  have h₂ : 0<y-yStar := by linarith
  have he : cross x-cross y = (xStar-yStar)*(y-x)/((x-yStar)*(y-yStar)) := by
    unfold cross
    field_simp
    ring
  rw [he,abs_div,abs_mul,abs_of_pos separation.1,abs_sub_comm y x,
    abs_of_pos (mul_pos h₁ h₂)]
  exact le_trans (div_le_self (by have := separation.1;positivity) (one_le_mul_of_one_le_of_one_le hu hv))
    (mul_le_mul_of_nonneg_right separation.2 (abs_nonneg _))

theorem score_lipschitz {M : Block} (ha : 0<M.a) {x y : ℝ} (hx : 0≤x) (hy : 0≤y) :
    |M.score x - M.score y| ≤ lipschitz M * |x-y| := by
  have hp : 1 ≤ (M.a:ℝ) := by exact_mod_cast ha
  have h₁ : 1 ≤ (M.a:ℝ) + M.b*x := by linarith [mul_nonneg (Nat.cast_nonneg M.b) hx]
  have h₂ : 1 ≤ (M.a:ℝ) + M.b*y := by linarith [mul_nonneg (Nat.cast_nonneg M.b) hy]
  have h₁' : 0 < (M.a:ℝ) + M.b*x := by linarith
  have h₂' : 0 < (M.a:ℝ) + M.b*y := by linarith
  have he : M.score x - M.score y =
      ((M.a:ℝ)*M.d - (M.b:ℝ)*M.c)*(x-y) / ((M.a+M.b*x)*(M.a+M.b*y)) := by
    unfold Block.score
    field_simp
    ring
  rw [he,abs_div,abs_mul,abs_of_pos (mul_pos h₁' h₂')]
  exact div_le_self (by positivity) (one_le_mul_of_one_le_of_one_le h₁ h₂)

end
end WidthTwo.Rate
end

-- Asymptotic.lean
section

namespace WidthTwo.Rate
open Filter Topology Asymptotics
noncomputable section
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 3200000
variable {k : ℕ}

theorem score_positive (hl : 1≤k) (hu : k≤16) : 0 < (template k).mat.a := by
  have h := template_good k hl hu
  simp only [Template.good,Block.check,Bool.and_eq_true,decide_eq_true_eq] at h
  exact h.1.1.2.1.1

theorem score_tendsto (hl : 1≤k) (hu : k≤16) :
    Tendsto (fun m => (template k).mat.score (q m)) atTop (𝓝 ((template k).mat.score qStar)) := by
  let M := (template k).mat
  have ha : 0 < (M.a:ℝ) := by exact_mod_cast score_positive hl hu
  have hq := qStar_pos
  have h₀ : (M.a:ℝ)+M.b*qStar ≠ 0 := by positivity
  exact ((q_limit.const_mul (M.d:ℝ)).const_add (M.c:ℝ)).div
    ((q_limit.const_mul (M.b:ℝ)).const_add (M.a:ℝ)) h₀

theorem score_range (hl : 1≤k) (hu : k≤16) (m : ℕ) :
    0 ≤ (template k).mat.score (q m) ∧ (template k).mat.score (q m) ≤ f beta :=
  ⟨score_nn _ hl hu,((template k).properties (template_good _ hl hu) m).2.2.2.2.1⟩

theorem f_beta_bound : f beta < xStar := (iter_beta 1).2

theorem score_limit_range (hl : 1≤k) (hu : k≤16) :
    0≤(template k).mat.score qStar ∧ (template k).mat.score qStar < xStar := by
  have hlim := score_tendsto hl hu
  exact ⟨ge_of_tendsto hlim (Eventually.of_forall fun m => (score_range hl hu m).1),
    lt_of_le_of_lt (le_of_tendsto hlim (Eventually.of_forall fun m => (score_range hl hu m).2))
      f_beta_bound⟩

theorem leading_pos (hl : 1≤k) (hu : k≤16) : 0 < leading k := by
  obtain ⟨h₁,h₂⟩ := score_limit_range hl hu
  exact mul_pos K_window.1 (div_pos (sub_pos.mpr h₂) (by linarith [y_window.2]))

theorem cross_error (hl : 1≤k) (hu : k≤16) (m : ℕ) :
    |cross ((template k).mat.score (q m))-cross ((template k).mat.score qStar)| ≤
      6*lipschitz (template k).mat * decay^m := by
  have h₀ : 0≤lipschitz (template k).mat := abs_nonneg _
  apply le_trans (cross_lipschitz (score_nn _ hl hu) (score_limit_range hl hu).1)
  have h₁ := score_lipschitz (score_positive hl hu) (q_nonneg m) qStar_pos.le
  have h₂ := (h₁.trans (mul_le_mul_of_nonneg_left (q_rate m) h₀))
  linarith only [h₂]

theorem quadratic_error {p u v L : ℝ} (hp : 0<p) (hu : 0≤u ∧ u≤1) (hv : 0≤v ∧ v≤1)
    (hl : |u-v| ≤ 6*L*p) :
    |K*p*u/(1+H*p*u)-K*v*p| ≤ (6*L+1)*p^2 := by
  have hk := K_window.1
  have hh := H_window.1
  have hu' := hu.1
  have hv' := hv.1
  have ht : 0 < 1+H*p*u := by positivity
  have he : K*p*u/(1+H*p*u)-K*v*p =
      (K*p/(1+H*p*u))*((u-v)-H*p*u*v) := by
    field_simp
    ring
  have h₁ : K*p/(1+H*p*u) ≤ p :=
    le_trans (div_le_self (by positivity) (le_add_of_nonneg_right (by positivity)))
      (mul_le_of_le_one_left hp.le K_window.2)
  have h₂ : H*p*u*v ≤ p := by
    apply le_trans (mul_le_of_le_one_right (by positivity) hv.2)
    apply le_trans (mul_le_of_le_one_right (by positivity) hu.2)
    exact mul_le_of_le_one_left hp.le H_window.2
  have h₃ : |(u-v)-H*p*u*v| ≤ 6*L*p+p := by
    apply le_trans (abs_sub _ _)
    rw [abs_of_nonneg (show 0≤H*p*u*v by positivity)]
    exact add_le_add hl h₂
  rw [he,abs_mul,abs_of_pos (show 0 < K*p/(1+H*p*u) by positivity)]
  exact (mul_le_mul h₁ h₃ (abs_nonneg _) hp.le).trans_eq (by ring)

theorem exact_minimum (hl : 1≤k) (hu : k≤16) (m : ℕ) :
    mu (56+16*m+k)-D =
      K*decay^m*cross ((template k).mat.score (q m)) /
        (1+H*decay^m*cross ((template k).mat.score (q m))) := by
  rw [mu_formula _ _ hl hu]
  obtain ⟨hl',hu'⟩ := score_range hl hu m
  exact exact_formula hl' (hu'.trans f_beta_bound.le) m

theorem mu_error (hl : 1≤k) (hu : k≤16) (m : ℕ) :
    |mu (56+16*m+k)-D-leading k*decay^m| ≤ error k * decay^(2*m) := by
  obtain ⟨hz,hz'⟩ := score_range hl hu m
  obtain ⟨hv,hv'⟩ := score_limit_range hl hu
  rw [exact_minimum hl hu m,Nat.mul_comm 2 m,pow_mul]
  exact quadratic_error (pow_pos decay_window.1 m)
    (cross_range hz (hz'.trans f_beta_bound.le)) (cross_range hv hv'.le) (cross_error hl hu m)

theorem mu_asymptotic (hl : 1≤k) (hu : k≤16) :
    0 < leading k ∧ (fun m : ℕ => mu (56+16*m+k)-D-leading k*decay^m) =O[atTop]
      (fun m : ℕ => decay^(2*m)) := by
  refine ⟨leading_pos hl hu,isBigO_iff.mpr ⟨error k,?_⟩⟩
  apply Eventually.of_forall
  intro m
  simp only [Real.norm_eq_abs,abs_of_pos (pow_pos decay_window.1 _)]
  exact mu_error hl hu m

theorem nu_at (hl : 1≤k) (hu : k≤16) (m : ℕ) :
    nu (56+16*m+k) = mu (56+16*m+blockLeader (decide (m=0)) k) := by
  unfold nu recordOrder cycleNo residue
  rw [ite_eq_right (by omega),show (56+16*m+k-57)/16=m by omega,
    show (56+16*m+k-57)%16+1=k by omega]

theorem late_bounds (_hl : 1≤k) (_hu : k≤16) :
    1≤blockLeader false k ∧ blockLeader false k ≤16 := by
  unfold blockLeader
  split_ifs <;> omega

theorem nu_asymptotic (hl : 1≤k) (hu : k≤16) :
    0 < leading (blockLeader false k) ∧
      (fun m : ℕ => nu (56+16*m+k)-D-leading (blockLeader false k)*decay^m) =O[atTop]
      (fun m : ℕ => decay^(2*m)) := by
  obtain ⟨hj,hj'⟩ := late_bounds hl hu
  refine ⟨leading_pos hj hj',isBigO_iff.mpr ⟨error (blockLeader false k),?_⟩⟩
  filter_upwards [eventually_gt_atTop (0:ℕ)] with m hm
  simp only [Real.norm_eq_abs,abs_of_pos (pow_pos decay_window.1 _)]
  rw [nu_at hl hu,decide_eq_false (show m≠0 by omega)]
  exact mu_error hj hj' m




end
end WidthTwo.Rate
end

-- LadderData.lean
section


namespace WidthTwo.Ladder
open Ch
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 200000000
set_option maxRecDepth 100000
def S : Word := [L,P,M,R,L,P,M,R,P,L,M,R,P,L,M]
def front : Word := P::S

def zSeed (v : Span) := Cell.start 348844 1000000 [] v 0 [guardZ 64728 100000]
def firstSeed := zSeed (Span.same [2640,2004])
def repeatSeed := zSeed ⟨[100000,76695],[100000,76715]⟩

def cannotFinish (s : Cell) :=
  !(decide (s.v.lo.length=2) && s.rows.all (·.canMeet (Span.same [1,1])))

def notEarly (os : List Sheet) :=
  (List.range os.length).all (fun k =>
    (search 348844 1000000 [repeatSeed] (os.take k)).all cannotFinish)

def rightStarts (ss : List Cell) :=
  ss.all fun s => decide (s.w.head? ≠ some R ∨ s.w.take B.length=B)

def startD0 : Sheet := [[[],[],[],[],[(2,0)],[],[],[]]]
def startD1 : Sheet := [[[(1,813945675508),(4,1061054324490)],[],[(1,813945675508),(4,1061054324490)],[],[(1,145351441496),(4,479648558502)],[],[(1,0),(4,2)],[]],[[],[],[],[],[],[],[],[]]]
def startD2 : Sheet := [[[(1,174488920418),(5,2906804861197),(6,4418706218382)],[],[(1,174488920418),(5,2906804861197),(6,4418706218382)],[],[(1,813945675508),(6,2936054324490)],[],[(1,813945675508),(6,2936054324490)],[]],[[(1,174488920418),(5,2906804861197),(6,4418706218382)],[],[(1,174488920418),(5,2906804861197),(6,4418706218382)],[],[(1,813945675508),(6,2936054324490)],[],[(1,813945675508),(6,2936054324490)],[]],[[(1,1191837026526),(6,5058162973472)],[],[(1,1191837026526),(6,5058162973472)],[],[(2,0)],[],[(2,0)],[]],[[(1,1191837026526),(6,5058162973472)],[],[(1,1191837026526),(6,5058162973472)],[],[(2,0)],[],[],[]],[[],[],[],[],[],[],[],[]],[[],[(0,813945675508),(5,4186054324490)],[],[(5,0)],[],[(0,813945675508),(5,4186054324490)],[],[]],[[(1,188945675508),(6,2311054324490)],[],[(1,188945675508),(6,2311054324490)],[],[(2,0)],[],[],[]]]
def startD3 : Sheet := [[[],[],[],[],[],[(0,203402430598),(3,3517348106107),(8,14404249463292)],[],[(0,203402430598),(3,3517348106107),(8,14404249463292)]],[[],[],[],[(3,0)],[],[],[],[(3,0)]],[[],[(3,436054324490),(8,2063945675508)],[],[(3,436054324490),(8,2063945675508)],[],[(3,436054324490),(8,2063945675508)],[],[(3,436054324490),(8,2063945675508)]],[[],[],[],[(3,0)],[],[],[],[]]]
def startD4 : Sheet := [[[],[(0,2877555397904),(5,4127891351017),(6,494553251076)],[],[(0,898546364196),(5,1110048085916),(9,491405549885)],[(2,305159638083),(5,1031916845568),(10,3037923516346)],[(0,3402030018500),(5,11802716224549),(6,8545253756948)],[(2,305159638083),(5,1031916845568),(10,3037923516346)],[(0,201549519500),(5,298450480498)]],[[],[(0,7267684059220),(5,9012573263410),(9,3719742677367)],[],[(0,558162973472),(5,2691837026526)],[(2,305159638083),(5,1031916845568),(10,3037923516346)],[(0,8197619728562),(5,11802380271436)],[(2,305159638083),(5,1031916845568),(10,3037923516346)],[(0,3561054324490),(5,9563945675508)]],[[],[(0,930271622454),(5,1162923516346),(9,406804861197)],[],[(0,1918706218382),(5,11831293781616)],[],[(0,7325511079580),(5,10174488920418)],[],[(0,4),(5,13)]],[[],[(0,7325511079580),(5,10174488920418)],[],[(0,4),(5,13)],[],[(0,7325511079580),(5,10174488920418)],[],[(0,4),(5,13)]],[[],[(0,813945675508),(5,1217304324490)],[],[(0,5436054324490),(5,17063945675508)],[],[(0,813945675508),(5,1217304324490)],[],[(0,5436054324490),(5,17063945675508)]],[[],[],[],[],[(2,0)],[],[],[]]]
def startD5 : Sheet := [[[],[(3,15526676015),(4,1012060563064),(7,1472412760918)],[],[(4,201549519500),(7,298450480498)],[],[(3,15526676015),(4,1012060563064),(7,1472412760918)],[],[(4,201549519500),(7,298450480498)]],[[],[(4,201549519500),(7,298450480498)],[],[(4,201549519500),(7,298450480498)],[],[(4,201549519500),(7,298450480498)],[],[(4,201549519500),(7,298450480498)]],[[],[(4,8197619728562),(7,11802380271436)],[],[(4,8197619728562),(7,11802380271436)],[],[(4,8197619728562),(7,11802380271436)],[],[(4,8197619728562),(7,11802380271436)]],[[],[(0,2572619728562),(7,13052380271436)],[],[(3,0)],[],[(0,2572619728562),(7,13052380271436)],[],[(3,0)]],[[],[(0,8141136520654),(4,42321815595337),(7,89537047884006)],[],[(0,3023466761256),(7,11164267328798),(11,812265909943)],[],[(0,8141136520654),(4,42321815595337),(7,89537047884006)],[],[(0,7325511079580),(7,27674488920418)]],[[],[(0,1918706218382),(7,11831293781616)],[],[(3,0)],[],[(0,2572619728562),(7,11802380271436)],[],[(3,0)]],[[],[(0,8141136520654),(4,42321815595337),(7,89537047884006)],[],[(0,7325511079580),(7,27674488920418)],[],[(0,8141136520654),(4,42321815595337),(7,89537047884006)],[],[(0,7325511079580),(7,27674488920418)]],[[],[(0,2572619728562),(7,11802380271436)],[],[(3,0)],[],[(0,2572619728562),(7,11802380271436)],[],[(3,0)]],[[],[(0,8141136520654),(4,42321815595337),(7,89537047884006)],[],[(0,7325511079580),(7,27674488920418)],[],[(0,8141136520654),(4,42321815595337),(7,89537047884006)],[],[(0,7325511079580),(7,27674488920418)]],[[],[(0,2572619728562),(7,11802380271436)],[],[(3,0)],[],[(0,2572619728562),(7,11802380271436)],[],[(3,0)]],[[],[(0,8141136520654),(4,42321815595337),(7,89537047884006)],[],[(0,7325511079580),(7,27674488920418)],[],[(0,8141136520654),(4,42321815595337),(7,89537047884006)],[],[(0,7325511079580),(7,27674488920418)]],[[],[(0,2572619728562),(7,11802380271436)],[],[(3,0)],[],[(0,2572619728562),(7,11802380271436)],[],[]],[[],[],[],[(0,813945675508),(7,3404804324490)],[],[],[],[(0,813945675508),(7,3404804324490)]],[[],[(0,393753980146),(7,2106246019852)],[],[(3,0)],[],[(0,393753980146),(7,2106246019852)],[],[(3,0)]],[[],[],[],[(0,813945675508),(7,3404804324490)],[],[],[],[(0,813945675508),(7,3404804324490)]],[[],[(0,393753980146),(7,2106246019852)],[],[(3,0)],[],[(0,393753980146),(7,2106246019852)],[],[]],[[],[(3,123554324490),(12,2376445675508)],[],[(3,123554324490),(12,2376445675508)],[],[(3,123554324490),(12,2376445675508)],[],[(3,123554324490),(12,2376445675508)]],[[],[],[],[(3,0)],[],[],[],[]]]
def startD6 : Sheet := [[[(2,51712280209766),(5,35543645490498),(9,36494074299733)],[(0,21363302368928),(5,29069728377544),(6,5816969253525)],[(2,5436054324490),(9,11438945675508)],[(0,145351441496),(9,354648558502)],[(2,51712280209766),(5,35543645490498),(9,36494074299733)],[(0,21806075755679),(5,65990114361492),(6,49703809882826)],[(2,5436054324490),(9,11438945675508)],[(0,479648558502),(5,645351441496)]],[[(2,51712280209766),(5,35543645490498),(9,36494074299733)],[(0,21806075755679),(5,65990114361492),(6,49703809882826)],[(2,5436054324490),(9,11438945675508)],[(0,479648558502),(5,645351441496)],[(2,51712280209766),(5,35543645490498),(9,36494074299733)],[(0,21806075755679),(5,65990114361492),(6,49703809882826)],[(2,5436054324490),(9,11438945675508)],[(0,479648558502),(5,645351441496)]],[[(2,13981644034552),(5,11189373370364),(9,11078982595081)],[(0,21514924935201),(5,58141136520654),(6,35343938544142)],[(2,3808162973472),(9,10566837026526)],[(0,1595195675508),(5,2311054324490)],[(2,13981644034552),(5,11189373370364),(9,11078982595081)],[(0,21514924935201),(5,58141136520654),(6,35343938544142)],[(2,3808162973472),(9,10566837026526)],[(0,1595195675508),(5,2311054324490)]],[[],[],[(1,25256526107376),(2,207031336681085),(9,651462137211536)],[],[(2,0)],[],[(2,0)],[]],[[],[],[],[],[],[],[],[]],[[(1,72619728562),(14,17427380271436)],[],[(1,72619728562),(14,17427380271436)],[],[(2,0)],[],[],[]]]
def startD7 : Sheet := [[[(1,110179192264000),(4,161355217951754),(8,10965589784243)],[],[(1,34999664046886),(4,52500335953112)],[(3,15225932831631),(4,86421129389288),(11,232727937779078)],[(1,138815553941958),(4,103967154965769),(8,668467291092270)],[],[(1,31308162973472),(4,89941837026526)],[(4,2703402430598),(11,7921597569400)]],[[],[],[],[],[],[(0,460936397314),(3,10023538260371),(16,828890525342312)],[],[(0,460936397314),(3,10023538260371),(16,828890525342312)]],[[],[],[],[(3,0)],[],[],[],[(3,0)]],[[],[(3,174488920418),(16,16075511079580)],[],[(3,174488920418),(16,16075511079580)],[],[(3,174488920418),(16,16075511079580)],[],[(3,174488920418),(16,16075511079580)]],[[],[],[],[(3,0)],[],[],[],[]]]
def startD8 : Sheet := [[[(1,113522744898377),(5,633628221359676),(6,2176972781853392),(13,3040876251888551)],[],[(1,154243915703495),(5,5092218622635010),(6,18713425964769467),(13,41763861496892024)],[],[(1,24203545428828),(6,133687491178519),(13,137108963392650)],[],[(1,121447376817026),(6,1191783274028919),(13,2771769349154052)],[]],[[(1,2322619728562),(6,12177380271436)],[],[(1,2322619728562),(6,12177380271436)],[],[(2,0)],[],[(2,0)],[]],[[],[(0,155532223084656),(5,214476197285629),(6,32491579629712)],[],[(0,354085182220742),(5,305303538000734),(9,378111279778521)],[(2,518223738447),(5,1750539679226),(18,104106236582324)],[(0,240544274311800),(5,784150736162701),(6,584054989525496)],[(2,518223738447),(5,1750539679226),(18,104106236582324)],[(0,14325511079580),(5,20174488920418)]],[[],[(0,79364910635378),(5,67169499580376),(9,88465589784243)],[],[(0,4884010006166),(9,33865989993832)],[(2,518223738447),(5,1750539679226),(18,104106236582324)],[(0,65522794855030),(5,89477205144968)],[(2,518223738447),(5,1750539679226),(18,104106236582324)],[(0,5561054324490),(5,14563945675508)]],[[],[(0,122104281591530),(5,97713459481526),(9,152682258926941)],[],[(0,8547269475626),(9,90202730524372)],[],[(0,59418034312156),(5,78081965687842)],[],[(0,12376445675508),(5,33561054324490)]],[[],[(0,59418034312156),(5,78081965687842)],[],[(0,12376445675508),(5,33561054324490)],[],[(0,59418034312156),(5,78081965687842)],[],[(0,12376445675508),(5,33561054324490)]],[[],[(0,813945675508),(5,1158710574490)],[],[(0,16134010006166),(5,50115989993832)],[],[(0,813945675508),(5,1158710574490)],[],[(0,8436054324490),(5,26063945675508)]],[[],[],[],[],[(2,0)],[],[],[]]]
def startD9 : Sheet := [[[],[(3,243918928514731),(4,1013166061678402),(7,1025415009806864)],[],[(0,12658406255918),(4,259730264008905),(7,410111329735174)],[],[(3,243918928514731),(4,1013166061678402),(7,1025415009806864)],[],[(4,14325511079580),(7,20174488920418)]],[[],[(0,12658406255918),(4,259730264008905),(7,410111329735174)],[],[(0,12658406255918),(4,259730264008905),(7,410111329735174)],[],[(4,14325511079580),(7,20174488920418)],[],[(4,14325511079580),(7,20174488920418)]],[[],[(0,94518415393496),(4,919445108715415),(7,1601036475891086)],[],[(0,65522794855030),(7,239477205144968)],[],[(0,94518415393496),(4,919445108715415),(7,1601036475891086)],[],[(0,65522794855030),(7,239477205144968)]],[[],[(0,22250274791950),(7,81420995862455),(11,45078729345592)],[],[(3,0)],[],[(0,4328402430598),(7,19796597569400)],[],[(3,0)]],[[],[(0,75766154163614),(4,1479571823394341),(11,5384662022442042)],[],[(0,6715639740896),(11,60159360259102)],[],[(0,75766154163614),(4,1479571823394341),(11,5384662022442042)],[],[(0,59418034312156),(7,210581965687842)]],[[],[(0,8547269475626),(11,90202730524372)],[],[(3,0)],[],[(0,4328402430598),(7,18046597569400)],[],[(3,0)]],[[],[(0,75766154163614),(4,1479571823394341),(11,5384662022442042)],[],[(0,59418034312156),(7,210581965687842)],[],[(0,75766154163614),(4,1479571823394341),(11,5384662022442042)],[],[(0,59418034312156),(7,210581965687842)]],[[],[(0,4328402430598),(7,18046597569400)],[],[(3,0)],[],[(0,4328402430598),(7,18046597569400)],[],[(3,0)]],[[],[(0,75766154163614),(4,1479571823394341),(11,5384662022442042)],[],[(0,59418034312156),(7,210581965687842)],[],[(0,75766154163614),(4,1479571823394341),(11,5384662022442042)],[],[(0,59418034312156),(7,210581965687842)]],[[],[(0,4328402430598),(7,18046597569400)],[],[(3,0)],[],[(0,4328402430598),(7,18046597569400)],[],[(3,0)]],[[],[(0,75766154163614),(4,1479571823394341),(11,5384662022442042)],[],[(0,59418034312156),(7,210581965687842)],[],[(0,75766154163614),(4,1479571823394341),(11,5384662022442042)],[],[(0,59418034312156),(7,210581965687842)]],[[],[(0,4328402430598),(7,18046597569400)],[],[(3,0)],[],[(0,4328402430598),(7,18046597569400)],[],[]],[[],[(0,36047919839390),(4,488890936694042),(11,2556936143466565)],[],[(0,813945675508),(7,3229023074490)],[],[(0,36047919839390),(4,488890936694042),(11,2556936143466565)],[],[(0,813945675508),(7,3229023074490)]],[[],[(0,2115206660376),(7,10384793339622)],[],[(3,0)],[],[(0,2115206660376),(7,10384793339622)],[],[(3,0)]],[[],[(0,36047919839390),(4,488890936694042),(11,2556936143466565)],[],[(0,813945675508),(7,3229023074490)],[],[(0,36047919839390),(4,488890936694042),(11,2556936143466565)],[],[(0,813945675508),(7,3229023074490)]],[[],[(0,2115206660376),(7,10384793339622)],[],[(3,0)],[],[(0,2115206660376),(7,10384793339622)],[],[]],[[],[],[],[],[],[],[],[]],[[],[(0,3662251610120),(11,162587748389878)],[],[(3,0)],[],[(0,3662251610120),(11,162587748389878)],[],[]]]
def startD10 : Sheet := [[[],[],[],[],[],[],[],[]],[[],[],[],[],[],[],[],[]],[[(1,144231597786),(22,281105768402212)],[],[(1,144231597786),(22,281105768402212)],[],[(2,0)],[],[(2,0)],[]],[[(1,144231597786),(22,281105768402212)],[],[(1,144231597786),(22,281105768402212)],[],[(2,0)],[],[],[]]]
def startD11 : Sheet := [[[(1,587093025026214),(4,831407008587311),(7,105249966386472)],[(3,8455433747284),(4,3410416030142),(24,3633134150222571)],[(1,2232050770150436),(4,7634022479517104),(7,5581426750332457)],[(3,8455433747284),(4,3410416030142),(24,3633134150222571)],[(1,11036978962354102),(4,12803270452290322),(8,7119750585355573)],[(3,6366824490),(24,4329570675508)],[(1,64615989993832),(4,94384010006166)],[(3,6366824490),(24,4329570675508)]],[[(1,2232050770150436),(4,7634022479517104),(7,5581426750332457)],[(3,8455433747284),(4,3410416030142),(24,3633134150222571)],[(1,2232050770150436),(4,7634022479517104),(7,5581426750332457)],[(3,8455433747284),(4,3410416030142),(24,3633134150222571)],[(1,64615989993832),(4,94384010006166)],[(3,6366824490),(24,4329570675508)],[(1,64615989993832),(4,94384010006166)],[(3,6366824490),(24,4329570675508)]],[[(1,7998116374976323),(4,9322834992428488),(8,4927798632595186)],[(3,6366824490),(24,4329570675508)],[(1,146496100789642),(4,207878899210356)],[(3,6366824490),(24,4329570675508)],[(1,4478442887043514),(4,1524883462718337),(8,21887923650238146)],[(3,6366824490),(24,4329570675508)],[(1,3951679324490),(4,10540508175508)],[(3,6366824490),(24,4329570675508)]],[[(1,146496100789642),(4,207878899210356)],[(3,6366824490),(24,4329570675508)],[(1,146496100789642),(4,207878899210356)],[(3,6366824490),(24,4329570675508)],[(1,3951679324490),(4,10540508175508)],[(3,6366824490),(24,4329570675508)],[(1,3951679324490),(4,10540508175508)],[(3,6366824490),(24,4329570675508)]],[[],[],[],[],[],[(3,291486773590),(24,260958513226408)],[],[(3,291486773590),(24,260958513226408)]],[[],[],[],[(3,0)],[],[],[],[(3,0)]],[[],[(3,291486773590),(24,260958513226408)],[],[(3,291486773590),(24,260958513226408)],[],[(3,291486773590),(24,260958513226408)],[],[(3,291486773590),(24,260958513226408)]],[[],[],[],[(3,0)],[],[],[],[]]]
def startD12 : Sheet := [[[(5,7468330147625),(6,9733996443216),(26,1190297673409156)],[],[(5,7468330147625),(6,9733996443216),(26,1190297673409156)],[],[(5,19355857353885),(6,10596459393000),(26,12323797683253112)],[],[(5,19355857353885),(6,10596459393000),(26,12323797683253112)],[]],[[(5,7468330147625),(6,9733996443216),(26,1190297673409156)],[],[(5,7468330147625),(6,9733996443216),(26,1190297673409156)],[],[(5,19355857353885),(6,10596459393000),(26,12323797683253112)],[],[(5,19355857353885),(6,10596459393000),(26,12323797683253112)],[]],[[],[(0,3340353844797836),(5,4028652849012860),(9,1659743306189301)],[],[(0,94890057162200),(9,746359942837798)],[],[(0,453367741258512),(5,640382258741486)],[],[(0,78686054324490),(5,219563945675508)]],[[],[(0,453367741258512),(5,640382258741486)],[],[(0,78686054324490),(5,219563945675508)],[],[(0,453367741258512),(5,640382258741486)],[],[(0,78686054324490),(5,219563945675508)]],[[],[(0,49650686206048),(5,76286813793950)],[],[(0,168634010006166),(5,533865989993832)],[],[(0,49650686206048),(5,76286813793950)],[],[(0,168634010006166),(5,533865989993832)]],[[],[],[],[],[(2,0)],[],[],[]]]
def startD13 : Sheet := [[[],[(0,25232501096657),(4,410167593428558),(19,19320849905474782)],[],[(0,453367741258512),(7,1740382258741486)],[],[(0,25232501096657),(4,410167593428558),(19,19320849905474782)],[],[(0,453367741258512),(7,1740382258741486)]],[[],[(0,3072933086647580),(7,10430574767508572),(11,9342742145843845)],[],[(3,0)],[],[(0,2517619728562),(7,11852380271436)],[],[(3,0)]],[[],[(0,25232501096657),(4,410167593428558),(19,19320849905474782)],[],[(0,453367741258512),(7,1740382258741486)],[],[(0,25232501096657),(4,410167593428558),(19,19320849905474782)],[],[(0,453367741258512),(7,1740382258741486)]],[[],[(0,2517619728562),(7,11852380271436)],[],[(3,0)],[],[(0,2517619728562),(7,11852380271436)],[],[(3,0)]],[[],[(0,25232501096657),(4,410167593428558),(19,19320849905474782)],[],[(0,453367741258512),(7,1740382258741486)],[],[(0,25232501096657),(4,410167593428558),(19,19320849905474782)],[],[(0,453367741258512),(7,1740382258741486)]],[[],[(0,2517619728562),(7,11852380271436)],[],[(3,0)],[],[(0,2517619728562),(7,11852380271436)],[],[(3,0)]],[[],[(0,25232501096657),(4,410167593428558),(19,19320849905474782)],[],[(0,453367741258512),(7,1740382258741486)],[],[(0,25232501096657),(4,410167593428558),(19,19320849905474782)],[],[(0,453367741258512),(7,1740382258741486)]],[[],[(0,2517619728562),(7,11852380271436)],[],[(3,0)],[],[(0,2517619728562),(7,11852380271436)],[],[]],[[],[(0,3229036730243),(4,36903020884796),(19,2297680442384958)],[],[(0,49650686206048),(7,213786813793950)],[],[(0,3229036730243),(4,36903020884796),(19,2297680442384958)],[],[(0,49650686206048),(7,213786813793950)]],[[],[(0,129270107230126),(7,725729892769872)],[],[(3,0)],[],[(0,129270107230126),(7,725729892769872)],[],[(3,0)]],[[],[(0,3229036730243),(4,36903020884796),(19,2297680442384958)],[],[(0,49650686206048),(7,213786813793950)],[],[(0,3229036730243),(4,36903020884796),(19,2297680442384958)],[],[(0,49650686206048),(7,213786813793950)]],[[],[(0,129270107230126),(7,725729892769872)],[],[(3,0)],[],[(0,129270107230126),(7,725729892769872)],[],[]],[[],[],[],[],[],[],[],[]],[[],[(0,1218734818028),(19,672531265181970)],[],[(3,0)],[],[(0,1218734818028),(19,672531265181970)],[],[]]]
def startD14 : Sheet := [[[],[],[],[],[],[],[],[]],[[],[],[],[],[],[],[],[]],[[(1,53459629890),(30,1162446540370108)],[],[(1,53459629890),(30,1162446540370108)],[],[(2,0)],[],[(2,0)],[]],[[(1,53459629890),(30,1162446540370108)],[],[(1,53459629890),(30,1162446540370108)],[],[(2,0)],[],[],[]]]
def startD15 : Sheet := [[[(1,29838139537336552),(4,41876217823899768),(7,5560642638763677)],[(3,27703125657418),(4,13359742200108),(32,120001437132142471)],[(1,39997018417479673),(4,135076630500439410),(7,99400101082080914)],[(3,27703125657418),(4,13359742200108),(32,120001437132142471)],[(1,172563481016355662),(4,188267496358495586),(8,127474022625148749)],[(3,36813793950),(32,286525686206048)],[(1,269917362405930),(4,390082637594068)],[(3,36813793950),(32,286525686206048)]],[[(1,39997018417479673),(4,135076630500439410),(7,99400101082080914)],[(3,27703125657418),(4,13359742200108),(32,120001437132142471)],[(1,39997018417479673),(4,135076630500439410),(7,99400101082080914)],[(3,27703125657418),(4,13359742200108),(32,120001437132142471)],[(1,269917362405930),(4,390082637594068)],[(3,36813793950),(32,286525686206048)],[(1,269917362405930),(4,390082637594068)],[(3,36813793950),(32,286525686206048)]],[[(1,41061127049340449),(4,44987130884875430),(8,29535492065784118)],[(3,36813793950),(32,286525686206048)],[(1,306763886711920),(4,430423613288078)],[(3,36813793950),(32,286525686206048)],[(1,38548389319336),(8,217701610680662)],[(3,36813793950),(32,286525686206048)],[(1,263474313793950),(4,699025686206048)],[(3,36813793950),(32,286525686206048)]],[[(1,306763886711920),(4,430423613288078)],[(3,36813793950),(32,286525686206048)],[(1,306763886711920),(4,430423613288078)],[(3,36813793950),(32,286525686206048)],[(1,263474313793950),(4,699025686206048)],[(3,36813793950),(32,286525686206048)],[(1,263474313793950),(4,699025686206048)],[(3,36813793950),(32,286525686206048)]],[[],[],[],[],[],[(3,104892769872),(32,1076770107230126)],[],[(3,104892769872),(32,1076770107230126)]],[[],[],[],[(3,0)],[],[],[],[(3,0)]],[[],[(3,104892769872),(32,1076770107230126)],[],[(3,104892769872),(32,1076770107230126)],[],[(3,104892769872),(32,1076770107230126)],[],[(3,104892769872),(32,1076770107230126)]],[[],[],[],[(3,0)],[],[],[],[]]]
def startD16 : Sheet := [[[(5,305042362405930),(6,470270137594068)],[],[(5,305042362405930),(6,470270137594068)],[],[(5,305042362405930),(6,470270137594068)],[],[(5,305042362405930),(6,470270137594068)],[]],[[(5,305042362405930),(6,470270137594068)],[],[(5,305042362405930),(6,470270137594068)],[],[(5,305042362405930),(6,470270137594068)],[],[(5,305042362405930),(6,470270137594068)],[]],[[],[(0,37034176181882970),(5,46313352220602044),(9,15621221597514983)],[],[(0,137276194871416),(9,1028973805128582)],[],[(0,371973173707612),(5,529276826292386)],[],[(0,1619884010006166),(5,4536365989993832)]],[[],[(0,371973173707612),(5,529276826292386)],[],[(0,1619884010006166),(5,4536365989993832)],[],[(0,371973173707612),(5,529276826292386)],[],[(0,1619884010006166),(5,4536365989993832)]],[[],[(0,135928927810002),(5,210321072189996)],[],[(0,231860879198022),(5,735639120801976)],[],[(0,135928927810002),(5,210321072189996)],[],[(0,231860879198022),(5,735639120801976)]],[[],[],[],[],[(2,0)],[],[],[]]]
def startD17 : Sheet := [[[],[],[],[(0,371973173707612),(7,1439776826292386)],[],[],[],[(0,371973173707612),(7,1439776826292386)]],[[],[(0,20150152737591450),(7,77254508266343696),(11,45176588996064851)],[],[(3,0)],[],[(0,256854832041988),(7,1224895167958010)],[],[(3,0)]],[[],[],[],[(0,371973173707612),(7,1439776826292386)],[],[],[],[(0,371973173707612),(7,1439776826292386)]],[[],[(0,256854832041988),(7,1224895167958010)],[],[(3,0)],[],[(0,256854832041988),(7,1224895167958010)],[],[(3,0)]],[[],[],[],[(0,371973173707612),(7,1439776826292386)],[],[],[],[(0,371973173707612),(7,1439776826292386)]],[[],[(0,256854832041988),(7,1224895167958010)],[],[(3,0)],[],[(0,256854832041988),(7,1224895167958010)],[],[(3,0)]],[[],[],[],[(0,371973173707612),(7,1439776826292386)],[],[],[],[(0,371973173707612),(7,1439776826292386)]],[[],[(0,256854832041988),(7,1224895167958010)],[],[(3,0)],[],[(0,256854832041988),(7,1224895167958010)],[],[]],[[],[],[],[(0,135928927810002),(7,589696072189996)],[],[],[],[(0,135928927810002),(7,589696072189996)]],[[],[(0,87962952115992),(7,500162047884006)],[],[(3,0)],[],[(0,87962952115992),(7,500162047884006)],[],[(3,0)]],[[],[],[],[(0,135928927810002),(7,589696072189996)],[],[],[],[(0,135928927810002),(7,589696072189996)]],[[],[(0,87962952115992),(7,500162047884006)],[],[(3,0)],[],[(0,87962952115992),(7,500162047884006)],[],[]],[[],[(3,8572189996),(36,410928927810002)],[],[(3,8572189996),(36,410928927810002)],[],[(3,8572189996),(36,410928927810002)],[],[(3,8572189996),(36,410928927810002)]],[[],[],[],[(3,0)],[],[],[],[]]]
def startD18 : Sheet := [[[(2,495739215469737347),(5,265455641226596112),(9,61727188703821324),(13,728850454599845213)],[(0,831590952786954877871),(5,448389822167973838238),(6,7492317774636545147206),(13,21194900486658526136681)],[(2,128883490071805782),(9,249635794743075773),(13,286511965185118442)],[(0,860512001270490),(13,5235737998729508)],[(2,90379938044233466),(5,60553127442543343),(9,52748184513223188)],[(0,119276913073242647380),(5,414850590941018216210),(6,373605265191214263589),(13,21228588294524872817)],[(2,1156162251610120),(9,2097587748389878)],[(0,96966389458443972),(5,82472801870405174),(9,67470808671150851)]],[[(2,90379938044233466),(5,60553127442543343),(9,52748184513223188)],[(0,39066559483720246),(5,82672854895742099),(6,52335585620537652)],[(2,1156162251610120),(9,2097587748389878)],[(0,481162093430731077),(5,255368295867954686),(9,590379610701314234)],[(2,90379938044233466),(5,60553127442543343),(9,52748184513223188)],[(0,233637388516717978),(5,811248946204515935),(6,714324915278766084)],[(2,1156162251610120),(9,2097587748389878)],[(0,4146371386786102),(5,5263628613213896)]],[[(2,90379938044233466),(5,60553127442543343),(9,52748184513223188)],[(0,60688099261006002),(5,96601849034669219),(6,40985051704324776)],[(2,1156162251610120),(9,2097587748389878)],[(0,190262925055399158),(5,7949890256739161),(9,387967184687861678)],[(2,90379938044233466),(5,60553127442543343),(9,52748184513223188)],[(0,233637388516717978),(5,811248946204515935),(6,714324915278766084)],[(2,1156162251610120),(9,2097587748389878)],[(0,4146371386786102),(5,5263628613213896)]],[[(2,90379938044233466),(5,60553127442543343),(9,52748184513223188)],[(0,233637388516717978),(5,811248946204515935),(6,714324915278766084)],[(2,1156162251610120),(9,2097587748389878)],[(0,4146371386786102),(5,5263628613213896)],[(2,90379938044233466),(5,60553127442543343),(9,52748184513223188)],[(0,233637388516717978),(5,811248946204515935),(6,714324915278766084)],[(2,1156162251610120),(9,2097587748389878)],[(0,4146371386786102),(5,5263628613213896)]],[[(2,606585630540378962),(5,419824011763427904),(9,359316607696193131)],[(0,266810753349514028),(5,359450517798643259),(6,89563728851842710)],[(2,1619884010006166),(9,3085115989993832)],[(0,2531085568130508),(9,5672664431869490)],[(2,606585630540378962),(5,419824011763427904),(9,359316607696193131)],[(0,155525888015959566),(5,525026097594536364),(6,446944264389504067)],[(2,1619884010006166),(9,3085115989993832)],[(0,2688008012918058),(5,3468241987081940)]],[[(2,606585630540378962),(5,419824011763427904),(9,359316607696193131)],[(0,155525888015959566),(5,525026097594536364),(6,446944264389504067)],[(2,1619884010006166),(9,3085115989993832)],[(0,2688008012918058),(5,3468241987081940)],[(2,606585630540378962),(5,419824011763427904),(9,359316607696193131)],[(0,155525888015959566),(5,525026097594536364),(6,446944264389504067)],[(2,1619884010006166),(9,3085115989993832)],[(0,2688008012918058),(5,3468241987081940)]],[[(2,162512102716360534),(5,133780684266333891),(9,104673463017305572)],[(0,231697380136982124),(5,679284081766506641),(6,469937288096511232)],[(2,2195475718334286),(9,5610774281665712)],[(0,701973173707612),(5,984526826292386)],[(2,162512102716360534),(5,133780684266333891),(9,104673463017305572)],[(0,231697380136982124),(5,679284081766506641),(6,469937288096511232)],[(2,2195475718334286),(9,5610774281665712)],[(0,701973173707612),(5,984526826292386)]],[[],[],[(1,1838148255938854685),(2,15568707420156175060),(9,46367723073904970252)],[],[(2,0)],[],[(2,0)],[]],[[(2,38826967385607593),(5,23040967840019512),(9,35607689774372892)],[(0,40691103835856420),(5,55415606576434939),(6,10318289587708638)],[(2,231860879198022),(9,493764120801976)],[(0,11067915944312538),(5,2117558592729770),(9,23411025462957689)],[(2,38826967385607593),(5,23040967840019512),(9,35607689774372892)],[(0,77414387515201154),(5,238803248984556793),(6,179563613500242050)],[(2,231860879198022),(9,493764120801976)],[(0,81976309270000),(5,111523690729998)]],[[(2,38826967385607593),(5,23040967840019512),(9,35607689774372892)],[(0,77414387515201154),(5,238803248984556793),(6,179563613500242050)],[(2,231860879198022),(9,493764120801976)],[(0,81976309270000),(5,111523690729998)],[(2,38826967385607593),(5,23040967840019512),(9,35607689774372892)],[(0,77414387515201154),(5,238803248984556793),(6,179563613500242050)],[(2,231860879198022),(9,493764120801976)],[(0,81976309270000),(5,111523690729998)]],[[(2,20719345666958281),(5,14558751969454634),(9,21773152363587082)],[],[(2,327792830586042),(9,914707169413956)],[],[(2,20719345666958281),(5,14558751969454634),(9,21773152363587082)],[],[(2,327792830586042),(9,914707169413956)],[]],[[],[],[],[],[(2,0)],[],[(2,0)],[]],[[],[],[],[],[],[],[],[]],[[(1,2525033962),(38,1507184974966036)],[],[(1,2525033962),(38,1507184974966036)],[],[(2,0)],[],[],[]]]
def startD19 : Sheet := [[[(1,2528114405801420795),(4,3843913884063266188),(8,35066710135313014)],[],[(1,55804909606238),(4,85132590393760)],[(3,2396830400820877211),(4,13100280561058282666),(11,33335285288120840120)],[(1,1598474707557954836),(4,1284797107735412875),(8,7410458184706632286)],[],[(1,1654658484626762),(4,4779841515373236)],[(4,1524256018741842),(11,4234493981258156)]],[[(1,194869667274977473),(4,280104115396987664),(8,26518717328034860)],[],[(1,762667097951932),(4,1134207902048066)],[],[(1,242702651446947750),(4,130278314525101584),(8,1277776534027950663)],[],[(1,679230096495986),(4,1943269903504012)],[]],[[(1,762667097951932),(4,1134207902048066)],[],[(1,762667097951932),(4,1134207902048066)],[],[(1,679230096495986),(4,1943269903504012)],[],[(1,679230096495986),(4,1943269903504012)],[]],[[],[],[],[],[],[(0,709405500228),(3,15075038901026),(40,3098643590555598743)],[],[(0,709405500228),(3,15075038901026),(40,3098643590555598743)]],[[],[],[],[(3,0)],[],[],[],[(3,0)]],[[],[(3,3023578016),(40,694371976421982)],[],[(3,3023578016),(40,694371976421982)],[],[(3,3023578016),(40,694371976421982)],[],[(3,3023578016),(40,694371976421982)]],[[],[],[],[(3,0)],[],[],[],[]]]
def startD20 : Sheet := [[[(1,2363581661016557236293),(5,13617459355447826786333),(6,47318037843482292294882),(13,63573700398803323682488)],[],[(1,221904101133059306185),(5,36149302523902438446185),(6,125993764706627937816176),(13,266845185197086564431450)],[],[(1,653335449364689843),(6,3786814344193724240),(13,4022578956441585914)],[],[(1,1012187818783097763),(6,10098158194949303114),(13,22381232736267599120)],[]],[[(1,5991919485836918),(6,32383080514163080)],[],[(1,5991919485836918),(6,32383080514163080)],[],[(2,0)],[],[(2,0)],[]],[[],[],[],[],[(1,762667097951932),(6,3102332902048066)],[],[(1,762667097951932),(6,3102332902048066)],[]],[[],[],[],[],[(1,762667097951932),(6,3102332902048066)],[],[(1,762667097951932),(6,3102332902048066)],[]],[[(1,203815025033962),(6,1051934974966036)],[],[(1,203815025033962),(6,1051934974966036)],[],[(2,0)],[],[(2,0)],[]],[[(1,203815025033962),(6,1051934974966036)],[],[(1,203815025033962),(6,1051934974966036)],[],[(2,0)],[],[(2,0)],[]],[[],[],[],[],[(1,762667097951932),(6,3102332902048066)],[],[(1,762667097951932),(6,3102332902048066)],[]],[[],[],[],[],[(1,762667097951932),(6,3102332902048066)],[],[(1,762667097951932),(6,3102332902048066)],[]],[[(1,203815025033962),(6,1051934974966036)],[],[(1,203815025033962),(6,1051934974966036)],[],[(2,0)],[],[(2,0)],[]],[[(1,203815025033962),(6,1051934974966036)],[],[(1,203815025033962),(6,1051934974966036)],[],[(2,0)],[],[],[]],[[],[(0,145740203555554648),(5,201165277753735929),(6,30193268690709420)],[],[(0,675791089058538566),(5,595432081215292274),(9,702726829726169157)],[(2,1568330634732),(5,5273970699554),(42,778543657698665711)],[(0,223227216159954826),(5,729517776346512708),(6,543010007493532463)],[(2,1568330634732),(5,5273970699554),(42,778543657698665711)],[(0,618496976421982),(5,872503023578016)]],[[],[(0,152298871587208655),(5,132209119626397082),(9,164313258786394260)],[],[(0,214372973510090),(9,1464377026489908)],[(2,1568330634732),(5,5273970699554),(42,778543657698665711)],[(0,1413899953571938),(5,1934225046428060)],[(2,1568330634732),(5,5273970699554),(42,778543657698665711)],[(0,60046597569400),(5,157390902430598)]],[[],[(0,238002140464713368),(5,197822636543090222),(9,283152722992196407)],[],[(0,94608486391058),(9,974766513608940)],[],[(0,2563114932177840),(5,3374385067822158)],[],[(0,2137178927810002),(5,5801571072189996)]],[[],[(0,2563114932177840),(5,3374385067822158)],[],[(0,2137178927810002),(5,5801571072189996)],[],[(0,2563114932177840),(5,3374385067822158)],[],[(0,2137178927810002),(5,5801571072189996)]],[[],[(0,1124058977877928),(5,1602816022122070)],[],[(0,698122973510090),(5,2166252026489908)],[],[(0,1124058977877928),(5,1602816022122070)],[],[(0,91109097569400),(5,281640902430598)]],[[],[],[],[],[(2,0)],[],[],[]]]
def startData : List Sheet := [startD0,startD1,startD2,startD3,startD4,startD5,startD6,startD7,startD8,startD9,startD10,startD11,startD12,startD13,startD14,startD15,startD16,startD17,startD18,startD19,startD20]
theorem startLen : startData.length=21 := by decide +kernel
def firstD0 : Sheet := [[[],[],[],[(3,0)],[],[],[],[]]]
def firstD1 : Sheet := [[[],[(0,27185762),(5,42064236)],[],[(0,46372182),(5,147127816)],[],[(0,27185762),(5,42064236)],[],[(0,46372182),(5,147127816)]],[[],[],[],[],[(2,0)],[],[],[]]]
def firstD2 : Sheet := [[[],[],[],[(0,9061920),(7,39313078)],[],[],[],[(0,9061920),(7,39313078)]],[[],[(0,17592552),(7,100032446)],[],[(3,0)],[],[(0,17592552),(7,100032446)],[],[(3,0)]],[[],[],[],[(0,9061920),(7,39313078)],[],[],[],[(0,9061920),(7,39313078)]],[[],[(0,17592552),(7,100032446)],[],[(3,0)],[],[(0,17592552),(7,100032446)],[],[]],[[],[(3,6249),(8,246557288)],[],[(3,6249),(8,246557288)],[],[(3,6249),(8,246557288)],[],[(3,6249),(8,246557288)]],[[],[],[],[(3,0)],[],[],[],[]]]
def firstD3 : Sheet := [[[(2,7765348073),(5,4608054472),(9,7121722452)],[(0,8138124740),(5,11083119739),(6,2063755518)],[(2,46372182),(9,98752816)],[(0,2213597418),(5,423580090),(9,4682122489)],[(2,7765348073),(5,4608054472),(9,7121722452)],[(0,15483118754),(5,47760761273),(6,35912369970)],[(2,46372182),(9,98752816)],[(0,49185762),(5,66914236)]],[[(2,7765348073),(5,4608054472),(9,7121722452)],[(0,15483118754),(5,47760761273),(6,35912369970)],[(2,46372182),(9,98752816)],[(0,49185762),(5,66914236)],[(2,7765348073),(5,4608054472),(9,7121722452)],[(0,15483118754),(5,47760761273),(6,35912369970)],[(2,46372182),(9,98752816)],[(0,49185762),(5,66914236)]],[[(2,12431519165),(5,8735011504),(9,13064219328)],[],[(2,65558602),(9,182941396)],[],[(2,12431519165),(5,8735011504),(9,13064219328)],[],[(2,65558602),(9,182941396)],[]],[[],[],[],[],[(2,0)],[],[(2,0)],[]],[[],[],[],[],[],[],[],[]],[[(1,1840),(10,904311230)],[],[(1,1840),(10,904311230)],[],[(2,0)],[],[],[]]]
def firstD4 : Sheet := [[[(1,38974087553),(4,56021404464),(8,5303007980)],[],[(1,152533292),(4,226841706)],[],[(1,16180256556),(4,8685681594),(8,85184561847)],[],[(1,135846026),(4,388653972)],[]],[[(1,152533292),(4,226841706)],[],[(1,152533292),(4,226841706)],[],[(1,135846026),(4,388653972)],[],[(1,135846026),(4,388653972)],[]],[[],[],[],[],[],[(0,64650383432),(3,1373901491566),(12,232398505208999999)],[],[(0,64650383432),(3,1373901491566),(12,232398505208999999)]],[[],[],[],[(3,0)],[],[],[],[(3,0)]],[[],[(3,4408),(12,833246057)],[],[(3,4408),(12,833246057)],[],[(3,4408),(12,833246057)],[],[(3,4408),(12,833246057)]],[[],[],[],[(3,0)],[],[],[],[]]]
def firstD5 : Sheet := [[[],[],[],[],[(1,152533292),(6,620466706)],[],[(1,152533292),(6,620466706)],[]],[[],[],[],[],[(1,152533292),(6,620466706)],[],[(1,152533292),(6,620466706)],[]],[[(1,40762922),(6,210387076)],[],[(1,40762922),(6,210387076)],[],[(2,0)],[],[(2,0)],[]],[[(1,40762922),(6,210387076)],[],[(1,40762922),(6,210387076)],[],[(2,0)],[],[(2,0)],[]],[[],[],[],[],[(1,152533292),(6,620466706)],[],[(1,152533292),(6,620466706)],[]],[[],[],[],[],[(1,152533292),(6,620466706)],[],[(1,152533292),(6,620466706)],[]],[[(1,40762922),(6,210387076)],[],[(1,40762922),(6,210387076)],[],[(2,0)],[],[(2,0)],[]],[[(1,40762922),(6,210387076)],[],[(1,40762922),(6,210387076)],[],[(2,0)],[],[],[]],[[],[(0,29147715728),(5,40233046529),(6,6038987740)],[],[(0,135158717206),(5,119088710274),(9,140542572517)],[(2,20418686918),(5,68665013080),(14,8341570325999999)],[(0,44646252666),(5,145903923988),(6,108600823343)],[(2,20418686918),(5,68665013080),(14,8341570325999999)],[(0,123699342),(5,174500656)]],[[],[(0,30459918175),(5,26442416442),(9,32861915380)],[],[(0,42874810),(9,292875188)],[(2,20418686918),(5,68665013080),(14,8341570325999999)],[(0,282779818),(5,386845180)],[(2,20418686918),(5,68665013080),(14,8341570325999999)],[(0,12009320),(5,31478178)]],[[],[(0,47600791848),(5,39565788382),(9,56628919767)],[],[(0,18921838),(9,194953160)],[],[(0,512622560),(5,674877438)],[],[(0,427435762),(5,1160314236)]],[[],[(0,512622560),(5,674877438)],[],[(0,427435762),(5,1160314236)],[],[(0,512622560),(5,674877438)],[],[(0,427435762),(5,1160314236)]],[[],[(0,224811608),(5,320563390)],[],[(0,139624810),(5,433250188)],[],[(0,224811608),(5,320563390)],[],[(0,18221820),(5,56328178)]],[[],[],[],[],[(2,0)],[],[],[]]]
def firstD6 : Sheet := [[[(1,26012755947628),(4,41646833291676),(7,57650292552874),(12,142678619207818)],[(3,55760743941812),(4,24278840600519),(8,51339959122038),(12,15156022085627)],[(1,24425330886),(4,65377304360),(7,48936864751)],[(3,105211804334),(4,57827943533),(8,88153002130)],[(1,95004269939),(8,55203377862),(12,380072602196)],[(3,11500968),(8,30249030)],[(1,597912925142),(4,564204682058),(8,356657392797)],[(3,24133236),(8,44866762)]],[[(1,92347294140),(4,184994196272),(7,106949509585)],[(3,105211804334),(4,57827943533),(8,88153002130)],[(1,38704799031),(4,137916173410),(7,120631877556)],[(3,105211804334),(4,57827943533),(8,88153002130)],[(1,514753792382),(4,368268585878),(8,508042621737)],[(3,24133236),(8,44866762)],[(1,279377366),(4,361022632)],[(3,24133236),(8,44866762)]],[[(1,111418595620),(4,173856479462),(7,67088424915)],[(3,105211804334),(4,57827943533),(8,88153002130)],[(1,38704799031),(4,137916173410),(7,120631877556)],[(3,105211804334),(4,57827943533),(8,88153002130)],[(1,431594659622),(4,172332489698),(8,659427850677)],[(3,24133236),(8,44866762)],[(1,279377366),(4,361022632)],[(3,24133236),(8,44866762)]],[[(1,38704799031),(4,137916173410),(7,120631877556)],[(3,105211804334),(4,57827943533),(8,88153002130)],[(1,38704799031),(4,137916173410),(7,120631877556)],[(3,105211804334),(4,57827943533),(8,88153002130)],[(1,279377366),(4,361022632)],[(3,24133236),(8,44866762)],[(1,279377366),(4,361022632)],[(3,24133236),(8,44866762)]],[[(1,1751272908),(4,2358242936),(7,534484153)],[(3,12599722574),(4,7184749337),(8,10767278086)],[(1,38751365287),(4,134101913114),(7,113465571596)],[(3,12599722574),(4,7184749337),(8,10767278086)],[(1,126017785840),(4,27743585072),(8,239948629085)],[(3,135846026),(8,264403972)],[(1,90738216),(4,119061782)],[(3,135846026),(8,264403972)]],[[(1,38751365287),(4,134101913114),(7,113465571596)],[(3,12599722574),(4,7184749337),(8,10767278086)],[(1,38751365287),(4,134101913114),(7,113465571596)],[(3,12599722574),(4,7184749337),(8,10767278086)],[(1,90738216),(4,119061782)],[(3,135846026),(8,264403972)],[(1,90738216),(4,119061782)],[(3,135846026),(8,264403972)]],[[(1,194864891667),(4,579747508076),(7,396802350254)],[(3,319164161480),(4,223250225633),(8,306198862884)],[(1,194864891667),(4,579747508076),(7,396802350254)],[(3,319164161480),(4,223250225633),(8,306198862884)],[(1,99219430),(4,141218068)],[(3,14917760),(8,38652238)],[(1,99219430),(4,141218068)],[(3,14917760),(8,38652238)]],[[],[],[],[(3,0)],[],[],[],[(3,0)]],[[],[(3,88313393232),(4,373944861636),(7,382053995129)],[],[(0,3884773020),(4,100790470808),(7,155813256169)],[],[(3,88313393232),(4,373944861636),(7,382053995129)],[],[(4,123699342),(7,174500656)]],[[],[(0,3884773020),(4,100790470808),(7,155813256169)],[],[(0,3884773020),(4,100790470808),(7,155813256169)],[],[(4,123699342),(7,174500656)],[],[(4,123699342),(7,174500656)]],[[],[(0,13436317062),(4,127716448363),(7,223923609572)],[],[(0,282779818),(7,1035595180)],[],[(0,13436317062),(4,127716448363),(7,223923609572)],[],[(0,282779818),(7,1035595180)]],[[],[(0,78609031840),(7,296414555945),(11,144346162212)],[],[(3,0)],[],[(0,1491990),(7,6847008)],[],[(3,0)]],[[],[(0,33781318234),(4,531672995087),(11,2009908936676)],[],[(0,118562166),(11,1040437832)],[],[(0,33781318234),(4,531672995087),(11,2009908936676)],[],[(0,170874186),(7,606875812)]],[[],[(0,18921838),(11,194953160)],[],[(3,0)],[],[(0,1491990),(7,6240008)],[],[(3,0)]],[[],[(0,33781318234),(4,531672995087),(11,2009908936676)],[],[(0,170874186),(7,606875812)],[],[(0,33781318234),(4,531672995087),(11,2009908936676)],[],[(0,170874186),(7,606875812)]],[[],[(0,1491990),(7,6240008)],[],[(3,0)],[],[(0,1491990),(7,6240008)],[],[(3,0)]],[[],[(0,33781318234),(4,531672995087),(11,2009908936676)],[],[(0,170874186),(7,606875812)],[],[(0,33781318234),(4,531672995087),(11,2009908936676)],[],[(0,170874186),(7,606875812)]],[[],[(0,1491990),(7,6240008)],[],[(3,0)],[],[(0,1491990),(7,6240008)],[],[(3,0)]],[[],[(0,33781318234),(4,531672995087),(11,2009908936676)],[],[(0,170874186),(7,606875812)],[],[(0,33781318234),(4,531672995087),(11,2009908936676)],[],[(0,170874186),(7,606875812)]],[[],[(0,1491990),(7,6240008)],[],[(3,0)],[],[(0,1491990),(7,6240008)],[],[]],[[],[(0,32210022382),(4,345380250113),(11,1909264477502)],[],[(0,74937202),(7,297812796)],[],[(0,32210022382),(4,345380250113),(11,1909264477502)],[],[(0,74937202),(7,297812796)]],[[],[(0,309998406),(7,1526251592)],[],[(3,0)],[],[(0,309998406),(7,1526251592)],[],[(3,0)]],[[],[(0,32210022382),(4,345380250113),(11,1909264477502)],[],[(0,74937202),(7,297812796)],[],[(0,32210022382),(4,345380250113),(11,1909264477502)],[],[(0,74937202),(7,297812796)]],[[],[(0,309998406),(7,1526251592)],[],[(3,0)],[],[(0,309998406),(7,1526251592)],[],[]],[[],[],[],[],[],[],[],[]],[[],[(0,15093398),(11,702906600)],[],[(3,0)],[],[(0,15093398),(11,702906600)],[],[]]]
def firstD7 : Sheet := [[[],[(0,1047174229878),(5,1552400298160),(9,67514221959)],[],[(0,1304746619000),(5,687377012614),(9,6809140118383)],[],[(0,1592239208),(5,2399010790)],[],[(0,1429931442),(5,4107318556)]],[[],[(0,1592239208),(5,2399010790)],[],[(0,1429931442),(5,4107318556)],[],[(0,1592239208),(5,2399010790)],[],[(0,1429931442),(5,4107318556)]],[[],[],[],[],[],[],[],[]],[[],[],[],[],[],[],[],[]],[[(1,1242),(18,4861125647)],[],[(1,1242),(18,4861125647)],[],[(2,0)],[],[(2,0)],[]],[[(1,1242),(18,4861125647)],[],[(1,1242),(18,4861125647)],[],[(2,0)],[],[],[]]]
def firstD8 : Sheet := [[[],[],[],[],[],[],[],[]],[[],[(0,210585276),(7,1112364722)],[],[(3,0)],[],[(0,210585276),(7,1112364722)],[],[(3,0)]],[[],[],[],[],[],[],[],[]],[[],[(0,210585276),(7,1112364722)],[],[(3,0)],[],[(0,210585276),(7,1112364722)],[],[(3,0)]],[[],[],[],[],[],[],[],[]],[[],[(0,210585276),(7,1112364722)],[],[(3,0)],[],[(0,210585276),(7,1112364722)],[],[(3,0)]],[[],[],[],[],[],[],[],[]],[[],[(0,210585276),(7,1112364722)],[],[(3,0)],[],[(0,210585276),(7,1112364722)],[],[]],[[(1,1316473598944),(4,1863933718037),(7,236219183016)],[(3,869076549102),(4,420898950896),(20,678526787596499999)],[(1,1670493638080),(4,5711736608669),(7,4176589503248)],[(3,869076549102),(4,420898950896),(20,678526787596499999)],[(1,1372587702988),(4,1590271019188),(8,888059777821)],[(3,855),(20,1197936608)],[(1,186275062),(4,272024936)],[(3,855),(20,1197936608)]],[[(1,1670493638080),(4,5711736608669),(7,4176589503248)],[(3,869076549102),(4,420898950896),(20,678526787596499999)],[(1,1670493638080),(4,5711736608669),(7,4176589503248)],[(3,869076549102),(4,420898950896),(20,678526787596499999)],[(1,186275062),(4,272024936)],[(3,855),(20,1197936608)],[(1,186275062),(4,272024936)],[(3,855),(20,1197936608)]],[[(1,994369119546),(4,1157631606696),(8,614712273755)],[(3,855),(20,1197936608)],[(1,281562526),(4,399437472)],[(3,855),(20,1197936608)],[(1,3338779312994),(4,1107735618683),(8,16375199818320)],[(3,855),(20,1197936608)],[(1,1093563390),(4,2916561608)],[(3,855),(20,1197936608)]],[[(1,281562526),(4,399437472)],[(3,855),(20,1197936608)],[(1,281562526),(4,399437472)],[(3,855),(20,1197936608)],[(1,1093563390),(4,2916561608)],[(3,855),(20,1197936608)],[(1,1093563390),(4,2916561608)],[(3,855),(20,1197936608)]],[[],[(3,558399390370),(7,767264109628),(20,1731802629344499999)],[],[(3,558399390370),(7,767264109628),(20,1731802629344499999)],[],[(3,2438),(20,4512496813)],[],[(3,2438),(20,4512496813)]],[[],[],[],[(3,0)],[],[],[],[(3,0)]],[[],[(3,2438),(20,4512496813)],[],[(3,2438),(20,4512496813)],[],[(3,2438),(20,4512496813)],[],[(3,2438),(20,4512496813)]],[[],[],[],[(3,0)],[],[],[],[]]]
def firstD9 : Sheet := [[[(2,7659176755833875),(5,3241717996360638),(9,7691272433386702),(13,1194551332918781)],[(0,842097325693721),(5,1340610966171204),(6,1878406403213438),(13,4651799060671633)],[(2,17891440),(9,40671058)],[(0,2511086565301),(9,1537266633296),(13,9788989301400)],[(2,5281926257912),(5,2599209994519),(9,5025851497566)],[(0,1042177430882),(5,2763590130619),(6,2045069438496)],[(2,609772182),(9,1138477816)],[(0,4413186196288),(5,4317550826334),(9,2431357977375)]],[[(2,17891440),(9,40671058)],[(0,4135018930878),(9,1591152812590),(13,19204255006529)],[(2,17891440),(9,40671058)],[(0,17891440),(9,380702308)],[(2,609772182),(9,1138477816)],[(0,3326740512340),(5,3500419644118),(9,1220517843539)],[(2,609772182),(9,1138477816)],[(0,1698009260),(9,9816490738)]],[[(2,5281926257912),(5,2599209994519),(9,5025851497566)],[(0,2615623953602),(5,5214109166907),(6,2974487879488)],[(2,609772182),(9,1138477816)],[(0,7657608581241),(5,5890283277502),(9,6981392141254)],[(2,5281926257912),(5,2599209994519),(9,5025851497566)],[(0,2641240238492),(5,9526128003347),(6,8344251508158)],[(2,609772182),(9,1138477816)],[(0,3678047532),(5,4772952466)]],[[(2,609772182),(9,1138477816)],[(0,5484717213345),(5,4527331724406),(9,4288401062246)],[(2,609772182),(9,1138477816)],[(0,94313201),(9,607202422)],[(2,609772182),(9,1138477816)],[(0,3408391120),(5,4269608878)],[(2,609772182),(9,1138477816)],[(0,1134472182),(5,2770627816)]],[[(2,5281926257912),(5,2599209994519),(9,5025851497566)],[(0,49170203834),(5,76578719883),(6,29044326280)],[(2,609772182),(9,1138477816)],[(0,3244422384952),(5,1572732451167),(9,4550034163878)],[(2,5281926257912),(5,2599209994519),(9,5025851497566)],[(0,2641240238492),(5,9526128003347),(6,8344251508158)],[(2,609772182),(9,1138477816)],[(0,3678047532),(5,4772952466)]],[[(2,609772182),(9,1138477816)],[(0,2157976701004),(5,1026912080287),(9,3067883218706)],[(2,609772182),(9,1138477816)],[(0,1320013202),(9,9613986796)],[(2,609772182),(9,1138477816)],[(0,3408391120),(5,4269608878)],[(2,609772182),(9,1138477816)],[(0,1134472182),(5,2770627816)]],[[(2,5281926257912),(5,2599209994519),(9,5025851497566)],[(0,2641240238492),(5,9526128003347),(6,8344251508158)],[(2,609772182),(9,1138477816)],[(0,3678047532),(5,4772952466)],[(2,5281926257912),(5,2599209994519),(9,5025851497566)],[(0,2641240238492),(5,9526128003347),(6,8344251508158)],[(2,609772182),(9,1138477816)],[(0,3678047532),(5,4772952466)]],[[(2,609772182),(9,1138477816)],[(0,3408391120),(5,4269608878)],[(2,609772182),(9,1138477816)],[(0,1134472182),(5,2770627816)],[(2,609772182),(9,1138477816)],[(0,3408391120),(5,4269608878)],[(2,609772182),(9,1138477816)],[(0,1134472182),(5,2770627816)]],[[(2,5051726658590),(5,2588510902348),(9,4913225689059)],[(0,3406851325940),(5,4587966978243),(6,1014496695814)],[(2,1429931442),(9,2795568556)],[(0,5727371711064),(5,1893180525007),(9,9944408513926)],[(2,5051726658590),(5,2588510902348),(9,4913225689059)],[(0,5293833007820),(5,18520986914858),(6,15685477827319)],[(2,1429931442),(9,2795568556)],[(0,7167097036),(5,9444652962)]],[[(2,1429931442),(9,2795568556)],[(0,3554480343168),(5,801539783247),(9,6980106623582)],[(2,1429931442),(9,2795568556)],[(0,565507586),(9,4756367412)],[(2,1429931442),(9,2795568556)],[(0,6627784212),(5,8437965786)],[(2,1429931442),(9,2795568556)],[(0,2741681442),(5,6875943556)]],[[(2,5051726658590),(5,2588510902348),(9,4913225689059)],[(0,5293833007820),(5,18520986914858),(6,15685477827319)],[(2,1429931442),(9,2795568556)],[(0,7167097036),(5,9444652962)],[(2,5051726658590),(5,2588510902348),(9,4913225689059)],[(0,5293833007820),(5,18520986914858),(6,15685477827319)],[(2,1429931442),(9,2795568556)],[(0,7167097036),(5,9444652962)]],[[(2,1429931442),(9,2795568556)],[(0,6627784212),(5,8437965786)],[(2,1429931442),(9,2795568556)],[(0,4338941558),(5,10905058440)],[(2,1429931442),(9,2795568556)],[(0,6627784212),(5,8437965786)],[(2,1429931442),(9,2795568556)],[(0,2741681442),(5,6875943556)]],[[(2,233350187096),(5,149299611103),(9,257793951798)],[(0,2673664865752),(5,8008739279375),(6,5479452604870)],[(2,1969244266),(9,5114005732)],[(0,3138239208),(5,4483760790)],[(2,233350187096),(5,149299611103),(9,257793951798)],[(0,2673664865752),(5,8008739279375),(6,5479452604870)],[(2,1969244266),(9,5114005732)],[(0,3138239208),(5,4483760790)]],[[(2,1969244266),(9,5114005732)],[(0,2868582796),(5,3980417202)],[(2,1969244266),(9,5114005732)],[(0,172416146),(5,521396352)],[(2,1969244266),(9,5114005732)],[(0,2868582796),(5,3980417202)],[(2,1969244266),(9,5114005732)],[(0,4592744266),(5,13274755732)]],[[],[],[],[],[(2,0)],[],[(2,0)],[]],[[],[],[],[],[(2,0)],[],[],[]],[[],[(0,1250919441097),(5,1510031096848),(9,619232462052)],[],[(0,117339898),(9,921910100)],[],[(0,979826990),(5,1384235508)],[],[(0,170071820),(5,474603178)]],[[],[(0,979826990),(5,1384235508)],[],[(0,170071820),(5,474603178)],[],[(0,979826990),(5,1384235508)],[],[(0,170071820),(5,474603178)]],[[],[(0,1716935582),(5,2638439416)],[],[(0,1457999810),(5,4616000188)],[],[(0,1716935582),(5,2638439416)],[],[(0,1457999810),(5,4616000188)]],[[],[],[],[],[(2,0)],[],[],[]]]
def firstD10 : Sheet := [[[(1,28622472707003),(4,42115422668070),(8,2271527624924)],[],[(1,2112512852),(4,3171924646)],[],[(1,5913701763958),(4,2548088081521),(8,32053006154518)],[],[(1,7575197966),(4,21723302032)],[]],[[(1,2112512852),(4,3171924646)],[],[(1,2112512852),(4,3171924646)],[],[(1,7575197966),(4,21723302032)],[],[(1,7575197966),(4,21723302032)],[]],[[(1,1860841058),(4,3037096440)],[],[(1,1860841058),(4,3037096440)],[],[(1,6568510790),(4,21183989208)],[],[(1,6568510790),(4,21183989208)],[]],[[],[(0,675921326),(11,16723078672)],[],[(3,0)],[],[(0,675921326),(11,16723078672)],[],[]],[[],[(0,740393073528),(4,2233861378811),(11,14442943297658)],[],[(0,326608996),(7,1254016002)],[],[(0,740393073528),(4,2233861378811),(11,14442943297658)],[],[(0,326608996),(7,1254016002)]],[[],[(0,1152592895828),(7,3925389846321),(11,3480285507848)],[],[(3,0)],[],[(0,36269918),(7,170800080)],[],[(3,0)]],[[],[(0,740393073528),(4,2233861378811),(11,14442943297658)],[],[(0,326608996),(7,1254016002)],[],[(0,740393073528),(4,2233861378811),(11,14442943297658)],[],[(0,326608996),(7,1254016002)]],[[],[(0,36269918),(7,170800080)],[],[(3,0)],[],[(0,36269918),(7,170800080)],[],[(3,0)]],[[],[(0,740393073528),(4,2233861378811),(11,14442943297658)],[],[(0,326608996),(7,1254016002)],[],[(0,740393073528),(4,2233861378811),(11,14442943297658)],[],[(0,326608996),(7,1254016002)]],[[],[(0,36269918),(7,170800080)],[],[(3,0)],[],[(0,36269918),(7,170800080)],[],[(3,0)]],[[],[(0,740393073528),(4,2233861378811),(11,14442943297658)],[],[(0,326608996),(7,1254016002)],[],[(0,740393073528),(4,2233861378811),(11,14442943297658)],[],[(0,326608996),(7,1254016002)]],[[],[(0,36269918),(7,170800080)],[],[(3,0)],[],[(0,36269918),(7,170800080)],[],[]],[[],[],[],[(0,572311860),(7,2464688138)],[],[],[],[(0,572311860),(7,2464688138)]],[[],[(0,248311902),(7,1394438096)],[],[(3,0)],[],[(0,248311902),(7,1394438096)],[],[(3,0)]],[[],[],[],[(0,572311860),(7,2464688138)],[],[],[],[(0,572311860),(7,2464688138)]],[[],[(0,248311902),(7,1394438096)],[],[(3,0)],[],[(0,248311902),(7,1394438096)],[],[]],[[],[(3,597),(24,5154185582)],[],[(3,597),(24,5154185582)],[],[(3,597),(24,5154185582)],[],[(3,597),(24,5154185582)]],[[],[],[],[(3,0)],[],[],[],[]]]
def firstData : List Sheet := [firstD0,firstD1,firstD2,firstD3,firstD4,firstD5,firstD6,firstD7,firstD8,firstD9,firstD10]
theorem firstLen : firstData.length=11 := by decide +kernel
def laterD0 : Sheet := [[[],[],[],[(3,0)],[],[],[],[]]]
def laterD1 : Sheet := [[[],[(0,2497020470),(5,3838078372)],[],[(0,326249266),(5,1032996708)],[],[(0,2497020470),(5,3838078372)],[],[(0,326249266),(5,1032996708)]],[[],[],[],[],[(2,0)],[],[],[]]]
def laterD2 : Sheet := [[[],[],[],[(0,25222428),(7,108642704)],[],[],[],[(0,25222428),(7,108642704)]],[[],[(0,1624910470),(7,9127737794)],[],[(3,0)],[],[(0,1624910470),(7,9127737794)],[],[(3,0)]],[[],[],[],[(0,25222428),(7,108642704)],[],[],[],[(0,25222428),(7,108642704)]],[[],[(0,1624910470),(7,9127737794)],[],[(3,0)],[],[(0,1624910470),(7,9127737794)],[],[]],[[],[(3,999),(8,1499473862)],[],[(3,999),(8,1499473862)],[],[(3,999),(8,1499473862)],[],[(3,999),(8,1499473862)]],[[],[],[],[(3,0)],[],[],[],[]]]
def laterD3 : Sheet := [[[(2,1691872553716899),(5,1040971490627962),(9,1469695610091736)],[(0,129740727023100),(5,176686860499999),(6,33383906476898)],[(2,4241240470),(9,9011733372)],[(0,1094481611692227118),(5,124804891373907118),(9,2451184868519881677)],[(2,1691872553716899),(5,1040971490627962),(9,1469695610091736)],[(0,4069962915656336858),(5,12502136037610905608),(6,9399333212666734783)],[(2,4241240470),(9,9011733372)],[(0,22485451198),(5,30525490708)]],[[(2,1691872553716899),(5,1040971490627962),(9,1469695610091736)],[(0,4069962915656336858),(5,12502136037610905608),(6,9399333212666734783)],[(2,4241240470),(9,9011733372)],[(0,22485451198),(5,30525490708)],[(2,1691872553716899),(5,1040971490627962),(9,1469695610091736)],[(0,4069962915656336858),(5,12502136037610905608),(6,9399333212666734783)],[(2,4241240470),(9,9011733372)],[(0,22485451198),(5,30525490708)]],[[(2,2717165492700349),(5,1971755935932940),(9,2692378243834108)],[],[(2,5985460470),(9,16685388372)],[],[(2,2717165492700349),(5,1971755935932940),(9,2692378243834108)],[],[(2,5985460470),(9,16685388372)],[]],[[],[],[],[],[(2,0)],[],[(2,0)],[]],[[],[],[],[],[],[],[],[]],[[(1,7363),(10,137483580304)],[],[(1,7363),(10,137483580304)],[],[(2,0)],[],[],[]]]
def laterD4 : Sheet := [[[(1,4100504403058328108),(4,5917244991275543608),(8,525004879690680533)],[],[(1,13892773736),(4,20695496638)],[],[(1,1706467905659603806),(4,992465115575422806),(8,8821056895784069581)],[],[(1,12383715482),(4,35456877580)],[]],[[(1,13892773736),(4,20695496638)],[],[(1,13892773736),(4,20695496638)],[],[(1,12383715482),(4,35456877580)],[],[(1,12383715482),(4,35456877580)],[(4,3369130470),(11,12383715482)]],[[],[],[],[],[],[(0,5899367143076),(3,125305810003158),(12,805773518747791626439)],[],[(0,5899367143076),(3,125305810003158),(12,805773518747791626439)]],[[],[],[],[(3,0)],[],[],[],[(3,0)]],[[],[(3,8817),(12,63354365794)],[],[(3,8817),(12,63354365794)],[],[(3,8817),(12,63354365794)],[],[(3,8817),(12,63354365794)]],[[],[],[],[(3,0)],[],[],[],[]]]
def laterD5 : Sheet := [[[],[],[],[],[(1,13892901626),(6,56618342592)],[],[(1,13892901626),(6,56618342592)],[]],[[],[],[],[],[(1,13892901626),(6,56618342592)],[],[(1,13892901626),(6,56618342592)],[]],[[(1,18538908134),(6,95978283772)],[],[(1,18538908134),(6,95978283772)],[],[(2,0)],[],[(2,0)],[]],[[(1,18538908134),(6,95978283772)],[],[(1,18538908134),(6,95978283772)],[],[(2,0)],[],[(2,0)],[]],[[],[],[],[],[(1,13892901626),(6,56618342592)],[],[(1,13892901626),(6,56618342592)],[]],[[],[],[],[],[(1,13892901626),(6,56618342592)],[],[(1,13892901626),(6,56618342592)],[]],[[(1,18538908134),(6,95978283772)],[],[(1,18538908134),(6,95978283772)],[],[(2,0)],[],[(2,0)],[]],[[],[(0,15148105115456476550),(5,20910797120734124999),(6,3148496221527648448)],[],[(0,7000814479955793749),(5,6145071565307704698),(9,7313643283531926550)],[(2,13045103305292),(5,43845448540374),(14,202453231812547216099)],[(0,129228379128636882),(5,421950218710428124),(6,314007016734647491)],[(2,13045103305292),(5,43845448540374),(14,202453231812547216099)],[(0,11287049314),(5,15917397216)]],[[],[(0,3940131505674374999),(5,3405270399150660840),(9,4275442786837214158)],[],[(0,3899538586),(9,26714994360)],[(2,13045103305292),(5,43845448540374),(14,202453231812547216099)],[(0,25804364100),(5,35289202806)],[(2,13045103305292),(5,43845448540374),(14,202453231812547216099)],[(0,1095698210),(5,2871563710)]],[[],[(0,12277505668313531249),(5,10137886963269406596),(9,14737097024386937152)],[],[(0,1718111557),(9,17784100652)],[],[(0,46782209828),(5,61569825142)],[],[(0,39001410066),(5,105853967968)]],[[],[(0,46782209828),(5,61569825142)],[],[(0,39001410066),(5,105853967968)],[],[(0,46782209828),(5,61569825142)],[],[(0,39001410066),(5,105853967968)]],[[],[(0,20514704678),(5,29243763384)],[],[(0,259884864),(5,806583870)],[],[(0,20514704678),(5,29243763384)],[],[(0,8312152398),(5,25692917398)]],[[],[],[],[],[(2,0)],[],[],[]]]
def laterD6 : Sheet := [[[(1,16064431998836160575150352),(4,25689030307838251398701474),(7,34215996852281906814519871),(12,84540293138079161965524599)],[(3,67499248090451878183810799),(4,29256225451200647089248299),(8,63134210389871492750066296),(12,16998610719303057185817002)],[(1,12750553913985636262),(4,34024286165518687499),(7,25391584725932176236)],[(3,108136452616397387786),(4,58760562505457522786),(8,91998370673311761061)],[(1,50750853933635624999),(8,32965727947160838750),(12,195796114395215286248)],[(3,1070220700),(8,2765141726)],[(1,156327246940987937429),(4,148050177668418375734),(8,92667700806783606418)],[(3,57133282),(8,106315498)]],[[(1,5348657436963055420),(4,10699283227464562499),(7,6166753020717882078)],[(3,108136452616397387786),(4,58760562505457522786),(8,91998370673311761061)],[(1,5023922988797874448),(4,17910842663043159374),(7,15658172636748003675)],[(3,108136452616397387786),(4,58760562505457522786),(8,91998370673311761061)],[(1,134753724578771717429),(4,97237103232651105734),(8,131923185609767096418)],[(3,57133282),(8,106315498)],[(1,127357957326),(4,164686856836)],[(3,57133282),(8,106315498)]],[[(1,394722259342708086),(4,615743126515687499),(7,236917008130104412)],[(3,108136452616397387786),(4,58760562505457522786),(8,91998370673311761061)],[(1,5023922988797874448),(4,17910842663043159374),(7,15658172636748003675)],[(3,108136452616397387786),(4,58760562505457522786),(8,91998370673311761061)],[(1,37726734072185165809),(4,15474676265627945244),(8,57059556804250195472)],[(3,57133282),(8,106315498)],[(1,127357957326),(4,164686856836)],[(3,57133282),(8,106315498)]],[[(1,5023922988797874448),(4,17910842663043159374),(7,15658172636748003675)],[(3,108136452616397387786),(4,58760562505457522786),(8,91998370673311761061)],[(1,5023922988797874448),(4,17910842663043159374),(7,15658172636748003675)],[(3,108136452616397387786),(4,58760562505457522786),(8,91998370673311761061)],[(1,127357957326),(4,164686856836)],[(3,57133282),(8,106315498)],[(1,127357957326),(4,164686856836)],[(3,57133282),(8,106315498)]],[[(1,776576148156537268),(4,1046110248746062499),(7,236550401446900230)],[(3,11510323320363598642),(4,6490687251480723642),(8,9989848266507530117)],[(1,1676804023501756482),(4,5805528407306053124),(7,4909699082055202891)],[(3,11510323320363598642),(4,6490687251480723642),(8,9989848266507530117)],[(1,33090770707071425809),(4,7768977656432875244),(8,62281629363559005472)],[(3,12383843372),(8,24122825268)],[(1,124102177326),(4,162942636836)],[(3,12383843372),(8,24122825268)]],[[(1,1676804023501756482),(4,5805528407306053124),(7,4909699082055202891)],[(3,11510323320363598642),(4,6490687251480723642),(8,9989848266507530117)],[(1,1676804023501756482),(4,5805528407306053124),(7,4909699082055202891)],[(3,11510323320363598642),(4,6490687251480723642),(8,9989848266507530117)],[(1,124102177326),(4,162942636836)],[(3,12383843372),(8,24122825268)],[(1,124102177326),(4,162942636836)],[(3,12383843372),(8,24122825268)]],[[(1,3374180260140642078),(4,10040257240972743749),(7,6866877414245489170)],[(3,18207478918127207158),(4,12616552731889259658),(8,17765943204737948833)],[(1,3374180260140642078),(4,10040257240972743749),(7,6866877414245489170)],[(3,18207478918127207158),(4,12616552731889259658),(8,17765943204737948833)],[(1,13572754606),(4,19328459807)],[(3,34014581864),(8,88176342702)],[(1,13572754606),(4,19328459807)],[(3,34014581864),(8,88176342702)]],[[],[],[],[(3,0)],[],[(0,62103933832414374),(8,23212454006864060070),(15,91623042593652406297)],[],[(3,0)]],[[],[(4,7438726249210428507),(7,12252998503565084374),(8,2309188549384824616)],[],[(0,209350240161508690),(4,5207671872193253808),(7,8078190302183287499)],[],[(4,7438726249210428507),(7,12252998503565084374),(8,2309188549384824616)],[],[(4,11287147002),(7,15917294904)]],[[],[(0,209350240161508690),(4,5207671872193253808),(7,8078190302183287499)],[],[(0,209350240161508690),(4,5207671872193253808),(7,8078190302183287499)],[],[(4,11287147002),(7,15917294904)],[],[(4,11287147002),(7,15917294904)]],[[],[(0,69702123024171117),(4,665380073685629506),(7,1165100114395591874)],[],[(0,25804608320),(7,94464697026)],[],[(0,69702123024171117),(4,665380073685629506),(7,1165100114395591874)],[],[(0,25804608320),(7,94464697026)]],[[],[(0,4050102295862780010),(7,15189333568752669260),(11,7577519317670578131)],[],[(3,0)],[],[(0,3404736314),(7,15615085216)],[],[(3,0)]],[[],[(0,2835921341277402926),(4,46444903667708753322),(11,174271441071250718749)],[],[(0,10771984818),(11,94906364024)],[],[(0,2835921341277402926),(4,46444903667708753322),(11,174271441071250718749)],[],[(0,2227730924),(7,7908843558)]],[[],[(0,1718111557),(11,17784100652)],[],[(3,0)],[],[(0,17023507152),(7,71157876662)],[],[(3,0)]],[[],[(0,2835921341277402926),(4,46444903667708753322),(11,174271441071250718749)],[],[(0,2227730924),(7,7908843558)],[],[(0,2835921341277402926),(4,46444903667708753322),(11,174271441071250718749)],[],[(0,2227730924),(7,7908843558)]],[[],[(0,17023507152),(7,71157876662)],[],[(3,0)],[],[(0,17023507152),(7,71157876662)],[],[(3,0)]],[[],[(0,2835921341277402926),(4,46444903667708753322),(11,174271441071250718749)],[],[(0,2227730924),(7,7908843558)],[],[(0,2835921341277402926),(4,46444903667708753322),(11,174271441071250718749)],[],[(0,2227730924),(7,7908843558)]],[[],[(0,17023507152),(7,71157876662)],[],[(3,0)],[],[(0,17023507152),(7,71157876662)],[],[(3,0)]],[[],[(0,2835921341277402926),(4,46444903667708753322),(11,174271441071250718749)],[],[(0,2227730924),(7,7908843558)],[],[(0,2835921341277402926),(4,46444903667708753322),(11,174271441071250718749)],[],[(0,2227730924),(7,7908843558)]],[[],[(0,17023507152),(7,71157876662)],[],[(3,0)],[],[(0,17023507152),(7,71157876662)],[],[]],[[],[(0,54061271163581426),(4,605522453322805447),(11,3310743414008205624)],[],[(0,6838258158),(7,27167236060)],[],[(0,54061271163581426),(4,605522453322805447),(11,3310743414008205624)],[],[(0,6838258158),(7,27167236060)]],[[],[(0,28294213834),(7,139233454952)],[],[(3,0)],[],[(0,28294213834),(7,139233454952)],[],[(3,0)]],[[],[(0,54061271163581426),(4,605522453322805447),(11,3310743414008205624)],[],[(0,6838258158),(7,27167236060)],[],[(0,54061271163581426),(4,605522453322805447),(11,3310743414008205624)],[],[(0,6838258158),(7,27167236060)]],[[],[(0,28294213834),(7,139233454952)],[],[(3,0)],[],[(0,28294213834),(7,139233454952)],[],[]],[[],[],[],[],[],[],[],[]],[[],[(0,1389946412),(11,64121169916)],[],[(3,0)],[],[(0,1389946412),(11,64121169916)],[],[]]]
def laterD7 : Sheet := [[[],[(0,135852747093871359374),(5,201231447146436617536),(9,8957254335214960587)],[],[(0,169163900912917284992),(5,87269277014419583742),(9,886769269641402172915)],[],[(0,145341716960),(5,218890928706)],[],[(0,130492761166),(5,374754559068)]],[[],[],[],[],[],[],[],[]],[[],[],[],[],[],[],[],[]],[[(1,1242),(18,184769669279)],[],[(1,1242),(18,184769669279)],[],[(2,0)],[],[(2,0)],[]],[[(1,1242),(18,184769669279)],[],[(1,1242),(18,184769669279)],[],[(2,0)],[],[],[]]]
def laterD8 : Sheet := [[[],[(0,65204138991209179932816),(4,349162262748255026517182),(12,44304766205513143011012329),(19,183455603605577480129027789)],[],[(0,1148614536),(19,66587143266)],[],[(0,123201946099575046481348),(4,1179194605199241726686150),(12,221666430636964748594065291),(19,894077021717257299049468295)],[],[(0,1148614536),(19,66587143266)]],[[],[(0,96146457180),(7,507460223750)],[],[(3,0)],[],[(0,96146457180),(7,507460223750)],[],[(3,0)]],[[],[(0,350318678088657917936153),(4,5061647186707923941032595),(12,1084069897440543535407802024),(19,4342970663268013638703826324)],[],[(0,1148614536),(19,66587143266)],[],[(0,280981809318503314887887),(4,6631671745933297616893361),(12,1552514983226867754067664274),(19,6193778261473482895242910574)],[],[(0,1148614536),(19,66587143266)]],[[],[(0,96146457180),(7,507460223750)],[],[(3,0)],[],[(0,96146457180),(7,507460223750)],[],[(3,0)]],[[(1,85570727110573867893),(4,121192227584068828124),(7,15380669459330491480)],[(3,79293026014306),(4,38402524648568),(20,2353261962924426661679)],[(1,108625330966730614812),(4,371267488502886046874),(7,271382334412540525811)],[(3,79293026014306),(4,38402524648568),(20,2353261962924426661679)],[(1,357071140979239406249),(4,413869013082655488260),(8,230742639691362980488)],[(3,3423),(20,182136886894)],[(1,84958741950),(4,124074781460)],[(3,3423),(20,182136886894)]],[[(1,108625330966730614812),(4,371267488502886046874),(7,271382334412540525811)],[(3,79293026014306),(4,38402524648568),(20,2353261962924426661679)],[(1,108625330966730614812),(4,371267488502886046874),(7,271382334412540525811)],[(3,79293026014306),(4,38402524648568),(20,2353261962924426661679)],[(1,84958741950),(4,124074781460)],[(3,3423),(20,182136886894)],[(1,84958741950),(4,124074781460)],[(3,3423),(20,182136886894)]],[[(1,258692628024175468749),(4,301290317511988461702),(8,159703133845028694546)],[(3,3423),(20,182136886894)],[(1,77049925204),(4,109313400518)],[(3,3423),(20,182136886894)],[(1,434357731936799484374),(4,144947810647077686195),(8,2128620548826829766928)],[(3,3423),(20,182136886894)],[(1,99753065842),(4,266051257136)],[(3,3423),(20,182136886894)]],[[(1,77049925204),(4,109313400518)],[(3,3423),(20,182136886894)],[(1,77049925204),(4,109313400518)],[(3,3423),(20,182136886894)],[(1,99753065842),(4,266051257136)],[(3,3423),(20,182136886894)],[(1,99753065842),(4,266051257136)],[(3,3423),(20,182136886894)]],[[],[(3,152727562648280),(7,210008690851718),(20,18010034428947490624999)],[],[(3,152727562648280),(7,210008690851718),(20,18010034428947490624999)],[],[(3,14633),(20,1029144645774)],[],[(3,14633),(20,1029144645774)]],[[],[],[],[(3,0)],[],[],[],[(3,0)]],[[],[(3,14633),(20,1029144645774)],[],[(3,14633),(20,1029144645774)],[],[(3,14633),(20,1029144645774)],[],[(3,14633),(20,1029144645774)]],[[],[],[],[(3,0)],[],[],[],[]]]
def laterD9 : Sheet := [[[],[(0,325165597408750562499),(5,392566606750220186730),(9,160832084331323500768)],[],[(0,74911540800),(9,588673465562)],[],[(0,3082227080),(5,4354340436)],[],[(0,3102876332),(5,8658881932)]],[[],[(0,3082227080),(5,4354340436)],[],[(0,3102876332),(5,8658881932)],[],[(0,3082227080),(5,4354340436)],[],[(0,3102876332),(5,8658881932)]],[[],[(0,156627099284),(5,240688520226)],[],[(0,133001745236),(5,421080871530)],[],[(0,156627099284),(5,240688520226)],[],[(0,133001745236),(5,421080871530)]],[[],[],[],[],[(2,0)],[],[],[]]]
def laterD10 : Sheet := [[[],[(0,2052496039119025),(4,6200946682334404),(11,40062551387971836)],[],[(0,14897646028),(7,57197329332)],[],[(0,2052496039119025),(4,6200946682334404),(11,40062551387971836)],[],[(0,14897646028),(7,57197329332)]],[[],[(0,5990330875409990624),(7,20391885847238122341),(11,18104940677757724532)],[],[(3,0)],[],[(0,3308775314),(7,15580981216)],[],[(3,0)]],[[],[(0,2052496039119025),(4,6200946682334404),(11,40062551387971836)],[],[(0,14897646028),(7,57197329332)],[],[(0,2052496039119025),(4,6200946682334404),(11,40062551387971836)],[],[(0,14897646028),(7,57197329332)]],[[],[(0,3308775314),(7,15580981216)],[],[(3,0)],[],[(0,3308775314),(7,15580981216)],[],[(3,0)]],[[],[(0,2052496039119025),(4,6200946682334404),(11,40062551387971836)],[],[(0,14897646028),(7,57197329332)],[],[(0,2052496039119025),(4,6200946682334404),(11,40062551387971836)],[],[(0,14897646028),(7,57197329332)]],[[],[(0,3308775314),(7,15580981216)],[],[(3,0)],[],[(0,3308775314),(7,15580981216)],[],[(3,0)]],[[],[(0,2052496039119025),(4,6200946682334404),(11,40062551387971836)],[],[(0,14897646028),(7,57197329332)],[],[(0,2052496039119025),(4,6200946682334404),(11,40062551387971836)],[],[(0,14897646028),(7,57197329332)]],[[],[(0,3308775314),(7,15580981216)],[],[(3,0)],[],[(0,3308775314),(7,15580981216)],[],[]],[[],[],[],[(0,52209893644),(7,224834908958)],[],[],[],[(0,52209893644),(7,224834908958)]],[[],[(0,22652667310),(7,127205237892)],[],[(3,0)],[],[(0,22652667310),(7,127205237892)],[],[(3,0)]],[[],[],[],[(0,52209893644),(7,224834908958)],[],[],[],[(0,52209893644),(7,224834908958)]],[[],[(0,22652667310),(7,127205237892)],[],[(3,0)],[],[(0,22652667310),(7,127205237892)],[],[]],[[],[(3,2391),(24,783660369964)],[],[(3,2391),(24,783660369964)],[],[(3,2391),(24,783660369964)],[],[(3,2391),(24,783660369964)]],[[],[],[],[(3,0)],[],[],[],[]]]
def laterData : List Sheet := [laterD0,laterD1,laterD2,laterD3,laterD4,laterD5,laterD6,laterD7,laterD8,laterD9,laterD10]
theorem laterLen : laterData.length=11 := by decide +kernel

theorem startCert :
    forced S (search 3488434595928 10000000000000
      [initial 3488434595928 10000000000000] startData) = true := by decide +kernel

theorem firstCert :
    rightStarts (search 348844 1000000 [firstSeed] firstData) = true := by decide +kernel

theorem laterCert :
    forced B (search 348844 1000000 [repeatSeed] laterData) = true := by decide +kernel

theorem closingCert : notEarly laterData = true := by decide +kernel





end WidthTwo.Ladder

end

-- LadderForce.lean
section

namespace WidthTwo.Ladder
open Ch
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 2300000
variable {a b w : Word} {p r x y : ℕ}

theorem named_front (h : Low 3488434595928 10000000000000 w) (hn : Named w)
    (hlen : 41 ≤ w.length) : ∃ r, w = front ++ r := by
  obtain ⟨b,rfl,hc⟩ := hn
  have hs := h.initial ⟨b,rfl,hc⟩
  obtain ⟨r,hr⟩ := required_prefix (show Low _ _ ([P]++b) from h) hs rfl
    (os:=startData) (by rw [startLen];simp at hlen;omega)
    (by rw [startLen];decide) startCert
  exact ⟨r,by rw [hr];rfl⟩

theorem middle (hw : Low 348844 1000000 (a++b))
    (hv : run a [1] = [p,r]) (hq : 100000*r ≤ 76715*p) :
    Median 348844 1000000 [p,r] (run (dual true b) [1]) 0 := by
  obtain ⟨i,hi⟩ := hw.median
  have ha := hw.adjacent hi
  rw [hv] at hi ha
  have hl := hi.low
  have hr := hi.high
  have he : i=0 ∨ i=1 := by simp only [List.length_cons,List.length_nil] at hr; omega
  rcases he with rfl|rfl
  · exact hi
  have hx := ha.left
  change (1000000-2*348844)*p < 348844*r at hx
  omega

theorem seed_matches (hw : Low 348844 1000000 (a++b))
    (hv : run a [1]=[p,r]) (hu : run (dual true b) [1]=[x,y])
    {v : Span} {l u t : ℕ} (hm : Mix l u t v [p,r])
    (hp : 0<p) (hhi : 100000*r≤76715*p) (hz : 64728*x<100000*y) :
    (zSeed v).atSeam 348844 1000000 a b := by
  have h := middle hw hv hhi
  rw [hu] at h
  unfold Cell.atSeam
  rw [hv,hu]
  apply start_matches [] h rfl hm
  simpa only [List.mem_singleton,forall_eq] using guardZ_holds hz (hm.weight_positive hp)

theorem first_block (hw : Low 348844 1000000 (front++b)) (hR : b.head?=some R)
    (hu : run (dual true b) [1]=[x,y]) (hz : 64728*x<100000*y) (hl : 11<b.length) :
    ∃ r, b=B++r := by
  have hv : run front [1]=[2640,2004] := by decide +kernel
  have hs : firstSeed.atSeam 348844 1000000 front b :=
    seed_matches hw hv hu (Mix.one _) (by decide) (by decide) hz
  obtain ⟨s,hm,he⟩ := search_prefix hw hs firstData (by rwa [firstLen])
  have hh := firstCert
  simp only [rightStarts,List.all_eq_true,decide_eq_true_eq] at hh
  have hc := hh s hm
  change s.w=[]++b.take firstData.length at he
  rw [he,List.nil_append,firstLen] at hc
  have hr : (b.take 11).head?=some R := by cases b <;> exact hR
  have hb := hc.resolve_left (not_not.mpr hr)
  rw [List.take_take,min_eq_left (show B.length≤11 by decide)] at hb
  exact ⟨b.drop B.length,(List.take_append_drop _ _).symm.trans (congrArg (fun x => x ++ b.drop B.length) hb)⟩

theorem no_early (hw : Low 348844 1000000 (a++b)) (hv : run a [1]=[p,r])
    (hs : repeatSeed.atSeam 348844 1000000 a b) : laterData.length < b.length := by
  have hb : b ≠ [] := by
    intro hh
    have hn := hw.ind.2.1
    rw [hh,List.append_nil,hv] at hn
    simp at hn
  obtain ⟨z,hz⟩ := last_M hw.ind
  have hh := congrArg List.length hz
  simp only [List.length_append,List.length_singleton] at hh
  have hp := List.length_pos_iff.mpr hb
  obtain ⟨c,hc,rfl⟩ := align hz (by omega)
  by_contra! hu
  rw [List.length_append,List.length_singleton] at hu
  have ha : Low 348844 1000000 ((a++c)++[M]) := by rwa [List.append_assoc]
  obtain ⟨d,hd,_,hd'⟩ := search_complete ha (by simp) (show repeatSeed ∈ [repeatSeed] by simp)
    hs (laterData.take c.length) (by rw [List.length_take];omega)
  have he := closingCert
  simp only [notEarly,List.all_eq_true,List.mem_range] at he
  have hnot := he c.length (by omega) d hd
  obtain ⟨_,l,u,t,hm,hr⟩ := hd'
  have hdim : d.v.lo.length=2 := hm.size.1.trans ha.ind.valid.seam.symm
  have hmatch : d.rows.all (·.canMeet (Span.same [1,1]))=true :=
    List.all_eq_true.mpr fun z hz => (hr _ hz).canMeet (Mix.one [1,1])
  simp [cannotFinish,hdim,hmatch] at hnot

theorem next_block (hw : Low 348844 1000000 (a++b))
    (hv : run a [1]=[p,r]) (hu : run (dual true b) [1]=[x,y])
    (hp : 0<p) (hlo : 76695*p≤100000*r) (hhi : 100000*r≤76715*p)
    (hz : 64728*x<100000*y) : ∃ t, b=B++t := by
  have hm := Mix.segment (by decide : 76695 < 76715) (by decide : 0 < 100000) hp hlo hhi
  have hs : repeatSeed.atSeam 348844 1000000 a b := seed_matches hw hv hu hm hp hhi hz
  exact required_prefix hw hs rfl (no_early hw hv hs)
    (by rw [laterLen];decide) laterCert

end WidthTwo.Ladder
end

-- Rails.lean
section

namespace WidthTwo.Ladder
open Ch Orders Paths
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 3000000

/-- Reflexive transitive closure of all steps +2 and any selected steps +3.
There are no other generating comparisons. -/
inductive Reach (r : ℕ → Prop) (i : ℕ) : ℕ → Prop
  | refl : Reach r i i
  | hop {j k : ℕ} : Reach r i j → (k=j+2 ∨ (k=j+3 ∧ r j)) → Reach r i k

namespace Reach
variable {r : ℕ → Prop} {i j k : ℕ}

theorem span (h : Reach r i j) : j=i ∨ i+2≤j := by
  induction h with
  | refl => exact Or.inl rfl
  | hop h hg ih => omega

theorem chain (h : Reach r i j) (h' : Reach r j k) : Reach r i k := by
  induction h' with
  | refl => exact h
  | hop _ hs ih => exact ih.hop hs

theorem two (r : ℕ → Prop) (i : ℕ) : Reach r i (i+2) :=
  Reach.refl.hop (Or.inl rfl)

theorem rail (r : ℕ → Prop) (d : ℕ) (h : i≤j) : Reach r (2*i+d) (2*j+d) := by
  induction j, h using Nat.le_induction with
  | base => exact Reach.refl
  | succ j _ ih => exact ih.hop (Or.inl (by omega))

theorem five (h : Reach r i (i+5)) : Reach r i (i+3) ∨ Reach r (i+2) (i+5) := by
  generalize hk : i+5=k at h ⊢
  cases h with
  | refl => omega
  | @hop j k h hh =>
    rcases hh with hh|⟨hh,hr⟩
    · left; rwa [show j=i+3 by omega] at h
    right
    have hj : j=i+2 := by omega
    exact Reach.refl.hop (Or.inr ⟨by omega,hj ▸ hr⟩)

end Reach

variable {p q : ℕ}
def num : Label p q → ℕ
  | .inl i => 2*i.val
  | .inr j => 2*j.val+1

theorem num_inj : Function.Injective (num (p:=p) (q:=q)) := by
  rintro (i|j) (k|l) he <;> simp only [num] at he
  · exact congrArg Sum.inl (Fin.ext (by omega))
  · omega
  · omega
  exact congrArg Sum.inr (Fin.ext (by omega))

def Balanced (p q : ℕ) : Prop := p=q ∨ p=q+1

theorem num_bound (h : Balanced p q) (u : Label p q) : num u < p+q := by
  unfold Balanced at h
  cases u <;> simp only [num] <;> omega

theorem num_surj (h : Balanced p q) {k : ℕ} (hk : k < p+q) :
    ∃ i : Label p q, num i=k := by
  unfold Balanced at h
  by_cases he : k%2=0
  · exact ⟨.inl ⟨k/2,by omega⟩,show 2*(k/2)=k by omega⟩
  exact ⟨.inr ⟨k/2,by omega⟩,show 2*(k/2)+1=k by omega⟩

variable {α : Type} [PartialOrder α]

/-- Positions 0,2,4,... and 1,3,5,... are the two rails. -/
structure Rails (C : Labeling α) : Prop where
  size : Balanced C.p C.q
  generated : ∃ r : ℕ → Prop, ∀ i j : Label C.p C.q, C.frame.rel i j ↔ Reach r (num i) (num j)

def IsLadder (α : Type) [PartialOrder α] := ∃ C : Labeling α, Rails C
variable {C : Labeling α}

theorem Rails.not_break (h : Rails C) : ¬C.frame.Break := by
  rintro ⟨I,⟨x,hx⟩,⟨y,hy⟩,hc⟩
  obtain ⟨r,hr⟩ := h.generated
  have next (u v : Label C.p C.q) (he : num u+1=num v) : I u ↔ I v := by
    constructor
    · intro hu
      by_contra hv
      have := ((hr u v).mp (hc u v hu hv)).span
      omega
    intro hv
    by_contra hu
    have := ((hr v u).mp (hc v u hv hu)).span
    omega
  obtain ⟨z,hz⟩ := num_surj h.size (show 0<C.p+C.q by have := num_bound h.size x;omega)
  have all (i : ℕ) (u : Label C.p C.q) (he : num u=i) : I z ↔ I u := by
    induction i generalizing u with
    | zero => rw [num_inj (hz.trans he.symm)]
    | succ i ih =>
      have hb := num_bound h.size u
      obtain ⟨v,hv⟩ := num_surj h.size (show i<C.p+C.q by omega)
      exact (ih v hv).trans (next v u (by omega))
  exact hy ((all _ y rfl).mp ((all _ x rfl).mpr hx))

theorem Rails.atomic [Fintype α] (h : Rails C) (hn : 2 ≤ Fintype.card α) :
    Indecomp C.strip := C.atomic.mpr ⟨hn,mt C.split_iff.mpr h.not_break⟩

theorem Rails.no_reversed_front (h : Rails C) (hn : 41≤C.strip.length) {b : Word}
    (he : reflect C.strip=front++b) : False := by
  have hl : C.strip.length=C.p+C.q := C.frame.corridor.length_word
  have hs := h.size
  unfold Balanced at hs
  let i : Fin C.q := ⟨0,by omega⟩
  let j : Fin C.p := ⟨1,by omega⟩
  have hc : C.frame.yx i j := by
    have hh := C.swap.xcuts i j
    rw [C.strip_swap,he] at hh
    exact hh.mpr (show 0<1 by decide)
  obtain ⟨r,hr⟩ := h.generated
  have hh := ((hr (.inr i) (.inl j)).mp hc).span
  change 2=1 ∨ 1+2≤2 at hh
  omega

theorem Rails.required_R (h : Rails C) (hi : Indecomp C.strip) (hn : 41≤C.strip.length)
    {b : Word} (he : C.strip=front++b) : b.head?=some R := by
  have hl : C.strip.length=C.p+C.q := C.frame.corridor.length_word
  have hs := h.size
  unfold Balanced at hs
  have hh := congrArg List.length he
  have hf : front.length=16 := rfl
  rw [List.length_append,hf] at hh
  cases b with
  | nil => simp at hh;omega
  | cons c b =>
    have hb : b≠[] := by intro h;subst b;simp at hh;omega
    have hm : c≠M := by
      intro hc;subst c
      have hh' := hi.2.2 (front++[M]) b (by rw [he,List.append_assoc];rfl)
        (by rw [←List.length_pos_iff,List.length_append];simp) hb
      exact absurd hh' (by decide +kernel)
    let y₇ : Fin C.q := ⟨6,by omega⟩
    let y₈ : Fin C.q := ⟨7,by omega⟩
    let x₉ : Fin C.p := ⟨8,by omega⟩
    let x₁₀ : Fin C.p := ⟨9,by omega⟩
    have h₁ : C.frame.yx y₇ x₁₀ := by rw [C.ycuts,he];exact (show 6<7 by decide)
    have h₂ : ¬C.frame.yx y₇ x₉ := by rw [C.ycuts,he];exact (show ¬6<6 by decide)
    obtain ⟨r,hr⟩ := h.generated
    have h₃ : Reach r 13 18 := (hr (.inr y₇) (.inl x₁₀)).mp h₁
    have h₄ : ¬Reach r 13 16 := mt (hr (.inr y₇) (.inl x₉)).mpr h₂
    have h₅ : Reach r 15 18 := (Reach.five (i:=13) h₃).resolve_left h₄
    have h₆ : C.frame.yx y₈ x₁₀ := (hr (.inr y₈) (.inl x₁₀)).mpr h₅
    rw [C.ycuts,he] at h₆
    have h₇ : 7<7+c.right := by
      change 7 < rightSum ((front++c::b).take 17) at h₆
      have ht : (front++c::b).take 17=front++[c] := by
        rw [show 17=front.length+1 by rfl,take_follow];rfl
      rw [ht,rightSum_append,rightSum_one] at h₆
      exact h₆
    have only_R (d : Ch) (hnot : d≠M) (hgt : 7<7+d.right) : d=R := by
      cases d with
      | P => exact absurd hgt (by decide)
      | L => exact absurd hgt (by decide)
      | R => rfl
      | M => exact (hnot rfl).elim
    exact congrArg some (only_R c hm h₇)

theorem Rails.begin (h : Rails C) (hn : 41≤C.strip.length)
    (hl : Low 3488434595928 10000000000000 C.strip) :
    ∃ b, C.strip=front++b ∧ b.head?=some R := by
  rcases hl.normal with hh|hh
  · obtain ⟨b,hb⟩ := named_front hl hh hn
    exact ⟨b,hb,h.required_R hl.ind hn hb⟩
  obtain ⟨b,hb⟩ := named_front hl.exchange hh (by simpa using hn)
  exact (h.no_reversed_front hn hb).elim

end WidthTwo.Ladder
end

-- LadderLower.lean
section


namespace WidthTwo.Ladder
open Ch Orders Function
noncomputable section
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 2200000

def infimum : ℝ := (68257-27*Real.sqrt 433)/194056
def hL (z : ℝ) := (921+699*z)/(2640+2004*z)
def lead : ℕ → Word
  | 0 => S
  | m+1 => lead m ++ B
def cap (m : ℕ) := P :: lead m

@[simp] theorem cap_zero : cap 0=front := rfl
@[simp] theorem cap_step (m : ℕ) : cap (m+1)=cap m++B := rfl
@[simp] theorem cap_length (m : ℕ) : (cap m).length=16+8*m := by
  induction m with
  | zero => rfl
  | succ m ih => rw [cap_step,List.length_append,ih,length_B];omega

theorem hL_strict : StrictAntiOn hL (Set.Ici 0) := by
  intro x hx y hy hxy
  change 0≤x at hx
  change 0≤y at hy
  unfold hL
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]
  linarith

theorem hL_fixed : hL xStar=infimum := by
  unfold hL infimum
  rw [div_eq_div_iff (by have := xStar_pos;positivity) (by norm_num)]
  unfold xStar
  nlinarith only [Real.sq_sqrt (show (0:ℝ)≤433 by norm_num)]

theorem infimum_bounds :
    decimal < infimum ∧ infimum < (3488434595928:ℝ)/10000000000000 := by
  unfold decimal infimum
  obtain ⟨hl,hu⟩ := sqrt433_window
  constructor <;> linarith

theorem smallCheck :
    (List.range 41).all (fun n =>
      let e := smallEntry n
      decide (n<4 ∨ (0<e.b ∧ 3488434595928*e.b < e.a*10000000000000))) = true := by
  decide +kernel

theorem small_gap {n : ℕ} (hl : 4≤n) (hu : n≤40) : infimum < mu n := by
  have h := smallCheck
  simp only [List.all_eq_true,List.mem_range,decide_eq_true_eq] at h
  obtain ⟨hb,hg⟩ := (h n (by omega)).resolve_left (by omega)
  apply lt_trans infimum_bounds.2
  rw [mu,ite_eq_left (by omega),Entry.value,div_lt_div_iff₀ (by norm_num) (by exact_mod_cast hb)]
  exact_mod_cast hg

theorem advance (m : ℕ) :
    ∃ p r : ℕ, run (cap m) [1]=[p,r] ∧ 0<p ∧
      72540*p≤100000*r ∧ 100000*r≤76715*p ∧ (0 < m → 76695*p≤100000*r) := by
  induction m with
  | zero => exact ⟨2640,2004,by decide +kernel,by decide,by decide,by decide,by omega⟩
  | succ m ih =>
    obtain ⟨p,r,hv,hp,hlo,hhi,_⟩ := ih
    exact ⟨42*p+27*r,32*p+21*r,by rw [cap_step,run_append,hv,advance_B],
      by omega,by omega,by omega,by omega⟩

theorem back_matrix : aligned (dual true S) true ⟨921,699,1719,1305⟩ = true := by
  decide +kernel

theorem back_S (x y : ℕ) :
    run (dual true S) [x,y]=[921*x+699*y,1719*x+1305*y] := aligned_formula back_matrix x y

theorem back (m x y : ℕ) (hx : 0<x) (hy : 0<y) :
    ∃ p r : ℕ, run (dual true (lead m)) [x,y]=[p,r] ∧ 0<p ∧ p<r ∧
      (p:ℝ)/(p+r) = hL ((f^[m]) ((y:ℝ)/x)) := by
  induction m generalizing x y with
  | zero =>
    refine ⟨921*x+699*y,1719*x+1305*y,back_S x y,by omega,by omega,?_⟩
    have hx' : 0 < (x:ℝ) := by exact_mod_cast hx
    simp only [iterate_zero_apply,hL]
    push_cast
    field_simp
    ring
  | succ m ih =>
    obtain ⟨p,r,he,hp,hr,hh⟩ := ih (42*x+32*y) (27*x+21*y) (by omega) (by omega)
    rw [z_back hx] at hh
    exact ⟨p,r,by rw [lead,dual_append,run_append,back_B,he],hp,hr,
      by rw [iterate_succ_apply];exact hh⟩

theorem endpoint {m x y : ℕ} {b : Word} (hw : Valid (cap m++b))
    (hu : run (dual true b) [1]=[x,y]) (hx : 0<x) (hy : 0<y) :
    minority (total (cap m++b)) (cut [P] (lead m++b) 1)=hL ((f^[m]) ((y:ℝ)/x)) := by
  obtain ⟨p,r,he,hp,hr,hh⟩ := back m x y hx hy
  have hs : run (dual true (lead m ++ b)) [1] = [p,r] := by
    rw [dual_append,run_append,hu,he]
  have ht : total (cap m++b)=p+r := by
    have hn := seam_total (a:=[P]) (b:=lead m++b) hw
    rw [hs] at hn
    change total ([P]++(lead m++b)) = _
    rw [← hn]
    simp [dot,run,step,rise]
  have hc : cut [P] (lead m++b) 1=p := by
    unfold cut
    rw [hs]
    simp [mass,run,step,rise]
  unfold minority
  rw [ht,hc,min_eq_left (by omega),Nat.cast_add]
  exact hh

theorem seed_bound {m : ℕ} {b : Word} (hw : Valid (cap m++b))
    (hb : balance (cap m++b)≤ infimum) :
    ∃ x y : ℕ, run (dual true b) [1]=[x,y] ∧ 64728*x<100000*y := by
  obtain ⟨p,r,hv,_⟩ := advance m
  obtain ⟨x,y,hu,hx,hy⟩ := hw.suffix_pos.two (by rw [hw.seam,hv];rfl)
  have he : hL ((f^[m]) ((y:ℝ)/x)) ≤ infimum := by
    rw [←endpoint hw hu hx hy]
    exact le_trans (minority_le [P] (lead m++b) 1) hb
  have h₀ : 0≤(y:ℝ)/x := by positivity
  have hh : xStar ≤ (y:ℝ)/x := by
    by_contra! hn
    have hm := (iter_strict m h₀ xStar_pos.le hn).trans_eq (iter_fixed m)
    have ht := hL_strict (iter_nonneg _ h₀) xStar_pos.le hm
    rw [hL_fixed] at ht
    exact not_lt_of_ge he ht
  exact ⟨x,y,hu,(ratio_gt_iff (a:=64728) (by decide : 0<100000) hx).mp
    (by simpa using lt_of_lt_of_le xStar_window.1 hh)⟩

variable {α : Type} [PartialOrder α] [Fintype α] {C : Labeling α}

theorem all_blocks (h : Rails C) (hn : 41≤C.strip.length)
    (hb : balance C.strip≤ infimum) (m : ℕ) : ∃ b, C.strip=cap (m+1)++b := by
  have hi := h.atomic (by rw [←C.length];omega)
  have hc : Low 3488434595928 10000000000000 C.strip :=
    ⟨by decide,by decide,hi,by simpa using lt_of_le_of_lt hb infimum_bounds.2⟩
  have hl : Low 348844 1000000 C.strip :=
    ⟨by decide,by decide,hi,lt_of_le_of_lt hb (lt_trans infimum_bounds.2 (by norm_num))⟩
  induction m with
  | zero =>
    obtain ⟨b,hbe,hr⟩ := h.begin hn hc
    have hv : Valid (cap 0++b) := hbe ▸ hi.valid
    obtain ⟨x,y,hu,hz⟩ := seed_bound hv (hbe ▸ hb)
    have ht := hn
    rw [hbe,List.length_append,show front.length=16 by rfl] at ht
    obtain ⟨r,hx⟩ := first_block (hbe ▸ hl) hr hu hz (by omega)
    exact ⟨r,by rw [hbe,hx,cap_step,cap_zero,List.append_assoc]⟩
  | succ m ih =>
    obtain ⟨b,hbe⟩ := ih
    have hv : Valid (cap (m+1)++b) := hbe ▸ hi.valid
    obtain ⟨x,y,hu,hz⟩ := seed_bound hv (hbe ▸ hb)
    obtain ⟨p,r,hv',hp,h₁,h₂,h₃⟩ := advance (m+1)
    obtain ⟨z,he⟩ := next_block (hbe ▸ hl) hv' hu hp (h₃ (by omega)) h₂ hz
    exact ⟨z,by rw [hbe,he,cap_step (m+1),List.append_assoc]⟩

theorem strict_lower (h : IsLadder α) (hn : 4≤Fintype.card α) :
    infimum < delta α := by
  obtain ⟨C,hC⟩ := h
  rw [C.balance_eq]
  rw [←C.length] at hn
  by_cases hu : C.strip.length≤40
  · have hi := hC.atomic (by rw [←C.length];omega)
    exact lt_of_lt_of_le (small_gap hn hu) (mu_lower hi)
  by_contra! hb
  obtain ⟨b,he⟩ := all_blocks hC (by omega) hb C.strip.length
  have hh := congrArg List.length he
  rw [List.length_append,cap_length] at hh
  omega


end
end WidthTwo.Ladder
end

-- Corners.lean
section

namespace WidthTwo.Ladder
open Ch Orders Paths
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 2700000
variable {p q : ℕ}

def Corner (n d : ℕ) (l : ℕ → ℕ) :=
  ∀ t, 0<t → t<n → l (t-1)<l t → l (t+1)=l t → 2*l t + d = t

/-- Every cross-chain comparison can be reduced along the two rails to
one comparison at a corner. The corner identity gives precisely a +3 step. -/
theorem crossing (r : ℕ → Prop) {l : ℕ → ℕ} {d : ℕ} (hd : d≤1)
    (h : Pace l (p+q)) (hb : ∀ t, t≤p+q → l t≤t ∧ l t≤p)
    (hc : Corner (p+q) d l)
    (hr : ∀ i : Fin p, ∀ j : Fin q, i.val<l (i.val+j.val+1) →
      2*j.val+(1-d) = 2*i.val+d+3 → r (2*i.val+d))
    (i : Fin p) (j : Fin q) (he : i.val<l (i.val+j.val+1)) :
    Reach r (2*i.val+d) (2*j.val+(1-d)) := by
  let t := i.val+j.val+1
  change i.val<l t at he
  have ht : 0<t := by dsimp [t];omega
  have hu : t<p+q := by dsimp [t];omega
  have hn := h t hu
  have hp := h (t-1) (by omega)
  rw [Nat.sub_add_cancel (by omega : 1≤t)] at hp
  by_cases h₁ : i.val+1<l (t+1)
  · have hh := (hb (t+1) (by omega)).2
    let i' : Fin p := ⟨i.val+1,by omega⟩
    have hi : i'.val<l (i'.val+j.val+1) := by
      rw [show i'.val+j.val+1=t+1 by dsimp [t,i'];omega]
      exact h₁
    exact (Reach.rail r d (show i.val≤ i'.val by dsimp [i'];omega)).chain
      (crossing r hd h hb hc hr i' j hi)
  by_cases h₂ : i.val<l (t-1)
  · have hh := (hb (t-1) (by omega)).1
    have hj : 0<j.val := by dsimp [t] at hh h₂;omega
    let j' : Fin q := ⟨j.val-1,by omega⟩
    have h' : i.val<l (i.val+j'.val+1) := by
      rw [show i.val+j'.val+1=t-1 by dsimp [t,j'];omega]
      exact h₂
    exact (crossing r hd h hb hc hr i j' h').chain
      (Reach.rail r (1-d) (show j'.val≤j.val by dsimp [j'];omega))
  have heq := hc t ht hu (by omega) (by omega)
  have hh : 2*j.val+(1-d)=2*i.val+d+3 := by dsimp [t] at *;omega
  exact Reach.refl.hop (Or.inr ⟨hh,hr i j he hh⟩)
termination_by p-i.val+j.val
decreasing_by
  · change p-i'.val+j.val < p-i.val+j.val
    dsimp only [i']
    omega
  · change p-i.val+j'.val < p-i.val+j.val
    dsimp only [j']
    omega

def rungs (P : Frame p q) (n : ℕ) :=
  ∃ i j, P.rel i j ∧ num i=n ∧ num j=n+3

theorem two_rel (P : Frame p q) (i j : Label p q) (h : num j=num i+2) : P.rel i j := by
  cases i with
  | inl i =>
    cases j with
    | inl j => change i≤j;simp only [num] at h;omega
    | inr j => simp only [num] at h;omega
  | inr i =>
    cases j with
    | inl j => simp only [num] at h;omega
    | inr j => change i≤j;simp only [num] at h;omega

theorem path_rel (P : Frame p q) (hs : Balanced p q)
    (x y : Label p q) (h : Reach (rungs P) (num x) (num y)) : P.rel x y := by
  generalize he : num y=k at h
  induction h generalizing y with
  | refl =>
    rw [num_inj he]
    exact P.reflexive _
  | @hop i j h hstep ih =>
    have hj := num_bound hs y
    obtain ⟨z,hz⟩ := num_surj hs (show i<p+q by omega)
    apply P.transitive (ih z hz)
    rcases hstep with h₂|⟨h₃,h₄⟩
    · exact two_rel P z y (by omega)
    obtain ⟨u,v,hu,hz',hy'⟩ := h₄
    rw [num_inj (hz.trans hz'.symm),num_inj (show num y=num v by omega)]
    exact hu

theorem rails_by_corners {α : Type} [PartialOrder α] (C : Labeling α)
    (hs : Balanced C.p C.q)
    (hx : Corner (C.p+C.q) 0 C.frame.corridor.x)
    (hy : Corner (C.p+C.q) 1 C.frame.corridor.y) : Rails C := by
  refine ⟨hs,rungs C.frame,?_⟩
  intro u v
  refine ⟨?_,path_rel _ hs _ _⟩
  intro hu
  cases u with
  | inl i =>
    cases v with
    | inl j =>
      have hh : i.val ≤ j.val := hu
      exact Reach.rail _ 0 hh
    | inr j =>
      have hb (t : ℕ) (ht : t≤C.p+C.q) := floor_bounds C.frame.xy ht
      have hc := (crosses C.frame.left i j).mp hu
      refine crossing _ (p:=C.p) (q:=C.q) (by decide : 0≤1) C.frame.corridor.dx
        (fun t ht => ⟨(hb t ht).1,(hb t ht).2.1⟩) hx ?_ i j hc
      intro a b hab hh
      exact ⟨.inl a,.inr b,(crosses C.frame.left _ _).mpr hab,rfl,hh⟩
  | inr i =>
    cases v with
    | inr j =>
      have hh : i.val ≤ j.val := hu
      exact Reach.rail _ 1 hh
    | inl j =>
      have hb (t : ℕ) (ht : t≤C.q+C.p) := floor_bounds C.frame.yx ht
      have hc := (crosses C.frame.right i j).mp hu
      have hm : Pace C.frame.corridor.y (C.q+C.p) := by rw [Nat.add_comm];exact C.frame.corridor.dy
      have hg : Corner (C.q+C.p) 1 C.frame.corridor.y := by rw [Nat.add_comm];exact hy
      refine crossing _ (p:=C.q) (q:=C.p) (by decide : 1≤1) hm
        (fun t ht => ⟨(hb t ht).1,(hb t ht).2.1⟩) hg ?_ i j hc
      intro a b hab hh
      exact ⟨.inr a,.inl b,(crosses C.frame.right _ _).mpr hab,rfl,hh⟩

/-- The two signed coordinates store twice the corresponding lower
endpoint minus the rank. We need only the previous pair of increments. -/
structure Scan where
  x : ℤ
  y : ℤ
  c : Ch
  ok : Bool
  deriving DecidableEq

def initialScan : Scan := ⟨0,0,P,true⟩

def scanStep (s : Scan) (d : Ch) : Scan :=
  ⟨s.x+2*(d.left:ℤ)-1,s.y+2*(d.right:ℤ)-1,d,
    s.ok && decide (s.c.left=1 → d.left=0 → s.x=0) &&
      decide (s.c.right=1 → d.right=0 → s.y= -1)⟩

def scan (s : Scan) (w : Word) := w.foldl scanStep s
@[simp] theorem scan_append (s : Scan) (a b : Word) : scan s (a++b)=scan (scan s a) b :=
  List.foldl_append

theorem scan_specs (w : Word) :
    (scan initialScan w).x=2*(bot w:ℤ)-w.length ∧
    (scan initialScan w).y=2*(rightSum w:ℤ)-w.length := by
  induction w using List.reverseRecOn with
  | nil => exact ⟨rfl,rfl⟩
  | append_singleton w c ih =>
    rw [scan_append,bot_append,rightSum_append,bot_singleton,rightSum_one,
      List.length_append,List.length_singleton]
    change (scan initialScan w).x+2*(c.left:ℤ)-1 = _ ∧
      (scan initialScan w).y+2*(c.right:ℤ)-1 = _
    constructor <;> omega

theorem scan_ok_prefix (s : Scan) (w : Word) (h : (scan s w).ok=true) :
    s.ok=true := by
  induction w generalizing s with
  | nil => exact h
  | cons c w ih =>
    have hh := ih (scanStep s c) h
    simp only [scanStep,Bool.and_eq_true] at hh
    exact hh.1.1

theorem scan_corner {a b : Word} {c d : Ch} (h : (scan initialScan (a++c::d::b)).ok=true) :
    (c.left=1 → d.left=0 → 2*bot (a++[c])=a.length+1) ∧
    (c.right=1 → d.right=0 → 2*rightSum (a++[c])+1=a.length+1) := by
  let s := scan initialScan (a++[c])
  have hh : (scan (scanStep s d) b).ok=true := by
    rw [show a++c::d::b=(a++[c])++(d::b) by simp,scan_append] at h
    exact h
  have ht := scan_ok_prefix _ _ hh
  have he : s.c=c := by unfold s;rw [scan_append];rfl
  simp only [scanStep,he,Bool.and_eq_true,decide_eq_true_eq] at ht
  have specs := scan_specs (a++[c])
  change s.x = _ ∧ s.y = _ at specs
  rw [List.length_append,List.length_singleton] at specs
  constructor
  · intro h₁ h₂
    have := ht.1.2 h₁ h₂
    omega
  intro h₁ h₂
  have := ht.2 h₁ h₂
  omega

theorem chop {w : Word} {t : ℕ} (ht : 0<t) (hu : t<w.length) :
    ∃ a b : Word, ∃ c d : Ch, w=a++c::d::b ∧ t=a.length+1 := by
  let a := w.take (t-1)
  have hh : w=a++w.drop (t-1) := (List.take_append_drop _ _).symm
  have ha : a.length=t-1 := by simp [a];omega
  have hb : 2≤(w.drop (t-1)).length := by rw [List.length_drop];omega
  cases he : w.drop (t-1) with
  | nil => rw [he] at hb;contradiction
  | cons c v =>
    cases v with
    | nil => rw [he] at hb;contradiction
    | cons d b => exact ⟨a,b,c,d,by rw [he] at hh;exact hh,by omega⟩

theorem corner_both {w : Word} (h : (scan initialScan w).ok=true) :
    Corner w.length 0 (fun t => bot (w.take t)) ∧
    Corner w.length 1 (fun t => rightSum (w.take t)) := by
  constructor <;> intro t ht hu h₁ h₂
  · obtain ⟨a,b,c,d,rfl,rfl⟩ := chop ht hu
    have h₃ := (scan_corner h).1
    simp only [Nat.add_sub_cancel,List.take_left,take_follow,
      show a.length+1+1=a.length+2 by omega] at h₁ h₂
    change bot a<bot (a++[c]) at h₁
    change bot (a++[c,d])=bot (a++[c]) at h₂
    have hc : c.left=1 := by
      rw [bot_append,bot_singleton] at h₁
      cases c <;> simp only [Ch.left] at * <;> omega
    have hd : d.left=0 := by
      rw [bot_append,bot_append,bot_singleton] at h₂
      simp only [bot_cons,bot_singleton] at h₂;omega
    change 2 * bot ((a++c::d::b).take (a.length+1)) + 0 = a.length+1
    rw [take_follow]
    exact h₃ hc hd
  obtain ⟨a,b,c,d,rfl,rfl⟩ := chop ht hu
  have h₃ := (scan_corner h).2
  simp only [Nat.add_sub_cancel,List.take_left,take_follow,
    show a.length+1+1=a.length+2 by omega] at h₁ h₂
  change rightSum a<rightSum (a++[c]) at h₁
  change rightSum (a++[c,d])=rightSum (a++[c]) at h₂
  have hc : c.right=1 := by
    rw [rightSum_append,rightSum_one] at h₁
    cases c <;> simp only [Ch.right] at * <;> omega
  have hd : d.right=0 := by
    rw [rightSum_append,rightSum_append,rightSum_one] at h₂
    simp only [rightSum_cons,rightSum_one] at h₂;omega
  change 2 * rightSum ((a++c::d::b).take (a.length+1)) + 1 = a.length+1
  rw [take_follow]
  exact h₃ hc hd

theorem ladder_by_scan {α : Type} [PartialOrder α] (C : Labeling α)
    (hs : Balanced C.p C.q) (h : (scan initialScan C.strip).ok=true) : Rails C := by
  obtain ⟨hx,hy⟩ := corner_both h
  have hn : C.strip.length=C.p+C.q := C.frame.corridor.length_word
  apply rails_by_corners C hs
  · intro t ht hu h₁ h₂
    have ha (i : ℕ) (hi : i≤C.p+C.q) : bot (C.strip.take i)=C.frame.corridor.x i :=
      (C.frame.corridor.limits hi).1
    have hh := hx t ht (by omega)
    dsimp only at hh
    rw [ha (t-1) (by omega),ha t (by omega),ha (t+1) (by omega)] at hh
    exact hh h₁ h₂
  intro t ht hu h₁ h₂
  have ha (i : ℕ) (hi : i≤C.p+C.q) : rightSum (C.strip.take i)=C.frame.corridor.y i :=
    (C.frame.corridor.limits hi).2.1
  have hh := hy t ht (by omega)
  dsimp only at hh
  rw [ha (t-1) (by omega),ha t (by omega),ha (t+1) (by omega)] at hh
  exact hh h₁ h₂

end WidthTwo.Ladder
end

-- LadderUpper.lean
section


namespace WidthTwo.Ladder
open Ch Orders Paths Filter Topology Function
noncomputable section
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 2600000
set_option maxRecDepth 100000

def sample (m : ℕ) := cap m ++ [R,L] ++ dual true (cap m)

theorem sample_length (m : ℕ) : (sample m).length=34+16*m := by
  simp [sample];omega

theorem sample_dual (m : ℕ) : dual true (sample m)=sample m := by
  have he : dual true [R,L]=[R,L] := rfl
  unfold sample
  rw [dual_append,dual_append,dual_dual,he,List.append_assoc]

theorem cap_shape (m : ℕ) : Shape 1 2 (cap m) := by
  induction m with
  | zero =>
    have hs : Shape 2 2 S := shape_of_check (by decide +kernel)
    exact P_shape.link hs le_rfl
  | succ m ih => exact ih.link B_shape le_rfl

theorem sample_ind (m : ℕ) : Indecomp (sample m) := by
  have hc : Shape 2 2 [R,L] := shape_of_check (by decide +kernel)
  have hs := ((cap_shape m).link hc le_rfl).link (cap_shape m).rev le_rfl
  exact ⟨by rw [sample_length];omega,hs.endSize [1] rfl,hs.inside [1] rfl⟩

def startState : Scan := ⟨0,-2,M,true⟩
def endState : Scan := ⟨0,-2,L,true⟩

theorem start_scan (m : ℕ) : scan initialScan (cap m)=startState := by
  induction m with
  | zero => decide +kernel
  | succ m ih =>
    rw [cap_step,scan_append,ih]
    decide +kernel

theorem end_scan (m : ℕ) : scan endState (dual true (cap m))=⟨0,0,M,true⟩ := by
  induction m with
  | zero => decide +kernel
  | succ m ih =>
    rw [cap_step,dual_append,scan_append,
      show scan endState (dual true B)=endState by decide +kernel]
    exact ih

theorem sample_scan (m : ℕ) : scan initialScan (sample m)=⟨0,0,M,true⟩ := by
  rw [sample,scan_append,scan_append,start_scan,
    show scan startState [R,L]=endState by decide +kernel,end_scan]

theorem sample_ladder (m : ℕ) :
    IsLadder (realize (sample m) (sample_ind m).valid).carrier := by
  let C := canonical (sample m) (sample_ind m).valid
  have he : C.strip=sample m := realized _ _
  have h := scan_specs (sample m)
  rw [sample_scan] at h
  obtain ⟨hx,hy⟩ := h
  change (0:ℤ) = _ at hx hy
  obtain ⟨hp,hq⟩ := C.sides
  rw [he] at hp hq
  exact ⟨C,ladder_by_scan C (Or.inl (by omega)) (by rw [he,sample_scan])⟩

theorem cap_mixed (m : ℕ) : ∃ l r t, Mix l r t windowSpan (run (cap m) [1]) := by
  obtain ⟨p,r,he,hp,h₁,h₂,_⟩ := advance m
  rw [he]
  exact ⟨_,_,_,Mix.segment (by decide : 72540<76715)
    (by decide : 0<100000) hp h₁ h₂⟩

theorem rectS : rectangle (Span.same [1,1]) zSpan S = true := by decide +kernel
theorem rectMid : rectangle windowSpan windowSpan [R,L] = true := by decide +kernel

theorem lead_clean (m : ℕ) {x y : ℕ} (hz : ZBand x y) : Clean [1,1] [x,y] (lead m) := by
  induction m generalizing x y with
  | zero =>
    obtain ⟨_,_,_,h⟩ := hz.mixed
    exact rectangle_sound (Mix.one _) h rectS
  | succ m ih =>
    obtain ⟨_,_,_,h⟩ := hz.mixed
    obtain ⟨_,_,_,h₁⟩ := cap_mixed m
    rw [lead]
    apply Clean.join
    · rw [back_B];exact ih hz.backB
    exact rectangle_sound h₁ h rectB

def capBound (m : ℕ) := hL ((f^[m]) beta)

theorem bound_gt (m : ℕ) : infimum < capBound m := by
  rw [←hL_fixed]
  exact hL_strict (iter_nonneg m beta_nonneg) xStar_pos.le (iter_beta m).2

theorem bound_safe (m : ℕ) : (34884:ℝ)/100000 ≤ capBound m :=
  le_trans (by norm_num [decimal] : (34884:ℝ)/100000 ≤ decimal)
    (le_trans infimum_bounds.1.le (bound_gt m).le)

theorem cap_upper {m x y : ℕ} {b : Word} (hw : Valid (cap m++b))
    (hu : run (dual true b) [1]=[x,y]) (hz : ZBand x y)
    (a c : Word) (he : cap m=a++c) (i : ℕ) :
    minority (total (cap m++b)) (cut a (c++b) i) ≤ capBound m := by
  have hlo := bound_safe m
  have h₀ : 0≤capBound m := by linarith
  have ht : cap m++b=a++(c++b) := by rw [he,List.append_assoc]
  have hv : Valid (a++(c++b)) := ht ▸ hw
  cases a with
  | nil =>
    cases i with
    | zero => simpa [cut,mass,minority] using h₀
    | succ i =>
      rw [ht,deterministic hv (by simp)]
      exact h₀
  | cons d a =>
    change P::lead m=d::(a++c) at he
    obtain ⟨hd,hc⟩ := List.cons.inj he
    subst d
    by_cases ha : a=[]
    · subst a
      rw [List.nil_append] at hc
      rcases lt_trichotomy i 1 with hi|hi|hi
      · have h : i=0 := by omega
        simpa [h,cut,mass,minority] using h₀
      · have hy : 0<y := by unfold ZBand at hz;omega
        rw [hi,←hc,endpoint hw hu hz.1 hy]
        have hb : beta≤(y:ℝ)/x := by
          have hh := (ratio_ge_iff (a:=5650) (by decide : 0<10000) hz.1).mpr hz.2.1
          norm_num [beta] at hh ⊢
          linarith
        have hs := le_trans beta_nonneg hb
        exact hL_strict.antitoneOn (iter_nonneg m beta_nonneg) (iter_nonneg m hs)
          ((iter_strict m).monotoneOn beta_nonneg hs hb)
      rw [ht,deterministic hv (show 2≤ i from hi)]
      exact h₀
    have hclean := lead_clean m hz a c hc ha
    have hs : Safe (run (P::a) [1]) (run (dual true (c++b)) [1]) := by
      rw [dual_append,run_append,hu]
      exact hclean
    rw [ht]
    exact le_trans (safe_implies hv hs i) hlo

theorem center_step (p r : ℕ) : run [R,L] [p,r]=[2*p+r,p+r] := by
  change [(0+p)+(p+r),p+r]=[2*p+r,p+r]
  rw [show (0+p)+(p+r)=2*p+r by omega]

theorem sample_front {m : ℕ} {a b : Word} (he : sample m=a++b)
    (hl : a.length ≤ (cap m).length) (i : ℕ) :
    minority (total (sample m)) (cut a b i) ≤ capBound m := by
  have hw := (sample_ind m).valid
  obtain ⟨p,r,hv,hp,h₁,h₂,_⟩ := advance m
  have hh : run (dual true ([R,L]++dual true (cap m))) [1]=[2*p+r,p+r] := by
    rw [dual_append,dual_dual,run_append,hv,show dual true [R,L]=[R,L] from rfl,center_step]
  have hz : ZBand (2*p+r) (p+r) := by unfold ZBand;omega
  unfold sample at hw he ⊢
  rw [List.append_assoc] at hw he ⊢
  obtain ⟨c,hc,rfl⟩ := align he.symm hl
  exact cap_upper hw hh hz a c hc i

theorem sample_upper (m : ℕ) : balance (sample m) ≤ capBound m := by
  apply balance_le
  intro a b he i
  by_cases h₁ : a.length≤(cap m).length
  · exact sample_front he h₁ i
  by_cases h₂ : b.length≤(cap m).length
  · have hv : Valid (a++b) := he ▸ (sample_ind m).valid
    obtain ⟨j,hj⟩ := minor_dual hv true i
    have hr : sample m=dual true b ++ dual true a := by
      rw [←dual_append,←he,sample_dual]
    rw [he,hj,←he]
    exact sample_front hr (by simpa using h₂) j
  have hw : sample m=cap m++([R,L]++dual true (cap m)) := List.append_assoc _ _ _
  obtain ⟨i₁,hi₁,hi₂⟩ := align (hw.symm.trans he) (by omega)
  have hlen : i₁.length ≤ [R,L].length := by
    have hr := congrArg List.length hi₂
    simp only [List.length_append,length_dual] at hr
    omega
  obtain ⟨i₂,hw',hb₂⟩ := align hi₂.symm hlen
  have hne : i₁≠[] := by intro heq;simp [hi₁,heq] at h₁
  obtain ⟨_,_,_,hm⟩ := cap_mixed m
  have hc := rectangle_sound hm hm rectMid i₁ i₂ hw' hne
  have hh : Safe (run a [1]) (run (dual true b) [1]) := by
    rw [hi₁,hb₂,run_append,dual_append,run_append,dual_dual]
    exact hc
  rw [he]
  exact le_trans (safe_implies (he ▸ (sample_ind m).valid) hh i) (bound_safe m)

theorem cap_limit : Tendsto capBound atTop (𝓝 infimum) := by
  have hn : 2640+2004*xStar≠0 := by have := xStar_pos;positivity
  have hh : ContinuousAt hL xStar := by unfold hL;fun_prop (disch:=assumption)
  rw [←hL_fixed]
  exact hh.tendsto.comp (iter_tendsto beta beta_nonneg beta_strict.le)

def ladderScores : Set ℝ :=
  {z | ∃ A : Poset, IsLadder A.carrier ∧ 4≤Fintype.card A.carrier ∧ z=delta A.carrier}

theorem sharp_ladder : IsGLB ladderScores infimum ∧ infimum∉ladderScores := by
  have h (z : ℝ) (hz : z∈ladderScores) : infimum<z := by
    obtain ⟨A,ha,hn,rfl⟩ := hz
    exact strict_lower ha hn
  refine ⟨⟨fun z hz => (h z hz).le,?_⟩,fun hz => lt_irrefl _ (h _ hz)⟩
  intro z hz
  by_contra! hh
  obtain ⟨m,hm⟩ := (cap_limit.eventually (gt_mem_nhds hh)).exists
  have hw : balance (sample m)∈ladderScores :=
    ⟨realize _ (sample_ind m).valid,sample_ladder m,by rw [realized_card,sample_length];omega,
      (realized_delta _ _).symm⟩
  exact not_lt_of_ge (le_trans (hz hw) (sample_upper m)) hm

theorem ladder_not_minimal {α : Type} [PartialOrder α] [Fintype α]
    (h : IsLadder α) (hn : 57≤Fintype.card α) : mu (Fintype.card α)<delta α :=
  lt_trans (all_large_below hn) (lt_trans infimum_bounds.1 (strict_lower h (by omega)))



end
end WidthTwo.Ladder
end

-- Full.lean
section






/-! Principal claims. Each declaration has its complete dependency chain
in the assembled source and is individually audited for imported axioms. -/
open WidthTwo WidthTwo.Orders
























































































end

-- Check every theorem in this unit.
#print axioms WidthTwo.run_nil
#print axioms WidthTwo.run_cons
#print axioms WidthTwo.run_append
#print axioms WidthTwo.dual_nil
#print axioms WidthTwo.dual_cons
#print axioms WidthTwo.dual_append
#print axioms WidthTwo.length_dual
#print axioms WidthTwo.star_star
#print axioms WidthTwo.dual_dual
#print axioms WidthTwo.length_rise
#print axioms WidthTwo.dims
#print axioms WidthTwo.dim_eq
#print axioms WidthTwo.run_dim
#print axioms WidthTwo.dim_back
#print axioms WidthTwo.dim_rev
#print axioms WidthTwo.Indecomp.valid
#print axioms WidthTwo.Valid.seam
#print axioms WidthTwo.Indecomp.dualTrue
#print axioms WidthTwo.val_neg
#print axioms WidthTwo.val_nat
#print axioms WidthTwo.val_ge
#print axioms WidthTwo.val_out
#print axioms WidthTwo.val_nil
#print axioms WidthTwo.val_cons_zero
#print axioms WidthTwo.val_cons
#print axioms WidthTwo.val_rise_aux
#print axioms WidthTwo.val_rise
#print axioms WidthTwo.val_tail
#print axioms WidthTwo.val_dropLast
#print axioms WidthTwo.val_step
#print axioms WidthTwo.step_pos
#print axioms WidthTwo.positive_run
#print axioms WidthTwo.Valid.positive
#print axioms WidthTwo.Valid.total_pos
#print axioms WidthTwo.below_nat
#print axioms WidthTwo.below_low
#print axioms WidthTwo.below_zero
#print axioms WidthTwo.below_high
#print axioms WidthTwo.mass_succ
#print axioms WidthTwo.below_succ
#print axioms WidthTwo.below_mono
#print axioms WidthTwo.below_le_dot
#print axioms WidthTwo.dot_comm
#print axioms WidthTwo.mass_comm
#print axioms WidthTwo.val_frontier
#print axioms WidthTwo.val_backward
#print axioms WidthTwo.edgeL
#print axioms WidthTwo.edgeR
#print axioms WidthTwo.dot_step
#print axioms WidthTwo.dot_run
#print axioms WidthTwo.seam_total
#print axioms WidthTwo.Valid.rev
#print axioms WidthTwo.total_dual_true
#print axioms WidthTwo.balances_nonempty
#print axioms WidthTwo.balances_bounded
#print axioms WidthTwo.minority_le
#print axioms WidthTwo.balance_le
#print axioms WidthTwo.balance_dual_true
#print axioms WidthTwo.separated
#print axioms WidthTwo.pascal
#print axioms WidthTwo.concave_step
#print axioms WidthTwo.concave_run
#print axioms WidthTwo.Valid.concave
#print axioms WidthTwo.inheritRatio
#print axioms WidthTwo.turnRatio
#print axioms WidthTwo.Low.cut_lt
#print axioms WidthTwo.Low.median
#print axioms WidthTwo.Median.unique
#print axioms WidthTwo.Median.swap
#print axioms WidthTwo.Median.move
#print axioms WidthTwo.adjacent_prev
#print axioms WidthTwo.Low.adjacent
#print axioms WidthTwo.Mix.one
#print axioms WidthTwo.Mix.segment
#print axioms WidthTwo.Span.dims.move
#print axioms WidthTwo.Mix.move
#print axioms WidthTwo.Mix.mass
#print axioms WidthTwo.Mix.dot
#print axioms WidthTwo.Span.cost_move
#print axioms WidthTwo.length_leftMask
#print axioms WidthTwo.length_rightMask
#print axioms WidthTwo.dot_leftMask
#print axioms WidthTwo.dot_rightMask
#print axioms WidthTwo.Mix.maskL
#print axioms WidthTwo.Mix.maskR
#print axioms WidthTwo.Row.holds.move
#print axioms WidthTwo.Row.left
#print axioms WidthTwo.Row.right
#print axioms WidthTwo.selected
#print axioms WidthTwo.bill_succ
#print axioms WidthTwo.bill_zero
#print axioms WidthTwo.bill_total
#print axioms WidthTwo.payment_positive
#print axioms WidthTwo.covered_false
#print axioms WidthTwo.loses_false
#print axioms WidthTwo.start_matches
#print axioms WidthTwo.Cell.matchesAt.move
#print axioms WidthTwo.Mix.passes
#print axioms WidthTwo.Cell.matchesAt.allowed
#print axioms WidthTwo.moves_mem
#print axioms WidthTwo.child_exists
#print axioms WidthTwo.grow_contains
#print axioms WidthTwo.search_complete
#print axioms WidthTwo.ch_reflect_reflect
#print axioms WidthTwo.reflect_nil
#print axioms WidthTwo.reflect_cons
#print axioms WidthTwo.reflect_append
#print axioms WidthTwo.reflect_length
#print axioms WidthTwo.reflect_reflect
#print axioms WidthTwo.reflect_dual
#print axioms WidthTwo.dual_reflect
#print axioms WidthTwo.from_end
#print axioms WidthTwo.val_rev
#print axioms WidthTwo.step_reflect
#print axioms WidthTwo.run_reflect
#print axioms WidthTwo.run_reflect_one
#print axioms WidthTwo.Indecomp.reflectWord
#print axioms WidthTwo.dot_reverse
#print axioms WidthTwo.mass_reverse
#print axioms WidthTwo.total_reflect
#print axioms WidthTwo.balance_reflect_le
#print axioms WidthTwo.balance_reflect
#print axioms WidthTwo.Indecomp.dualWord
#print axioms WidthTwo.balance_dual
#print axioms WidthTwo.two_iff
#print axioms WidthTwo.Positive.two
#print axioms WidthTwo.Valid.suffix_pos
#print axioms WidthTwo.Indecomp.first
#print axioms WidthTwo.Low.dualWord
#print axioms WidthTwo.Low.exchange
#print axioms WidthTwo.Low.normal
#print axioms WidthTwo.Low.normalDual
#print axioms WidthTwo.Low.initial
#print axioms WidthTwo.Low.middle_median
#print axioms WidthTwo.Mix.weight_positive
#print axioms WidthTwo.guardZ_holds
#print axioms WidthTwo.guardZrev_holds
#print axioms WidthTwo.Low.midStart
#print axioms WidthTwo.dual_twice
#print axioms WidthTwo.Mix.orientBy
#print axioms WidthTwo.Mix.pay
#print axioms WidthTwo.Mix.endpoint_nonpos
#print axioms WidthTwo.Row.holds.canMeet
#print axioms WidthTwo.Median.reverse
#print axioms WidthTwo.medianFits_true
#print axioms WidthTwo.possible_true
#print axioms WidthTwo.pairsPass_sound
#print axioms WidthTwo.align
#print axioms WidthTwo.centerExists
#print axioms WidthTwo.joined_pass
#print axioms WidthTwo.Classified.minimum
#print axioms WidthTwo.Classified.iff
#print axioms WidthTwo.proper_sound
#print axioms WidthTwo.minority_bound
#print axioms WidthTwo.within_iff
#print axioms WidthTwo.onePeak_lower
#print axioms WidthTwo.Entry.realized_spec
#print axioms WidthTwo.margin_eq
#print axioms WidthTwo.smallOK_covered
#print axioms WidthTwo.smallOK_sound
#print axioms WidthTwo.two_unique
#print axioms WidthTwo.two_classified
#print axioms WidthTwo.Orders.Inc.flip
#print axioms WidthTwo.Orders.Inc.ne
#print axioms WidthTwo.Orders.finite_min
#print axioms WidthTwo.Orders.finite_max
#print axioms WidthTwo.Orders.two_color_finset
#print axioms WidthTwo.Orders.partition
#print axioms WidthTwo.Orders.Coloring.total
#print axioms WidthTwo.Orders.Coloring.width
#print axioms WidthTwo.Orders.separation_of_two_classes
#print axioms WidthTwo.Orders.unique_coloring
#print axioms WidthTwo.Orders.Frame.reflexive
#print axioms WidthTwo.Orders.Frame.antisymmetric
#print axioms WidthTwo.Orders.Frame.transitive
#print axioms WidthTwo.Orders.Frame.complete_iff
#print axioms WidthTwo.Orders.Frame.sub_iff
#print axioms WidthTwo.Orders.Frame.ext_rel
#print axioms WidthTwo.Orders.Frame.extends_iff
#print axioms WidthTwo.Orders.Frame.extension_mem
#print axioms WidthTwo.Orders.gate_exists
#print axioms WidthTwo.Orders.gate_floor
#print axioms WidthTwo.Orders.floor_le
#print axioms WidthTwo.Orders.floor_bounds
#print axioms WidthTwo.Orders.floor_step
#print axioms WidthTwo.Orders.floor_sub
#print axioms WidthTwo.Orders.crosses
#print axioms WidthTwo.Orders.Frame.slack
#print axioms WidthTwo.Orders.Frame.full_sum
#print axioms WidthTwo.Paths.nx_nil
#print axioms WidthTwo.Paths.nx_append
#print axioms WidthTwo.Paths.bot_append
#print axioms WidthTwo.Paths.bot_singleton
#print axioms WidthTwo.Paths.nx_yes
#print axioms WidthTwo.Paths.nx_no
#print axioms WidthTwo.Paths.TraceOK.last
#print axioms WidthTwo.Paths.snoc_iff
#print axioms WidthTwo.Paths.mem_traces
#print axioms WidthTwo.Paths.mem_selected
#print axioms WidthTwo.Paths.selected_off
#print axioms WidthTwo.Paths.extend_card
#print axioms WidthTwo.Paths.extend_disjoint
#print axioms WidthTwo.Paths.selected_next
#print axioms WidthTwo.Paths.Counts.next
#print axioms WidthTwo.Paths.count_empty
#print axioms WidthTwo.Paths.all_count
#print axioms WidthTwo.Paths.Counts.last
#print axioms WidthTwo.Paths.traces_total
#print axioms WidthTwo.Orders.pace_range
#print axioms WidthTwo.Orders.pace_any
#print axioms WidthTwo.Orders.front_closed
#print axioms WidthTwo.Orders.recover_floor
#print axioms WidthTwo.Orders.Corridor.baseX
#print axioms WidthTwo.Orders.Corridor.baseY
#print axioms WidthTwo.Orders.Corridor.getX
#print axioms WidthTwo.Orders.Corridor.getY
#print axioms WidthTwo.Orders.Corridor.complete
#print axioms WidthTwo.Orders.Frame.original
#print axioms WidthTwo.Orders.Frame.sub_corridor
#print axioms WidthTwo.Orders.Frame.eq_corridor
#print axioms WidthTwo.Orders.rightSum_append
#print axioms WidthTwo.Orders.rightSum_one
#print axioms WidthTwo.Orders.states_add
#print axioms WidthTwo.Orders.length_encode
#print axioms WidthTwo.Orders.take_encode
#print axioms WidthTwo.Orders.Corridor.length_word
#print axioms WidthTwo.Orders.Corridor.colors
#print axioms WidthTwo.Orders.Corridor.limits
#print axioms WidthTwo.Orders.Corridor.valid
#print axioms WidthTwo.Orders.Live.init
#print axioms WidthTwo.Orders.Live.sum
#print axioms WidthTwo.Orders.endpoints
#print axioms WidthTwo.Orders.bot_cons
#print axioms WidthTwo.Orders.rightSum_cons
#print axioms WidthTwo.Orders.prefix_steps
#print axioms WidthTwo.Orders.same_words
#print axioms WidthTwo.Orders.recovered_word
#print axioms WidthTwo.Orders.Frame.uniqueness
#print axioms WidthTwo.Orders.length_record
#print axioms WidthTwo.Orders.take_record
#print axioms WidthTwo.Orders.Corridor.traceLength
#print axioms WidthTwo.Orders.Corridor.trace_counts
#print axioms WidthTwo.Orders.trace_steps
#print axioms WidthTwo.Orders.trace_equal
#print axioms WidthTwo.Orders.trace_criteria
#print axioms WidthTwo.Orders.trace_surj
#print axioms WidthTwo.Orders.trace_inj
#print axioms WidthTwo.Orders.trace_mem
#print axioms WidthTwo.Paths.val_leftMask_nat
#print axioms WidthTwo.Paths.val_leftMask
#print axioms WidthTwo.Paths.earlier_count
#print axioms WidthTwo.Paths.earlier_through
#print axioms WidthTwo.Paths.dot_one
#print axioms WidthTwo.Paths.traces_cut
#print axioms WidthTwo.Orders.Frame.filtered_count
#print axioms WidthTwo.Orders.Frame.card_extensions
#print axioms WidthTwo.Orders.Frame.card_cut
#print axioms WidthTwo.Orders.Frame.chance_yx
#print axioms WidthTwo.Orders.Frame.chance_same_x
#print axioms WidthTwo.Orders.Frame.chance_same_y
#print axioms WidthTwo.Orders.Frame.chance_cut
#print axioms WidthTwo.Orders.Frame.chance_in_range
#print axioms WidthTwo.Orders.Frame.zero_balance
#print axioms WidthTwo.Orders.Frame.spectrum_eq
#print axioms WidthTwo.Orders.Frame.actual_balance
#print axioms WidthTwo.Orders.initial_naturals
#print axioms WidthTwo.Orders.Frame.break_of_bottleneck
#print axioms WidthTwo.Orders.Frame.bottleneck_of_break
#print axioms WidthTwo.Orders.Frame.indecomp_iff
#print axioms WidthTwo.Orders.Frame.indecomp_noncomplete
#print axioms WidthTwo.Orders.enumerate_color
#print axioms WidthTwo.Orders.has_labeling
#print axioms WidthTwo.Orders.Labeling.lab_rel
#print axioms WidthTwo.Orders.Labeling.card
#print axioms WidthTwo.Orders.Labeling.split_iff
#print axioms WidthTwo.Orders.Labeling.side_left
#print axioms WidthTwo.Orders.Labeling.side_right
#print axioms WidthTwo.Orders.Labeling.coloring
#print axioms WidthTwo.Orders.Labeling.exact_iff
#print axioms WidthTwo.Orders.Labeling.length
#print axioms WidthTwo.Orders.Labeling.valid
#print axioms WidthTwo.Orders.Labeling.atomic
#print axioms WidthTwo.Orders.Labeling.induce_inj
#print axioms WidthTwo.Orders.Labeling.induce_extension
#print axioms WidthTwo.Orders.Labeling.induce_surj
#print axioms WidthTwo.Orders.mem_extensions
#print axioms WidthTwo.Orders.orientation_counts
#print axioms WidthTwo.Orders.chance_pair
#print axioms WidthTwo.Orders.chance_diag
#print axioms WidthTwo.Orders.Labeling.filtered_equal
#print axioms WidthTwo.Orders.Labeling.extensions_equal
#print axioms WidthTwo.Orders.Labeling.count_equal
#print axioms WidthTwo.Orders.Labeling.chance_equal
#print axioms WidthTwo.Orders.Labeling.balance_eq
#print axioms WidthTwo.Orders.Labeling.actual_total
#print axioms WidthTwo.Orders.Labeling.width_of_atom
#print axioms WidthTwo.Orders.Points.frame_labels
#print axioms WidthTwo.Orders.Points.strip_labels
#print axioms WidthTwo.Orders.realized
#print axioms WidthTwo.Orders.realized_delta
#print axioms WidthTwo.Orders.realized_card
#print axioms WidthTwo.Orders.realized_atom
#print axioms WidthTwo.Orders.extension_positive
#print axioms WidthTwo.Orders.before_sum
#print axioms WidthTwo.Orders.minority_prob
#print axioms WidthTwo.Orders.actual_maximum
#print axioms WidthTwo.Orders.greatest_count
#print axioms WidthTwo.Orders.example_sound
#print axioms WidthTwo.Orders.exact41
#print axioms WidthTwo.Orders.exact44
#print axioms WidthTwo.Orders.exact47
#print axioms WidthTwo.Orders.exact50
#print axioms WidthTwo.Orders.exact53
#print axioms WidthTwo.Orders.exact56
#print axioms WidthTwo.Orders.exact74
#print axioms WidthTwo.Orders.index_size
#print axioms WidthTwo.Orders.index_eq
#print axioms WidthTwo.Orders.reflect_encode
#print axioms WidthTwo.Orders.Labeling.left_iff
#print axioms WidthTwo.Orders.Labeling.right_iff
#print axioms WidthTwo.Orders.Labeling.same
#print axioms WidthTwo.Orders.Labeling.side_swap
#print axioms WidthTwo.Orders.Labeling.strip_swap
#print axioms WidthTwo.Orders.Labeling.only_two
#print axioms WidthTwo.Orders.Labeling.frame_relabel
#print axioms WidthTwo.Orders.Labeling.strip_relabel
#print axioms WidthTwo.Orders.Labeling.sides
#print axioms WidthTwo.Orders.Labeling.iso_of_eq
#print axioms WidthTwo.Orders.Labeling.iso_iff
#print axioms WidthTwo.Orders.dual_bot
#print axioms WidthTwo.Orders.Labeling.xcuts
#print axioms WidthTwo.Orders.Labeling.ycuts
#print axioms WidthTwo.Orders.Labeling.of_cuts
#print axioms WidthTwo.Orders.Labeling.strip_rev
#print axioms WidthTwo.e3OK
#print axioms WidthTwo.e3Class
#print axioms WidthTwo.e4OK
#print axioms WidthTwo.e4Class
#print axioms WidthTwo.e5OK
#print axioms WidthTwo.e5Class
#print axioms WidthTwo.e6OK
#print axioms WidthTwo.e6Class
#print axioms WidthTwo.e7OK
#print axioms WidthTwo.e7Class
#print axioms WidthTwo.e8OK
#print axioms WidthTwo.e8Class
#print axioms WidthTwo.e9OK
#print axioms WidthTwo.e9Class
#print axioms WidthTwo.e10OK
#print axioms WidthTwo.e10Class
#print axioms WidthTwo.e11OK
#print axioms WidthTwo.e11Class
#print axioms WidthTwo.e12OK
#print axioms WidthTwo.e12Class
#print axioms WidthTwo.e13OK
#print axioms WidthTwo.e13Class
#print axioms WidthTwo.e14OK
#print axioms WidthTwo.e14Class
#print axioms WidthTwo.e15OK
#print axioms WidthTwo.e15Class
#print axioms WidthTwo.e16OK
#print axioms WidthTwo.e16Class
#print axioms WidthTwo.e17OK
#print axioms WidthTwo.e17Class
#print axioms WidthTwo.e18OK
#print axioms WidthTwo.e18Class
#print axioms WidthTwo.e19OK
#print axioms WidthTwo.e19Class
#print axioms WidthTwo.e20OK
#print axioms WidthTwo.e20Class
#print axioms WidthTwo.e21OK
#print axioms WidthTwo.e21Class
#print axioms WidthTwo.e22OK
#print axioms WidthTwo.e22Class
#print axioms WidthTwo.e23OK
#print axioms WidthTwo.e23Class
#print axioms WidthTwo.e24OK
#print axioms WidthTwo.e24Class
#print axioms WidthTwo.e25OK
#print axioms WidthTwo.e25Class
#print axioms WidthTwo.e26OK
#print axioms WidthTwo.e26Class
#print axioms WidthTwo.e27OK
#print axioms WidthTwo.e27Class
#print axioms WidthTwo.e28OK
#print axioms WidthTwo.e28Class
#print axioms WidthTwo.e29OK
#print axioms WidthTwo.e29Class
#print axioms WidthTwo.e30OK
#print axioms WidthTwo.e30Class
#print axioms WidthTwo.e31OK
#print axioms WidthTwo.e31Class
#print axioms WidthTwo.e32OK
#print axioms WidthTwo.e32Class
#print axioms WidthTwo.e33OK
#print axioms WidthTwo.e33Class
#print axioms WidthTwo.e34OK
#print axioms WidthTwo.e34Class
#print axioms WidthTwo.e35OK
#print axioms WidthTwo.e35Class
#print axioms WidthTwo.e36OK
#print axioms WidthTwo.e36Class
#print axioms WidthTwo.e37OK
#print axioms WidthTwo.e37Class
#print axioms WidthTwo.e38OK
#print axioms WidthTwo.e38Class
#print axioms WidthTwo.e39OK
#print axioms WidthTwo.e39Class
#print axioms WidthTwo.e40OK
#print axioms WidthTwo.e40Class
#print axioms WidthTwo.e41OK
#print axioms WidthTwo.e41Class
#print axioms WidthTwo.e42OK
#print axioms WidthTwo.e42Class
#print axioms WidthTwo.e43OK
#print axioms WidthTwo.e43Class
#print axioms WidthTwo.e44OK
#print axioms WidthTwo.e44Class
#print axioms WidthTwo.e45OK
#print axioms WidthTwo.e45Class
#print axioms WidthTwo.e46OK
#print axioms WidthTwo.e46Class
#print axioms WidthTwo.e47OK
#print axioms WidthTwo.e47Class
#print axioms WidthTwo.e48OK
#print axioms WidthTwo.e48Class
#print axioms WidthTwo.e49OK
#print axioms WidthTwo.e49Class
#print axioms WidthTwo.e50OK
#print axioms WidthTwo.e50Class
#print axioms WidthTwo.e51OK
#print axioms WidthTwo.e51Class
#print axioms WidthTwo.e52OK
#print axioms WidthTwo.e52Class
#print axioms WidthTwo.e53OK
#print axioms WidthTwo.e53Class
#print axioms WidthTwo.e54OK
#print axioms WidthTwo.e54Class
#print axioms WidthTwo.e55OK
#print axioms WidthTwo.e55Class
#print axioms WidthTwo.e56OK
#print axioms WidthTwo.e56Class
#print axioms WidthTwo.small_minima
#print axioms WidthTwo.Mix.basis
#print axioms WidthTwo.Mix.along
#print axioms WidthTwo.aligned_formula
#print axioms WidthTwo.C_matrix
#print axioms WidthTwo.B_matrix
#print axioms WidthTwo.C_back_matrix
#print axioms WidthTwo.B_back_matrix
#print axioms WidthTwo.advance_C
#print axioms WidthTwo.advance_B
#print axioms WidthTwo.back_C
#print axioms WidthTwo.back_B
#print axioms WidthTwo.cap0Len
#print axioms WidthTwo.cap0OK
#print axioms WidthTwo.cap1Len
#print axioms WidthTwo.cap1OK
#print axioms WidthTwo.ceiling0Len
#print axioms WidthTwo.ceiling0OK
#print axioms WidthTwo.repeat0Len
#print axioms WidthTwo.repeat0OK
#print axioms WidthTwo.length_C
#print axioms WidthTwo.length_B
#print axioms WidthTwo.length_trail
#print axioms WidthTwo.stem_succ
#print axioms WidthTwo.length_stem
#print axioms WidthTwo.stem_ne
#print axioms WidthTwo.search_prefix
#print axioms WidthTwo.required_prefix
#print axioms WidthTwo.force_cap0
#print axioms WidthTwo.force_cap1
#print axioms WidthTwo.force_B
#print axioms WidthTwo.force_ceiling
#print axioms WidthTwo.cap_ceiling
#print axioms WidthTwo.f_strict
#print axioms WidthTwo.g_strict
#print axioms WidthTwo.h_strict
#print axioms WidthTwo.sqrt433_window
#print axioms WidthTwo.xStar_window
#print axioms WidthTwo.D_window
#print axioms WidthTwo.xStar_pos
#print axioms WidthTwo.beta_nonneg
#print axioms WidthTwo.beta_strict
#print axioms WidthTwo.xStar_eq
#print axioms WidthTwo.f_fix
#print axioms WidthTwo.h_fixed
#print axioms WidthTwo.D_irrational
#print axioms WidthTwo.q_next
#print axioms WidthTwo.q_tail
#print axioms WidthTwo.q_late
#print axioms WidthTwo.q_all
#print axioms WidthTwo.f_nonneg
#print axioms WidthTwo.iter_nonneg
#print axioms WidthTwo.iter_strict
#print axioms WidthTwo.iter_fixed
#print axioms WidthTwo.iter_beta
#print axioms WidthTwo.step_beta
#print axioms WidthTwo.h_iter_beta
#print axioms WidthTwo.h_iter_above
#print axioms WidthTwo.f_contraction
#print axioms WidthTwo.iter_rate
#print axioms WidthTwo.iter_tendsto
#print axioms WidthTwo.h_beta_lim
#print axioms WidthTwo.ratio_ge_iff
#print axioms WidthTwo.ratio_gt_iff
#print axioms WidthTwo.ratio_bounded
#print axioms WidthTwo.q_advance
#print axioms WidthTwo.z_back
#print axioms WidthTwo.stem_counts
#print axioms WidthTwo.counts_window
#print axioms WidthTwo.counts_late
#print axioms WidthTwo.stem_suffix
#print axioms WidthTwo.trail_back
#print axioms WidthTwo.stem_endpoint
#print axioms WidthTwo.stem_lower
#print axioms WidthTwo.stem_monotone
#print axioms WidthTwo.entrance
#print axioms WidthTwo.budget_step
#print axioms WidthTwo.budget_small
#print axioms WidthTwo.Low.from_budget
#print axioms WidthTwo.forced_stem
#print axioms WidthTwo.central_seed
#print axioms WidthTwo.centered
#print axioms WidthTwo.center_pass
#print axioms WidthTwo.dual_full
#print axioms WidthTwo.full_halves
#print axioms WidthTwo.tooSmall_mixed
#print axioms WidthTwo.endCounts
#print axioms WidthTwo.no_failEnd
#print axioms WidthTwo.keepCenter_sound
#print axioms WidthTwo.centered_only
#print axioms WidthTwo.Shape.nonempty
#print axioms WidthTwo.Shape.link
#print axioms WidthTwo.Shape.rev
#print axioms WidthTwo.Shape.mirror
#print axioms WidthTwo.Shape.dualWord
#print axioms WidthTwo.shape_of_check
#print axioms WidthTwo.P_shape
#print axioms WidthTwo.C_shape
#print axioms WidthTwo.B_shape
#print axioms WidthTwo.stem_shape
#print axioms WidthTwo.full_indecomp
#print axioms WidthTwo.Can.comm
#print axioms WidthTwo.Can.interp
#print axioms WidthTwo.quadrant_sound
#print axioms WidthTwo.rectangle_sound
#print axioms WidthTwo.Clean.join
#print axioms WidthTwo.rectC
#print axioms WidthTwo.rectB
#print axioms WidthTwo.ZBand.backB
#print axioms WidthTwo.ZBand.mixed
#print axioms WidthTwo.stem_mixed
#print axioms WidthTwo.trail_clean
#print axioms WidthTwo.safe_implies
#print axioms WidthTwo.deterministic
#print axioms WidthTwo.minor_dual
#print axioms WidthTwo.stem_upper
#print axioms WidthTwo.stem_lowbound
#print axioms WidthTwo.AtEnd.lower
#print axioms WidthTwo.AtEnd.upper
#print axioms WidthTwo.full_balance
#print axioms WidthTwo.linear_window
#print axioms WidthTwo.Block.endTest_ok
#print axioms WidthTwo.Block.ratio
#print axioms WidthTwo.Block.ordered
#print axioms WidthTwo.end_from_block
#print axioms WidthTwo.Template.properties
#print axioms WidthTwo.Template.sandwich
#print axioms WidthTwo.Template.classified
#print axioms WidthTwo.goodT1
#print axioms WidthTwo.okT1
#print axioms WidthTwo.classifiedT1
#print axioms WidthTwo.goodT2
#print axioms WidthTwo.okT2
#print axioms WidthTwo.classifiedT2
#print axioms WidthTwo.goodT3
#print axioms WidthTwo.okT3
#print axioms WidthTwo.classifiedT3
#print axioms WidthTwo.goodT4
#print axioms WidthTwo.okT4
#print axioms WidthTwo.classifiedT4
#print axioms WidthTwo.goodT5
#print axioms WidthTwo.okT5
#print axioms WidthTwo.classifiedT5
#print axioms WidthTwo.goodT6
#print axioms WidthTwo.okT6
#print axioms WidthTwo.classifiedT6
#print axioms WidthTwo.goodT7
#print axioms WidthTwo.okT7
#print axioms WidthTwo.classifiedT7
#print axioms WidthTwo.goodT8
#print axioms WidthTwo.okT8
#print axioms WidthTwo.classifiedT8
#print axioms WidthTwo.goodT9
#print axioms WidthTwo.okT9
#print axioms WidthTwo.classifiedT9
#print axioms WidthTwo.goodT10
#print axioms WidthTwo.okT10
#print axioms WidthTwo.classifiedT10
#print axioms WidthTwo.goodT11
#print axioms WidthTwo.okT11
#print axioms WidthTwo.classifiedT11
#print axioms WidthTwo.goodT12
#print axioms WidthTwo.okT12
#print axioms WidthTwo.classifiedT12
#print axioms WidthTwo.goodT13
#print axioms WidthTwo.okT13
#print axioms WidthTwo.classifiedT13
#print axioms WidthTwo.goodT14
#print axioms WidthTwo.okT14
#print axioms WidthTwo.classifiedT14
#print axioms WidthTwo.goodT15
#print axioms WidthTwo.okT15
#print axioms WidthTwo.classifiedT15
#print axioms WidthTwo.goodT16
#print axioms WidthTwo.okT16
#print axioms WidthTwo.classifiedT16
#print axioms WidthTwo.template_good
#print axioms WidthTwo.large_minima
#print axioms WidthTwo.large_split
#print axioms WidthTwo.all_minima
#print axioms WidthTwo.mu_formula
#print axioms WidthTwo.mu_lower
#print axioms WidthTwo.smallGapChecked
#print axioms WidthTwo.mu_small_gap
#print axioms WidthTwo.mu_strict
#print axioms WidthTwo.strict_atomic
#print axioms WidthTwo.atomic_sharp
#print axioms WidthTwo.Orders.indecomposableScores_eq
#print axioms WidthTwo.Orders.minimum_all_orders
#print axioms WidthTwo.Orders.representative_spec
#print axioms WidthTwo.Orders.classified_at
#print axioms WidthTwo.Orders.classified_isomorphism
#print axioms WidthTwo.Orders.representative_iso
#print axioms WidthTwo.Orders.atomRange_eq
#print axioms WidthTwo.Orders.atom_infimum
#print axioms WidthTwo.recordSmallChecked
#print axioms WidthTwo.record_small
#print axioms WidthTwo.affine_strict
#print axioms WidthTwo.Block.top_pos
#print axioms WidthTwo.Block.low_window
#print axioms WidthTwo.Block.high_window
#print axioms WidthTwo.belowScore.sound
#print axioms WidthTwo.dominates_sound
#print axioms WidthTwo.blockRecordChecked
#print axioms WidthTwo.recordAt_both
#print axioms WidthTwo.compareEarly_sound
#print axioms WidthTwo.score_lb
#print axioms WidthTwo.score_nn
#print axioms WidthTwo.before_41
#print axioms WidthTwo.block_bounds
#print axioms WidthTwo.block_precedes
#print axioms WidthTwo.winners_formula
#print axioms WidthTwo.record_block
#print axioms WidthTwo.record_all
#print axioms WidthTwo.smallTypeChecked
#print axioms WidthTwo.largeTypeChecked
#print axioms WidthTwo.full_not_reflect
#print axioms WidthTwo.full_inj
#print axioms WidthTwo.full_dual
#print axioms WidthTwo.type_family
#print axioms WidthTwo.type_check
#print axioms WidthTwo.Orders.iso_dual
#print axioms WidthTwo.Orders.one_type
#print axioms WidthTwo.Orders.two_types
#print axioms WidthTwo.peakOK_sound
#print axioms WidthTwo.peaks2
#print axioms WidthTwo.peaks3
#print axioms WidthTwo.peaks4
#print axioms WidthTwo.peaks5
#print axioms WidthTwo.peaks6
#print axioms WidthTwo.peaks7
#print axioms WidthTwo.peaks8
#print axioms WidthTwo.peaks9
#print axioms WidthTwo.peaks10
#print axioms WidthTwo.peaks11
#print axioms WidthTwo.peaks12
#print axioms WidthTwo.peaks13
#print axioms WidthTwo.peaks14
#print axioms WidthTwo.peaks15
#print axioms WidthTwo.peaks16
#print axioms WidthTwo.peaks17
#print axioms WidthTwo.peaks18
#print axioms WidthTwo.peaks19
#print axioms WidthTwo.peaks20
#print axioms WidthTwo.peaks21
#print axioms WidthTwo.peaks22
#print axioms WidthTwo.peaks23
#print axioms WidthTwo.peaks24
#print axioms WidthTwo.peaks25
#print axioms WidthTwo.peaks26
#print axioms WidthTwo.peaks27
#print axioms WidthTwo.peaks28
#print axioms WidthTwo.peaks29
#print axioms WidthTwo.peaks30
#print axioms WidthTwo.peaks31
#print axioms WidthTwo.peaks32
#print axioms WidthTwo.peaks33
#print axioms WidthTwo.peaks34
#print axioms WidthTwo.peaks35
#print axioms WidthTwo.peaks36
#print axioms WidthTwo.peaks37
#print axioms WidthTwo.peaks38
#print axioms WidthTwo.peaks39
#print axioms WidthTwo.peaks40
#print axioms WidthTwo.peaks41
#print axioms WidthTwo.peaks42
#print axioms WidthTwo.peaks43
#print axioms WidthTwo.peaks44
#print axioms WidthTwo.peaks45
#print axioms WidthTwo.peaks46
#print axioms WidthTwo.peaks47
#print axioms WidthTwo.peaks48
#print axioms WidthTwo.peaks49
#print axioms WidthTwo.peaks50
#print axioms WidthTwo.peaks51
#print axioms WidthTwo.peaks52
#print axioms WidthTwo.peaks53
#print axioms WidthTwo.peaks54
#print axioms WidthTwo.peaks55
#print axioms WidthTwo.peaks56
#print axioms WidthTwo.small_peaks_all
#print axioms WidthTwo.small_peaks
#print axioms WidthTwo.AtEnd.inside
#print axioms WidthTwo.total_dual
#print axioms WidthTwo.InnerBound.dual_of
#print axioms WidthTwo.inner_bound
#print axioms WidthTwo.Template.at_ends
#print axioms WidthTwo.Template.inside
#print axioms WidthTwo.large_peaks_only_endpoints
#print axioms WidthTwo.first_P
#print axioms WidthTwo.front_reflect
#print axioms WidthTwo.last_M
#print axioms WidthTwo.back_M
#print axioms WidthTwo.front_reverse
#print axioms WidthTwo.back_reverse
#print axioms WidthTwo.AtEnd.front
#print axioms WidthTwo.Block.ordered_strict
#print axioms WidthTwo.Block.transpose_of_equal
#print axioms WidthTwo.matrix_type_checked
#print axioms WidthTwo.PeakProfile.dual_word
#print axioms WidthTwo.template_profile
#print axioms WidthTwo.large_profile
#print axioms WidthTwo.Orders.Labeling.first_pair
#print axioms WidthTwo.Orders.Labeling.last_pair
#print axioms WidthTwo.Valid.finish
#print axioms WidthTwo.Valid.restart
#print axioms WidthTwo.Valid.leftPart
#print axioms WidthTwo.Valid.rightPart
#print axioms WidthTwo.Valid.append
#print axioms WidthTwo.total_append
#print axioms WidthTwo.Mix.scaleOne
#print axioms WidthTwo.scale_mass
#print axioms WidthTwo.cut_append_left
#print axioms WidthTwo.cut_append_right
#print axioms WidthTwo.minority_mul
#print axioms WidthTwo.minority_append_left
#print axioms WidthTwo.minority_append_right
#print axioms WidthTwo.balance_append
#print axioms WidthTwo.Atom.indecomp
#print axioms WidthTwo.Indecomp.atom
#print axioms WidthTwo.Atom.internal
#print axioms WidthTwo.Valid.atom_or_split
#print axioms WidthTwo.Valid.components
#print axioms WidthTwo.valid_nil
#print axioms WidthTwo.valid_flatten
#print axioms WidthTwo.balance_nonneg
#print axioms WidthTwo.balance_nil
#print axioms WidthTwo.Components.bound
#print axioms WidthTwo.Components.le
#print axioms WidthTwo.Components.unique
#print axioms WidthTwo.Orders.Frame.before_cut
#print axioms WidthTwo.Orders.Frame.cut_before
#print axioms WidthTwo.Orders.ordinalRank_bound
#print axioms WidthTwo.Orders.Labeling.index_inj
#print axioms WidthTwo.Orders.Labeling.index_image
#print axioms WidthTwo.Orders.Labeling.initial_card
#print axioms WidthTwo.Orders.Labeling.ordinalRank_iff
#print axioms WidthTwo.take_follow
#print axioms WidthTwo.states_after
#print axioms WidthTwo.gap_cons
#print axioms WidthTwo.Components.gaps
#print axioms WidthTwo.Orders.Labeling.consecutive_iff
#print axioms WidthTwo.Orders.Labeling.nonpagoda_iff
#print axioms WidthTwo.Orders.Labeling.width_of_gap
#print axioms WidthTwo.Orders.Labeling.width_of_nonpagoda
#print axioms WidthTwo.Orders.SumOrder.congr
#print axioms WidthTwo.Orders.sum_order_of
#print axioms WidthTwo.Orders.Labeling.counts
#print axioms WidthTwo.Orders.Labeling.offset_xy
#print axioms WidthTwo.Orders.Labeling.offset_yx
#print axioms WidthTwo.Orders.Labeling.segment_rel
#print axioms WidthTwo.Orders.Labeling.seam_strict
#print axioms WidthTwo.Orders.Labeling.sum_order
#print axioms WidthTwo.Orders.append_isomorphic
#print axioms WidthTwo.third_below
#print axioms WidthTwo.nu_strict
#print axioms WidthTwo.nu_positive
#print axioms WidthTwo.Atom.three
#print axioms WidthTwo.Atom.value_three
#print axioms WidthTwo.Atom.value_one
#print axioms WidthTwo.Atom.small_value
#print axioms WidthTwo.atom_L
#print axioms WidthTwo.length_at_most
#print axioms WidthTwo.Components.length_le
#print axioms WidthTwo.Record.le
#print axioms WidthTwo.Record.attains
#print axioms WidthTwo.Components.lower
#print axioms WidthTwo.Components.eq_iff
#print axioms WidthTwo.padded_example
#print axioms WidthTwo.Orders.nonpagoda_minimum
#print axioms WidthTwo.Orders.nonpagoda_minimizers
#print axioms WidthTwo.Orders.strict_nonpagoda
#print axioms WidthTwo.Orders.sharp_nonpagoda
#print axioms WidthTwo.sizes_nil
#print axioms WidthTwo.sizes_cons
#print axioms WidthTwo.sizes_append
#print axioms WidthTwo.sizes_sum
#print axioms WidthTwo.sizes_of_gaps
#print axioms WidthTwo.sizes_iso
#print axioms WidthTwo.Atom.one
#print axioms WidthTwo.Padded.good
#print axioms WidthTwo.champions_same
#print axioms WidthTwo.atom_sizes_iso
#print axioms WidthTwo.good_sizes_iso
#print axioms WidthTwo.padded_sizes_iff
#print axioms WidthTwo.placement_count
#print axioms WidthTwo.Placement.pieces_length
#print axioms WidthTwo.Placement.pieces_tiny
#print axioms WidthTwo.Placement.pieces_sum
#print axioms WidthTwo.Placement.pieces_inj
#print axioms WidthTwo.Placement.pieces_surj
#print axioms WidthTwo.Placement.pattern
#print axioms WidthTwo.Placement.unique_split
#print axioms WidthTwo.Placement.code_inj
#print axioms WidthTwo.Placement.code_exists
#print axioms WidthTwo.Placement.code_surj
#print axioms WidthTwo.tiny_sizes
#print axioms WidthTwo.padded_pattern
#print axioms WidthTwo.atom_E
#print axioms WidthTwo.realize_tiny
#print axioms WidthTwo.pattern_realized
#print axioms WidthTwo.Orders.placement_optimal
#print axioms WidthTwo.Orders.Optimal.display
#print axioms WidthTwo.Orders.displays_iff_iso
#print axioms WidthTwo.Orders.count_nonpagoda_types
#print axioms WidthTwo.Orders.OneStrictPair.transport
#print axioms WidthTwo.Orders.EFrame_spec
#print axioms WidthTwo.Orders.EFrame_pair
#print axioms WidthTwo.Orders.three_exception
#print axioms WidthTwo.Orders.trivial_iso
#print axioms WidthTwo.Orders.third_point
#print axioms WidthTwo.Orders.strict_pair_iso
#print axioms WidthTwo.Orders.tiny_represented
#print axioms WidthTwo.Orders.DirectPagoda.represented
#print axioms WidthTwo.Orders.direct_of_components
#print axioms WidthTwo.Orders.direct_iff
#print axioms WidthTwo.Orders.directScores_eq
#print axioms WidthTwo.Orders.direct_minimum
#print axioms WidthTwo.Orders.direct_sharp
#print axioms WidthTwo.listed_interior
#print axioms WidthTwo.mu_positive
#print axioms WidthTwo.Orders.chance_le_zero
#print axioms WidthTwo.Orders.chance_symm
#print axioms WidthTwo.Orders.Labeling.normalize_minimum
#print axioms WidthTwo.Orders.Labeling.same_side_zero
#print axioms WidthTwo.Orders.Labeling.interior_of_pos
#print axioms WidthTwo.Orders.Labeling.chance_interior
#print axioms WidthTwo.Orders.Labeling.finite_pair_maximum
#print axioms WidthTwo.Orders.Labeling.large_pair_maximum
#print axioms WidthTwo.firstSizeChecked
#print axioms WidthTwo.decimal_small
#print axioms WidthTwo.firstSizeWord
#print axioms WidthTwo.valid_components_empty
#print axioms WidthTwo.Components.full
#print axioms WidthTwo.Orders.above_third
#print axioms WidthTwo.Orders.first_size
#print axioms WidthTwo.Orders.first_witness
#print axioms WidthTwo.Orders.first_unique
#print axioms WidthTwo.all_large_below
#print axioms WidthTwo.cycle_limit
#print axioms WidthTwo.mu_limit
#print axioms WidthTwo.nu_limit
#print axioms WidthTwo.decimalCheck_ok
#print axioms WidthTwo.decimal_spec
#print axioms WidthTwo.DecimalOrder.low
#print axioms WidthTwo.decimal_covered
#print axioms WidthTwo.Orders.decimal_necessary
#print axioms WidthTwo.Orders.decimal_orders
#print axioms WidthTwo.Orders.decimal_small_minimal
#print axioms WidthTwo.Orders.decimal_unique
#print axioms WidthTwo.Orders.reflected_mem
#print axioms WidthTwo.Orders.reflected_spec
#print axioms WidthTwo.Orders.reflected_limit
#print axioms WidthTwo.states_of_singletons
#print axioms WidthTwo.Orders.Labeling.nonsingleton
#print axioms WidthTwo.Orders.width_two_gap
#print axioms WidthTwo.Rate.y_eq
#print axioms WidthTwo.Rate.y_window
#print axioms WidthTwo.Rate.separation
#print axioms WidthTwo.Rate.decay_window
#print axioms WidthTwo.Rate.K_window
#print axioms WidthTwo.Rate.H_window
#print axioms WidthTwo.Rate.cross_range
#print axioms WidthTwo.Rate.cross_fix
#print axioms WidthTwo.Rate.cross_iter
#print axioms WidthTwo.Rate.h_difference
#print axioms WidthTwo.Rate.exact_formula
#print axioms WidthTwo.Rate.q_conjugate
#print axioms WidthTwo.Rate.seed_range
#print axioms WidthTwo.Rate.q_limit
#print axioms WidthTwo.Rate.qStar_pos
#print axioms WidthTwo.Rate.q_nonneg
#print axioms WidthTwo.Rate.q_rate
#print axioms WidthTwo.Rate.cross_lipschitz
#print axioms WidthTwo.Rate.score_lipschitz
#print axioms WidthTwo.Rate.score_positive
#print axioms WidthTwo.Rate.score_tendsto
#print axioms WidthTwo.Rate.score_range
#print axioms WidthTwo.Rate.f_beta_bound
#print axioms WidthTwo.Rate.score_limit_range
#print axioms WidthTwo.Rate.leading_pos
#print axioms WidthTwo.Rate.cross_error
#print axioms WidthTwo.Rate.quadratic_error
#print axioms WidthTwo.Rate.exact_minimum
#print axioms WidthTwo.Rate.mu_error
#print axioms WidthTwo.Rate.mu_asymptotic
#print axioms WidthTwo.Rate.nu_at
#print axioms WidthTwo.Rate.late_bounds
#print axioms WidthTwo.Rate.nu_asymptotic
#print axioms WidthTwo.Ladder.startLen
#print axioms WidthTwo.Ladder.firstLen
#print axioms WidthTwo.Ladder.laterLen
#print axioms WidthTwo.Ladder.startCert
#print axioms WidthTwo.Ladder.firstCert
#print axioms WidthTwo.Ladder.laterCert
#print axioms WidthTwo.Ladder.closingCert
#print axioms WidthTwo.Ladder.named_front
#print axioms WidthTwo.Ladder.middle
#print axioms WidthTwo.Ladder.seed_matches
#print axioms WidthTwo.Ladder.first_block
#print axioms WidthTwo.Ladder.no_early
#print axioms WidthTwo.Ladder.next_block
#print axioms WidthTwo.Ladder.Reach.span
#print axioms WidthTwo.Ladder.Reach.chain
#print axioms WidthTwo.Ladder.Reach.two
#print axioms WidthTwo.Ladder.Reach.rail
#print axioms WidthTwo.Ladder.Reach.five
#print axioms WidthTwo.Ladder.num_inj
#print axioms WidthTwo.Ladder.num_bound
#print axioms WidthTwo.Ladder.num_surj
#print axioms WidthTwo.Ladder.Rails.not_break
#print axioms WidthTwo.Ladder.Rails.atomic
#print axioms WidthTwo.Ladder.Rails.no_reversed_front
#print axioms WidthTwo.Ladder.Rails.required_R
#print axioms WidthTwo.Ladder.Rails.begin
#print axioms WidthTwo.Ladder.cap_zero
#print axioms WidthTwo.Ladder.cap_step
#print axioms WidthTwo.Ladder.cap_length
#print axioms WidthTwo.Ladder.hL_strict
#print axioms WidthTwo.Ladder.hL_fixed
#print axioms WidthTwo.Ladder.infimum_bounds
#print axioms WidthTwo.Ladder.smallCheck
#print axioms WidthTwo.Ladder.small_gap
#print axioms WidthTwo.Ladder.advance
#print axioms WidthTwo.Ladder.back_matrix
#print axioms WidthTwo.Ladder.back_S
#print axioms WidthTwo.Ladder.back
#print axioms WidthTwo.Ladder.endpoint
#print axioms WidthTwo.Ladder.seed_bound
#print axioms WidthTwo.Ladder.all_blocks
#print axioms WidthTwo.Ladder.strict_lower
#print axioms WidthTwo.Ladder.crossing
#print axioms WidthTwo.Ladder.two_rel
#print axioms WidthTwo.Ladder.path_rel
#print axioms WidthTwo.Ladder.rails_by_corners
#print axioms WidthTwo.Ladder.scan_append
#print axioms WidthTwo.Ladder.scan_specs
#print axioms WidthTwo.Ladder.scan_ok_prefix
#print axioms WidthTwo.Ladder.scan_corner
#print axioms WidthTwo.Ladder.chop
#print axioms WidthTwo.Ladder.corner_both
#print axioms WidthTwo.Ladder.ladder_by_scan
#print axioms WidthTwo.Ladder.sample_length
#print axioms WidthTwo.Ladder.sample_dual
#print axioms WidthTwo.Ladder.cap_shape
#print axioms WidthTwo.Ladder.sample_ind
#print axioms WidthTwo.Ladder.start_scan
#print axioms WidthTwo.Ladder.end_scan
#print axioms WidthTwo.Ladder.sample_scan
#print axioms WidthTwo.Ladder.sample_ladder
#print axioms WidthTwo.Ladder.cap_mixed
#print axioms WidthTwo.Ladder.rectS
#print axioms WidthTwo.Ladder.rectMid
#print axioms WidthTwo.Ladder.lead_clean
#print axioms WidthTwo.Ladder.bound_gt
#print axioms WidthTwo.Ladder.bound_safe
#print axioms WidthTwo.Ladder.cap_upper
#print axioms WidthTwo.Ladder.center_step
#print axioms WidthTwo.Ladder.sample_front
#print axioms WidthTwo.Ladder.sample_upper
#print axioms WidthTwo.Ladder.cap_limit
#print axioms WidthTwo.Ladder.sharp_ladder
#print axioms WidthTwo.Ladder.ladder_not_minimal
