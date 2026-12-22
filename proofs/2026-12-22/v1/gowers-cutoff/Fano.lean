import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases

/-! The Fano-plane family answering two 2016 questions of Gowers on union-closed families. -/
namespace GowersFano
open Finset

/-- Members containing `x` of size at least `r+1`. -/
def L {α : Type} [DecidableEq α] (F : Finset (Finset α)) (x : α) (r : ℕ) : ℕ :=
  (F.filter fun A => x ∈ A ∧ r + 1 ≤ A.card).card
/-- Members omitting `x` of size at least `r`. -/
def R {α : Type} [DecidableEq α] (F : Finset (Finset α)) (x : α) (r : ℕ) : ℕ :=
  (F.filter fun A => x ∉ A ∧ r ≤ A.card).card
def UnionClosed {α : Type} [DecidableEq α] (F : Finset (Finset α)) : Prop :=
  ∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F

variable {l : ℕ}
/-- Seven blocks of `l` points. -/
abbrev Pt (l : ℕ) := Fin 7 × Fin l
/-- Labels for the complements: empty/full, singletons, and a block with at most one point
from each of two further blocks. -/
abbrev Lab (l : ℕ) := Bool ⊕ (Pt l ⊕ (Fin 7 × Option (Fin l) × Option (Fin l)))

def mem (q : Pt l) : Lab l → Bool
  | .inl b => b
  | .inr (.inl p) => decide (q = p)
  | .inr (.inr (i, a, b)) =>
      decide (q.1 = i) || (decide (q.1 = i + 1) && decide (a = some q.2))
        || (decide (q.1 = i + 3) && decide (b = some q.2))

def row (k : Lab l) : Finset (Pt l) := univ.filter fun q => mem q k = true
@[simp] lemma mem_row {q : Pt l} {k : Lab l} : q ∈ row k ↔ mem q k = true := by simp [row]

def one (a : Option (Fin l)) : ℕ := if a = none then 0 else 1
def size : Lab l → ℕ
  | .inl b => if b then 7 * l else 0
  | .inr (.inl _) => 1
  | .inr (.inr (_, a, b)) => l + one a + one b

lemma line_iff {q : Pt l} {i : Fin 7} {a b : Option (Fin l)} :
    mem q (.inr (.inr (i, a, b))) = true ↔
      q.1 = i ∨ (q.1 = i + 1 ∧ a = some q.2) ∨ (q.1 = i + 3 ∧ b = some q.2) := by
  simp [mem, or_assoc]

lemma sum_one (a : Option (Fin l)) : (univ.filter fun p : Fin l => a = some p).card = one a := by
  cases a <;> simp [one, filter_eq]

lemma one_le (a : Option (Fin l)) : one a ≤ 1 := by unfold one; split_ifs <;> omega
lemma ne1 (i : Fin 7) : i ≠ i + 1 := by revert i; decide
lemma ne3 (i : Fin 7) : i ≠ i + 3 := by revert i; decide
lemma ne13 (i : Fin 7) : i + 1 ≠ i + 3 := by revert i; decide

lemma row_card (k : Lab l) : (row k).card = size k := by
  rcases k with b | p | ⟨i, a, b⟩
  · cases b <;> simp [row, mem, size]
  · simp [row, mem, size, filter_eq']
  · have h : ∀ m : Fin 7, (∑ p : Fin l, if mem (m, p) (.inr (.inr (i, a, b))) = true then 1 else 0)
        = (if m = i then l else 0) + (if m = i + 1 then one a else 0)
          + (if m = i + 3 then one b else 0) := by
      intro m
      have e : (i ≠ i + 1 ∧ i ≠ i + 3) ∧ i + 1 ≠ i + 3 := ⟨⟨ne1 i, ne3 i⟩, ne13 i⟩
      by_cases h0 : m = i
      · subst h0; simp [line_iff, e.1.1, e.1.2]
      · by_cases h1 : m = i + 1
        · subst h1; simp [line_iff, e.2, e.1.1.symm, sum_one]
        · by_cases h3 : m = i + 3
          · subst h3; simp [line_iff, e.2.symm, e.1.2.symm, sum_one]
          · simp [line_iff, h0, h1, h3]
    rw [row, card_filter, Fintype.sum_prod_type]
    simp only [h, sum_add_distrib, sum_ite_eq', mem_univ, ite_true, size]

/-! ### Closure -/
lemma fano : ∀ i j m n : Fin 7, i ≠ j →
    (m = i ∨ m = i + 1 ∨ m = i + 3) → (m = j ∨ m = j + 1 ∨ m = j + 3) →
    (n = i ∨ n = i + 1 ∨ n = i + 3) → (n = j ∨ n = j + 1 ∨ n = j + 3) → m = n := by decide

lemma opt_eq {m i : Fin 7} {u v : Fin l} {a b : Option (Fin l)} (hm : m ≠ i)
    (h : m = i ∨ (m = i + 1 ∧ a = some u) ∨ (m = i + 3 ∧ b = some u))
    (k : m = i ∨ (m = i + 1 ∧ a = some v) ∨ (m = i + 3 ∧ b = some v)) : u = v := by
  have e : i + 1 ≠ i + 3 := ne13 i
  rcases h with h | ⟨h, h'⟩ | ⟨h, h'⟩
  · exact absurd h hm
  · rcases k with k | ⟨_, k'⟩ | ⟨k, _⟩
    · exact absurd k hm
    · exact Option.some.inj (h'.symm.trans k')
    · exact absurd (h.symm.trans k) e
  · rcases k with k | ⟨k, _⟩ | ⟨_, k'⟩
    · exact absurd k hm
    · exact absurd (k.symm.trans h) e
    · exact Option.some.inj (h'.symm.trans k')

lemma lines_meet {i j : Fin 7} (hij : i ≠ j) {a b c d : Option (Fin l)} {p q : Pt l}
    (hp : mem p (.inr (.inr (i, a, b))) = true) (hp' : mem p (.inr (.inr (j, c, d))) = true)
    (hq : mem q (.inr (.inr (i, a, b))) = true) (hq' : mem q (.inr (.inr (j, c, d))) = true) :
    p = q := by
  rw [line_iff] at hp hp' hq hq'
  obtain ⟨m, u⟩ := p
  obtain ⟨n, v⟩ := q
  have e : m = n := fano i j m n hij (by tauto) (by tauto) (by tauto) (by tauto)
  subst e
  by_cases h : m = i
  · exact Prod.ext rfl (opt_eq (fun k => hij (h.symm.trans k)) hp' hq')
  · exact Prod.ext rfl (opt_eq h hp hq)

lemma small_label (S : Finset (Pt l)) (h : ∀ p ∈ S, ∀ q ∈ S, p = q) : ∃ k, S = row k := by
  rcases S.eq_empty_or_nonempty with e | ⟨p, hp⟩
  · exact ⟨.inl false, by rw [e]; ext q; simp [mem]⟩
  · refine ⟨.inr (.inl p), ?_⟩
    ext q
    simp only [mem_row, mem, decide_eq_true_eq]
    exact ⟨fun hq => h q hq p hp, fun e => e ▸ hp⟩

lemma meet (j k : Lab l) : ∃ t, row j ∩ row k = row t := by
  rcases j with b | p | ⟨i, a, b⟩
  · cases b
    · exact ⟨.inl false, by ext q; simp [mem]⟩
    · exact ⟨k, by ext q; simp [mem]⟩
  · refine small_label _ fun x hx y hy => ?_
    simp only [mem_inter, mem_row, mem, decide_eq_true_eq] at hx hy
    exact hx.1.trans hy.1.symm
  · rcases k with b' | p | ⟨j, c, d⟩
    · cases b'
      · exact ⟨.inl false, by ext q; simp [mem]⟩
      · exact ⟨.inr (.inr (i, a, b)), by ext q; simp [mem]⟩
    · refine small_label _ fun x hx y hy => ?_
      simp only [mem_inter, mem_row] at hx hy
      have hx' := hx.2
      have hy' := hy.2
      simp only [mem, decide_eq_true_eq] at hx' hy'
      exact hx'.trans hy'.symm
    · by_cases hij : i = j
      · subst hij
        refine ⟨.inr (.inr (i, if a = c then a else none, if b = d then b else none)), ?_⟩
        ext q
        simp only [mem_inter, mem_row, line_iff]
        have e : i + 1 ≠ i + 3 := ne13 i
        constructor
        · rintro ⟨h | ⟨h, h'⟩ | ⟨h, h'⟩, k | ⟨k, k'⟩ | ⟨k, k'⟩⟩
          · exact Or.inl h
          · exact Or.inl h
          · exact Or.inl h
          · exact Or.inl k
          · exact Or.inr (Or.inl ⟨h, by rw [ite_eq_left (h'.trans k'.symm)]; exact h'⟩)
          · exact absurd (h.symm.trans k) e
          · exact Or.inl k
          · exact absurd (k.symm.trans h) e
          · exact Or.inr (Or.inr ⟨h, by rw [ite_eq_left (h'.trans k'.symm)]; exact h'⟩)
        · rintro (h | ⟨h, h'⟩ | ⟨h, h'⟩)
          · exact ⟨Or.inl h, Or.inl h⟩
          · by_cases t : a = c
            · rw [ite_eq_left t] at h'
              exact ⟨Or.inr (Or.inl ⟨h, h'⟩), Or.inr (Or.inl ⟨h, t ▸ h'⟩)⟩
            · rw [ite_eq_right t] at h'; cases h'
          · by_cases t : b = d
            · rw [ite_eq_left t] at h'
              exact ⟨Or.inr (Or.inr ⟨h, h'⟩), Or.inr (Or.inr ⟨h, t ▸ h'⟩)⟩
            · rw [ite_eq_right t] at h'; cases h'
      · refine small_label _ fun x hx y hy => ?_
        simp only [mem_inter, mem_row] at hx hy
        exact lines_meet hij hx.1 hx.2 hy.1 hy.2

/-! ### Different labels give different sets -/
lemma size_line (i : Fin 7) (a b : Option (Fin l)) :
    size (.inr (.inr (i, a, b)) : Lab l) = l + one a + one b := rfl
lemma size_pt (p : Pt l) : size (.inr (.inl p) : Lab l) = 1 := rfl
lemma size_bool (b : Bool) : size (.inl b : Lab l) = 0 ∨ size (.inl b : Lab l) = 7 * l := by
  cases b <;> simp [size]

lemma opt_ext {a c : Option (Fin l)} (h : ∀ u, a = some u ↔ c = some u) : a = c := by
  cases a with
  | none => cases c with
    | none => rfl
    | some v => exact ((h v).2 rfl)
  | some v => exact ((h v).1 rfl).symm

lemma row_inj (hl : 2 ≤ l) : Function.Injective (row : Lab l → Finset (Pt l)) := by
  intro j k h
  have c : size j = size k := by rw [← row_card, ← row_card, h]
  have m : ∀ q, mem q j = true ↔ mem q k = true := fun q => by rw [← mem_row, ← mem_row, h]
  rcases j with b | p | ⟨i, a, b⟩ <;> rcases k with b' | p' | ⟨j, c', d⟩
  · cases b <;> cases b' <;> first | rfl | (exfalso; simp [size] at c; omega)
  · exfalso
    rw [size_pt] at c
    rcases size_bool (l := l) b with s | s <;> omega
  · exfalso
    rw [size_line] at c
    have := one_le c'; have := one_le d
    rcases size_bool (l := l) b with s | s <;> omega
  · exfalso
    rw [size_pt] at c
    rcases size_bool (l := l) b' with s | s <;> omega
  · have := (m p).1 (by simp [mem])
    simp only [mem, decide_eq_true_eq] at this
    rw [this]
  · exfalso; rw [size_pt, size_line] at c; omega
  · exfalso
    rw [size_line] at c
    have := one_le a; have := one_le b
    rcases size_bool (l := l) b' with s | s <;> omega
  · exfalso; rw [size_pt, size_line] at c; omega
  · by_cases hij : i = j
    · subst hij
      have e : (i + 1 ≠ i ∧ i + 3 ≠ i) ∧ i + 1 ≠ i + 3 :=
        ⟨⟨(ne1 i).symm, (ne3 i).symm⟩, ne13 i⟩
      have ha : a = c' := opt_ext fun u => by
        have := m (i + 1, u)
        simpa [line_iff, e.1.1, e.2] using this
      have hb : b = d := opt_ext fun u => by
        have := m (i + 3, u)
        simpa [line_iff, e.1.2, e.2.symm] using this
      rw [ha, hb]
    · exfalso
      have x := lines_meet hij (a := a) (b := b) (c := c') (d := d) (p := (i, ⟨0, by omega⟩)) (q := (i, ⟨1, by omega⟩))
        (by simp [line_iff]) ((m _).1 (by simp [line_iff]))
        (by simp [line_iff]) ((m _).1 (by simp [line_iff]))
      simp at x

/-! ### The family and its counts -/
def family (l : ℕ) : Finset (Finset (Pt l)) := univ.image fun k : Lab l => (row k)ᶜ

lemma family_closed : UnionClosed (family l) := by
  intro A hA B hB
  simp only [family, mem_image, mem_univ, true_and] at *
  obtain ⟨j, rfl⟩ := hA
  obtain ⟨k, rfl⟩ := hB
  obtain ⟨t, ht⟩ := meet j k
  exact ⟨t, by rw [← ht, compl_inter]⟩

lemma compl_inj (hl : 2 ≤ l) : Function.Injective fun k : Lab l => (row k)ᶜ :=
  fun _ _ h => row_inj hl (compl_injective h)

lemma count (hl : 2 ≤ l) (P : Finset (Pt l) → Prop) [DecidablePred P] :
    ((family l).filter P).card = (univ.filter fun k : Lab l => P (row k)ᶜ).card := by
  rw [family, filter_image, card_image_of_injective _ (compl_inj hl)]

lemma compl_size (k : Lab l) : ((row k)ᶜ).card = 7 * l - size k := by
  rw [card_compl, row_card]; simp

lemma label_card : Fintype.card (Lab l) = 7 * l ^ 2 + 21 * l + 9 := by
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_option, Fintype.card_fin,
    Fintype.card_bool]
  ring

/-- Labels of size at most `l+1`. -/
lemma low_total (hl : 2 ≤ l) :
    (univ.filter fun k : Lab l => size k ≤ l + 1).card = 21 * l + 8 := by
  have t : ¬ 7 * l ≤ l + 1 := by omega
  have s : 1 ≤ l + 1 := by omega
  rw [card_filter]
  simp only [Fintype.sum_sum_type, Fintype.sum_prod_type, Fintype.sum_option, Fintype.sum_bool,
    size, one]
  simp [t]
  ring

lemma low_through (hl : 2 ≤ l) (x : Pt l) :
    (univ.filter fun k : Lab l => mem x k = true ∧ size k ≤ l + 1).card = 2 * l + 4 := by
  have t : ¬ 7 * l ≤ l + 1 := by omega
  obtain ⟨m, u⟩ := x
  rw [card_filter]
  simp only [Fintype.sum_sum_type, Fintype.sum_prod_type, Fintype.sum_option, Fintype.sum_bool,
    size, one, line_iff]
  fin_cases m <;> simp [Fin.sum_univ_seven, mem, t, Prod.ext_iff, ite_and, sum_add_distrib, filter_eq', apply_ite Finset.card] <;> ring

lemma top_through (hl : 2 ≤ l) (x : Pt l) :
    (univ.filter fun k : Lab l => mem x k = true ∧ size k ≤ l + 2).card = (l + 2) ^ 2 := by
  have t : ¬ 7 * l ≤ l + 2 := by omega
  obtain ⟨m, u⟩ := x
  rw [card_filter]
  simp only [Fintype.sum_sum_type, Fintype.sum_prod_type, Fintype.sum_option, Fintype.sum_bool,
    size, one, line_iff]
  fin_cases m <;> simp [Fin.sum_univ_seven, mem, t, Prod.ext_iff, ite_and, sum_add_distrib, filter_eq', apply_ite Finset.card] <;> ring

/-- Theorem 1 of the paper, for every block size `l ≥ 2`. -/
theorem main (hl : 2 ≤ l) :
    UnionClosed (family l) ∧ (family l).card = 7 * l ^ 2 + 21 * l + 9 ∧
      ∀ x : Pt l, L (family l) x (6 * l - 2) = 19 * l + 4 ∧
        R (family l) x (6 * l - 2) = (l + 2) ^ 2 := by
  refine ⟨family_closed, ?_, fun x => ⟨?_, ?_⟩⟩
  · rw [family, card_image_of_injective _ (compl_inj hl), card_univ, label_card]
  · have e : (univ.filter fun k : Lab l => x ∈ (row k)ᶜ ∧ 6 * l - 2 + 1 ≤ ((row k)ᶜ).card)
        = univ.filter fun k : Lab l => ¬ mem x k = true ∧ size k ≤ l + 1 := by
      ext k
      simp only [mem_filter, mem_univ, true_and, mem_compl, mem_row, compl_size]
      exact and_congr_right fun _ => by omega
    rw [L, count hl, e]
    have a := low_through hl x
    have b := low_total hl
    have s := card_filter_add_card_filter_not
      (s := univ.filter fun k : Lab l => size k ≤ l + 1) (fun k => mem x k = true)
    simp only [filter_filter] at s
    simp only [and_comm] at s a ⊢
    omega
  · have e : (univ.filter fun k : Lab l => x ∉ (row k)ᶜ ∧ 6 * l - 2 ≤ ((row k)ᶜ).card)
        = univ.filter fun k : Lab l => mem x k = true ∧ size k ≤ l + 2 := by
      ext k
      simp only [mem_filter, mem_univ, true_and, mem_compl, mem_row, compl_size, not_not]
      exact and_congr_right fun _ => by omega
    rw [R, count hl, e, top_through hl x]

/-- The example on 112 points with 2137 sets: 308 against 324 at every point. -/
theorem example_112 : Fintype.card (Pt 16) = 112 ∧ UnionClosed (family 16) ∧
    (family 16).card = 2137 ∧
    ∀ x, L (family 16) x 94 = 308 ∧ R (family 16) x 94 = 324 := by
  have h := main (l := 16) (by norm_num)
  exact ⟨by simp, h.1, by simpa using h.2.1, fun x => by simpa using h.2.2 x⟩

/-- Gowers's second question (a point may depend on `r`) has a negative answer. -/
theorem second_question_false :
    ¬ ∀ (α : Type) [Fintype α] [DecidableEq α] (F : Finset (Finset α)),
      UnionClosed F → (∃ A ∈ F, A.Nonempty) → ∀ r, ∃ x, R F x r ≤ L F x r := by
  intro h
  obtain ⟨_, c, k, v⟩ := example_112
  obtain ⟨x, hx⟩ := h (Pt 16) (family 16) c (by
    refine ⟨(row (.inl false))ᶜ, mem_image_of_mem _ (mem_univ _), ⟨(0, 0), ?_⟩⟩
    simp [mem]) 94
  have := v x
  omega

/-- Gowers's first question (one point for all `r`) has a negative answer. -/
theorem first_question_false :
    ¬ ∀ (α : Type) [Fintype α] [DecidableEq α] (F : Finset (Finset α)),
      UnionClosed F → (∃ A ∈ F, A.Nonempty) → ∃ x, ∀ r, R F x r ≤ L F x r := by
  intro h
  refine second_question_false fun α _ _ F c n r => ?_
  obtain ⟨x, hx⟩ := h α F c n
  exact ⟨x, hx r⟩

/-- No constant factor rescues the second question. -/
theorem no_constant_factor (N : ℕ) : ∃ (l r : ℕ), 0 < l ∧ UnionClosed (family l) ∧
    ∀ x : Pt l, N * L (family l) x r < R (family l) x r := by
  refine ⟨19 * N + 19, 6 * (19 * N + 19) - 2, by omega, family_closed, fun x => ?_⟩
  obtain ⟨a, b⟩ := (main (l := 19 * N + 19) (by omega)).2.2 x
  rw [a, b]
  nlinarith

#print axioms main
#print axioms example_112
#print axioms second_question_false
#print axioms first_question_false
#print axioms no_constant_factor
end GowersFano
