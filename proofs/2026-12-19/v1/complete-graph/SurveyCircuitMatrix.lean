import SurveyCircuit

/-! Sylvester doubling, counting agreements rather than taking dot products.
An agreement count of half a row gives the required pairwise overlaps by a
pointwise identity. This constructs the design for every binary order ≥ 8. -/
namespace SurveyCircuit

variable {n : Nat}

private theorem splitRange (n : Nat) :
    List.finRange (n+n) =
      (List.finRange n).map (Fin.castAdd n) ++
      (List.finRange n).map (Fin.natAdd n) := by
  apply List.ext_getElem (by simp)
  intro i hi hi'
  by_cases h : i < n
  · rw [List.getElem_append_left (by simpa using h)]
    apply Fin.ext
    simp
  · rw [List.getElem_append_right (by simpa using Nat.le_of_not_lt h)]
    apply Fin.ext
    simp
    omega

private def join (p q : Fin n → Bool) : Fin (n+n) → Bool :=
  Fin.addCases (motive := fun _ => Bool) p q

def agree (p q : Fin n → Bool) : Nat :=
  card (fun j => p j == q j)

private theorem agree_join (p q r s : Fin n → Bool) :
    agree (join p q) (join r s) = agree p r + agree q s := by
  unfold agree card
  rw [splitRange, List.countP_append]
  simp only [List.countP_map, Function.comp_def, join, Fin.addCases_left, Fin.addCases_right]

private theorem agree_flip (p q : Fin n → Bool) :
    agree (fun j => !p j) (fun j => !q j) = agree p q := by
  have h (j) : ((!p j) == (!q j)) = (p j == q j) := by
    cases p j <;> cases q j <;> rfl
  simp only [agree, h]

private theorem agree_symm (p q : Fin n → Bool) : agree p q = agree q p := by
  have h (j) : (p j == q j) = (q j == p j) := by cases p j <;> cases q j <;> rfl
  simp only [agree, h]

private theorem agree_split (p q : Fin n → Bool) :
    agree p q + agree p (fun j => !q j) = n := by
  have aux (l : List (Fin n)) :
      l.countP (fun j => p j == q j) + l.countP (fun j => p j == !q j) = l.length := by
    induction l with
    | nil => rfl
    | cons i l ih =>
      simp only [List.countP_cons, List.length_cons]
      cases p i <;> cases q i <;> simp <;> omega
  simpa [agree,card] using aux (List.finRange n)

private theorem overlap_agree (p q : Fin n → Bool) :
    2 * overlap p q + n = agree p q + card p + card q := by
  have aux (l : List (Fin n)) :
      2 * l.countP (fun j => p j && q j) + l.length =
        l.countP (fun j => p j == q j) + l.countP p + l.countP q := by
    induction l with
    | nil => rfl
    | cons i l ih =>
      simp only [List.countP_cons, List.length_cons]
      cases p i <;> cases q i <;> simp <;> omega
  simpa [overlap,agree,card] using aux (List.finRange n)

/-- Rows encode the plus positions. The first row is all plus. -/
structure Sylvester (n : Nat) where
  pos : 0 < n
  row : Fin n → Fin n → Bool
  top (j) : row ⟨0,pos⟩ j = true
  ortho (i k) : i ≠ k → 2 * agree (row i) (row k) = n

namespace Sylvester

def double (H : Sylvester n) : Sylvester (n+n) where
  pos := by have := H.pos; omega
  row := Fin.addCases (motive := fun _ => Fin (n+n) → Bool)
    (fun i => join (H.row i) (H.row i))
    (fun i => join (H.row i) (fun j => !H.row i j))
  top := by
    change ∀ j, Fin.addCases _ _ (Fin.castAdd n (⟨0,H.pos⟩ : Fin n)) j = true
    intro j
    rw [Fin.addCases_left]
    cases j using Fin.addCases <;> simp only [join, Fin.addCases_left, Fin.addCases_right, H.top]
  ortho := by
    intro i k ne
    cases i using Fin.addCases with
    | left i =>
      cases k using Fin.addCases with
      | left k =>
        have := H.ortho i k (fun e => ne (congrArg (Fin.castAdd n) e))
        simp only [Fin.addCases_left, agree_join]
        omega
      | right k =>
        rw [Fin.addCases_left, Fin.addCases_right, agree_join, agree_split]
        omega
    | right i =>
      cases k using Fin.addCases with
      | left k =>
        rw [Fin.addCases_right, Fin.addCases_left, agree_symm, agree_join, agree_split]
        omega
      | right k =>
        have := H.ortho i k (fun e => ne (congrArg (Fin.natAdd n) e))
        simp only [Fin.addCases_right, agree_join, agree_flip]
        omega

def matrix : (k : Nat) → Sylvester (2^k)
  | 0 => ⟨by decide, fun _ _ => true, fun _ => rfl, by
      intro i j ne
      exact False.elim (ne (Fin.ext (by omega)))⟩
  | k+1 => by
    rw [Nat.pow_succ, Nat.mul_two]
    exact (matrix k).double

theorem twice (H : Sylvester n) (i : Fin n) (hi : 0 < i.val) :
    2 * card (H.row i) = n := by
  have := H.ortho i ⟨0,H.pos⟩ (by
    intro e
    have h : i.val = 0 := congrArg Fin.val e
    omega)
  simpa [agree,H.top] using this

theorem quarter (H : Sylvester n) (i k : Fin n)
    (hi : 0 < i.val) (hk : 0 < k.val) (ne : i ≠ k) :
    overlap (H.row i) (H.row k) = n/4 := by
  have := overlap_agree (H.row i) (H.row k)
  have := H.twice i hi
  have := H.twice k hk
  have := H.ortho i k ne
  omega

/-- Use row 1 as the distinguished set and rows 2 through n−1 as the
ordinary sets. Row 0 enforces the required half size. -/
def design (H : Sylvester n) (large : 8 ≤ n) (four : n % 4 = 0) : Design n where
  large := large
  four := four
  A i := H.row ⟨i.val+2, by omega⟩
  star := H.row ⟨1, by omega⟩
  half := by
    intro i
    have := H.twice ⟨i.val+2, by omega⟩ (by simp)
    omega
  starHalf := by
    have := H.twice ⟨1, by omega⟩ (by simp)
    omega
  pair := by
    intro i k ne
    apply H.quarter
    · simp
    · simp
    · intro e
      have h : i.val+2 = k.val+2 := congrArg Fin.val e
      omega
  cross := by
    intro i
    apply H.quarter
    · simp
    · simp
    · intro e
      have h : i.val+2 = 1 := congrArg Fin.val e
      omega

end Sylvester

def binaryDesign (k : Nat) : Design (2^(k+3)) :=
  let eq : 2^(k+3) = 2^k * 8 := Nat.pow_add 2 k 3
  let pos : 0 < 2^k := Nat.pow_pos (by decide)
  (Sylvester.matrix (k+3)).design (by omega) (by omega)

end SurveyCircuit

#print axioms SurveyCircuit.Sylvester.double
#print axioms SurveyCircuit.Sylvester.matrix
#print axioms SurveyCircuit.Sylvester.twice
#print axioms SurveyCircuit.Sylvester.quarter
#print axioms SurveyCircuit.binaryDesign
