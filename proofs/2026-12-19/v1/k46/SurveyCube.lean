import SurveyFace

/-!
A complete bipartite report on four left and six right variables.
The first three left bits index a vertex of the cube, least significant
bit first. The fourth is a free tag. Six strict affine tests determine
the right bits whenever the observed nonnegative score is zero.
-/
namespace SurveyAffine.Bipartite.Cube
open Sites

abbrev Row := Dual (Fin 4) (Fin 6)

def right (i : Fin 16) : Nat :=
  ([0b000000,0b010001,0b110010,0b111001,0b000011,0b001011,0b100111,0b011111] :
    List Nat).get ⟨i.val % 8, Nat.mod_lt _ (by decide)⟩

def word (i : Fin 16) : Row :=
  (fun k => i.val.testBit k.val,fun j => (right i).testBit (5-j.val))

def key (x : Row) : Fin 16 :=
  (if x.1 0 then 1 else 0) + (if x.1 1 then 2 else 0) +
  (if x.1 2 then 4 else 0) + (if x.1 3 then 8 else 0)

theorem left (x : Row) : (word (key x)).1 = x.1 := by
  funext i
  have all : ∀ i : Fin 4, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by decide
  cases a : x.1 0 <;> cases b : x.1 1 <;> cases c : x.1 2 <;> cases d : x.1 3 <;>
    rcases all i with rfl|rfl|rfl|rfl <;> simp only [key,a,b,c,d] <;> decide +kernel

def coef (j : Fin 6) : Int × Int × Int × Int :=
  ([(-1,-3,5,-2),(-2,3,4,-4),(-5,4,2,2),(-4,-1,3,3),(-1,-2,2,4),(-2,3,1,3)] :
    List (Int × Int × Int × Int)).get j

def score (j : Fin 6) (x : Site (Fin 4)) : Int :=
  let (a,b,c,d) := coef j
  a + b * hit (x 0) + c * hit (x 1) + d * hit (x 2)

def budget (x : Site (Fin 4)) : Int := 2 * hit (x 0) + 7 * hit (x 1) + 4 * hit (x 2)

def labels : List (Fin 6) := [0,1,2,3,4,5]

def slack (x : Row) :=
  budget x.1 - sumOn labels (fun j => score j x.1 * hit (x.2 j))

theorem recorded : Observed slack := by
  have single (i : Fin 4) : Observed (fun x : Row => hit (x.1 i)) :=
    Observed.edge i 0 (fun a _ => hit a)
  apply Observed.sub (Observed.add (Observed.add (Observed.scale 2 (single 0))
    (Observed.scale 7 (single 1))) (Observed.scale 4 (single 2)))
  apply Observed.total labels (fun j (x : Row) => score j x.1 * hit (x.2 j))
  intro j
  have q (i : Fin 4) (r : Int) :
      Observed (fun x : Row => r * hit (x.1 i) * hit (x.2 j)) :=
    Observed.edge i j (fun a b => r * hit a * hit b)
  have z (r : Int) : Observed (fun x : Row => r * hit (x.2 j)) :=
    Observed.edge 0 j (fun _ b => r * hit b)
  simp only [score]
  cases coef j with
  | mk a w =>
    obtain ⟨b,c,d⟩ := w
    simp only [Int.add_mul]
    exact Observed.add (Observed.add (Observed.add (z a) (q 0 b)) (q 1 c)) (q 2 d)

def loss (i : Fin 16) (j : Fin 6) (b : Bool) :=
  score j (word i).1 * hit ((word i).2 j) - score j (word i).1 * hit b

set_option maxHeartbeats 800000 in
theorem strict : ∀ (i : Fin 16) (j : Fin 6) (b : Bool),
    0 ≤ loss i j b ∧ (loss i j b = 0 → (word i).2 j = b) := by decide +kernel

theorem tight : ∀ i, slack (word i) = 0 := by decide +kernel

theorem losses (x : Row) : slack x = sumOn labels (fun j => loss (key x) j (x.2 j)) := by
  have h := Int.sub_eq_zero.mp (tight (key x))
  rw [left] at h
  simp only [loss,s_sub,left,h,slack]

theorem valid (x : Row) : 0 ≤ slack x := by
  rw [losses]
  exact s_nonneg _ (fun j _ => (strict _ j _).1)

theorem identify (x : Row) (h : slack x = 0) : word (key x) = x := by
  rw [losses] at h
  have a := s_vanish _ (fun j _ => (strict (key x) j (x.2 j)).1) h
  apply Prod.ext (left x)
  funext j
  exact (strict _ _ _).2 (a j ((show ∀ j, j ∈ labels from by decide) j))

def codes : List (Fin 16) := [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15]

def face : Face (Fin 4) (Fin 6) (Fin 16) where
  codes := codes
  distinct := by decide
  complete := by decide
  word := word
  key := key
  recover := by decide +kernel
  slack := slack
  recorded := recorded
  valid := valid
  tight := tight
  identify := identify

end SurveyAffine.Bipartite.Cube

#print axioms SurveyAffine.Bipartite.Cube.recorded
#print axioms SurveyAffine.Bipartite.Cube.strict
#print axioms SurveyAffine.Bipartite.Cube.tight
#print axioms SurveyAffine.Bipartite.Cube.identify
