import SurveyBits

/-! The three-bit cube. Indices 0 through 7 use the least significant
    bit for the first coordinate. Signed histograms allow subtraction. -/
namespace SurveyAffine.Bipartite.Three

abbrev X := Fin 8
abbrev V := X → Int

def vertices : List X := [0,1,2,3,4,5,6,7]
def total (u : V) := u 0 + u 1 + u 2 + u 3 + u 4 + u 5 + u 6 + u 7
def even (u : V) := u 0 + u 3 + u 5 + u 6
def odd (u : V) := u 1 + u 2 + u 4 + u 7
def ab (u : V) := u 3 + u 7
def ac (u : V) := u 5 + u 7
def bc (u : V) := u 6 + u 7

structure Moment where
  n : Int
  a : Int
  b : Int
  c : Int
  deriving DecidableEq

def obs (u : V) : Moment :=
  ⟨total u, u 1 + u 3 + u 5 + u 7, u 2 + u 3 + u 6 + u 7, u 4 + u 5 + u 6 + u 7⟩

def Nonneg (u : V) := ∀ x, 0 ≤ u x
def Fits (u y : V) := ∀ x, 0 ≤ y x ∧ y x ≤ u x
def Profile (u : V) (b : Moment) := ∃ y, Fits u y ∧ obs y = b
def Feasible {J : Type} (u : V) (r : J → Moment) := Nonneg u ∧ ∀ j, Profile u (r j)
def Mixed (u : V) := 0 < even u ∧ 0 < odd u

def dist (y z : V) := total (fun i => ((y i - z i).natAbs : Int))

/-- The lifting layer only needs small steps in a single right column at
    fixed left counts. Every intermediate has the prescribed moment. -/
inductive ColumnPath (u : V) : V → V → Prop where
  | move {y z} : Fits u y → Fits u z → obs y = obs z → dist y z ≤ 6 → ColumnPath u y z
  | join {y z w} : ColumnPath u y z → ColumnPath u z w → ColumnPath u y w

def LocalConnectivity : Prop :=
  ∀ (u y z : V), Fits u y → Fits u z → obs y = obs z → ColumnPath u y z

/-- A projected step admits full lifts agreeing on c. The right counts in
    the common sites have moments s, with remaining moments t. -/
structure Lift {J : Type} (u v : V) (r : J → Moment) : Prop where
  parts : ∃ c a b : V, ∃ s t : J → Moment,
    Feasible c s ∧ Feasible a t ∧ Feasible b t ∧
    (∀ i, u i = c i + a i) ∧ (∀ i, v i = c i + b i) ∧
    (∀ j, r j = ⟨(s j).n + (t j).n, (s j).a + (t j).a,
      (s j).b + (t j).b, (s j).c + (t j).c⟩) ∧
    obs a = obs b ∧ total a ≤ 6

inductive Walk {J : Type} (r : J → Moment) : V → V → Prop where
  | stay {u} : Walk r u u
  | step {u v} : Lift u v r → Walk r u v
  | join {u v w} : Walk r u v → Walk r v w → Walk r u w

def ProjectedConnectivity : Prop :=
  ∀ {J : Type} (r : J → Moment) (u v : V),
    Feasible u r → Feasible v r → obs u = obs v → Walk r u v

end SurveyAffine.Bipartite.Three
