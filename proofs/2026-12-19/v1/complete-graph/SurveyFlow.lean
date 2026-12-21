import SurveyAffine

/-! Signed changes on a finite collection of allowed row and column pairs. -/
namespace SurveyAffine

structure Network (R B K : Type) where
  rows : List R
  cols : List B
  keys : List K
  rowNd : rows.Nodup
  colNd : cols.Nodup
  keyNd : keys.Nodup
  rowAll (r : R) : r ∈ rows
  colAll (b : B) : b ∈ cols
  keyAll (k : K) : k ∈ keys
  admit : R → B → Prop
  bit : K → B → Bool

namespace Network
variable {R B K : Type} (D : Network R B K)

def size : Nat := D.rows.length + D.cols.length + 1 + D.keys.length

structure Flow (g : R → B → Int) : Prop where
  supported (r : R) (b : B) : ¬ D.admit r b → g r b = 0
  row (r : R) : Vanish D.cols D.bit (g r)
  col (b : B) : sumOn D.rows (fun r => g r b) = 0

/-- One unit fixes every entry of the flow. -/
structure Witness (gap : Nat) where
  val : R → B → Int
  flow : D.Flow val
  r₀ : R
  b₀ : B
  r₁ : R
  b₁ : B
  unit : val r₀ b₀ = 1
  terminal : (val r₁ b₁).natAbs = gap
  unique (g : R → B → Int) : D.Flow g → ∀ r b, g r b = g r₀ b₀ * val r b

end Network
end SurveyAffine
