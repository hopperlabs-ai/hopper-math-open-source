import SurveyThreeLattice

/-! Choose a short signed step toward any integral displacement. -/
namespace SurveyAffine.Bipartite.Three.WalkGeometry

def Closer (d s : Dir) : Prop :=
  Between 0 s.a d.a ∧ Between 0 s.b d.b ∧ Between 0 s.c d.c ∧ Between 0 s.e d.e

structure Pick (d s : Dir) : Prop where
  valid : Allowed s
  live : s.a ≠ 0 ∨ s.b ≠ 0 ∨ s.c ≠ 0 ∨ s.e ≠ 0
  bt : Closer d s
  drops : ∀ i, shift s i < 0 → expr d i < 0

/-- A coordinate dominates, a pair of positive magnitudes dominates, or
    all four magnitudes agree. In the first case evenness will give at
    least two units to spend on the dominating coordinate. -/
private theorem alternatives (a b c e : Nat) (hn : 0 < a + b + c + e) :
    b + c + e < a ∨
    a + c + e < b ∨
    a + b + e < c ∨
    a + b + c < e ∨
    (0 < a ∧ 0 < b ∧ c + e < a + b) ∨
    (0 < a ∧ 0 < c ∧ b + e < a + c) ∨
    (0 < a ∧ 0 < e ∧ b + c < a + e) ∨
    (0 < b ∧ 0 < c ∧ a + e < b + c) ∨
    (0 < b ∧ 0 < e ∧ a + c < b + e) ∨
    (0 < c ∧ 0 < e ∧ a + b < c + e) ∨
    (0 < a ∧ a=b ∧ b=c ∧ c=e) := by
  by_cases ha : b + c + e < a
  · exact .inl ha
  right
  by_cases hb : a + c + e < b
  · exact .inl hb
  right
  by_cases hc : a + b + e < c
  · exact .inl hc
  right
  by_cases he : a + b + c < e
  · exact .inl he
  right
  by_cases hab : c + e < a + b
  · exact .inl ⟨by omega, by omega, hab⟩
  right
  by_cases hac : b + e < a + c
  · exact .inl ⟨by omega, by omega, hac⟩
  right
  by_cases hae : b + c < a + e
  · exact .inl ⟨by omega, by omega, hae⟩
  right
  by_cases hbc : a + e < b + c
  · exact .inl ⟨by omega, by omega, hbc⟩
  right
  by_cases hbe : a + c < b + e
  · exact .inl ⟨by omega, by omega, hbe⟩
  right
  by_cases hce : a + b < c + e
  · exact .inl ⟨by omega, by omega, hce⟩
  right
  exact ⟨by omega, by omega, by omega, by omega⟩

local macro "takeDir " s:term : tactic =>
  `(tactic| (
    refine ⟨$s, ?_⟩
    constructor
    · decide
    · decide
    · simp [Closer, Between] <;> omega
    · apply eight <;> simp [shift] <;> omega))

private theorem chooseA (d : Dir) (hp : (d.a + d.b + d.c + d.e) % 2 = 0)
    (h : d.b.natAbs + d.c.natAbs + d.e.natAbs < d.a.natAbs) : ∃ s, Pick d s := by
  by_cases ha : d.a > 0
  · takeDir ⟨2,0,0,0⟩
  · takeDir ⟨-2,0,0,0⟩

private theorem chooseB (d : Dir) (hp : (d.a + d.b + d.c + d.e) % 2 = 0)
    (h : d.a.natAbs + d.c.natAbs + d.e.natAbs < d.b.natAbs) : ∃ s, Pick d s := by
  by_cases hb : d.b > 0
  · takeDir ⟨0,2,0,0⟩
  · takeDir ⟨0,-2,0,0⟩

private theorem chooseC (d : Dir) (hp : (d.a + d.b + d.c + d.e) % 2 = 0)
    (h : d.a.natAbs + d.b.natAbs + d.e.natAbs < d.c.natAbs) : ∃ s, Pick d s := by
  by_cases hc : d.c > 0
  · takeDir ⟨0,0,2,0⟩
  · takeDir ⟨0,0,-2,0⟩

private theorem chooseE (d : Dir) (hp : (d.a + d.b + d.c + d.e) % 2 = 0)
    (h : d.a.natAbs + d.b.natAbs + d.c.natAbs < d.e.natAbs) : ∃ s, Pick d s := by
  by_cases he : d.e > 0
  · takeDir ⟨0,0,0,2⟩
  · takeDir ⟨0,0,0,-2⟩

private theorem chooseAB (d : Dir)
    (h : (0 < d.a.natAbs ∧ 0 < d.b.natAbs ∧ d.c.natAbs + d.e.natAbs < d.a.natAbs + d.b.natAbs)) : ∃ s, Pick d s := by
  by_cases ha : d.a > 0
  · by_cases hb : d.b > 0
    · takeDir ⟨1,1,0,0⟩
    · takeDir ⟨1,-1,0,0⟩
  · by_cases hb : d.b > 0
    · takeDir ⟨-1,1,0,0⟩
    · takeDir ⟨-1,-1,0,0⟩

private theorem chooseAC (d : Dir)
    (h : (0 < d.a.natAbs ∧ 0 < d.c.natAbs ∧ d.b.natAbs + d.e.natAbs < d.a.natAbs + d.c.natAbs)) : ∃ s, Pick d s := by
  by_cases ha : d.a > 0
  · by_cases hc : d.c > 0
    · takeDir ⟨1,0,1,0⟩
    · takeDir ⟨1,0,-1,0⟩
  · by_cases hc : d.c > 0
    · takeDir ⟨-1,0,1,0⟩
    · takeDir ⟨-1,0,-1,0⟩

private theorem chooseAE (d : Dir)
    (h : (0 < d.a.natAbs ∧ 0 < d.e.natAbs ∧ d.b.natAbs + d.c.natAbs < d.a.natAbs + d.e.natAbs)) : ∃ s, Pick d s := by
  by_cases ha : d.a > 0
  · by_cases he : d.e > 0
    · takeDir ⟨1,0,0,1⟩
    · takeDir ⟨1,0,0,-1⟩
  · by_cases he : d.e > 0
    · takeDir ⟨-1,0,0,1⟩
    · takeDir ⟨-1,0,0,-1⟩

private theorem chooseBC (d : Dir)
    (h : (0 < d.b.natAbs ∧ 0 < d.c.natAbs ∧ d.a.natAbs + d.e.natAbs < d.b.natAbs + d.c.natAbs)) : ∃ s, Pick d s := by
  by_cases hb : d.b > 0
  · by_cases hc : d.c > 0
    · takeDir ⟨0,1,1,0⟩
    · takeDir ⟨0,1,-1,0⟩
  · by_cases hc : d.c > 0
    · takeDir ⟨0,-1,1,0⟩
    · takeDir ⟨0,-1,-1,0⟩

private theorem chooseBE (d : Dir)
    (h : (0 < d.b.natAbs ∧ 0 < d.e.natAbs ∧ d.a.natAbs + d.c.natAbs < d.b.natAbs + d.e.natAbs)) : ∃ s, Pick d s := by
  by_cases hb : d.b > 0
  · by_cases he : d.e > 0
    · takeDir ⟨0,1,0,1⟩
    · takeDir ⟨0,1,0,-1⟩
  · by_cases he : d.e > 0
    · takeDir ⟨0,-1,0,1⟩
    · takeDir ⟨0,-1,0,-1⟩

private theorem chooseCE (d : Dir)
    (h : (0 < d.c.natAbs ∧ 0 < d.e.natAbs ∧ d.a.natAbs + d.b.natAbs < d.c.natAbs + d.e.natAbs)) : ∃ s, Pick d s := by
  by_cases hc : d.c > 0
  · by_cases he : d.e > 0
    · takeDir ⟨0,0,1,1⟩
    · takeDir ⟨0,0,1,-1⟩
  · by_cases he : d.e > 0
    · takeDir ⟨0,0,-1,1⟩
    · takeDir ⟨0,0,-1,-1⟩

/-- In an exact tie, use a pair containing the last coordinate when
    the product of the first three signs is positive, and the first
    two coordinates otherwise. The eight Walsh rows check the rule. -/
private theorem chooseABCE (d : Dir)
    (h : (0 < d.a.natAbs ∧ d.a.natAbs = d.b.natAbs ∧ d.b.natAbs = d.c.natAbs ∧ d.c.natAbs = d.e.natAbs)) : ∃ s, Pick d s := by
  by_cases ha : d.a > 0
  · by_cases hb : d.b > 0
    · by_cases hc : d.c > 0
      · by_cases he : d.e > 0
        · takeDir ⟨1,0,0,1⟩
        · takeDir ⟨1,0,0,-1⟩
      · takeDir ⟨1,1,0,0⟩
    · by_cases hc : d.c > 0
      · takeDir ⟨1,-1,0,0⟩
      · by_cases he : d.e > 0
        · takeDir ⟨1,0,0,1⟩
        · takeDir ⟨1,0,0,-1⟩
  · by_cases hb : d.b > 0
    · by_cases hc : d.c > 0
      · takeDir ⟨-1,1,0,0⟩
      · by_cases he : d.e > 0
        · takeDir ⟨-1,0,0,1⟩
        · takeDir ⟨-1,0,0,-1⟩
    · by_cases hc : d.c > 0
      · by_cases he : d.e > 0
        · takeDir ⟨-1,0,0,1⟩
        · takeDir ⟨-1,0,0,-1⟩
      · takeDir ⟨-1,-1,0,0⟩

theorem select (d : Dir) (hp : (d.a + d.b + d.c + d.e) % 2 = 0)
    (hn : 0 < d.a.natAbs + d.b.natAbs + d.c.natAbs + d.e.natAbs) : ∃ s, Pick d s := by
  rcases alternatives _ _ _ _ hn with h|h|h|h|h|h|h|h|h|h|h
  · exact chooseA d hp h
  · exact chooseB d hp h
  · exact chooseC d hp h
  · exact chooseE d hp h
  · exact chooseAB d h
  · exact chooseAC d h
  · exact chooseAE d h
  · exact chooseBC d h
  · exact chooseBE d h
  · exact chooseCE d h
  · exact chooseABCE d h

end SurveyAffine.Bipartite.Three.WalkGeometry
