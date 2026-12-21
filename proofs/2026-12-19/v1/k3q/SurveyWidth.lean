/-!
Four named surveys. A cell counts sites of one exact membership type.
sA is A only, ab is exactly A and B, xA is all except A, t is all four,
and o counts unused sites. There are no assumptions on the overlaps.
-/
namespace SurveyWidth

structure Table where
  o : Int
  t : Int
  sA : Int
  sB : Int
  sC : Int
  sD : Int
  ab : Int
  ac : Int
  ad : Int
  bc : Int
  bd : Int
  cd : Int
  xA : Int
  xB : Int
  xC : Int
  xD : Int

namespace Table

def Valid (h : Table) : Prop :=
  0 ≤ h.o ∧ 0 ≤ h.t ∧ 0 ≤ h.sA ∧ 0 ≤ h.sB ∧ 0 ≤ h.sC ∧ 0 ≤ h.sD ∧
  0 ≤ h.ab ∧ 0 ≤ h.ac ∧ 0 ≤ h.ad ∧ 0 ≤ h.bc ∧ 0 ≤ h.bd ∧ 0 ≤ h.cd ∧
  0 ≤ h.xA ∧ 0 ≤ h.xB ∧ 0 ≤ h.xC ∧ 0 ≤ h.xD

def union (h : Table) : Int :=
  h.t + h.sA + h.sB + h.sC + h.sD + h.ab + h.ac + h.ad +
  h.bc + h.bd + h.cd + h.xA + h.xB + h.xC + h.xD

/-- All four sizes and all six inclusive pair intersections, in alphabetical order. -/
def report (h : Table) : List Int :=
  [h.o + h.union, h.sA+h.ab+h.ac+h.ad+h.xB+h.xC+h.xD+h.t,
   h.sB+h.ab+h.bc+h.bd+h.xA+h.xC+h.xD+h.t, h.sC+h.ac+h.bc+h.cd+h.xA+h.xB+h.xD+h.t,
   h.sD+h.ad+h.bd+h.cd+h.xA+h.xB+h.xC+h.t,
   h.ab+h.xC+h.xD+h.t, h.ac+h.xB+h.xD+h.t, h.ad+h.xB+h.xC+h.t,
   h.bc+h.xA+h.xD+h.t, h.bd+h.xA+h.xC+h.t, h.cd+h.xA+h.xB+h.t]

def loss (t a b c d : Int) := 3*t-a-b-c-d

/-- Consume t all-four rows and add a,b,c,d to the respective triple counts.
The other changes are forced by invariance of the report. -/
def move (h : Table) (t a b c d : Int) : Table :=
  ⟨h.o+loss t a b c d, h.t-t,
   h.sA-2*t+b+c+d, h.sB-2*t+a+c+d, h.sC-2*t+a+b+d, h.sD-2*t+a+b+c,
   h.ab+t-c-d, h.ac+t-b-d, h.ad+t-b-c, h.bc+t-a-d, h.bd+t-a-c, h.cd+t-a-b,
   h.xA+a, h.xB+b, h.xC+c, h.xD+d⟩

theorem stable (h : Table) (t a b c d : Int) :
    (h.move t a b c d).report = h.report ∧
    (h.move t a b c d).union = h.union - loss t a b c d := by
  simp [move, report, union, loss]
  omega

set_option maxHeartbeats 3000000 in
theorem complete {h k : Table} (he : h.report = k.report) :
    ∃ t a b c d, h.move t a b c d = k := by
  refine ⟨h.t-k.t, k.xA-h.xA, k.xB-h.xB, k.xC-h.xC, k.xD-h.xD, ?_⟩
  cases h
  cases k
  simp [report, union, move, loss] at *
  omega

/-- The two types of six-row obstruction. -/
def Heavy (h : Table) : Prop :=
  1 ≤ h.t ∧ 1 ≤ h.sA ∧ 1 ≤ h.sB ∧ 1 ≤ h.sC ∧ 1 ≤ h.sD ∧
  6 ≤ h.t+h.sA+h.sB+h.sC+h.sD

def Pure (h : Table) : Prop :=
  h.ab+h.ac+h.ad+h.bc+h.bd+h.cd+h.xA+h.xB+h.xC+h.xD = 0

def Step (h : Table) (m : Int) : Prop :=
  ∃ t a b c d, loss t a b c d = m ∧ (h.move t a b c d).Valid

/- Sorted changes have only nine minimal patterns of rows to consume.
The two six-row obstructions are grouped into the fourth disjunct. -/
set_option maxHeartbeats 3000000 in
private theorem patterns (t a b c d : Int)
    (ab : a ≤ b) (bc : b ≤ c) (cd : c ≤ d) (pos : 0 < loss t a b c d) :
    (a < 0 ∧ 2*t-a-c-d ≥ 1) ∨
    (t ≥ 1 ∧ c+d-t ≥ 1 ∧ 2*t-a-b-d ≥ 1) ∨
    (b < 0 ∧ c+d-t ≥ 1 ∧ 2*t-a-b-d ≥ 1 ∧ 2*t-a-b-c ≥ 2) ∨
    (t ≥ 1 ∧ 2*t-b-c-d ≥ 1 ∧ (t ≥ 2 ∨ 2*t-a-b-c ≥ 2)) ∨
    (t ≥ 1 ∧ a+d-t ≥ 1 ∧ 2*t-a-b-c ≥ 2) ∨
    (t ≥ 2 ∧ a+d-t ≥ 1 ∧ 2*t-a-b-c ≥ 1) ∨
    (c < 0 ∧ a+d-t ≥ 1 ∧ 2*t-a-b-c ≥ 3) ∨
    (t ≥ 3 ∧ a+b-t ≥ 1) := by
  unfold loss at pos
  have cut : t ≤ 0 ∨ t = 1 ∨ t = 2 ∨ t ≥ 3 := by omega
  rcases cut with h|h|h|h
  · omega
  · subst t
    by_cases hc : c ≤ 0 <;> omega
  · subst t
    by_cases hc : c ≤ 1 <;> omega
  · omega

def Reduces (a b c d : Int) : Prop :=
  ∀ (h : Table) (t : Int), h.Valid → (h.move t a b c d).Valid →
    0 < loss t a b c d → h.Step 1 ∨ h.Heavy

set_option maxHeartbeats 2000000 in
private theorem sorted {a b c d : Int} (ab : a ≤ b) (bc : b ≤ c) (cd : c ≤ d) :
    Reduces a b c d := by
  intro h t hv hm hp
  have H := patterns t a b c d ab bc cd hp
  simp only [move, Valid, loss] at hv hm
  rcases H with h1|h2|h3|h4|h5|h6|h7|h8
  · exact .inl ⟨0,-1,0,0,0,rfl,by simp only [Valid, move, loss]; omega⟩
  · exact .inl ⟨1,0,0,1,1,rfl,by simp only [Valid, move, loss]; omega⟩
  · exact .inl ⟨0,-1,-1,0,1,rfl,by simp only [Valid, move, loss]; omega⟩
  · right
    unfold Heavy
    omega
  · exact .inl ⟨1,0,0,0,2,rfl,by simp only [Valid, move, loss]; omega⟩
  · exact .inl ⟨2,1,1,1,2,rfl,by simp only [Valid, move, loss]; omega⟩
  · exact .inl ⟨0,-1,-1,-1,2,rfl,by simp only [Valid, move, loss]; omega⟩
  · exact .inl ⟨3,2,2,2,2,rfl,by simp only [Valid, move, loss]; omega⟩

-- Three adjacent relabellings suffice to sort the four changes. The table
-- moves with its labels, so no symmetry of the observed report is assumed.

private def swapAB (h : Table) : Table :=
  ⟨h.o, h.t, h.sB, h.sA, h.sC, h.sD,
   h.ab, h.bc, h.bd, h.ac, h.ad, h.cd, h.xB, h.xA, h.xC, h.xD⟩

set_option maxHeartbeats 1000000 in
private theorem permAB {a b c d : Int} (p : Reduces b a c d) :
    Reduces a b c d := by
  intro h t hv hm hl
  have r := p (swapAB h) t (by simp only [Valid, swapAB] at *; omega)
    (by simp only [Valid, move, loss, swapAB] at *; omega) (by unfold loss at *; omega)
  rcases r with ⟨w,i,j,k,l,hw,hs⟩ | hh
  · left
    refine ⟨w,j,i,k,l,?_,?_⟩
    · unfold loss at *
      omega
    · simp only [Valid, move, loss, swapAB] at hs ⊢
      omega
  · right
    simp only [Heavy, swapAB] at hh ⊢
    omega

private def swapBC (h : Table) : Table :=
  ⟨h.o, h.t, h.sA, h.sC, h.sB, h.sD,
   h.ac, h.ab, h.ad, h.bc, h.cd, h.bd, h.xA, h.xC, h.xB, h.xD⟩

set_option maxHeartbeats 1000000 in
private theorem permBC {a b c d : Int} (p : Reduces a c b d) :
    Reduces a b c d := by
  intro h t hv hm hl
  have r := p (swapBC h) t (by simp only [Valid, swapBC] at *; omega)
    (by simp only [Valid, move, loss, swapBC] at *; omega) (by unfold loss at *; omega)
  rcases r with ⟨w,i,j,k,l,hw,hs⟩ | hh
  · left
    refine ⟨w,i,k,j,l,?_,?_⟩
    · unfold loss at *
      omega
    · simp only [Valid, move, loss, swapBC] at hs ⊢
      omega
  · right
    simp only [Heavy, swapBC] at hh ⊢
    omega

private def swapCD (h : Table) : Table :=
  ⟨h.o, h.t, h.sA, h.sB, h.sD, h.sC,
   h.ab, h.ad, h.ac, h.bd, h.bc, h.cd, h.xA, h.xB, h.xD, h.xC⟩

set_option maxHeartbeats 1000000 in
private theorem permCD {a b c d : Int} (p : Reduces a b d c) :
    Reduces a b c d := by
  intro h t hv hm hl
  have r := p (swapCD h) t (by simp only [Valid, swapCD] at *; omega)
    (by simp only [Valid, move, loss, swapCD] at *; omega) (by unfold loss at *; omega)
  rcases r with ⟨w,i,j,k,l,hw,hs⟩ | hh
  · left
    refine ⟨w,i,j,l,k,?_,?_⟩
    · unfold loss at *
      omega
    · simp only [Valid, move, loss, swapCD] at hs ⊢
      omega
  · right
    simp only [Heavy, swapCD] at hh ⊢
    omega

private theorem reduce (a b c d : Int) : Reduces a b c d := by
  have pair (i j k l : Int) (ik : i ≤ k) (jk : j ≤ k) (kl : k ≤ l) :
      Reduces i j k l := by
    rcases Int.le_total i j with e|e
    · exact sorted e jk kl
    · exact permAB (sorted e ik kl)
  have third (i j k l : Int) (ij : i ≤ j) (jl : j ≤ l) (kl : k ≤ l) :
      Reduces i j k l := by
    rcases Int.le_total j k with e|e
    · exact sorted ij e kl
    · exact permBC (pair i k j l ij e jl)
  have last (i j k l : Int) (il : i ≤ l) (jl : j ≤ l) (kl : k ≤ l) :
      Reduces i j k l := by
    rcases Int.le_total i j with e|e
    · exact third i j k l e jl kl
    · exact permAB (third j i k l e il kl)
  have two (i j k l : Int) (ik : i ≤ k) (jk : j ≤ k) : Reduces i j k l := by
    rcases Int.le_total k l with e|e
    · exact last i j k l (Int.le_trans ik e) (Int.le_trans jk e) e
    · exact permCD (last i j l k ik jk e)
  have one (i j k l : Int) (ij : i ≤ j) : Reduces i j k l := by
    rcases Int.le_total j k with e|e
    · exact two i j k l (Int.le_trans ij e) e
    · exact permBC (two i k j l ij e)
  rcases Int.le_total a b with e|e
  · exact one a b c d e
  · exact permAB (one b a c d e)

private theorem heavyTwo {h : Table} (v : h.Valid) (p : h.Heavy) : h.Step 2 := by
  simp only [Valid, Heavy] at *
  by_cases t : h.t ≥ 2
  · exact ⟨2,1,1,1,1,rfl,by simp only [Valid, move, loss]; omega⟩
  by_cases a : h.sA ≥ 2
  · exact ⟨1,1,0,0,0,rfl,by simp only [Valid, move, loss]; omega⟩
  by_cases b : h.sB ≥ 2
  · exact ⟨1,0,1,0,0,rfl,by simp only [Valid, move, loss]; omega⟩
  by_cases c : h.sC ≥ 2
  · exact ⟨1,0,0,1,0,rfl,by simp only [Valid, move, loss]; omega⟩
  exact ⟨1,0,0,0,1,rfl,by simp only [Valid, move, loss]; omega⟩

set_option maxHeartbeats 1500000 in
private theorem extraOne {h : Table} (v : h.Valid) (p : h.Heavy) (np : ¬ h.Pure) :
    h.Step 1 := by
  simp only [Valid, Heavy, Pure] at *
  by_cases hxA : h.xA ≥ 1
  · exact ⟨0,-1,0,0,0,rfl,by simp only [Valid, move, loss]; omega⟩
  by_cases hxB : h.xB ≥ 1
  · exact ⟨0,0,-1,0,0,rfl,by simp only [Valid, move, loss]; omega⟩
  by_cases hxC : h.xC ≥ 1
  · exact ⟨0,0,0,-1,0,rfl,by simp only [Valid, move, loss]; omega⟩
  by_cases hxD : h.xD ≥ 1
  · exact ⟨0,0,0,0,-1,rfl,by simp only [Valid, move, loss]; omega⟩
  by_cases hab : h.ab ≥ 1
  · exact ⟨1,0,0,1,1,rfl,by simp only [Valid, move, loss]; omega⟩
  by_cases hac : h.ac ≥ 1
  · exact ⟨1,0,1,0,1,rfl,by simp only [Valid, move, loss]; omega⟩
  by_cases had : h.ad ≥ 1
  · exact ⟨1,0,1,1,0,rfl,by simp only [Valid, move, loss]; omega⟩
  by_cases hbc : h.bc ≥ 1
  · exact ⟨1,1,0,0,1,rfl,by simp only [Valid, move, loss]; omega⟩
  by_cases hbd : h.bd ≥ 1
  · exact ⟨1,1,0,1,0,rfl,by simp only [Valid, move, loss]; omega⟩
  exact ⟨1,1,1,0,0,rfl,by simp only [Valid, move, loss]; omega⟩

theorem near {h k : Table} (hv : h.Valid) (kv : k.Valid) (same : h.report = k.report)
    (lt : k.union < h.union) :
    h.Step 1 ∨ (h.Heavy ∧ h.Pure ∧ h.Step 2) := by
  obtain ⟨t,a,b,c,d,rfl⟩ := complete same
  have dec := (stable h t a b c d).2
  rcases reduce a b c d h t hv kv (by omega) with hs|hh
  · exact Or.inl hs
  by_cases pure : h.Pure
  · exact Or.inr ⟨hh, pure, heavyTwo hv hh⟩
  exact Or.inl (extraOne hv hh pure)



/- A pure table uses only empty, singleton and all-four rows.
To lose exactly one site at least one triple change would be required,
but the six pair constraints then contradict one another. -/
set_option maxHeartbeats 1000000 in
theorem peak {h k : Table} (hv : h.Valid) (hp : h.Pure) (kv : k.Valid)
    (eq : h.report = k.report) : k.union ≤ h.union ∧ k.union ≠ h.union - 1 := by
  obtain ⟨t,a,b,c,d,rfl⟩ := complete eq
  rw [(stable h t a b c d).2]
  simp only [move, Valid, Pure, loss] at *
  have h0 : 0 ≤ a ∧ 0 ≤ b ∧ 0 ≤ c ∧ 0 ≤ d := by omega
  have h1 : a+b ≤ t ∧ a+c ≤ t ∧ a+d ≤ t ∧ b+c ≤ t ∧ b+d ≤ t ∧ c+d ≤ t := by omega
  clear hv hp kv
  by_cases ha : a ≥ 1 <;> by_cases hb : b ≥ 1 <;> omega

theorem ofStep {h : Table} {m : Int} (p : h.Step m) :
    ∃ k : Table, k.Valid ∧ h.report = k.report ∧ k.union = h.union - m := by
  obtain ⟨t,a,b,c,d,rfl,v⟩ := p
  exact ⟨_,v,(stable h t a b c d).1.symm,(stable h t a b c d).2⟩

end Table

open Table

def Feasible (f : List Int) (u : Int) : Prop :=
  ∃ h : Table, h.Valid ∧ h.report = f ∧ h.union = u

def Missing (f : List Int) (u : Int) : Prop :=
  (∃ l, Feasible f l ∧ l < u) ∧ (∃ r, Feasible f r ∧ u < r) ∧ ¬ Feasible f u

/-- Starting above a missing total, descend by at most two sites until
the first skipped value. -/
private theorem descend (f : List Int) (z : Int) (low : ∃ l, Feasible f l ∧ l < z)
    (absent : ¬ Feasible f z) (h : Table) (hv : h.Valid) (eq : h.report = f)
    (above : z < h.union) :
    ∃ top : Table, top.Valid ∧ top.report = f ∧ top.Heavy ∧ top.Pure ∧ z = top.union - 1 := by
  obtain ⟨l, ⟨k,kv,kf,ku⟩,lt⟩ := low
  have step (m : Int) (s : h.Step m) (p : 0 < m) (fits : m ≤ h.union - z) :
      ∃ k : Table, k.Valid ∧ k.report = f ∧ z < k.union ∧ k.union < h.union := by
    obtain ⟨k',v',eq',u'⟩ := ofStep s
    have kf' := eq'.symm.trans eq
    refine ⟨k',v',kf',?_,by omega⟩
    have ne : k'.union ≠ z := fun e => absent ⟨k',v',kf',e⟩
    omega
  have next : (h.Heavy ∧ h.Pure ∧ z = h.union - 1) ∨
      ∃ k : Table, k.Valid ∧ k.report = f ∧ z < k.union ∧ k.union < h.union := by
    rcases near hv kv (eq.trans kf.symm) (by omega) with s | ⟨hh,hp,s⟩
    · exact Or.inr (step 1 s (by decide) (by omega))
    · by_cases e : z = h.union - 1
      · exact Or.inl ⟨hh,hp,e⟩
      · exact Or.inr (step 2 s (by decide) (by omega))
  rcases next with e | ⟨k',v',eq',gt',lt'⟩
  · exact ⟨h,hv,eq,e⟩
  · exact descend f z ⟨l,⟨k,kv,kf,ku⟩,lt⟩ absent k' v' eq' gt'
termination_by (h.union - z).toNat
decreasing_by omega

theorem gapIff (f : List Int) (z : Int) :
    Missing f z ↔ ∃ h : Table, h.Valid ∧ h.report = f ∧ h.Heavy ∧ h.Pure ∧ z = h.union - 1 := by
  constructor
  · rintro ⟨low, ⟨u, ⟨h,hv,hf,rfl⟩,hu⟩, no⟩
    exact descend f z low no h hv hf hu
  · rintro ⟨h,hv,hf,hh,hp,rfl⟩
    obtain ⟨k,kv,eq,ku⟩ := ofStep (Table.heavyTwo hv hh)
    refine ⟨⟨k.union, ⟨k,kv,eq.symm.trans hf,rfl⟩,by omega⟩,
      ⟨h.union,⟨h,hv,hf,rfl⟩,by omega⟩, ?_⟩
    rintro ⟨j,jv,jf,ju⟩
    exact (peak hv hp jv (hf.trans jf.symm)).2 ju

/- A direct test on the eleven reported counts in order n,A,B,C,D,AB,AC,AD,BC,BD,CD. -/
set_option maxHeartbeats 3000000 in
theorem criterion (n A B C D ab ac ad bc bd cd z : Int) :
    Missing [n,A,B,C,D,ab,ac,ad,bc,bd,cd] z ↔
    1 ≤ ab ∧ ac = ab ∧ ad = ab ∧ bc = ab ∧ bd = ab ∧ cd = ab ∧
    ab < A ∧ ab < B ∧ ab < C ∧ ab < D ∧
    6 ≤ A+B+C+D-3*ab ∧ A+B+C+D-3*ab ≤ n ∧ z = A+B+C+D-3*ab-1 := by
  rw [gapIff]
  constructor
  · rintro ⟨h,hv,eq,hh,hp,hu⟩
    have zeros : h.ab = 0 ∧ h.ac = 0 ∧ h.ad = 0 ∧ h.bc = 0 ∧ h.bd = 0 ∧
        h.cd = 0 ∧ h.xA = 0 ∧ h.xB = 0 ∧ h.xC = 0 ∧ h.xD = 0 := by
      unfold Valid at hv
      unfold Table.Pure at hp
      clear eq hu hh
      omega
    obtain ⟨e1,e2,e3,e4,e5,e6,e7,e8,e9,e10⟩ := zeros
    have ho := hv.1
    clear hv hp
    simp [report, union, e1,e2,e3,e4,e5,e6,e7,e8,e9,e10] at eq hu
    unfold Heavy at hh
    omega
  · intro H
    refine ⟨⟨n-A-B-C-D+3*ab, ab, A-ab,B-ab,C-ab,D-ab,0,0,0,0,0,0,0,0,0,0⟩,?_⟩
    simp [report, union, Valid, Heavy, Table.Pure]
    omega

end SurveyWidth

#print axioms SurveyWidth.Table.near
#print axioms SurveyWidth.Table.peak
#print axioms SurveyWidth.gapIff
#print axioms SurveyWidth.criterion

namespace SurveyWidth

/-- The list index labels the site. Its flags record A, B, C and D in order. -/
abbrev Row := Bool × Bool × Bool × Bool

/-- Frame size, four marginal counts, and six inclusive intersections. -/
def rowReport (xs : List Row) : List Int :=
  [xs.length,
   xs.countP (fun z => z.1), xs.countP (fun z => z.2.1),
   xs.countP (fun z => z.2.2.1), xs.countP (fun z => z.2.2.2),
   xs.countP (fun z => z.1 && z.2.1), xs.countP (fun z => z.1 && z.2.2.1),
   xs.countP (fun z => z.1 && z.2.2.2), xs.countP (fun z => z.2.1 && z.2.2.1),
   xs.countP (fun z => z.2.1 && z.2.2.2), xs.countP (fun z => z.2.2.1 && z.2.2.2)]

def rowUnion (xs : List Row) : Int :=
  xs.countP (fun z => z.1 || z.2.1 || z.2.2.1 || z.2.2.2)

def Labelled (f : List Int) (u : Int) : Prop :=
  ∃ xs, rowReport xs = f ∧ rowUnion xs = u

/-- Count every exact row separately, including the unused sites. -/
def tabulate (xs : List Row) : Table where
  o := xs.count (false, false, false, false)
  t := xs.count (true, true, true, true)
  sA := xs.count (true, false, false, false)
  sB := xs.count (false, true, false, false)
  sC := xs.count (false, false, true, false)
  sD := xs.count (false, false, false, true)
  ab := xs.count (true, true, false, false)
  ac := xs.count (true, false, true, false)
  ad := xs.count (true, false, false, true)
  bc := xs.count (false, true, true, false)
  bd := xs.count (false, true, false, true)
  cd := xs.count (false, false, true, true)
  xA := xs.count (false, true, true, true)
  xB := xs.count (true, false, true, true)
  xC := xs.count (true, true, false, true)
  xD := xs.count (true, true, true, false)

/-- Allocate successive blocks of distinct labels to the sixteen cells. -/
def Table.rows (h : Table) : List Row :=
  List.replicate h.o.toNat (false, false, false, false) ++
  List.replicate h.t.toNat (true, true, true, true) ++
  List.replicate h.sA.toNat (true, false, false, false) ++
  List.replicate h.sB.toNat (false, true, false, false) ++
  List.replicate h.sC.toNat (false, false, true, false) ++
  List.replicate h.sD.toNat (false, false, false, true) ++
  List.replicate h.ab.toNat (true, true, false, false) ++
  List.replicate h.ac.toNat (true, false, true, false) ++
  List.replicate h.ad.toNat (true, false, false, true) ++
  List.replicate h.bc.toNat (false, true, true, false) ++
  List.replicate h.bd.toNat (false, true, false, true) ++
  List.replicate h.cd.toNat (false, false, true, true) ++
  List.replicate h.xA.toNat (false, true, true, true) ++
  List.replicate h.xB.toNat (true, false, true, true) ++
  List.replicate h.xC.toNat (true, true, false, true) ++
  List.replicate h.xD.toNat (true, true, true, false)

private def total (h : Table) (p : Row → Bool) : Int :=
  h.o * (if p (false, false, false, false) then 1 else 0) +
  h.t * (if p (true, true, true, true) then 1 else 0) +
  h.sA * (if p (true, false, false, false) then 1 else 0) +
  h.sB * (if p (false, true, false, false) then 1 else 0) +
  h.sC * (if p (false, false, true, false) then 1 else 0) +
  h.sD * (if p (false, false, false, true) then 1 else 0) +
  h.ab * (if p (true, true, false, false) then 1 else 0) +
  h.ac * (if p (true, false, true, false) then 1 else 0) +
  h.ad * (if p (true, false, false, true) then 1 else 0) +
  h.bc * (if p (false, true, true, false) then 1 else 0) +
  h.bd * (if p (false, true, false, true) then 1 else 0) +
  h.cd * (if p (false, false, true, true) then 1 else 0) +
  h.xA * (if p (false, true, true, true) then 1 else 0) +
  h.xB * (if p (true, false, true, true) then 1 else 0) +
  h.xC * (if p (true, true, false, true) then 1 else 0) +
  h.xD * (if p (true, true, true, false) then 1 else 0)

/-- One decomposition works for all eleven report fields and the union. -/
private theorem decomposition (xs : List Row) (p : Row → Bool) :
    (xs.countP p : Int) = total (tabulate xs) p := by
  induction xs with
  | nil => simp [total, tabulate]
  | cons z xs ih =>
    rw [List.countP_cons, Int.natCast_add, ih]
    have bit (b : Bool) : ((if b then 1 else 0 : Nat) : Int) = (if b then 1 else 0) := by
      cases b <;> rfl
    rw [bit]
    rcases z with ⟨a, b, c, d⟩
    cases a <;> cases b <;> cases c <;> cases d <;>
      simp [total, tabulate, Int.add_mul] <;> ac_rfl

private theorem blockCount (p : Row → Bool) (z : Row) {n : Int} (hn : 0 ≤ n) :
    ((List.replicate n.toNat z).countP p : Int) = n * (if p z then 1 else 0) := by
  cases h : p z <;> simp [List.countP_replicate, h, Int.max_eq_left hn]

private theorem allocation {h : Table} (hv : h.Valid) (p : Row → Bool) :
    (h.rows.countP p : Int) = total h p := by
  rcases hv with ⟨o,t,a,b,c,d,ab,ac,ad,bc,bd,cd,xA,xB,xC,xD⟩
  simp only [Table.rows, total, List.countP_append, Int.natCast_add,
    blockCount p _ o, blockCount p _ t, blockCount p _ a, blockCount p _ b,
    blockCount p _ c, blockCount p _ d, blockCount p _ ab, blockCount p _ ac,
    blockCount p _ ad, blockCount p _ bc, blockCount p _ bd, blockCount p _ cd,
    blockCount p _ xA, blockCount p _ xB, blockCount p _ xC, blockCount p _ xD]

private theorem counts {xs : List Row} {h : Table}
    (m : ∀ p, (xs.countP p : Int) = total h p) :
    rowReport xs = h.report ∧ rowUnion xs = h.union := by
  have size : xs.countP (fun _ => true) = xs.length := by simp
  simp only [rowReport, rowUnion, ← size, m]
  simp [total, Table.report, Table.union, Int.add_comm, Int.add_left_comm]

theorem tabulateValid (xs : List Row) : (tabulate xs).Valid := by
  simp [Table.Valid, tabulate]

theorem tabulateCounts (xs : List Row) :
    rowReport xs = (tabulate xs).report ∧ rowUnion xs = (tabulate xs).union :=
  counts (decomposition xs)

theorem Table.rowsCounts {h : Table} (hv : h.Valid) :
    rowReport h.rows = h.report ∧ rowUnion h.rows = h.union :=
  counts (allocation hv)

theorem labelledIffTable (f : List Int) (u : Int) :
    Labelled f u ↔ ∃ h : Table, h.Valid ∧ h.report = f ∧ h.union = u := by
  constructor
  · rintro ⟨xs, rfl, rfl⟩
    exact ⟨tabulate xs, tabulateValid xs, (tabulateCounts xs).1.symm,
      (tabulateCounts xs).2.symm⟩
  · rintro ⟨h, hv, rfl, rfl⟩
    exact ⟨h.rows, Table.rowsCounts hv⟩

end SurveyWidth

#print axioms SurveyWidth.tabulateValid
#print axioms SurveyWidth.tabulateCounts
#print axioms SurveyWidth.Table.rowsCounts
#print axioms SurveyWidth.labelledIffTable

namespace SurveyWidth

def LabelledMissing (f : List Int) (z : Int) : Prop :=
  (∃ l, Labelled f l ∧ l < z) ∧ (∃ r, Labelled f r ∧ z < r) ∧ ¬ Labelled f z

theorem labelledCriterion (n A B C D ab ac ad bc bd cd z : Int) :
    LabelledMissing [n,A,B,C,D,ab,ac,ad,bc,bd,cd] z ↔
    1 ≤ ab ∧ ac = ab ∧ ad = ab ∧ bc = ab ∧ bd = ab ∧ cd = ab ∧
    ab < A ∧ ab < B ∧ ab < C ∧ ab < D ∧
    6 ≤ A+B+C+D-3*ab ∧ A+B+C+D-3*ab ≤ n ∧ z = A+B+C+D-3*ab-1 := by
  rw [← criterion]
  have labels (f : List Int) (u : Int) : Labelled f u ↔ Feasible f u := labelledIffTable f u
  simp only [LabelledMissing, Missing, labels]

theorem oneHole {n A B C D ab ac ad bc bd cd i j : Int}
    (p : LabelledMissing [n,A,B,C,D,ab,ac,ad,bc,bd,cd] i)
    (q : LabelledMissing [n,A,B,C,D,ab,ac,ad,bc,bd,cd] j) : i = j := by
  rw [labelledCriterion] at p q
  omega

end SurveyWidth

#print axioms SurveyWidth.labelledCriterion
#print axioms SurveyWidth.oneHole

/-!
A report is [n, A, B, C, D, AB, AC, AD, BC, BD, CD]. The predicate
below is the arithmetic condition for an internal gap, with the six
equal pair counts written as one t. The combinatorics here is independent
of the proof that the condition detects gaps.
-/
namespace SurveyWidth.Count

def GapAt (n : Nat) (f : List Int) (z : Int) : Prop :=
  ∃ A B C D t : Int, f = [(n : Int),A,B,C,D,t,t,t,t,t,t] ∧
    1 ≤ t ∧ t < A ∧ t < B ∧ t < C ∧ t < D ∧
    6 ≤ A+B+C+D-3*t ∧ A+B+C+D-3*t ≤ n ∧ z = A+B+C+D-3*t-1

/-- Binomial coefficients via Pascal's recurrence. -/
def choose : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => choose n (k+1) + choose n k

/-- Enumerate k-subsets of 1 through n. A decreasing list gives each
    subset a canonical representation, with the largest element first. -/
def subsets : Nat → Nat → List (List Int)
  | _, 0 => [[]]
  | 0, _ + 1 => []
  | n + 1, k + 1 =>
    subsets n (k+1) ++ (subsets n k).map (fun s => (n+1 : Int) :: s)

def Decreasing : Int → List Int → Prop
  | _, [] => True
  | n, a :: s => 1 ≤ a ∧ a ≤ n ∧ Decreasing (a-1) s

theorem lengthSubsets (n k : Nat) : (subsets n k).length = choose n k := by
  induction n generalizing k with
  | zero => cases k <;> rfl
  | succ n ih => cases k <;> simp [subsets, choose, ih]

private theorem consMem (s : List Int) (a b : Int) (l : List (List Int)) :
    a :: s ∈ l.map (fun t => b :: t) ↔ a = b ∧ s ∈ l := by
  simp [List.mem_map]
  grind

theorem memSubsets (n k : Nat) (s : List Int) :
    s ∈ subsets n k ↔ s.length = k ∧ Decreasing n s := by
  induction n generalizing k s with
  | zero =>
    cases k <;> cases s <;> simp [subsets, Decreasing] <;> omega
  | succ n ih =>
    cases k with
    | zero => cases s <;> simp [subsets, Decreasing]
    | succ k =>
      cases s with
      | nil => simp [subsets, ih, List.mem_map]
      | cons a s =>
        rw [subsets, List.mem_append, consMem, ih, ih]
        simp only [List.length_cons, Nat.succ.injEq, Decreasing, Int.natCast_succ]
        by_cases h : a = (n : Int) + 1
        · have e : a-1 = (n : Int) := by omega
          rw [e]
          grind
        · grind

theorem nodupSubsets (n k : Nat) : (subsets n k).Nodup := by
  induction n generalizing k with
  | zero => cases k <;> simp [subsets]
  | succ n ih =>
    cases k with
    | zero => simp [subsets]
    | succ k =>
      rw [subsets, List.nodup_append]
      refine ⟨ih _, List.Pairwise.map _ (fun a b ne e => ne (List.cons.inj e).2) (ih _), ?_⟩
      intro a ha b hb eq
      obtain ⟨s, _, rfl⟩ := List.mem_map.mp hb
      subst a
      have hi := ((memSubsets n _ _).mp ha).2
      rw [Decreasing] at hi
      omega

/-- Omit the only subset whose largest element is below six. -/
def admissible (n : Nat) := (subsets n 5).erase [5,4,3,2,1]

theorem memAdmissible (n : Nat) (s : List Int) :
    s ∈ admissible n ↔ s ≠ [5,4,3,2,1] ∧ s.length = 5 ∧ Decreasing n s := by
  rw [admissible, (nodupSubsets n 5).mem_erase_iff, memSubsets]

theorem lengthAdmissible {n : Nat} (hn : 5 ≤ n) :
    (admissible n).length = choose n 5 - 1 := by
  have h : [5,4,3,2,1] ∈ subsets n 5 := by
    rw [memSubsets]
    simp [Decreasing]
    omega
  rw [admissible, List.length_erase_of_mem h, lengthSubsets]

/-- The successive increments, in ascending order, are t and A−t, B−t,
    C−t, D−t. This is their list of partial sums in descending order. -/
def sums : List Int → List Int
  | [_,A,B,C,D,t,_,_,_,_,_] => [A+B+C+D-3*t,A+B+C-2*t,A+B-t,A,t]
  | _ => []

def decode (n : Nat) : List Int → List Int
  | [h,c,b,a,t] => [n,a,t+b-a,t+c-b,t+h-c,t,t,t,t,t,t]
  | _ => []

private theorem shape {s : List Int} (len : s.length = 5) :
    ∃ h c b a t, s = [h,c,b,a,t] := by
  rcases s with _ | ⟨h,_ | ⟨c,_ | ⟨b,_ | ⟨a,_ | ⟨t,_ | ⟨x,l⟩⟩⟩⟩⟩⟩ <;>
    simp_all

theorem sumsDecode {n : Nat} {s : List Int} (hs : s ∈ admissible n) :
    sums (decode n s) = s := by
  obtain ⟨h,c,b,a,t,rfl⟩ := shape ((memAdmissible n s).mp hs).2.1
  simp [sums, decode]
  omega

theorem encodeGap {n : Nat} {f : List Int} {z : Int} (gap : GapAt n f z) :
    sums f ∈ admissible n ∧ decode n (sums f) = f := by
  obtain ⟨A,B,C,D,t,rfl,h⟩ := gap
  rw [memAdmissible]
  simp [sums, decode, Decreasing]
  omega

theorem decodeGap {n : Nat} {s : List Int} (hs : s ∈ admissible n) :
    ∃ z, GapAt n (decode n s) z := by
  rw [memAdmissible] at hs
  obtain ⟨h,c,b,a,t,rfl⟩ := shape hs.2.1
  simp [Decreasing] at hs
  refine ⟨h-1,a,t+b-a,t+c-b,t+h-c,t,rfl,?_⟩
  omega

/-- Enumerate reports, not witnesses or choices of missing totals. -/
def reports (n : Nat) := (admissible n).map (decode n)

theorem memReports (n : Nat) (f : List Int) :
    f ∈ reports n ↔ ∃ z, GapAt n f z := by
  rw [reports, List.mem_map]
  constructor
  · rintro ⟨s,hs,rfl⟩
    exact decodeGap hs
  · rintro ⟨z,h⟩
    exact ⟨sums f, encodeGap h⟩

private theorem nodupMapOn {l : List (List Int)} (d : l.Nodup)
    (g : List Int → List Int) (left : ∀ s, s ∈ l → sums (g s) = s) :
    (l.map g).Nodup := by
  induction l with
  | nil => exact List.nodup_nil
  | cons a l ih =>
    rw [List.nodup_cons] at d
    rw [List.map_cons, List.nodup_cons]
    refine ⟨?_, ih d.2 (fun s hs => left s (List.mem_cons_of_mem _ hs))⟩
    intro h
    obtain ⟨s, hs, eq⟩ := List.mem_map.mp h
    have same := congrArg sums eq
    rw [left s (List.mem_cons_of_mem _ hs), left a (by simp)] at same
    exact d.1 (same ▸ hs)

theorem nodupReports (n : Nat) : (reports n).Nodup :=
  nodupMapOn (List.Nodup.erase _ (nodupSubsets n 5)) (decode n) (fun _ => sumsDecode)

theorem countReports {n : Nat} (hn : 5 ≤ n) :
    (reports n).length = choose n 5 - 1 := by
  rw [reports, List.length_map, lengthAdmissible hn]

/-- At fixed n ≥ 5, exactly choose(n,5) − 1 different reports qualify. -/
theorem exactCount {n : Nat} (hn : 5 ≤ n) :
    (reports n).Nodup ∧ (∀ f, f ∈ reports n ↔ ∃ z, GapAt n f z) ∧
    (reports n).length = choose n 5 - 1 :=
  ⟨nodupReports n, memReports n, countReports hn⟩

end SurveyWidth.Count

#print axioms SurveyWidth.Count.memSubsets
#print axioms SurveyWidth.Count.nodupSubsets
#print axioms SurveyWidth.Count.lengthSubsets
#print axioms SurveyWidth.Count.sumsDecode
#print axioms SurveyWidth.Count.encodeGap
#print axioms SurveyWidth.Count.decodeGap
#print axioms SurveyWidth.Count.exactCount

namespace SurveyWidth.Count

def factorial : Nat → Nat
  | 0 => 1
  | k+1 => (k+1) * factorial k

/-- Falling factorial with k factors, zero when k exceeds n. -/
def falling : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _+1 => 0
  | n+1, k+1 => (n+1) * falling n k

private theorem fallingAbove {n k : Nat} (h : n < k) : falling n k = 0 := by
  induction n generalizing k with
  | zero => cases k with
    | zero => omega
    | succ => rfl
  | succ n ih =>
    cases k with
    | zero => omega
    | succ k => rw [falling, ih (by omega), Nat.mul_zero]

private theorem fallingRight (n k : Nat) :
    falling n (k+1) = (n-k) * falling n k := by
  induction n generalizing k with
  | zero => simp [falling]
  | succ n ih =>
    cases k with
    | zero => simp [falling]
    | succ k =>
      rw [falling, show falling (n+1) (k+1) = (n+1)*falling n k by rfl,
          ih k, Nat.succ_sub_succ_eq_sub]
      exact Nat.mul_left_comm _ _ _

/-- Pascal's recurrence agrees with the product definition of binomial
    coefficients for all n and k. -/
theorem factorialChoose (n k : Nat) : factorial k * choose n k = falling n k := by
  induction n generalizing k with
  | zero => cases k <;> simp [factorial, choose, falling]
  | succ n ih =>
    cases k with
    | zero => simp [factorial, choose, falling]
    | succ k =>
      calc
        _ = factorial (k+1) * choose n (k+1) + (k+1) * (factorial k * choose n k) := by
          rw [choose, Nat.mul_add, ← Nat.mul_assoc (k+1)]
          rfl
        _ = falling n (k+1) + (k+1) * falling n k := by rw [ih, ih]
        _ = falling (n+1) (k+1) := by
          rw [fallingRight, ← Nat.add_mul,
            show falling (n+1) (k+1) = (n+1)*falling n k by rfl]
          by_cases h : k ≤ n
          · rw [show n-k+(k+1) = n+1 by omega]
          · rw [fallingAbove (by omega : n < k), Nat.mul_zero, Nat.mul_zero]

theorem chooseFive (n : Nat) :
    choose n 5 = n * (n-1) * (n-2) * (n-3) * (n-4) / 120 := by
  have eq : 120 * choose n 5 = n * (n-1) * (n-2) * (n-3) * (n-4) := by
    calc
      _ = falling n 5 := factorialChoose n 5
      _ = _ := by
        rw [fallingRight n 4, fallingRight n 3, fallingRight n 2,
            fallingRight n 1, fallingRight n 0, show falling n 0 = 1 by simp [falling],
            Nat.mul_one, Nat.sub_zero]
        ac_rfl
  omega

theorem closedCount {n : Nat} (hn : 5 ≤ n) :
    (reports n).length = n * (n-1) * (n-2) * (n-3) * (n-4) / 120 - 1 := by
  rw [countReports hn, chooseFive]

/-- Match the eleven-input criterion directly, including unequal pair inputs. -/
theorem gapAtIff (n : Nat) (A B C D ab ac ad bc bd cd z : Int) :
    GapAt n [(n : Int),A,B,C,D,ab,ac,ad,bc,bd,cd] z ↔
    1 ≤ ab ∧ ac = ab ∧ ad = ab ∧ bc = ab ∧ bd = ab ∧ cd = ab ∧
    ab < A ∧ ab < B ∧ ab < C ∧ ab < D ∧
    6 ≤ A+B+C+D-3*ab ∧ A+B+C+D-3*ab ≤ n ∧ z = A+B+C+D-3*ab-1 := by
  constructor
  · rintro ⟨A',B',C',D',t,eq,conditions⟩
    simp at eq
    grind
  · rintro ⟨ht,hac,had,hbc,hbd,hcd,conditions⟩
    subst ac ad bc bd cd
    exact ⟨A,B,C,D,ab,rfl,ht,conditions⟩

theorem uniqueGap {n : Nat} {f : List Int} {z w : Int}
    (hz : GapAt n f z) (hw : GapAt n f w) : z = w := by
  obtain ⟨A,B,C,D,t,rfl,h⟩ := hz
  rw [gapAtIff] at hw
  omega

end SurveyWidth.Count

#print axioms SurveyWidth.Count.factorialChoose
#print axioms SurveyWidth.Count.chooseFive
#print axioms SurveyWidth.Count.closedCount
#print axioms SurveyWidth.Count.gapAtIff
#print axioms SurveyWidth.Count.uniqueGap

namespace SurveyWidth.Count

/-- The arithmetic predicate counts exactly labelled internal gaps.
    A feasible witness below z forces the eleven-field shape, so malformed
    lists with the right first entry cannot qualify. -/
theorem gapAtLabelled (n : Nat) (f : List Int) (z : Int) :
    GapAt n f z ↔ f.head? = some (n : Int) ∧ LabelledMissing f z := by
  constructor
  · rintro ⟨A,B,C,D,t,rfl,h⟩
    refine ⟨rfl, ?_⟩
    rw [labelledCriterion]
    exact ⟨h.1, rfl, rfl, rfl, rfl, rfl, h.2⟩
  · rintro ⟨head, missing⟩
    obtain ⟨l, ⟨xs,eq,_⟩, _⟩ := missing.1
    rw [← eq] at head missing ⊢
    change some (xs.length : Int) = some (n : Int) at head
    rw [rowReport, Option.some.inj head] at missing ⊢
    rw [gapAtIff, ← labelledCriterion]
    exact missing

theorem memLabelledReports (n : Nat) (f : List Int) :
    f ∈ reports n ↔ f.head? = some (n : Int) ∧ ∃ z, LabelledMissing f z := by
  rw [memReports]
  constructor
  · rintro ⟨z, gap⟩
    obtain ⟨first, h⟩ := (gapAtLabelled n f z).mp gap
    exact ⟨first, z, h⟩
  · rintro ⟨first, z, h⟩
    exact ⟨z, (gapAtLabelled n f z).mpr ⟨first, h⟩⟩

/-- Count distinct eleven-field reports for a fixed labelled frame. -/
theorem labelledCount {n : Nat} (hn : 5 ≤ n) :
    (reports n).Nodup ∧
    (∀ f, f ∈ reports n ↔ f.head? = some (n : Int) ∧ ∃ z, LabelledMissing f z) ∧
    (reports n).length = choose n 5 - 1 :=
  ⟨nodupReports n, memLabelledReports n, countReports hn⟩

theorem gapBounds {n : Nat} {f : List Int} {z : Int}
    (head : f.head? = some (n : Int)) (h : LabelledMissing f z) :
    5 ≤ z ∧ z < n := by
  obtain ⟨A,B,C,D,t,_,conditions⟩ := (gapAtLabelled n f z).mpr ⟨head,h⟩
  omega

/-- For a prescribed missing z the largest partial sum must be z+1.
    The other four sums may be any four distinct elements of 1 through z. -/
def fixedSums (z : Nat) :=
  (subsets z 4).map (fun s => ((z : Int)+1) :: s)

def fixedReports (n z : Nat) := (fixedSums z).map (decode n)

private theorem fixedSumsSpec {n z : Nat} (hz : 5 ≤ z) (hn : z < n) (s : List Int) :
    s ∈ fixedSums z ↔ s ∈ admissible n ∧ s.head? = some ((z : Int)+1) := by
  cases s with
  | nil => simp [fixedSums, List.mem_map]
  | cons a s =>
    rw [fixedSums, consMem, memSubsets, memAdmissible]
    simp only [List.head?_cons, Option.some.injEq, List.length_cons, Decreasing]
    constructor
    · rintro ⟨eq, len, order⟩
      have ne : a :: s ≠ [5,4,3,2,1] := by
        intro bad
        have := (List.cons.inj bad).1
        omega
      have e : a-1 = (z : Int) := by omega
      rw [e]
      exact ⟨⟨ne, by omega, by omega, by omega, order⟩, eq⟩
    · rintro ⟨⟨_, len, _, _, order⟩, eq⟩
      have e : a-1 = (z : Int) := by omega
      rw [e] at order
      exact ⟨eq, by omega, order⟩

private theorem gapHead {n : Nat} {f : List Int} {z : Int} (h : GapAt n f z) :
    (sums f).head? = some (z+1) := by
  obtain ⟨A,B,C,D,t,rfl,conditions⟩ := h
  simp [sums]
  omega

theorem memFixedReports {n z : Nat} (hz : 5 ≤ z) (hn : z < n) (f : List Int) :
    f ∈ fixedReports n z ↔ f.head? = some (n : Int) ∧ LabelledMissing f z := by
  rw [← gapAtLabelled, fixedReports, List.mem_map]
  constructor
  · rintro ⟨s, hs, rfl⟩
    obtain ⟨ad, first⟩ := (fixedSumsSpec hz hn s).mp hs
    obtain ⟨w,g⟩ := decodeGap ad
    have pos := gapHead g
    rw [sumsDecode ad, first, Option.some.injEq] at pos
    have eq : w = (z : Int) := by omega
    exact eq ▸ g
  · intro g
    obtain ⟨ad, eq⟩ := encodeGap g
    exact ⟨sums f, (fixedSumsSpec hz hn _).mpr ⟨ad, gapHead g⟩, eq⟩

/-- For each feasible gap position 5 ≤ z < n, exactly choose(z,4)
    different labelled reports have that internal gap. -/
theorem fixedGapCount {n z : Nat} (hz : 5 ≤ z) (hn : z < n) :
    (fixedReports n z).Nodup ∧
    (∀ f, f ∈ fixedReports n z ↔ f.head? = some (n : Int) ∧ LabelledMissing f z) ∧
    (fixedReports n z).length = choose z 4 := by
  have d : (fixedSums z).Nodup :=
    List.Pairwise.map _ (fun a b ne e => ne (List.cons.inj e).2) (nodupSubsets z 4)
  refine ⟨nodupMapOn d (decode n) ?_, memFixedReports hz hn, ?_⟩
  · intro s hs
    exact sumsDecode ((fixedSumsSpec hz hn s).mp hs).1
  · rw [fixedReports, List.length_map, fixedSums, List.length_map, lengthSubsets]

end SurveyWidth.Count

#print axioms SurveyWidth.Count.gapAtLabelled
#print axioms SurveyWidth.Count.labelledCount
#print axioms SurveyWidth.Count.gapBounds
#print axioms SurveyWidth.Count.memFixedReports
#print axioms SurveyWidth.Count.fixedGapCount
