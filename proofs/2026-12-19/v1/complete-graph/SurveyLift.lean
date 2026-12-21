import SurveyBits

/-!
Recovering the allowed form of every site from ordinary one- and two-survey
counts. No hypothesis about the support of a competing table is imposed.
-/

namespace SurveyAffine
namespace Sites
variable {I J : Type} {xs ys : List (Site I)}

theorem transfer {f : Site I → Int} (same : sumOn xs f = sumOn ys f)
    (nn : ∀ y ∈ ys, 0 ≤ f y) (zero : ∀ x ∈ xs, f x = 0) : ∀ y ∈ ys, f y = 0 := by
  apply s_vanish _ nn
  rw [← same]
  exact (s_eq xs (g := fun _ => 0) zero).trans (s_zero _)

theorem Report.forbidden (h : Report xs ys) (i j : I)
    (no : ∀ x ∈ xs, x i = true → x j = true → False) :
    ∀ y ∈ ys, y i = true → y j = true → False := by
  have z := transfer (h.two i j) (fun y _ => Int.mul_nonneg (hit_nonneg _) (hit_nonneg _)) (by
    intro x hx
    have := no x hx
    cases a : x i <;> cases b : x j <;> simp [joint,coord,a,b]
    exact this a b)
  intro y hy a b
  have := z y hy
  simp [joint,coord,a,b] at this

section Hot
variable [DecidableEq J]

def Hot (s : J → I) (x : Site I) : Prop := ∃ j, ∀ i, x (s i) = decide (i = j)

def load (s : J → I) (l : List J) (x : Site I) := sumOn l (fun j => coord (s j) x)

theorem Hot.load_one {s : J → I} {x : Site I} (h : Hot s x)
    (l : List J) (nd : l.Nodup) (full : ∀ i, i ∈ l) : load s l x = 1 := by
  obtain ⟨j,hj⟩ := h
  unfold load
  rw [s_all l (g := fun i => if i = j then (1 : Int) else 0) (by
    intro i; by_cases e : i = j <;> simp [coord,hj,e])]
  exact s_unique l nd full j (fun _ => 1)

/-- Zero off-diagonal overlaps give at most one active coordinate. Their total
    incidence count, equal to the number of sites, gives at least one. -/
theorem Report.hot (h : Report xs ys) (s : J → I) (l : List J)
    (nd : l.Nodup) (full : ∀ i, i ∈ l) (good : ∀ x ∈ xs, Hot s x) :
    ∀ y ∈ ys, Hot s y := by
  have pick (y) (hy : y ∈ ys) (j) (hj : y (s j) = true) : Hot s y := by
    refine ⟨j,fun i => ?_⟩
    by_cases e : i = j
    · simp [e,hj]
    have f : y (s i) ≠ true := by
      refine h.forbidden (s j) (s i) ?_ y hy hj
      intro x hx a b
      obtain ⟨k,hk⟩ := good x hx
      simp only [hk,decide_eq_true_eq] at a b
      exact e (b.trans a.symm)
    simp [e,Bool.eq_false_iff.mpr f]
  have dich (y) (hy : y ∈ ys) : Hot s y ∨ load s l y = 0 := by
    by_cases a : ∃ j, y (s j) = true
    · obtain ⟨j,hj⟩ := a
      exact Or.inl (pick y hy j hj)
    right
    have z (i) : y (s i) = false := Bool.eq_false_iff.mpr (fun b => a ⟨i,b⟩)
    simp [load,coord,z]
  have same : sumOn xs (fun x => 1 - load s l x) = sumOn ys (fun y => 1 - load s l y) := by
    rw [s_sub,s_sub,s_one,s_one,h.frame]
    unfold load
    rw [s_swap xs l, s_swap ys l]
    simp only [h.one]
  have z := transfer same (by
    intro y hy
    rcases dich y hy with b|b
    · rw [b.load_one l nd full]; decide
    · rw [b]; decide) (fun x hx => by rw [(good x hx).load_one l nd full]; omega)
  intro y hy
  rcases dich y hy with b|b
  · exact b
  · have := z y hy
    omega

end Hot

/-- A key bit is bounded by the tag at every site. On each named column,
    the two key–column and tag–column intersections distinguish either
    equality with the tag or a forced zero. -/
theorem Report.gate (h : Report xs ys) (z t b : I) (a : Bool)
    (sub : ∀ x ∈ xs, coord z x ≤ coord t x)
    (law : ∀ x ∈ xs, x b = true → x z = (x t && a)) :
    ∀ y ∈ ys, y b = true → y z = (y t && a) := by
  cases a with
  | false =>
    have no := h.forbidden b z (by
      intro x hx xb xz
      have := law x hx xb
      simp [xz] at this)
    intro y hy yb
    simpa only [Bool.and_false] using Bool.eq_false_iff.mpr (no y hy yb)
  | true =>
    have same : sumOn xs (fun x => coord z x - joint z t x) =
        sumOn ys (fun x => coord z x - joint z t x) := by rw [s_sub,s_sub,h.one,h.two]
    have z0 := transfer same (by
      intro y _
      cases ez : y z <;> cases et : y t <;> simp [joint,coord,ez,et]) (by
      intro x hx
      have a := sub x hx
      cases ez : x z <;> cases et : x t <;> simp [joint,coord,ez,et] at a ⊢)
    have same' : sumOn xs (fun x => joint b t x - joint b z x) =
        sumOn ys (fun x => joint b t x - joint b z x) := by rw [s_sub,s_sub,h.two,h.two]
    have z1 := transfer same' (by
      intro y hy
      have a := z0 y hy
      cases eb : y b <;> cases ez : y z <;> cases et : y t <;>
        simp [joint,coord,ez,et,eb] at a ⊢) (by
      intro x hx
      cases eb : x b with
      | false => simp [joint,coord,eb]
      | true => simp [joint,coord,eb,law x hx eb])
    intro y hy yb
    have a := z1 y hy
    cases ez : y z <;> cases et : y t <;> simp [joint,coord,ez,et,yb] at a ⊢

end Sites

namespace Network
open Sites

/-- Disjoint coordinate names for the two one-hot groups, the switching tag
    and all gated column bits. -/
inductive Name (R B K : Type)
  | row (r : R)
  | col (b : B)
  | tag
  | key (k : K)

open Name
variable {R B K : Type} (D : Network R B K)

def names : List (Name R B K) :=
  D.rows.map row ++ D.cols.map col ++ [tag] ++ D.keys.map key

theorem names_length : D.names.length = D.size := by simp [names,size]; omega

theorem names_full (i : Name R B K) : i ∈ D.names := by
  cases i <;> simp [names,D.rowAll,D.colAll,D.keyAll]

theorem names_nodup : D.names.Nodup := by
  have r : (D.rows.map (row (B := B) (K := K))).Nodup :=
    List.Pairwise.map _ (fun _ _ neq he => neq (row.inj he)) D.rowNd
  have c : (D.cols.map (col (R := R) (K := K))).Nodup :=
    List.Pairwise.map _ (fun _ _ neq he => neq (col.inj he)) D.colNd
  have k : (D.keys.map (key (R := R) (B := B))).Nodup :=
    List.Pairwise.map _ (fun _ _ neq he => neq (key.inj he)) D.keyNd
  simp [names,List.nodup_append,r,c,k]
  grind

abbrev Flag (R B K : Type) := Site (Name R B K)

variable [DecidableEq R] [DecidableEq B]

def encode (r : R) (b : B) (t : Bool) : Flag R B K
  | row i => decide (i = r)
  | col j => decide (j = b)
  | tag => t
  | key k => t && D.bit k b

def Shaped (xs : List (Flag R B K)) : Prop :=
  ∀ x ∈ xs, ∃ r b t, x = D.encode r b t

variable {D} {xs ys : List (Flag R B K)}

/-- Any list giving the same report has the same allowed form at every site.
    The restriction on which row–column cells can be nonempty follows later
    from the row–column counts. -/
theorem Shaped.transfer (s : D.Shaped xs) (h : Report xs ys) : D.Shaped ys := by
  have hr := h.hot row D.rows D.rowNd D.rowAll (by
    intro x hx; obtain ⟨r,b,t,rfl⟩ := s x hx; exact ⟨r,fun _ => rfl⟩)
  have hc := h.hot col D.cols D.colNd D.colAll (by
    intro x hx; obtain ⟨r,b,t,rfl⟩ := s x hx; exact ⟨b,fun _ => rfl⟩)
  intro y hy
  obtain ⟨r,er⟩ := hr y hy
  obtain ⟨b,eb⟩ := hc y hy
  refine ⟨r,b,y tag,?_⟩
  funext i
  cases i with
  | row i => exact er i
  | col j => exact eb j
  | tag => rfl
  | key k =>
    refine h.gate (key k) tag (col b) (D.bit k b) ?_ ?_ y hy (by simp [eb])
    · intro x hx
      obtain ⟨i,j,t,rfl⟩ := s x hx
      cases t <;> cases eq : D.bit k j <;> simp [coord,encode,eq]
    · intro x hx
      obtain ⟨i,j,t,rfl⟩ := s x hx
      simp only [encode,decide_eq_true_eq]
      rintro rfl; rfl

end Network
end SurveyAffine

#print axioms SurveyAffine.Sites.Report.hot
#print axioms SurveyAffine.Sites.Report.gate
#print axioms SurveyAffine.Network.names_nodup
#print axioms SurveyAffine.Network.Shaped.transfer

/-!
For an encoded table the two tag counts at a row–column cell have a fixed
sum. Their opposite changes parameterize differences of arbitrary statistic
sums. Everything here is over integers, with explicit lists witnessing
nonnegative histograms.
-/
namespace SurveyAffine
open Sites
namespace Network
open Name
variable {R B K : Type} (D : Network R B K)

theorem select_only {X : Type} [DecidableEq X] (l : List X) (nd : l.Nodup)
    (full : ∀ i, i ∈ l) (x : X) (f : X → Int) (z : ∀ i, i ≠ x → f i = 0) :
    sumOn l f = f x := by
  rw [← s_unique l nd full x f]
  apply s_all
  intro i
  by_cases e : i = x <;> simp [e,z]

/-- A triple count is used only to parameterize the possible tables,
    never as a reported observation. -/
def test (r : R) (b : B) (t : Bool) (x : Flag R B K) : Int :=
  joint (row r) (col b) x * hit (decide (x tag = t))

def mass (xs : List (Flag R B K)) (r : R) (b : B) (t : Bool) : Int :=
  sumOn xs (test r b t)

theorem test_nonneg (r : R) (b : B) (t : Bool) (x : Flag R B K) : 0 ≤ test r b t x :=
  Int.mul_nonneg (Int.mul_nonneg (hit_nonneg _) (hit_nonneg _)) (hit_nonneg _)

theorem mass_nonneg (xs : List (Flag R B K)) (r : R) (b : B) (t : Bool) :
    0 ≤ mass xs r b t := s_nonneg xs (fun x _ => test_nonneg _ _ _ x)

theorem mass_total (xs : List (Flag R B K)) (r : R) (b : B) :
    mass xs r b true + mass xs r b false = sumOn xs (joint (row r) (col b)) := by
  unfold mass
  rw [← s_add]
  apply s_all
  intro x
  cases e : x tag <;> simp [test,e]

variable [DecidableEq R] [DecidableEq B]

theorem test_encode (r i : R) (b j : B) (t u : Bool) :
    test r b t (D.encode i j u) = if i = r ∧ j = b ∧ u = t then 1 else 0 := by
  by_cases er : i = r
  · by_cases eb : j = b
    · by_cases et : u = t <;> simp [test,joint,coord,encode,er,eb,et]
    · simp [test,joint,coord,encode,Ne.symm eb,eb]
  · simp [test,joint,coord,encode,Ne.symm er,er]

theorem encode_inj (i r : R) (j b : B) (u t : Bool) :
    D.encode i j u = D.encode r b t ↔ i = r ∧ j = b ∧ u = t := by
  constructor
  · intro e
    have a := congrFun e (row i)
    have c := congrFun e (col j)
    simp [encode] at a c
    exact ⟨a,c,congrFun e tag⟩
  · rintro ⟨rfl,rfl,rfl⟩; rfl

theorem select_cell (r : R) (b : B) (f : R → B → Int)
    (z : ∀ i j, (i ≠ r ∨ j ≠ b) → f i j = 0) :
    sumOn D.rows (fun i => sumOn D.cols (f i)) = f r b := by
  rw [select_only D.rows D.rowNd D.rowAll r]
  · exact select_only D.cols D.colNd D.colAll b _ (fun j ne => z _ j (.inr ne))
  · intro i ne
    rw [s_all _ (g := fun _ => 0) (fun j => z i j (.inl ne)),s_zero]

/-- The list position labels a site. A value v contributes v sites of tag
    true when positive and −v sites of tag false when negative. -/
def realize (v : R → B → Int) : List (Flag R B K) :=
  D.rows.flatMap fun r => D.cols.flatMap fun b =>
    List.replicate (v r b).toNat (D.encode r b true) ++
    List.replicate (-v r b).toNat (D.encode r b false)

theorem realized (v : R → B → Int) : D.Shaped (D.realize v) := by
  intro x hx
  obtain ⟨r,_,hr⟩ := List.mem_flatMap.mp hx
  obtain ⟨b,_,hb⟩ := List.mem_flatMap.mp hr
  rcases List.mem_append.mp hb with a | a
  · exact ⟨r,b,true,(List.mem_replicate.mp a).2⟩
  · exact ⟨r,b,false,(List.mem_replicate.mp a).2⟩

theorem realized_mass (v : R → B → Int) (r : R) (b : B) (t : Bool) :
    mass (D.realize v) r b t = if t then (v r b).toNat else (-v r b).toNat := by
  simp only [mass,realize,s_flat,s_append,s_rep,D.test_encode]
  rw [D.select_cell r b]
  · cases t <;> simp
  · rintro i j (ne|ne) <;> simp [ne]

variable {D} {xs ys : List (Flag R B K)}

theorem Shaped.mass_count (s : D.Shaped xs) (r : R) (b : B) (t : Bool) :
    mass xs r b t = (multiplicity xs (D.encode r b t) : Int) := by
  classical
  unfold mass multiplicity
  rw [← hit_count]
  apply s_eq
  intro x hx
  obtain ⟨i,j,u,rfl⟩ := s x hx
  rw [D.test_encode]
  by_cases a : i = r ∧ j = b ∧ u = t
  · simp [a]
  · simp [a,show D.encode i j u ≠ D.encode r b t from mt (D.encode_inj ..).mp a]

theorem Shaped.evaluate (s : D.Shaped xs) (f : Flag R B K → Int) :
    sumOn xs f = sumOn D.rows (fun r => sumOn D.cols (fun b =>
      mass xs r b true * f (D.encode r b true) +
      mass xs r b false * f (D.encode r b false))) := by
  simp only [mass,← s_mul,← s_add]
  simp only [s_swap D.cols xs]
  rw [s_swap D.rows xs]
  apply s_eq
  intro x hx
  obtain ⟨r,b,t,rfl⟩ := s x hx
  rw [D.select_cell r b]
  · cases t <;> simp [D.test_encode]
  · rintro i j (ne|ne) <;> simp [D.test_encode,Ne.symm ne]

omit [DecidableEq R] [DecidableEq B] in
theorem at_member {r : R} {b : B} {t : Bool} {x : Flag R B K}
    (h : x ∈ xs) (e : test r b t x = 1) : mass xs r b t ≠ 0 := by
  intro hz
  have := s_vanish xs (fun y _ => test_nonneg r b t y) hz x h
  omega

theorem realized_disjoint (D : Network R B K) (v : R → B → Int) :
    ∀ x ∈ D.realize v, x ∉ D.realize (fun r b => -v r b) := by
  intro x a c
  obtain ⟨r,b,t,rfl⟩ := D.realized v x a
  have e : test r b t (D.encode r b t) = 1 := by simp [D.test_encode]
  have p := at_member a e
  have q := at_member c e
  rw [D.realized_mass] at p q
  cases t <;> simp only [ite_true,Bool.false_eq_true,ite_false] at p q <;> omega

omit [DecidableEq R] [DecidableEq B] in
theorem switch {xs ys : List (Flag R B K)} (h : Report xs ys) (r : R) (b : B) :
    mass ys r b false - mass xs r b false = -(mass ys r b true - mass xs r b true) := by
  have := h.two (row r) (col b)
  rw [← mass_total,← mass_total] at this
  omega

def Change (xs ys : List (Flag R B K)) (g : R → B → Int) : Prop :=
  (∀ r b, mass ys r b true - mass xs r b true = g r b) ∧
  (∀ r b, mass ys r b false - mass xs r b false = -g r b)

theorem realized_change (D : Network R B K) (v : R → B → Int) :
    Change (D.realize (fun r b => -v r b)) (D.realize v) v := by
  constructor <;> intro r b <;> simp only [D.realized_mass,ite_true,Bool.false_eq_true,ite_false] <;>
    omega

variable (D)

def variation (g : R → B → Int) (f : Flag R B K → Int) : Int :=
  sumOn D.rows (fun r => sumOn D.cols (fun b =>
    g r b * (f (D.encode r b true) - f (D.encode r b false))))

variable {D} {g : R → B → Int}

theorem Change.evaluate (h : Change xs ys g) (s : D.Shaped xs) (t : D.Shaped ys)
    (f : Flag R B K → Int) :
    sumOn ys f - sumOn xs f = D.variation g f := by
  rw [s.evaluate f,t.evaluate f,variation]
  simp only [← s_sub]
  apply s_all
  intro r
  apply s_all
  intro b
  have a := h.1 r b
  have c := h.2 r b
  grind

theorem Change.same (h : Change xs ys (fun _ _ => 0)) (s : D.Shaped xs) (t : D.Shaped ys) :
    SameTable ys xs := by
  intro f
  have z := h.evaluate s t f
  simp [variation] at z
  omega

end Network
end SurveyAffine

#print axioms SurveyAffine.Network.realized_mass
#print axioms SurveyAffine.Network.Shaped.mass_count
#print axioms SurveyAffine.Network.Shaped.evaluate
#print axioms SurveyAffine.Network.realized_disjoint
#print axioms SurveyAffine.Network.Change.evaluate

/-!
The report equations for changes are exactly those needed by the flow.
Arbitrary joint counts involving no row indicator depend only on the column
and tag, so no unverified higher-order statistic enters the argument.
-/
namespace SurveyAffine
open Sites
namespace Network
open Name
variable {R B K : Type} (D : Network R B K) [DecidableEq R] [DecidableEq B]

theorem row_tag (g : R → B → Int) (r : R) :
    D.variation g (joint (row r) tag) = sumOn D.cols (g r) := by
  unfold variation
  rw [select_only D.rows D.rowNd D.rowAll r]
  · simp [joint,coord,encode]
  · intro i ne; simp [joint,coord,encode,Ne.symm ne]

theorem row_key (g : R → B → Int) (r : R) (k : K) :
    D.variation g (joint (row r) (key k)) = sumOn D.cols (fun b =>
      if D.bit k b then g r b else 0) := by
  unfold variation
  rw [select_only D.rows D.rowNd D.rowAll r]
  · apply s_all
    intro b; cases e : D.bit k b <;> simp [joint,coord,encode,e]
  · intro i ne; simp [joint,coord,encode,Ne.symm ne]

theorem col_tag (g : R → B → Int) (b : B) :
    D.variation g (joint (col b) tag) = sumOn D.rows (fun r => g r b) := by
  unfold variation
  rw [s_swap D.rows D.cols,select_only D.cols D.colNd D.colAll b]
  · simp [joint,coord,encode]
  · intro j ne; simp [joint,coord,encode,Ne.symm ne]

variable {D} {g : R → B → Int} {xs ys : List (Flag R B K)}

theorem Flow.by_row (h : D.Flow g) (r : R) (j : Name R B K) :
    D.variation g (joint (Name.row r) j) = 0 := by
  cases j with
  | row i => simp [variation,joint,coord,encode]
  | col b => simp [variation,joint,coord,encode]
  | tag => exact (D.row_tag g r).trans (h.row r).1
  | key k => exact (D.row_key g r k).trans ((h.row r).2 k)

theorem Flow.by_col (h : D.Flow g) (r₀ : R) (f : Flag R B K → Int)
    (a : ∀ r b t, f (D.encode r b t) = f (D.encode r₀ b t)) :
    D.variation g f = 0 := by
  unfold variation
  rw [s_swap D.rows D.cols]
  apply (s_all _ (g := fun _ => 0) ?_).trans (s_zero _)
  intro b
  have c (r) : g r b * (f (D.encode r b true) - f (D.encode r b false)) =
      g r b * (f (D.encode r₀ b true) - f (D.encode r₀ b false)) := by
    rw [a r b true,a r b false]
  rw [s_all _ c,s_mul,h.col,Int.zero_mul]

theorem Flow.pair (h : D.Flow g) (r₀ : R) (i j : Name R B K) :
    D.variation g (joint i j) = 0 := by
  have comm (a b : Name R B K) : joint a b = joint b a :=
    funext fun _ => Int.mul_comm _ _
  have free (a : Name R B K)
      (q : ∀ r b t, coord a (D.encode r b t) = coord a (D.encode r₀ b t)) :
      D.variation g (joint a j) = 0 := by
    cases j with
    | row r => rw [comm]; exact h.by_row _ _
    | _ =>
      refine h.by_col r₀ _ ?_
      intro r b t
      unfold joint
      rw [q r b t]
      rfl
  cases i with
  | row r => exact h.by_row _ _
  | _ => exact free _ (fun _ _ _ => rfl)

/-- All pair counts agree, and the diagonal yields the singleton counts.
    The constant statistic recovers the number of sites. -/
theorem Flow.report (h : D.Flow g) (r₀ : R) (s : D.Shaped xs) (t : D.Shaped ys)
    (c : Change xs ys g) : Report xs ys := by
  have two (i j : Name R B K) : sumOn xs (joint i j) = sumOn ys (joint i j) := by
    have p := c.evaluate s t (joint i j)
    rw [h.pair r₀] at p
    omega
  refine ⟨?_,?_,two⟩
  · have p := c.evaluate s t (fun _ => 1)
    simp [variation,s_one] at p
    omega
  · intro i
    have eq : coord i = joint i i := by
      funext x; cases e : x i <;> simp [coord,joint,e]
    rw [eq]
    exact two _ _

/-- The support restriction concerns the exhibited input only. The output
    counts on a forbidden cell must vanish because their sum is observed. -/
theorem flow_of_report (s : D.Shaped xs) (h : Report xs ys)
    (z : ∀ r b, ¬D.admit r b → mass xs r b true + mass xs r b false = 0)
    (c : Change xs ys g) : D.Flow g := by
  have t := s.transfer h
  have zero (i j : Name R B K) : D.variation g (joint i j) = 0 := by
    rw [← c.evaluate s t,h.two,Int.sub_self]
  refine ⟨?_,?_,?_⟩
  · intro r b ne
    have a := z r b ne
    have y : mass ys r b true + mass ys r b false = 0 := by
      rw [mass_total,← h.two,← mass_total]
      exact a
    have := mass_nonneg xs r b true
    have := mass_nonneg xs r b false
    have := mass_nonneg ys r b true
    have := mass_nonneg ys r b false
    have := c.1 r b
    omega
  · intro r
    exact ⟨(D.row_tag g r).symm.trans (zero _ _),
      fun k => (D.row_key g r k).symm.trans (zero _ _)⟩
  · intro b
    exact (D.col_tag g b).symm.trans (zero _ _)

end Network
end SurveyAffine

#print axioms SurveyAffine.Network.Flow.report
#print axioms SurveyAffine.Network.flow_of_report

/-!
A primitive one-dimensional network produces exactly two multiplicity tables
under a pure binary report. Each positive or negative entry is realized by
that many list positions. A coordinatewise complement sends the desired
terminal pattern to the empty pattern, exposing the step in the union.
-/
namespace SurveyAffine
open Sites
namespace Network.Witness
variable {R B K : Type} {D : Network R B K} {gap : Nat} (w : D.Witness gap)

section Construction
variable [DecidableEq R] [DecidableEq B]

def plus := D.realize w.val
def minus := D.realize (fun r b => -w.val r b)

theorem plus_shape : D.Shaped w.plus := D.realized _
theorem minus_shape : D.Shaped w.minus := D.realized _

theorem report : Report w.minus w.plus :=
  w.flow.report w.r₀ w.minus_shape w.plus_shape (D.realized_change w.val)

theorem disjoint : ∀ x ∈ w.plus, x ∉ w.minus := D.realized_disjoint w.val

/-- At the unit cell there is exactly one site, so its change of tag is
    either zero or one. The primitive flow then fixes every other cell. -/
theorem only (zs : List (Flag R B K)) (h : Report w.minus zs) :
    SameTable zs w.minus ∨ SameTable zs w.plus := by
  let g (r : R) (b : B) := mass zs r b true - mass w.minus r b true
  have c : Change w.minus zs g := ⟨fun _ _ => rfl,switch h⟩
  have f : D.Flow g := flow_of_report w.minus_shape h (by
    intro r b bad
    simp [minus,D.realized_mass,w.flow.supported r b bad]) c
  have s := w.minus_shape.transfer h
  have p : g w.r₀ w.b₀ = 0 ∨ g w.r₀ w.b₀ = 1 := by
    have a := mass_nonneg zs w.r₀ w.b₀ true
    have b := mass_nonneg zs w.r₀ w.b₀ false
    have u := c.1 w.r₀ w.b₀
    have v := c.2 w.r₀ w.b₀
    simp [minus,D.realized_mass,w.unit] at u v
    omega
  rcases p with zero|one
  · have e : g = fun _ _ => 0 := by
      funext r b; rw [w.unique g f,zero,Int.zero_mul]
    rw [e] at c
    exact Or.inl (c.same w.minus_shape s)
  · have e : g = w.val := by
      funext r b; rw [w.unique g f,one,Int.one_mul]
    rw [e] at c
    right
    intro test
    have a := c.evaluate w.minus_shape s test
    have b := (D.realized_change w.val).evaluate w.minus_shape w.plus_shape test
    change sumOn w.plus test - sumOn w.minus test = D.variation w.val test at b
    omega

def focus := D.encode w.r₁ w.b₁ false

theorem focus_counts :
    multiplicity w.minus w.focus = (w.val w.r₁ w.b₁).toNat ∧
    multiplicity w.plus w.focus = (-w.val w.r₁ w.b₁).toNat := by
  have m := w.minus_shape.mass_count w.r₁ w.b₁ false
  have p := w.plus_shape.mass_count w.r₁ w.b₁ false
  change mass (D.realize _) _ _ _ = (multiplicity w.minus w.focus : Int) at m
  change mass (D.realize _) _ _ _ = (multiplicity w.plus w.focus : Int) at p
  rw [D.realized_mass] at m p
  simp only [Bool.false_eq_true,ite_false] at m p
  omega

theorem complemented (positive : 0 < gap) :
    Pair (w.minus.map (flip w.focus)) (w.plus.map (flip w.focus)) gap ∨
    Pair (w.plus.map (flip w.focus)) (w.minus.map (flip w.focus)) gap := by
  obtain ⟨m,p⟩ := w.focus_counts
  have := w.terminal
  have sign : 0 < w.val w.r₁ w.b₁ ∨ w.val w.r₁ w.b₁ < 0 := by omega
  rcases sign with pos|neg
  · left
    exact complement w.focus w.report (fun x a b => w.disjoint x b a) w.only
      (by omega) (by omega)
  · right
    exact complement w.focus w.report.symm w.disjoint
      (fun zs h => (w.only zs (w.report.trans h)).symm) (by omega) (by omega)

end Construction

/-- Binary lift, with no support, rank or genericity assumptions on a
    competing table. The index count includes both full one-hot groups. -/
theorem binary (w : D.Witness gap) (positive : 0 < gap) : HasStep D.size gap := by
  classical
  rcases w.complemented positive with h|h <;>
    exact ⟨_,D.names,_,_,D.names_nodup,D.names_full,D.names_length,h⟩

end Network.Witness
end SurveyAffine

#print axioms SurveyAffine.Network.Witness.report
#print axioms SurveyAffine.Network.Witness.only
#print axioms SurveyAffine.Network.Witness.focus_counts
#print axioms SurveyAffine.Network.Witness.complemented
#print axioms SurveyAffine.Network.Witness.binary
