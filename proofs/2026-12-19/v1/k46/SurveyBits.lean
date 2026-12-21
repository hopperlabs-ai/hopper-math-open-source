import SurveyFlow

/-!
Binary surveys at labelled sites. A site carries one arbitrary Boolean vector.
The observed data include the number of sites, all singleton counts, and all
inclusive pair counts. Histogram equality ignores only the order of sites.
-/
namespace SurveyAffine
namespace Sites

variable {X Y I J : Type}

@[simp] theorem s_nil (f : X → Int) : sumOn [] f = 0 := rfl

@[simp] theorem s_cons (a : X) (l : List X) (f : X → Int) :
    sumOn (a::l) f = f a + sumOn l f := by simp [sumOn]

@[simp] theorem s_zero (l : List X) : sumOn l (fun _ => 0) = 0 := by
  induction l <;> simp_all

theorem s_eq (l : List X) {f g : X → Int} (h : ∀ x ∈ l, f x = g x) :
    sumOn l f = sumOn l g := by
  simp only [sumOn, List.map_congr_left h]

theorem s_all (l : List X) {f g : X → Int} (h : ∀ x, f x = g x) :
    sumOn l f = sumOn l g := by rw [funext h]

theorem s_map (l : List X) (g : X → Y) (f : Y → Int) :
    sumOn (l.map g) f = sumOn l (fun x => f (g x)) := by simp [sumOn,Function.comp_def]

theorem s_add (l : List X) (f g : X → Int) :
    sumOn l (fun x => f x + g x) = sumOn l f + sumOn l g := by
  induction l with
  | nil => simp
  | cons x l ih => simp only [s_cons, ih]; omega

theorem s_sub (l : List X) (f g : X → Int) :
    sumOn l (fun x => f x - g x) = sumOn l f - sumOn l g := by
  induction l with
  | nil => simp
  | cons x l ih => simp only [s_cons, ih]; omega

theorem s_mul (l : List X) (f : X → Int) (a : Int) :
    sumOn l (fun x => f x * a) = sumOn l f * a := by
  induction l <;> simp_all [Int.add_mul]

theorem s_scale (l : List X) (a : Int) (f : X → Int) :
    sumOn l (fun x => a * f x) = a * sumOn l f := by
  induction l <;> simp_all [Int.mul_add]

theorem s_swap (l : List X) (m : List Y) (g : X → Y → Int) :
    sumOn l (fun i => sumOn m (g i)) = sumOn m (fun j => sumOn l (fun i => g i j)) := by
  induction l with
  | nil => simp
  | cons i l ih => simp only [s_cons,ih,s_add]

theorem s_append (l m : List X) (g : X → Int) :
    sumOn (l ++ m) g = sumOn l g + sumOn m g := by
  induction l <;> simp_all [Int.add_assoc]

theorem s_flat (l : List X) (f : X → List Y) (g : Y → Int) :
    sumOn (l.flatMap f) g = sumOn l (fun x => sumOn (f x) g) := by
  induction l <;> simp_all [s_append]

theorem s_rep (n : Nat) (a : X) (g : X → Int) :
    sumOn (List.replicate n a) g = (n : Int) * g a := by
  induction n <;> simp_all [List.replicate_succ, Int.add_mul,Int.add_comm]

theorem s_one (l : List X) : sumOn l (fun _ => 1) = (l.length : Int) := by
  induction l <;> simp_all [Int.add_comm]

theorem s_nonneg (l : List X) {f : X → Int} (h : ∀ x ∈ l, 0 ≤ f x) :
    0 ≤ sumOn l f := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.forall_mem_cons] at h
    exact Int.add_nonneg h.1 (ih h.2)

theorem s_vanish (l : List X) {f : X → Int} (h : ∀ x ∈ l, 0 ≤ f x)
    (z : sumOn l f = 0) : ∀ x ∈ l, f x = 0 := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.forall_mem_cons] at h ⊢
    rw [s_cons] at z
    have := s_nonneg l h.2
    exact ⟨by omega, ih h.2 (by omega)⟩

theorem s_unique [DecidableEq X] (l : List X) (nd : l.Nodup) (full : ∀ x, x ∈ l)
    (x : X) (f : X → Int) : sumOn l (fun i => if i = x then f i else 0) = f x := by
  have aux (m : List X) (d : m.Nodup) :
      sumOn m (fun i => if i = x then f i else 0) = if x ∈ m then f x else 0 := by
    induction m with
    | nil => simp
    | cons a m ih =>
      rw [List.nodup_cons] at d
      rw [s_cons, ih d.2]
      by_cases e : a = x
      · subst a; simp [d.1]
      · simp [e, Ne.symm e]
  rw [aux l nd]
  simp [full x]

def hit (b : Bool) : Int := if b then 1 else 0

@[simp] theorem hit_f : hit false = 0 := rfl
@[simp] theorem hit_t : hit true = 1 := rfl
@[simp] theorem hit_not (b : Bool) : hit (!b) = 1 - hit b := by cases b <;> decide
@[simp] theorem hit_and (a b : Bool) : hit (a && b) = hit a * hit b := by cases a <;> cases b <;> decide
theorem hit_nonneg (b : Bool) : 0 ≤ hit b := by cases b <;> decide

theorem hit_count (l : List X) (p : X → Bool) :
    sumOn l (fun x => hit (p x)) = (l.countP p : Int) := by
  induction l with
  | nil => simp
  | cons a l ih => cases e : p a <;> simp [e,ih,Int.add_comm]

abbrev Site (I : Type) := I → Bool

def coord (i : I) (x : Site I) := hit (x i)
def joint (i j : I) (x : Site I) := coord i x * coord j x

structure Report (xs ys : List (Site I)) : Prop where
  frame : xs.length = ys.length
  one (i : I) : sumOn xs (coord i) = sumOn ys (coord i)
  two (i j : I) : sumOn xs (joint i j) = sumOn ys (joint i j)

theorem Report.iff_counts (xs ys : List (Site I)) :
    Report xs ys ↔
      xs.length = ys.length ∧
      (∀ i, xs.countP (fun x => x i) = ys.countP (fun x => x i)) ∧
      (∀ i j, xs.countP (fun x => x i && x j) = ys.countP (fun x => x i && x j)) := by
  have one (l : List (Site I)) (i : I) :
      sumOn l (coord i) = (l.countP (fun x => x i) : Int) := hit_count _ _
  have two (l : List (Site I)) (i j : I) :
      sumOn l (joint i j) = (l.countP (fun x => x i && x j) : Int) := by
    rw [← hit_count]
    exact s_all _ (fun x => (hit_and (x i) (x j)).symm)
  constructor
  · intro h
    refine ⟨h.frame, ?_, ?_⟩
    · simpa only [one,Int.ofNat_inj] using h.one
    · simpa only [two,Int.ofNat_inj] using h.two
  · rintro ⟨a,b,c⟩
    exact ⟨a,fun i => by rw [one,one,b],fun i j => by rw [two,two,c]⟩

variable {xs ys zs : List (Site I)}

theorem Report.refl (xs : List (Site I)) : Report xs xs := ⟨rfl,fun _ => rfl,fun _ _ => rfl⟩
theorem Report.symm (h : Report xs ys) : Report ys xs :=
  ⟨h.frame.symm,fun i => (h.one i).symm,fun i j => (h.two i j).symm⟩
theorem Report.trans (h : Report xs ys) (k : Report ys zs) : Report xs zs :=
  ⟨h.frame.trans k.frame,fun i => (h.one i).trans (k.one i),
   fun i j => (h.two i j).trans (k.two i j)⟩

def flip (p x : Site I) : Site I := fun i => if p i then !(x i) else x i

@[simp] theorem flip_twice (p x : Site I) : flip p (flip p x) = x := by
  funext i
  cases h : p i <;> simp [flip,h]

@[simp] theorem map_twice (p : Site I) (xs : List (Site I)) :
    (xs.map (flip p)).map (flip p) = xs := by
  simp [Function.comp_def]

theorem Report.flip (h : Report xs ys) (p : Site I) :
    Report (xs.map (Sites.flip p)) (ys.map (Sites.flip p)) := by
  have once (i) : sumOn xs (fun x => hit (x i)) = sumOn ys (fun x => hit (x i)) := h.one i
  have pair (i j) : sumOn xs (fun x => hit (x i) * hit (x j)) =
      sumOn ys (fun x => hit (x i) * hit (x j)) := h.two i j
  refine ⟨by simp [h.frame],?_,?_⟩
  · intro i
    cases pi : p i <;> simp [s_map,coord,Sites.flip,pi,s_one,s_sub,h.frame,once]
  · intro i j
    cases pi : p i <;> cases pj : p j <;>
      simp [s_map,joint,coord,Sites.flip,pi,pj,Int.sub_mul,Int.mul_sub,s_sub,s_one,h.frame,once,pair]

/-- Equality of all integer test sums. Single-pattern indicators recover the
    usual multiplicities, and the test formulation also commutes with maps. -/
def SameTable (xs ys : List (Site I)) : Prop := ∀ f, sumOn xs f = sumOn ys f

theorem SameTable.refl (xs : List (Site I)) : SameTable xs xs := fun _ => rfl
theorem SameTable.map (h : SameTable xs ys) (g : Site I → Site J) :
    SameTable (xs.map g) (ys.map g) := by
  intro f
  rw [s_map,s_map,h]

noncomputable def multiplicity (xs : List (Site I)) (p : Site I) : Nat := by
  classical
  exact xs.countP fun x => decide (x = p)

noncomputable def covered (xs : List (Site I)) := xs.length - multiplicity xs (fun _ => false)

theorem SameTable.count (h : SameTable xs ys) (p : Site I) :
    multiplicity xs p = multiplicity ys p := by
  classical
  have z := h (fun x => hit (decide (x = p)))
  rw [hit_count,hit_count] at z
  exact Int.ofNat_inj.mp z

theorem SameTable.covered (h : SameTable xs ys) : Sites.covered xs = Sites.covered ys := by
  have z := h (fun _ => 1)
  rw [s_one,s_one] at z
  unfold Sites.covered
  rw [h.count]
  omega

theorem count_flipped (p : Site I) (xs : List (Site I)) :
    multiplicity (xs.map (flip p)) (fun _ => false) = multiplicity xs p := by
  classical
  have e (x : Site I) : flip p x = (fun _ => false) ↔ x = p := by
    constructor
    · intro k
      funext i
      have := congrFun k i
      cases hp : p i <;> cases hx : x i <;> simp_all [flip]
    · rintro rfl; funext i; cases hi : x i <;> simp [flip,hi]
  unfold multiplicity
  simp [List.countP_map, Function.comp_def, e]

theorem multiplicity_le (xs : List (Site I)) (p : Site I) : multiplicity xs p ≤ xs.length := by
  unfold multiplicity
  exact List.countP_le_length

structure Pair (xs ys : List (Site I)) (gap : Nat) : Prop where
  report : Report xs ys
  disjoint : ∀ p ∈ xs, p ∉ ys
  upper : covered ys = ys.length
  lower : covered xs + gap = covered ys
  only (zs : List (Site I)) : Report xs zs → SameTable zs xs ∨ SameTable zs ys

theorem Pair.exact {gap : Nat} (w : Pair xs ys gap) (u : Nat) :
    (∃ zs, Report xs zs ∧ covered zs = u) ↔ u = covered xs ∨ u = covered ys := by
  constructor
  · rintro ⟨zs,h,rfl⟩
    exact (w.only zs h).imp SameTable.covered SameTable.covered
  · rintro (rfl | rfl)
    · exact ⟨_, Report.refl _, rfl⟩
    · exact ⟨_, w.report, rfl⟩

theorem disjoint_map {Y : Type} {f : Site I → Y} (inj : ∀ a b, f a = f b → a = b)
    (d : ∀ p ∈ xs, p ∉ ys) : ∀ q ∈ xs.map f, q ∉ ys.map f := by
  intro q h k
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp h
  obtain ⟨b,hb,eq⟩ := List.mem_map.mp k
  exact d a ha ((inj b a eq) ▸ hb)

theorem complement {gap : Nat} (p : Site I) (h : Report xs ys)
    (d : ∀ x ∈ xs, x ∉ ys)
    (u : ∀ zs, Report xs zs → SameTable zs xs ∨ SameTable zs ys)
    (w : multiplicity xs p = gap) (v : multiplicity ys p = 0) :
    Pair (xs.map (flip p)) (ys.map (flip p)) gap := by
  refine ⟨h.flip p, disjoint_map ?_ d, ?_, ?_, ?_⟩
  · intro a b e
    simpa only [flip_twice] using congrArg (flip p) e
  · simp [covered,count_flipped,v]
  · have := multiplicity_le xs p
    have := h.frame
    simp only [covered,List.length_map,count_flipped]
    omega
  · intro zs k
    have back := k.flip p
    rw [map_twice] at back
    rcases u _ back with z|z
    · left
      simpa only [map_twice] using z.map (flip p)
    · right
      simpa only [map_twice] using z.map (flip p)

end Sites
open Sites

/-- A report on exactly m named binary surveys with two disjoint histograms
    whose union sizes differ by the stated step. -/
def HasStep (m gap : Nat) : Prop :=
  ∃ (I : Type) (names : List I) (xs ys : List (Site I)),
    names.Nodup ∧ (∀ i, i ∈ names) ∧ names.length = m ∧ Pair xs ys gap

end SurveyAffine

#print axioms SurveyAffine.Sites.Report.iff_counts
#print axioms SurveyAffine.Sites.Report.flip
#print axioms SurveyAffine.Sites.SameTable.count
#print axioms SurveyAffine.Sites.Pair.exact

/-! Extending a report by any number of empty surveys preserves its two tables. -/
namespace SurveyAffine
namespace Sites

variable {I : Type} {xs ys : List (Site I)} {n : Nat}

def padSite (n : Nat) (x : Site I) : Site (I ⊕ Fin n)
  | .inl i => x i
  | .inr _ => false

def restrictSite (x : Site (I ⊕ Fin n)) : Site I := fun i => x (.inl i)

theorem pad_inj (a b : Site I) (e : padSite n a = padSite n b) : a = b :=
  congrArg restrictSite e

theorem pad_covered (n : Nat) (xs : List (Site I)) :
    covered (xs.map (padSite n)) = covered xs := by
  have e (x : Site I) : padSite n x = (fun _ => false) ↔ x = (fun _ => false) := by
    constructor
    · exact fun h => congrArg restrictSite h
    · rintro rfl; funext i; cases i <;> rfl
  classical
  have b (x : Site I) :
      decide (padSite n x = (fun _ => false)) = decide (x = (fun _ => false)) := by
    apply Bool.eq_iff_iff.mpr
    rw [decide_eq_true_eq,decide_eq_true_eq]
    exact e x
  simp only [covered,multiplicity,List.countP_map,Function.comp_def,b,List.length_map]

theorem Report.pad (h : Report xs ys) (n : Nat) :
    Report (xs.map (padSite n)) (ys.map (padSite n)) := by
  refine ⟨by simp [h.frame],?_,?_⟩
  · intro i
    rw [s_map,s_map]
    cases i with
    | inl i => exact h.one i
    | inr j => simp [coord,padSite]
  · intro i j
    rw [s_map,s_map]
    cases i <;> cases j
    · exact h.two _ _
    all_goals simp [joint,coord,padSite]

theorem Report.restrict {zs : List (Site (I ⊕ Fin n))}
    (h : Report (xs.map (padSite n)) zs) :
    Report xs (zs.map restrictSite) ∧ (zs.map restrictSite).map (padSite n) = zs := by
  have zero (j : Fin n) : ∀ z ∈ zs, z (.inr j) = false := by
    have hz := (h.one (.inr j)).symm
    simp only [s_map,coord,padSite,hit_f,s_zero] at hz
    intro z zmem
    have := s_vanish zs (fun x _ => hit_nonneg (x (.inr j))) hz z zmem
    cases e : z (.inr j) <;> simp_all only [hit_t,Int.one_ne_zero]
  refine ⟨⟨by simpa using h.frame,?_,?_⟩,?_⟩
  · intro i
    have := h.one (.inl i)
    rw [s_map] at this ⊢
    exact this
  · intro i j
    have := h.two (.inl i) (.inl j)
    rw [s_map] at this ⊢
    exact this
  · rw [List.map_map]
    calc
      _ = zs.map id := by
        apply List.map_congr_left
        intro z hz
        funext i
        cases i with
        | inl _ => rfl
        | inr j => exact (zero j z hz).symm
      _ = _ := List.map_id _

theorem Pair.pad {gap : Nat} (p : Pair xs ys gap) (n : Nat) :
    Pair (xs.map (padSite n)) (ys.map (padSite n)) gap := by
  refine ⟨p.report.pad n,disjoint_map pad_inj p.disjoint,
    by rw [pad_covered,List.length_map,p.upper],by rw [pad_covered,pad_covered,p.lower],?_⟩
  intro zs h
  obtain ⟨hr,he⟩ := h.restrict
  rcases p.only _ hr with a|a
  · left
    simpa only [he] using a.map (padSite n)
  · right
    simpa only [he] using a.map (padSite n)

end Sites
open Sites

theorem HasStep.pad {m n gap : Nat} (s : HasStep m gap) (h : m ≤ n) : HasStep n gap := by
  obtain ⟨I,names,xs,ys,nd,full,e,p⟩ := s
  refine ⟨I ⊕ Fin (n-m),names.map Sum.inl ++ (List.finRange (n-m)).map Sum.inr,
    _,_,?_,?_,?_,p.pad (n-m)⟩
  · rw [List.nodup_append]
    refine ⟨List.Pairwise.map _ (fun _ _ neq he => neq (Sum.inl.inj he)) nd,
      List.Pairwise.map _ (fun _ _ neq he => neq (Sum.inr.inj he)) (List.nodup_finRange _),?_⟩
    simp
  · intro i; cases i <;> simp [full,List.mem_finRange]
  · simp [e]; omega

end SurveyAffine

#print axioms SurveyAffine.Sites.Report.restrict
#print axioms SurveyAffine.HasStep.pad

/-! Complete bipartite margins. Equality here is equality of the four
    cell counts on every edge. A move may remove and insert arbitrary lists
    of at most D sites and permute the sites before and after. -/
namespace SurveyAffine.Bipartite
open Sites
variable {I J : Type} {D gap : Nat}

abbrev Dual (I J : Type) := Site I × Site J

def duplicate (x : Site I) : Dual I I := (x,x)

def cell (i : I) (j : J) (a b : Bool) (x : Dual I J) : Bool :=
  (x.1 i == a) && (x.2 j == b)

def Edges (us vs : List (Dual I J)) : Prop :=
  ∀ (i : I) (j : J) (a b : Bool), us.countP (cell i j a b) = vs.countP (cell i j a b)

variable {us vs ws : List (Dual I J)}

theorem Edges.trans (h : Edges us vs) (e : Edges vs ws) : Edges us ws :=
  fun i j a b => (h i j a b).trans (e i j a b)

/-- A degree bound on actual replacements, with arbitrary unchanged sites. -/
structure Move (D : Nat) (us vs : List (Dual I J)) : Prop where
  same : Edges us vs
  replace : ∃ old new kept, old.length ≤ D ∧ new.length ≤ D ∧
    us.Perm (old ++ kept) ∧ vs.Perm (new ++ kept)

inductive Path (D : Nat) (us : List (Dual I J)) : List (Dual I J) → Prop where
  | stay : Path D us us
  | step {v w} : Path D us v → Move D v w → Path D us w

end SurveyAffine.Bipartite
