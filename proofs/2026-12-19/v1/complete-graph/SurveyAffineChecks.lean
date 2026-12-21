import SurveyLift
import SurveyStages
import SurveyBlocks

namespace SurveyAffine.Bipartite
open Sites
variable {I : Type} {D gap : Nat} {xs ys : List (Site I)} {us vs : List (Dual I I)}

private theorem sum_cell (i j : I) (a b : Bool) (l : List (Site I)) :
    ((l.map duplicate).countP (cell i j a b) : Int) =
      sumOn l (fun x => hit (x i == a) * hit (x j == b)) := by
  rw [← hit_count,s_map]
  simp only [cell,duplicate,hit_and]

private theorem marginals (i j : I) (l : List (Site I)) :
    let c := fun a b => (l.map duplicate).countP (cell i j a b)
    l.length = c false false + c false true + c true false + c true true := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    dsimp at *
    simp only [List.map_cons,List.countP_cons]
    cases hi : x i <;> cases hj : x j <;> simp [duplicate,cell,hi,hj] at * <;> omega

theorem duplicate_edges (h : Report xs ys) :
    Edges (xs.map duplicate) (ys.map duplicate) := by
  intro i j a b
  apply Int.ofNat_inj.mp
  rw [sum_cell,sum_cell]
  have one (i) : sumOn xs (fun x => hit (x i)) = sumOn ys (fun x => hit (x i)) := h.one i
  have pair (i j) : sumOn xs (fun x => hit (x i) * hit (x j)) =
      sumOn ys (fun x => hit (x i) * hit (x j)) := h.two i j
  cases a <;> cases b <;>
    simp [hit_not,Int.sub_mul,Int.mul_sub,s_sub,s_one,h.frame,one,pair]

/-- A matching diagonal edge excludes the two off-diagonal combinations at
    each site, even though the model only reports totals. -/
theorem diagonal (h : Edges (xs.map duplicate) vs) :
    vs = (vs.map Prod.fst).map duplicate := by
  have zero (i : I) (a b : Bool) (d : a ≠ b) : vs.countP (cell i i a b) = 0 := by
    rw [← h]
    apply List.countP_eq_zero.mpr
    intro x hx
    obtain ⟨u,_,rfl⟩ := List.mem_map.mp hx
    simp [cell,duplicate]
    grind
  have eq (p : Dual I I) (hp : p ∈ vs) : p.1 = p.2 := by
    funext i
    have h1 := List.countP_eq_zero.mp (zero i true false (by decide)) p hp
    have h2 := List.countP_eq_zero.mp (zero i false true (by decide)) p hp
    cases hl : p.1 i <;> cases hr : p.2 i <;> simp_all [cell]
  rw [List.map_map]
  refine (List.map_id vs).symm.trans ?_
  apply List.map_congr_left
  intro p hp
  exact Prod.ext rfl (eq p hp).symm

theorem project (i₀ : I) (h : Edges (xs.map duplicate) vs) :
    Report xs (vs.map Prod.fst) := by
  have hm : Edges (xs.map duplicate) ((vs.map Prod.fst).map duplicate) :=
    (diagonal h) ▸ h
  have pairs (i j : I) :
      sumOn xs (joint i j) = sumOn (vs.map Prod.fst) (joint i j) := by
    have t := congrArg (fun n : Nat => (n : Int)) (hm i j true true)
    simp only [sum_cell] at t
    change sumOn xs (fun x => hit (x i) * hit (x j)) =
      sumOn (vs.map Prod.fst) (fun x => hit (x i) * hit (x j))
    simpa using t
  refine ⟨?_,?_,pairs⟩
  · have t := marginals i₀ i₀ xs
    rw [marginals i₀ i₀ (vs.map Prod.fst)]
    simpa only [hm i₀ i₀] using t
  · intro i
    have eq : coord i = joint i i := by
      funext x; cases h : x i <;> simp [coord,joint,h]
    rw [eq,pairs]

/-- The number of all-zero left vectors can fall by at most the number removed. -/
theorem Move.loss (h : Move D us vs) (p : Site I) :
    multiplicity (us.map Prod.fst) p ≤ multiplicity (vs.map Prod.fst) p + D := by
  obtain ⟨old,new,kept,ho,_,hu,hv⟩ := h.replace
  unfold multiplicity
  rw [(hu.map _).countP_eq _, (hv.map _).countP_eq _,
    List.map_append,List.map_append,List.countP_append,List.countP_append]
  have t := multiplicity_le (old.map Prod.fst) p
  rw [List.length_map] at t
  unfold multiplicity at t
  omega

theorem separate (i₀ : I) (q : Pair xs ys gap) (h : D < gap) :
    ¬ Path D (xs.map duplicate) (ys.map duplicate) := by
  have drop : multiplicity xs (fun _ => false) = gap ∧
      multiplicity ys (fun _ => false) = 0 := by
    have g := q.lower
    have t := q.upper
    have := q.report.frame
    have a := multiplicity_le xs (fun _ => false)
    have b := multiplicity_le ys (fun _ => false)
    unfold covered at g t
    omega
  have inv {w : List (Dual I I)} (path : Path D (xs.map duplicate) w) :
      Edges (xs.map duplicate) w ∧ multiplicity (w.map Prod.fst) (fun _ => false) = gap := by
    induction path with
    | stay =>
      refine ⟨fun _ _ _ _ => rfl,?_⟩
      simpa [Function.comp_def,duplicate] using drop.1
    | @step v w _ mv ih =>
      have e := ih.1.trans mv.same
      refine ⟨e,?_⟩
      have loss := mv.loss (fun _ => false)
      rw [ih.2] at loss
      rcases q.only _ (project i₀ e) with a|b
      · rw [a.count,drop.1]
      · rw [b.count,drop.2] at loss; omega
  intro path
  have t := (inv path).2
  simp [Function.comp_def,duplicate] at t
  rw [drop.2] at t
  omega

/-- The two vertex parts have separate copies of the same m labels.
    No diagonal agreement is assumed of intermediate tables. -/
def Obstruction (m D : Nat) : Prop :=
  ∃ (I : Type) (names : List I) (us vs : List (Dual I I)),
    names.Nodup ∧ (∀ i, i ∈ names) ∧ names.length = m ∧
    Edges us vs ∧ ¬ Path D us vs

theorem transfer {m : Nat} (hm : 0 < m) (step : HasStep m gap) (h : D < gap) :
    Obstruction m D := by
  obtain ⟨I,names,xs,ys,nd,full,len,q⟩ := step
  have hn : names ≠ [] := by intro e; rw [e,List.length_nil] at len; omega
  exact ⟨I,names,_,_,nd,full,len,duplicate_edges q.report,separate (names.head hn) q h⟩

end SurveyAffine.Bipartite

#print axioms SurveyAffine.Bipartite.project
#print axioms SurveyAffine.Bipartite.transfer

/-! Exact rational witnesses for single-cell minimization.

A list of sites with the margins of d copies of the target represents a
nonnegative rational table by giving each listed site weight 1/d. A zero
numerator in one cell attains the minimum among *all* nonnegative real
tables. The integer optimum is established by uniqueness of its histogram.
No step assumes that the real fibre is the segment between the two tables. -/

namespace SurveyAffine
namespace Sites

variable {I : Type} {xs ys zs : List (Site I)} {d t gap : Nat}

namespace Relax

def copies (n : Nat) (xs : List (Site I)) : List (Site I) :=
  (List.replicate n xs).flatMap id

theorem copies_sum (n : Nat) (xs : List (Site I)) (f : Site I → Int) :
    sumOn (copies n xs) f = (n : Int) * sumOn xs f := by
  rw [copies,s_flat,s_rep]
  rfl

theorem copies_count (n : Nat) (xs : List (Site I)) (p : Site I → Bool) :
    (copies n xs).countP p = n * xs.countP p := by
  have h := copies_sum n xs (fun x => hit (p x))
  rw [hit_count,hit_count] at h
  exact Int.ofNat_inj.mp (by simpa using h)

/-- A denominator-d witness has precisely d times every reported margin. -/
theorem scaled_iff (d : Nat) (xs num : List (Site I)) :
    Report (copies d xs) num ↔
      num.length = d * xs.length ∧
      (∀ i, num.countP (fun x => x i) = d * xs.countP (fun x => x i)) ∧
      (∀ i j, num.countP (fun x => x i && x j) = d * xs.countP (fun x => x i && x j)) := by
  have h := copies_sum d xs (fun _ => 1)
  rw [s_one,s_one] at h
  have len : (copies d xs).length = d * xs.length := Int.ofNat_inj.mp (by simpa using h)
  rw [Report.iff_counts]
  simp only [len,copies_count]
  constructor <;> rintro ⟨a,b,c⟩ <;> exact ⟨a.symm,fun i => (b i).symm,fun i j => (c i j).symm⟩

private noncomputable def test (p : Site I) : Site I → Int := by
  classical
  exact fun x => hit (decide (x = p))

private theorem at_cell (p : Site I) : test p p = 1 := by
  classical
  simp [test]

private theorem cell_sum (xs : List (Site I)) (p : Site I) :
    sumOn xs (test p) = (multiplicity xs p : Int) := by
  classical
  exact hit_count _ _

private theorem remove_all (xs : List (Site I)) (p : Site I) :
    ∃ rest, ∀ f, sumOn xs f = (multiplicity xs p : Int) * f p + sumOn rest f := by
  classical
  induction xs with
  | nil => exact ⟨[],by simp [multiplicity]⟩
  | cons a xs ih =>
    obtain ⟨rest,h⟩ := ih
    by_cases e : a = p
    · subst a
      refine ⟨rest,fun f => ?_⟩
      rw [s_cons,h]
      simp [multiplicity,Int.add_mul]
      omega
    · refine ⟨a::rest,fun f => ?_⟩
      rw [s_cons,h,s_cons]
      simp [multiplicity,e]
      omega

private theorem preserve {xs' ys' : List (Site I)} (h : Report xs ys)
    (test : ∀ f, sumOn xs f = sumOn ys f → sumOn xs' f = sumOn ys' f) : Report xs' ys' := by
  refine ⟨?_,fun i => test _ (h.one i),fun i j => test _ (h.two i j)⟩
  have m := test (fun _ => 1) (by rw [s_one,s_one,h.frame])
  rw [s_one,s_one] at m
  exact Int.ofNat_inj.mp m

/-- Remove t copies of p from the first table. The numerator is t copies of
the first table with all d copies of p removed plus d-t copies of the second.
The last identity also tracks every other cell, even if its count changes. -/
structure Reduction (xs ys : List (Site I)) (p : Site I) (d t : Nat)
    (target num : List (Site I)) : Prop where
  restore (f) : sumOn xs f = (t : Int) * f p + sumOn target f
  unique (zs : List (Site I)) : Report target zs → SameTable zs target
  integral : multiplicity target p = d-t
  scaled : Report (copies d target) num
  zero : multiplicity num p = 0
  blend (f) : sumOn num f = (t : Int) * (sumOn xs f - (d : Int) * f p) +
      ((d-t : Nat) : Int) * sumOn ys f

theorem remove (p : Site I) (h : Report xs ys)
    (only : ∀ zs, Report xs zs → SameTable zs xs ∨ SameTable zs ys)
    (full : multiplicity xs p = d) (absent : multiplicity ys p = 0)
    (ht : 0 < t) (le : t ≤ d) :
    ∃ target num, Reduction xs ys p d t target num := by
  obtain ⟨rest,hr⟩ := remove_all xs p
  rw [full] at hr
  let target := List.replicate (d-t) p ++ rest
  let num := copies t rest ++ copies (d-t) ys
  have hd : ((d-t : Nat) : Int) + (t : Int) = d := by omega
  have restore (f) : sumOn xs f = (t : Int) * f p + sumOn target f := by
    unfold target
    rw [hr,s_append,s_rep]
    grind
  have blend (f) : sumOn num f = (t : Int) * (sumOn xs f - (d : Int) * f p) +
      ((d-t : Nat) : Int) * sumOn ys f := by
    unfold num
    rw [s_append,copies_sum,copies_sum,hr]
    grind
  refine ⟨target,num,restore,?_,?_,?_,?_,blend⟩
  · intro zs hz
    have back : Report xs (List.replicate t p ++ zs) := by
      apply preserve hz
      intro f eq
      rw [restore,eq,s_append,s_rep]
    rcases only _ back with same|other
    · intro f
      have eq := same f
      rw [s_append,s_rep,restore] at eq
      omega
    · have eq := other (test p)
      rw [s_append,s_rep,at_cell,cell_sum,cell_sum,absent] at eq
      omega
  · have eq := restore (test p)
    rw [cell_sum,full,at_cell,cell_sum] at eq
    omega
  · apply preserve h
    intro f eq
    rw [copies_sum,blend,← eq]
    have := restore f
    grind
  · have eq := blend (test p)
    rw [cell_sum,cell_sum,full,at_cell,cell_sum,absent] at eq
    simpa using eq

end Relax

/-- A rational witness of value zero and an integer fibre consisting of just
one histogram whose empty cell has the prescribed count. -/
structure Relaxation (target num : List (Site I)) (gap den : Nat) : Prop where
  positive : 0 < den
  integer (zs : List (Site I)) : Report target zs → SameTable zs target
  attained : multiplicity target (fun _ => false) = gap
  scaled : Report (Relax.copies den target) num
  zero : multiplicity num (fun _ => false) = 0

theorem Relaxation.exact {target num : List (Site I)} (w : Relaxation target num gap d)
    (zs : List (Site I)) (hz : Report target zs) :
    multiplicity zs (fun _ => false) = gap :=
  ((w.integer zs hz).count _).trans w.attained

theorem Pair.empty_counts (w : Pair xs ys gap) :
    multiplicity xs (fun _ => false) = gap ∧ multiplicity ys (fun _ => false) = 0 := by
  have := w.report.frame
  have lo := w.lower
  have hi := w.upper
  have := multiplicity_le xs (fun _ => false)
  have := multiplicity_le ys (fun _ => false)
  unfold covered at lo hi
  omega

theorem Pair.relax_at (w : Pair xs ys gap) (ht : 0 < t) (le : t ≤ gap) :
    ∃ target num, Relaxation (I:=I) target num (gap-t) gap := by
  obtain ⟨a,b⟩ := w.empty_counts
  obtain ⟨target,num,r⟩ := Relax.remove _ w.report w.only a b ht le
  exact ⟨target,num,by omega,r.unique,r.integral,r.scaled,r.zero⟩

end Sites
open Sites

def HasRelaxation (m gap den : Nat) : Prop :=
  ∃ (I : Type) (names : List I) (target num : List (Site I)),
    names.Nodup ∧ (∀ i, i ∈ names) ∧ names.length = m ∧ Relaxation target num gap den

theorem HasStep.relax_at {m H t : Nat} (h : HasStep m H) (ht : 0 < t) (le : t ≤ H) :
    HasRelaxation m (H-t) H := by
  obtain ⟨I,names,xs,ys,nd,all,len,w⟩ := h
  obtain ⟨target,num,r⟩ := w.relax_at ht le
  exact ⟨I,names,target,num,nd,all,len,r⟩

theorem HasStep.relax {m H : Nat} (h : HasStep m H) (positive : 0 < H) :
    HasRelaxation m (H-1) H := h.relax_at (by decide) positive

end SurveyAffine

#print axioms SurveyAffine.Sites.Relax.scaled_iff
#print axioms SurveyAffine.Sites.Relax.remove
#print axioms SurveyAffine.Sites.Relaxation.exact
#print axioms SurveyAffine.Sites.Pair.empty_counts
#print axioms SurveyAffine.Sites.Pair.relax_at
#print axioms SurveyAffine.HasStep.relax_at
#print axioms SurveyAffine.HasStep.relax

/-! Removing sites at the **opposite** terminal tag gives the reverse
integer/fractional gap. A dual bound is visible in just two coordinates.
Every empty site misses both, so its mass is bounded by the jointly absent
count, which is a linear combination of the reported margins. -/
namespace SurveyAffine
namespace Sites

variable {I J : Type} {xs ys zs : List (Site I)} {gap d t : Nat}

def miss (i j : I) (x : Site I) : Int := hit (!x i) * hit (!x j)

theorem miss_linear (i j : I) (xs : List (Site I)) :
    sumOn xs (miss i j) =
      (xs.length : Int) - sumOn xs (coord i) - sumOn xs (coord j) + sumOn xs (joint i j) := by
  have point (x : Site I) : miss i j x = 1 - coord i x - coord j x + joint i j x := by
    simp only [miss,coord,joint,hit_not]
    grind
  rw [s_all xs point]
  rw [s_add,s_sub,s_sub,s_one]

theorem empty_le_miss (i j : I) (xs : List (Site I)) :
    (multiplicity xs (fun _ => false) : Int) ≤ sumOn xs (miss i j) := by
  classical
  let f (x : Site I) := hit (decide (x = (fun _ => false)))
  have h : 0 ≤ sumOn xs (fun x => miss i j x - f x) := by
    apply s_nonneg
    intro x _
    by_cases e : x = (fun _ => false)
    · subst x; simp [miss,f]
    · simp only [f,e,decide_false,hit_f,Int.sub_zero,miss]
      exact Int.mul_nonneg (hit_nonneg _) (hit_nonneg _)
  have e : sumOn xs f = (multiplicity xs (fun _ => false) : Int) := hit_count _ _
  rw [s_sub,e] at h
  omega

/-- The dual coordinate pair certifies the rational upper bound. -/
structure UpperRelaxation (target num : List (Site I)) (gap den : Nat) : Prop where
  positive : 0 < den
  integer (zs : List (Site I)) : Report target zs → SameTable zs target
  zero : multiplicity target (fun _ => false) = 0
  scaled : Report (Relax.copies den target) num
  attained : multiplicity num (fun _ => false) = den * gap
  dual : ∃ i j, sumOn target (miss i j) = (gap : Int)

theorem UpperRelaxation.integer_count (w : UpperRelaxation xs ys gap d) (h : Report xs zs) :
    multiplicity zs (fun _ => false) = 0 := ((w.integer _ h).count _).trans w.zero

/-- Any denominator, with no shape assumption on fractional competitors. -/
theorem UpperRelaxation.bound (w : UpperRelaxation xs ys gap d) (n : Nat)
    (h : Report (Relax.copies n xs) zs) :
    multiplicity zs (fun _ => false) ≤ n * gap := by
  obtain ⟨i,j,dual⟩ := w.dual
  have eq : sumOn zs (miss i j) = sumOn (Relax.copies n xs) (miss i j) := by
    rw [miss_linear,miss_linear,h.frame,h.one,h.one,h.two]
  have := empty_le_miss i j zs
  rw [eq,Relax.copies_sum,dual] at this
  omega

theorem multiplicity_map {f : Site I → Site J} (inj : ∀ a b, f a = f b → a = b)
    (xs : List (Site I)) (p : Site I) :
    multiplicity (xs.map f) (f p) = multiplicity xs p := by
  classical
  have e (x) : decide (f x = f p) = decide (x = p) := by
    apply Bool.eq_iff_iff.mpr
    rw [decide_eq_true_eq,decide_eq_true_eq]
    exact ⟨inj _ _,congrArg f⟩
  simp only [multiplicity,List.countP_map,Function.comp_def,e]

/-- The second table carries all H occurrences of a different pattern q.
Both terminal patterns miss coordinates i,j, whose joint absence count is H. -/
structure Matched (xs ys : List (Site I)) (gap : Nat) : Prop where
  pair : Pair xs ys gap
  opposite : ∃ (q : Site I) (i j : I),
    multiplicity ys q = gap ∧ multiplicity xs q = 0 ∧
    miss i j q = 1 ∧ sumOn ys (miss i j) = (gap : Int)

theorem Matched.pad (w : Matched xs ys gap) (n : Nat) :
    Matched (xs.map (padSite n)) (ys.map (padSite n)) gap := by
  obtain ⟨q,i,j,a,b,c,e⟩ := w.opposite
  refine ⟨w.pair.pad n,padSite n q,Sum.inl i,Sum.inl j,?_,?_,c,?_⟩
  · rwa [multiplicity_map pad_inj]
  · rwa [multiplicity_map pad_inj]
  · rw [s_map]
    exact e

theorem Matched.upper_at (w : Matched xs ys gap) (ht : 0 < t) (le : t ≤ gap) :
    ∃ target num, UpperRelaxation (I:=I) target num (gap-t) gap := by
  obtain ⟨q,i,j,full,absent,off,capacity⟩ := w.opposite
  have h := w.pair
  have only (zs : List (Site I)) (k : Report ys zs) :
      SameTable zs ys ∨ SameTable zs xs := (h.only zs (h.report.trans k)).symm
  obtain ⟨target,num,r⟩ := Relax.remove _ h.report.symm only full absent ht le
  obtain ⟨a,b⟩ := h.empty_counts
  classical
  let f (x : Site I) := hit (decide (x = (fun _ => false)))
  have count (l : List (Site I)) :
      sumOn l f = (multiplicity l (fun _ => false) : Int) := hit_count _ _
  have qne : q ≠ (fun _ => false) := by
    intro e
    rw [e,b] at full
    omega
  have fq : f q = 0 := by simp [f,qne]
  refine ⟨target,num,by omega,r.unique,?_,r.scaled,?_,i,j,?_⟩
  · have eq := r.restore f
    rw [count,count,b,fq] at eq
    simpa using eq.symm
  · have eq := r.blend f
    rw [count,count,count,b,a,fq] at eq
    exact Int.ofNat_inj.mp (by simpa [Int.mul_comm] using eq)
  · have eq := r.restore (miss i j)
    rw [capacity,off,Int.mul_one] at eq
    omega

end Sites

open Sites

/-- The gap is a difference of optima. The denominator belongs to the
exhibited rational optimizer and need not be its lowest possible denominator. -/
def HasUpperRelaxation (m gap den : Nat) : Prop :=
  ∃ (I : Type) (names : List I) (target num : List (Site I)),
    names.Nodup ∧ (∀ i, i ∈ names) ∧ names.length = m ∧ UpperRelaxation target num gap den

namespace Network.Witness
open Name
variable {R B K : Type} {D : Network R B K} {gap : Nat} (w : D.Witness gap)

section Construction
variable [DecidableEq R] [DecidableEq B]

def opposite := D.encode w.r₁ w.b₁ true

theorem opposite_counts :
    multiplicity w.minus w.opposite = (-w.val w.r₁ w.b₁).toNat ∧
    multiplicity w.plus w.opposite = (w.val w.r₁ w.b₁).toNat := by
  have m := w.minus_shape.mass_count w.r₁ w.b₁ true
  have p := w.plus_shape.mass_count w.r₁ w.b₁ true
  change mass (D.realize _) _ _ _ = (multiplicity w.minus w.opposite : Int) at m
  change mass (D.realize _) _ _ _ = (multiplicity w.plus w.opposite : Int) at p
  rw [D.realized_mass] at m p
  simp only [ite_true] at m p
  omega

theorem matched (positive : 0 < gap) :
    Matched (w.minus.map (flip w.focus)) (w.plus.map (flip w.focus)) gap ∨
    Matched (w.plus.map (flip w.focus)) (w.minus.map (flip w.focus)) gap := by
  have inj (a b : Flag R B K) (e : flip w.focus a = flip w.focus b) : a = b := by
    simpa only [flip_twice] using congrArg (flip w.focus) e
  let i : Name R B K := row w.r₁
  let j : Name R B K := col w.b₁
  have off : miss i j (flip w.focus w.opposite) = 1 := by
    simp [miss,i,j,Sites.flip,focus,opposite,encode]
  have cap (l : List (Flag R B K)) :
      sumOn (l.map (flip w.focus)) (miss i j) = sumOn l (joint i j) := by
    rw [s_map]
    apply s_all
    intro x
    simp [miss,i,j,Sites.flip,focus,encode,joint,coord]
  have total : sumOn w.plus (joint i j) = (gap : Int) := by
    unfold i j plus
    rw [← mass_total,D.realized_mass,D.realized_mass]
    simp only [ite_true,Bool.false_eq_true,ite_false]
    have := w.terminal
    omega
  obtain ⟨m,p⟩ := w.opposite_counts
  obtain ⟨a,b⟩ := w.focus_counts
  rcases w.complemented positive with pair|pair
  · left
    have e := pair.empty_counts.1
    rw [count_flipped] at e
    refine ⟨pair,flip w.focus w.opposite,i,j,?_,?_,off,?_⟩
    · rw [multiplicity_map inj]; omega
    · rw [multiplicity_map inj]; omega
    · rw [cap,total]
  · right
    have e := pair.empty_counts.1
    rw [count_flipped] at e
    refine ⟨pair,flip w.focus w.opposite,i,j,?_,?_,off,?_⟩
    · rw [multiplicity_map inj]; omega
    · rw [multiplicity_map inj]; omega
    · rw [cap,w.report.two,total]

end Construction

theorem relax_max_at (w : D.Witness gap) {m t : Nat}
    (room : D.size ≤ m) (ht : 0 < t) (le : t ≤ gap) :
    HasUpperRelaxation m (gap-t) gap := by
  classical
  have h : ∃ xs ys : List (Flag R B K), Matched xs ys gap := by
    rcases w.matched (by omega) with p|p <;> exact ⟨_,_,p⟩
  obtain ⟨xs,ys,wit⟩ := h
  obtain ⟨target,num,upper⟩ := (wit.pad (m-D.size)).upper_at ht le
  refine ⟨Name R B K ⊕ Fin (m-D.size),
    D.names.map Sum.inl ++ (List.finRange (m-D.size)).map Sum.inr,target,num,?_,?_,?_,upper⟩
  · rw [List.nodup_append]
    refine ⟨List.Pairwise.map _ (fun _ _ neq e => neq (Sum.inl.inj e)) D.names_nodup,
      List.Pairwise.map _ (fun _ _ neq e => neq (Sum.inr.inj e)) (List.nodup_finRange _),?_⟩
    simp
  · intro i; cases i <;> simp [D.names_full]
  · simp [D.names_length]; omega

theorem relax_max (w : D.Witness gap) {m : Nat} (room : D.size ≤ m) (positive : 0 < gap) :
    HasUpperRelaxation m (gap-1) gap := w.relax_max_at room (by decide) positive

end Network.Witness
end SurveyAffine

#print axioms SurveyAffine.Sites.miss_linear
#print axioms SurveyAffine.Sites.empty_le_miss
#print axioms SurveyAffine.Sites.UpperRelaxation.integer_count
#print axioms SurveyAffine.Sites.UpperRelaxation.bound
#print axioms SurveyAffine.Sites.Matched.pad
#print axioms SurveyAffine.Sites.Matched.upper_at
#print axioms SurveyAffine.Network.Witness.opposite_counts
#print axioms SurveyAffine.Network.Witness.matched
#print axioms SurveyAffine.Network.Witness.relax_max_at
#print axioms SurveyAffine.Network.Witness.relax_max

/-! The finite result, with all parameters supplied. No design, support,
    rank or lifting hypotheses remain. Empty sets are allowed in the padding. -/
namespace SurveyAffine
open SurveyCircuit

def flagCount (k L : Nat) := 2*L + 6*2^(k+3) - 3

def exponent (k L : Nat) := (k+1)*(2^(k+3)-3)*L

theorem names (k L : Nat) :
    (Chain.net (block k) L).size = flagCount k L := by
  have h := Chain.size (block k) L
  rw [block_cols,block_keys] at h
  have t : 8 ≤ 2^(k+3) := Nat.pow_le_pow_right (n := 2) (i := 3) (by decide) (by omega)
  unfold flagCount
  omega

theorem step (k L : Nat) (pos : 0 < L) :
    HasStep (flagCount k L) (2 ^ exponent k L) := by
  rw [← names]
  have e : (block k).amp ^ L = 2 ^ exponent k L := by
    rw [block_amp_power,← Nat.pow_mul]
    rfl
  rw [← e]
  exact (Chain.witness (block k) pos).binary (by rw [e]; exact Nat.pow_pos (by decide))

theorem finite (d L : Nat) (large : 8 ≤ d) (pow : ∃ t : Nat, d = 2^t) (pos : 0 < L) :
    HasStep (2*L+6*d-3) (((d/4)^(d-3))^L) := by
  classical
  obtain ⟨C,K,M,cols,keys,amp⟩ := exists_block_at d large pow
  have t := Chain.size M L
  rw [cols,keys] at t
  have namesEq : (Chain.net M L).size = 2*L+6*d-3 := by omega
  rw [← namesEq,← amp]
  exact (Chain.witness M pos).binary (by
    rw [amp]; exact Nat.pow_pos (Nat.pow_pos (by omega)))

/-- A bound uniform in the number of named surveys, independent of frame size.
    The frame is existential and can be very large. -/
theorem growth (m : Nat) (hm : 72 ≤ m) :
    ∃ H, 2^(m*(m-54)*(m.log2-6)/54) ≤ H ∧ HasStep m H := by
  obtain ⟨k,L,hL,fit,low⟩ := parameters m hm
  rw [block_amp_power,← Nat.pow_mul] at low
  exact ⟨2^exponent k L,low,(step k L hL).pad fit⟩

/-- The minimum and maximum deviations use different reports. Each has one
    integer histogram. Every offset from zero through H−1 occurs. -/
theorem relaxation (k L m t : Nat) (pos : 0 < L) (room : flagCount k L ≤ m)
    (ht : 0 < t) (le : t ≤ 2^exponent k L) :
    HasRelaxation m (2^exponent k L - t) (2^exponent k L) ∧
    HasUpperRelaxation m (2^exponent k L - t) (2^exponent k L) := by
  refine ⟨((step k L pos).pad room).relax_at ht le,?_⟩
  have e : (block k).amp ^ L = 2 ^ exponent k L := by
    rw [block_amp_power,← Nat.pow_mul]; rfl
  rw [← e] at le ⊢
  exact (Chain.witness (block k) pos).relax_max_at (by rw [names]; exact room) ht le

/-- Both the bipartite degree obstruction and the two relaxation gaps
    follow at the same survey budget. -/
theorem consequences (m : Nat) (hm : 72 ≤ m) :
    ∃ H, 2^(m*(m-54)*(m.log2-6)/54) ≤ H ∧ HasStep m H ∧
    Bipartite.Obstruction m (H-1) ∧ HasRelaxation m (H-1) H ∧
    HasUpperRelaxation m (H-1) H := by
  obtain ⟨k,L,hL,fit,low⟩ := parameters m hm
  rw [block_amp_power,← Nat.pow_mul] at low
  have pos : 0 < 2^exponent k L := Nat.pow_pos (by decide)
  have h := (step k L hL).pad (show flagCount k L ≤ m from fit)
  exact ⟨2^exponent k L,low,h,Bipartite.transfer (by omega) h (by omega),
    relaxation k L m 1 hL fit (by decide) pos⟩

theorem example77 : HasStep 77 (2^80) := step 0 16 (by decide)

/-- On K_{77,77}, moves replacing at most 2^77 rows fail to connect a fibre. -/
theorem square77 : Bipartite.Obstruction 77 (2^77) :=
  Bipartite.transfer (by decide) example77 (by decide)

end SurveyAffine

#print axioms SurveyAffine.names
#print axioms SurveyAffine.step
#print axioms SurveyAffine.finite
#print axioms SurveyAffine.growth
#print axioms SurveyAffine.relaxation
#print axioms SurveyAffine.consequences
#print axioms SurveyAffine.example77
#print axioms SurveyAffine.square77
