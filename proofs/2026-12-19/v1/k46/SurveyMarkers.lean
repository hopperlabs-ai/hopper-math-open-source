import SurveyBits

/-!
Binary margins on a complete bipartite graph. A distinguished zero column
uses no identifying marker. Its place on the right carries the switching
bit. The other right-hand labels identify their own left-hand words.
-/
namespace SurveyAffine.Bipartite
open Sites

structure Marker (I C : Type) where
  cols : List C
  nd : cols.Nodup
  full : ∀ c, c ∈ cols
  i₀ : I
  zero : C
  src : C
  bit : I → C → Bool
  origin : ∀ i, bit i zero = false
  distinct : ∀ a b, (∀ i, bit i a = bit i b) → a = b
  v : C → Int
  unit : (v src).natAbs = 1
  base : Vanish cols bit v
  unique : ∀ g, Vanish cols bit g → g src = 0 → ∀ c, g c = 0

namespace Marker
variable {I C : Type} (M : Marker I C)

def degree : Nat := (M.cols.map fun c => (M.v c).natAbs).sum


variable {xs ys : List (Dual I C)}

/-- Sum an arbitrary function of a single observed edge. -/
theorem marginal (h : Edges xs ys) (i : I) (j : C) (f : Bool → Bool → Int) :
    sumOn xs (fun x => f (x.1 i) (x.2 j)) =
    sumOn ys (fun x => f (x.1 i) (x.2 j)) := by
  have part (a b : Bool) : sumOn xs (fun x => hit (cell i j a b x)) =
      sumOn ys (fun x => hit (cell i j a b x)) := by rw [hit_count,hit_count,h]
  have e (x : Dual I C) : f (x.1 i) (x.2 j) =
      hit (cell i j false false x) * f false false +
      hit (cell i j false true x) * f false true +
      hit (cell i j true false x) * f true false +
      hit (cell i j true true x) * f true true := by
    cases a : x.1 i <;> cases b : x.2 j <;> simp [cell,a,b]
  simp only [e,s_add,s_mul,part]

include M in
theorem frame (h : Edges xs ys) : xs.length = ys.length := by
  have a := marginal h M.i₀ M.zero (fun _ _ => 1)
  rwa [s_one,s_one,Int.ofNat_inj] at a

include M in
theorem left_sum (h : Edges xs ys) (i : I) :
    sumOn xs (fun x => hit (x.1 i)) = sumOn ys (fun x => hit (x.1 i)) :=
  marginal h i M.zero (fun a _ => hit a)

include M in
theorem right_sum (h : Edges xs ys) (c : C) :
    sumOn xs (fun x => hit (x.2 c)) = sumOn ys (fun x => hit (x.2 c)) :=
  marginal h M.i₀ c (fun _ b => hit b)

theorem joint_sum (h : Edges xs ys) (i : I) (c : C) :
    sumOn xs (fun x => hit (x.1 i) * hit (x.2 c)) =
    sumOn ys (fun x => hit (x.1 i) * hit (x.2 c)) :=
  marginal h i c (fun a b => hit a * hit b)

section Construction
variable [DecidableEq C]

def word (c : C) (t : Bool) : Dual I C :=
  (fun i => M.bit i c, fun j => if j = M.zero then t else decide (j = c))

def Shaped (xs : List (Dual I C)) := ∀ x ∈ xs, ∃ c t, x = M.word c t

/-- On the unmarked word this is f(zero). On a marked word this is the
    value at its unique active marker. The sum depends on singletons only. -/
def interpolate (f : C → Int) (x : Dual I C) :=
  f M.zero + sumOn M.cols (fun c =>
    if c = M.zero then 0 else hit (x.2 c) * (f c - f M.zero))

theorem at_word (f : C → Int) (c : C) (t : Bool) :
    M.interpolate f (M.word c t) = f c := by
  have e (j) : (if j = M.zero then 0 else hit ((M.word c t).2 j) * (f j - f M.zero)) =
      if j = c then f j - f M.zero else 0 := by
    by_cases a : j = M.zero
    · subst j; simp
    by_cases b : j = c
    · subst c; simp [a,word]
    · simp [a,b,word]
  unfold interpolate
  rw [s_all M.cols e,s_unique M.cols M.nd M.full c (fun j => f j - f M.zero)]
  omega

theorem unmarked (f : C → Int) (x : Dual I C) (z : ∀ c, c ≠ M.zero → x.2 c = false) :
    M.interpolate f x = f M.zero := by
  unfold interpolate
  rw [s_all M.cols (g := fun _ => 0) ?_,s_zero,Int.add_zero]
  intro c
  by_cases e : c = M.zero
  · simp [e]
  · simp [e,z c e]

theorem preserve (h : Edges xs ys) (f : C → Int) :
    sumOn xs (M.interpolate f) = sumOn ys (M.interpolate f) := by
  have const (zs : List (Dual I C)) :
      sumOn zs (fun _ => f M.zero) = (zs.length : Int) * f M.zero := by
    simpa only [s_one,Int.one_mul] using s_mul zs (fun _ => 1) (f M.zero)
  change sumOn xs (fun x => M.interpolate f x) = sumOn ys (fun y => M.interpolate f y)
  unfold interpolate
  rw [s_add,s_add,const,const,M.frame h,s_swap xs M.cols,s_swap ys M.cols]
  congr 1
  apply s_all
  intro c
  by_cases a : c = M.zero
  · simp [a]
  · simp only [a,ite_false,s_mul,M.right_sum h]

/-- A nonzero marker fixes the full left word by its edge counts. -/
theorem marked (s : M.Shaped xs) (h : Edges xs ys) (y : Dual I C) (hy : y ∈ ys)
    (c : C) (nc : c ≠ M.zero) (on : y.2 c = true) : y = M.word c (y.2 M.zero) := by
  have left (d : C) (nd : d ≠ M.zero) (hd : y.2 d = true) (i : I) :
      y.1 i = M.bit i d := by
    have z : xs.countP (cell i d (!(M.bit i d)) true) = 0 := by
      apply List.countP_eq_zero.mpr
      intro x hx
      obtain ⟨a,t,rfl⟩ := s x hx
      by_cases eq : d = a
      · subst a; simp [cell,word,nd]
      · simp [cell,word,nd,eq]
    rw [h] at z
    have p := List.countP_eq_zero.mp z y hy
    cases a : y.1 i <;> cases b : M.bit i d <;> simp [cell,a,b,hd] at p ⊢
  refine Prod.ext (funext (left c nc on)) ?_
  funext j
  by_cases e : j = M.zero
  · simp [word,e]
  by_cases k : j = c
  · subst j; simp [word,on,nc]
  have off : y.2 j = false := Bool.eq_false_iff.mpr (fun p => k
    (M.distinct j c (fun i => (left j e p i).symm.trans (left c nc on i))))
  simp [word,e,k,off]

theorem decode (s : M.Shaped xs) (h : Edges xs ys) : M.Shaped ys := by
  let value (i : I) (c : C) := hit (M.bit i c)
  let residue (i : I) (x : Dual I C) := hit (x.1 i) - M.interpolate (value i) x
  have van (i : I) (c : C) (t : Bool) : residue i (M.word c t) = 0 := by
    unfold residue
    rw [M.at_word]; simp [value,word]
  have nn (i : I) (y) (hy : y ∈ ys) : 0 ≤ residue i y := by
    by_cases p : ∃ c, c ≠ M.zero ∧ y.2 c = true
    · obtain ⟨c,a,b⟩ := p
      rw [M.marked s h y hy c a b,van]
      exact Int.le_refl _
    have off (c) (nc : c ≠ M.zero) : y.2 c = false :=
      Bool.eq_false_iff.mpr (fun on => p ⟨c,nc,on⟩)
    unfold residue
    rw [M.unmarked _ _ off]
    simp only [value,M.origin,hit_f,Int.sub_zero]
    exact hit_nonneg _
  have eq (i) : sumOn ys (residue i) = 0 := by
    have z : sumOn xs (residue i) = 0 := by
      apply (s_eq xs (g := fun _ => 0) ?_).trans (s_zero _)
      intro x hx
      obtain ⟨c,t,rfl⟩ := s x hx
      exact van i c t
    change sumOn ys (fun y => hit (y.1 i) - M.interpolate (value i) y) = 0
    rw [s_sub,← M.left_sum h,← M.preserve h,← s_sub]
    exact z
  intro y hy
  by_cases p : ∃ c, c ≠ M.zero ∧ y.2 c = true
  · obtain ⟨c,a,b⟩ := p
    exact ⟨_,_,M.marked s h y hy c a b⟩
  have off (c) (nc : c ≠ M.zero) : y.2 c = false :=
    Bool.eq_false_iff.mpr (fun on => p ⟨c,nc,on⟩)
  refine ⟨M.zero,y.2 M.zero,Prod.ext ?_ ?_⟩
  · funext i
    have z := s_vanish ys (nn i) (eq i) y hy
    unfold residue at z
    rw [M.unmarked _ _ off] at z
    cases e : y.1 i <;> simp [value,word,M.origin,e] at z ⊢
  · funext c
    by_cases e : c = M.zero
    · simp [word,e]
    · simp [word,e,off c e]


/-- Opposite choices of the tag on the two lists. Zero-weight columns do
    not occur. -/
def tag (pos : Bool) (c : C) : Bool :=
  if pos then decide (0 < M.v c) else decide (M.v c < 0)

def realize (pos : Bool) : List (Dual I C) :=
  M.cols.flatMap fun c => List.replicate (M.v c).natAbs (M.word c (M.tag pos c))

theorem realized (pos : Bool) : M.Shaped (M.realize pos) := by
  intro x hx
  obtain ⟨c,_,h⟩ := List.mem_flatMap.mp hx
  exact ⟨c,M.tag pos c,(List.mem_replicate.mp h).2⟩

theorem realized_length (pos : Bool) : (M.realize pos).length = M.degree := by
  unfold degree realize
  rw [List.length_flatMap]
  simp

theorem disjoint : ∀ p ∈ M.realize true, p ∉ M.realize false := by
  intro p u v
  obtain ⟨c,_,a⟩ := List.mem_flatMap.mp u
  obtain ⟨d,_,b⟩ := List.mem_flatMap.mp v
  obtain ⟨nz,rfl⟩ := List.mem_replicate.mp a
  have e := (List.mem_replicate.mp b).2
  have eq := M.distinct c d (fun i => congrArg (fun x : Dual I C => x.1 i) e)
  subst d
  have t := congrArg (fun x : Dual I C => x.2 M.zero) e
  simp [word,tag] at t
  omega

theorem difference (f : Dual I C → Int) :
    sumOn (M.realize true) f - sumOn (M.realize false) f =
    sumOn M.cols (fun c => M.v c * (f (M.word c true) - f (M.word c false))) := by
  simp only [realize,s_flat,s_rep,← s_sub]
  apply s_all
  intro c
  rcases Int.lt_trichotomy (M.v c) 0 with neg|zero|pos
  · have abs : ((M.v c).natAbs : Int) = -M.v c := by omega
    simp [abs,tag,neg,show ¬0 < M.v c by omega]
    grind
  · simp [zero]
  · have abs : ((M.v c).natAbs : Int) = M.v c := by omega
    simp [abs,tag,pos,show ¬M.v c < 0 by omega,Int.mul_sub]

omit [DecidableEq C] in
theorem value_zero (i : I) (a : Bool) :
    sumOn M.cols (fun c => M.v c * hit (M.bit i c == a)) = 0 := by
  have yes : sumOn M.cols (fun c => M.v c * hit (M.bit i c)) = 0 := by
    refine (s_all _ ?_).trans (M.base.2 i)
    intro c; cases t : M.bit i c <;> simp
  cases a
  · have e (b : Bool) : (b == false) = !b := by cases b <;> rfl
    simp only [e,hit_not,Int.mul_sub,Int.mul_one,s_sub,yes,M.base.1,Int.sub_self]
  · simpa using yes

theorem edges : Edges (M.realize true) (M.realize false) := by
  intro i j a b
  have t := M.difference (fun x => hit (cell i j a b x))
  rw [hit_count,hit_count] at t
  by_cases e : j = M.zero
  · subst j
    have minus : sumOn M.cols (fun c => M.v c * -hit (M.bit i c == a)) = 0 := by
      simpa [M.value_zero,Int.mul_neg] using
        s_mul M.cols (fun c => M.v c * hit (M.bit i c == a)) (-1)
    cases b <;> simp [cell,word,M.value_zero,minus] at t <;> omega
  · simp [cell,word,e] at t
    omega

/-- The indicator of a type, reconstructed from the markers. -/
def pick (c : C) := M.interpolate (fun j => if j = c then 1 else 0)

theorem pick_word (c d : C) (t : Bool) :
    M.pick c (M.word d t) = if d = c then 1 else 0 := M.at_word _ _ _

/-- Number of sites of a given type whose tag is one. -/
def markedCount (xs : List (Dual I C)) (c : C) :=
  sumOn xs (fun x => M.pick c x * hit (x.2 M.zero))

theorem realized_pick (pos : Bool) (c : C) :
    sumOn (M.realize pos) (M.pick c) = ((M.v c).natAbs : Int) := by
  simp only [realize,s_flat,s_rep,M.pick_word]
  refine (s_all _ ?_).trans (s_unique M.cols M.nd M.full c (fun j => ((M.v j).natAbs : Int)))
  intro j; by_cases e : j = c <;> simp [e]

theorem realized_count (pos : Bool) (c : C) :
    M.markedCount (M.realize pos) c = (M.v c).natAbs * hit (M.tag pos c) := by
  simp only [markedCount,realize,s_flat,s_rep,M.pick_word]
  refine (s_all _ ?_).trans (s_unique M.cols M.nd M.full c
    (fun j => (M.v j).natAbs * hit (M.tag pos j)))
  intro j; by_cases e : j = c <;> simp [e,word]

theorem within (s : M.Shaped xs) (c : C) :
    0 ≤ M.markedCount xs c ∧ M.markedCount xs c ≤ sumOn xs (M.pick c) := by
  have a (x) (hx : x ∈ xs) : 0 ≤ M.pick c x := by
    obtain ⟨d,t,rfl⟩ := s x hx
    rw [M.pick_word]
    split <;> decide
  constructor
  · exact s_nonneg _ (fun x hx => Int.mul_nonneg (a x hx) (hit_nonneg _))
  · have nn : 0 ≤ sumOn xs (fun x => M.pick c x - M.pick c x * hit (x.2 M.zero)) := by
      apply s_nonneg
      intro x hx
      cases e : x.2 M.zero <;> simp [a x hx]
    rw [s_sub] at nn
    unfold markedCount
    omega

theorem take_tags (s : M.Shaped xs) (f : C → Int) :
    sumOn M.cols (fun c => M.markedCount xs c * f c) =
    sumOn xs (fun x => hit (x.2 M.zero) * M.interpolate f x) := by
  simp only [markedCount,← s_mul]
  rw [s_swap]
  apply s_eq
  intro x hx
  obtain ⟨j,t,rfl⟩ := s x hx
  rw [M.at_word]
  refine (s_all _ ?_).trans (s_unique M.cols M.nd M.full j
    (fun c => hit ((M.word j t).2 M.zero) * f c))
  intro c
  by_cases e : c = j
  · simp [M.pick_word,e]
  · simp [M.pick_word,e,Ne.symm e]


theorem tag_total (s : M.Shaped xs) :
    sumOn M.cols (M.markedCount xs) = sumOn xs (fun x => hit (x.2 M.zero)) := by
  have one := M.take_tags s (fun _ => 1)
  simp only [Int.mul_one] at one
  rw [one]
  apply s_eq
  intro x hx
  obtain ⟨c,t,rfl⟩ := s x hx
  rw [M.at_word,Int.mul_one]

theorem tag_joint (s : M.Shaped xs) (i : I) :
    sumOn M.cols (fun c => if M.bit i c then M.markedCount xs c else 0) =
    sumOn xs (fun x => hit (x.1 i) * hit (x.2 M.zero)) := by
  have eq (c) : (if M.bit i c then M.markedCount xs c else 0) =
      M.markedCount xs c * hit (M.bit i c) := by
    cases t : M.bit i c <;> simp
  rw [s_all _ eq,M.take_tags s (fun c => hit (M.bit i c))]
  apply s_eq
  intro x hx
  obtain ⟨c,t,rfl⟩ := s x hx
  rw [M.at_word,Int.mul_comm]
  rfl

theorem balance (s : M.Shaped xs) (t : M.Shaped ys) (h : Edges xs ys) :
    Vanish M.cols M.bit (fun c => M.markedCount xs c - M.markedCount ys c) := by
  constructor
  · rw [s_sub,M.tag_total s,M.tag_total t,M.right_sum h,Int.sub_self]
  · intro i
    have eq (c) : (if M.bit i c then M.markedCount xs c - M.markedCount ys c else 0) =
        (if M.bit i c then M.markedCount xs c else 0) -
        (if M.bit i c then M.markedCount ys c else 0) := by
      cases e : M.bit i c <;> simp
    rw [s_all _ eq,s_sub,M.tag_joint s,M.tag_joint t,joint_sum h,Int.sub_self]

theorem evaluate (s : M.Shaped xs) (f : Dual I C → Int) :
    sumOn xs f = sumOn xs (M.interpolate fun c => f (M.word c false)) +
      sumOn M.cols (fun c => M.markedCount xs c * (f (M.word c true) - f (M.word c false))) := by
  rw [M.take_tags s (fun c => f (M.word c true) - f (M.word c false)),← s_add]
  apply s_eq
  intro x hx
  obtain ⟨c,t,rfl⟩ := s x hx
  rw [M.at_word,M.at_word]
  cases t <;> simp [word] <;> omega

/-- The tag count at the single source word determines the complete multiset
    of rows for any competitor, disregarding site order. -/
theorem determined (s : M.Shaped xs) (t : M.Shaped ys) (h : Edges xs ys)
    (same : M.markedCount xs M.src = M.markedCount ys M.src) : ys.Perm xs := by
  classical
  have equal (c) : M.markedCount xs c = M.markedCount ys c :=
    Int.sub_eq_zero.mp (M.unique _ (M.balance s t h) (by rw [same,Int.sub_self]) c)
  have eq (f) : sumOn ys f = sumOn xs f := by
    rw [M.evaluate s f,M.evaluate t f,M.preserve h]
    simp only [equal]
  apply List.perm_iff_count.mpr
  intro p
  have test := eq (fun x => hit (x == p))
  rw [hit_count,hit_count] at test
  rw [List.count_eq_countP,List.count_eq_countP]
  exact Int.ofNat_inj.mp test

theorem only (zs : List (Dual I C)) (h : Edges (M.realize true) zs) :
    zs.Perm (M.realize true) ∨ zs.Perm (M.realize false) := by
  have s := M.decode (M.realized true) h
  have q := M.within s M.src
  have n := M.preserve h (fun j => if j = M.src then 1 else 0)
  change sumOn (M.realize true) (M.pick M.src) = sumOn zs (M.pick M.src) at n
  rw [M.realized_pick,M.unit] at n
  have bounds : M.markedCount zs M.src = 0 ∨ M.markedCount zs M.src = 1 := by omega
  have sign : M.v M.src = 1 ∨ M.v M.src = -1 := by have := M.unit; omega
  have alt : M.markedCount (M.realize true) M.src = M.markedCount zs M.src ∨
      M.markedCount (M.realize false) M.src = M.markedCount zs M.src := by
    rw [M.realized_count,M.realized_count]
    rcases sign with e|e <;> simp [tag,e] <;> omega
  rcases alt with a|a
  · exact Or.inl (M.determined (M.realized true) s h a)
  · have e : Edges (M.realize false) zs :=
      Edges.trans (fun i c u v => (M.edges i c u v).symm) h
    exact Or.inr (M.determined (M.realized false) s e a)

end Construction


/-- Every path would have to jump between the two multisets at some step.
    Such a move cannot retain even one site because the supports are disjoint. -/
theorem obstruction {us vs : List (Dual I C)}
    (sep : ∀ p ∈ us, p ∉ vs)
    (onlyTwo : ∀ zs, Edges us zs → zs.Perm us ∨ zs.Perm vs)
    (D : Nat) (small : D < us.length) : ¬ Path D us vs := by
  have inv {zs : List (Dual I C)} (p : Path D us zs) : Edges us zs ∧ zs.Perm us := by
    induction p with
    | stay => exact ⟨fun _ _ _ _ => rfl,List.Perm.refl _⟩
    | @step a b _ mv ih =>
      have e := ih.1.trans mv.same
      refine ⟨e,?_⟩
      rcases onlyTwo b e with z|z
      · exact z
      obtain ⟨old,new,kept,bound,_,left,right⟩ := mv.replace
      have len := (ih.2.symm.trans left).length_eq
      rw [List.length_append] at len
      obtain ⟨p,hp⟩ := List.length_pos_iff_exists_mem.mp (show 0 < kept.length by omega)
      have pu := (left.symm.trans ih.2).mem_iff.mp (List.mem_append_right old hp)
      have pv := (right.symm.trans z).mem_iff.mp (List.mem_append_right new hp)
      exact (sep p pu pv).elim
  intro p
  obtain ⟨x,hx⟩ := List.length_pos_iff_exists_mem.mp (show 0 < us.length by omega)
  exact sep x hx ((inv p).2.mem_iff.mpr hx)

/-- Complete bipartite graph with left side I and right side C. All four
    cells of every edge are required. No within-side data are supplied. -/
theorem endpoints :
    ∃ us vs : List (Dual I C), us.length = M.degree ∧ vs.length = M.degree ∧
      Edges us vs ∧ (∀ p ∈ us, p ∉ vs) ∧
      (∀ zs, Edges us zs → zs.Perm us ∨ zs.Perm vs) ∧
      (∀ D, D < M.degree → ¬ Path D us vs) := by
  classical
  exact ⟨M.realize true,M.realize false,M.realized_length true,M.realized_length false,
    M.edges,M.disjoint,M.only,fun D small =>
      obstruction M.disjoint M.only D (by rw [M.realized_length]; exact small)⟩

end Marker
end SurveyAffine.Bipartite

#print axioms SurveyAffine.Bipartite.Marker.decode
#print axioms SurveyAffine.Bipartite.Marker.edges
#print axioms SurveyAffine.Bipartite.Marker.disjoint
#print axioms SurveyAffine.Bipartite.Marker.balance
#print axioms SurveyAffine.Bipartite.Marker.determined
#print axioms SurveyAffine.Bipartite.Marker.only
#print axioms SurveyAffine.Bipartite.Marker.obstruction
#print axioms SurveyAffine.Bipartite.Marker.endpoints
