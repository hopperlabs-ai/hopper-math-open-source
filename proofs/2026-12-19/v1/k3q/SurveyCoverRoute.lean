import SurveyCoverModel
import SurveyThreeGapLift

/-! Moves in the model with arbitrary neighborhoods. A step changes at
most six rows, retains every reported statistic and changes the number
of entirely blank rows by at most two. -/
namespace SurveyAffine.Bipartite.Three.Cover
open Sites Realization Gap

variable {J : Type} {G : Graph J} {xs ys zs : Table J} {u v : Row J}

def readings (G : Graph J) (xs : Table J) (j : J) := view (G.sees j) (obs (col xs j))

structure Reports (G : Graph J) (xs ys : Table J) : Prop where
  left : obs (hist xs)=obs (hist ys)
  fixed : pairs G.internal (hist xs)=pairs G.internal (hist ys)
  right : ∀ j, readings G xs j=readings G ys j

theorem Reports.symm (h : Reports G xs ys) : Reports G ys xs :=
  ⟨h.left.symm,h.fixed.symm,fun j => (h.right j).symm⟩

theorem Reports.trans (h : Reports G xs ys) (k : Reports G ys zs) : Reports G xs zs :=
  ⟨h.left.trans k.left,h.fixed.trans k.fixed,fun j => (h.right j).trans (k.right j)⟩

theorem reports_of_same (h : Same xs ys) : Reports G xs ys :=
  ⟨congrArg obs h.left,congrArg (pairs G.internal) h.left,
    fun j => congrArg (fun y => view (G.sees j) (obs y)) (h.right j)⟩

theorem Reports.cons (h : Reports G xs ys) (p : Row J) : Reports G (p::xs) (p::ys) := by
  constructor
  · have a := h.left
    simp only [obs,total,hist_cons,Moment.mk.injEq] at *
    omega
  · have a := h.fixed
    unfold pairs at a ⊢
    rw [view_iff] at a ⊢
    simp only [ab,ac,bc,hist_cons] at a ⊢
    refine ⟨trivial,fun e => ?_,fun e => ?_,fun e => ?_⟩
    · have := a.2.1 e; omega
    · have := a.2.2.1 e; omega
    · have := a.2.2.2 e; omega
  · intro j
    have a := h.right j
    unfold readings at a ⊢
    rw [view_iff] at a ⊢
    simp only [obs,total,col_cons] at a ⊢
    refine ⟨by omega,fun e => ?_,fun e => ?_,fun e => ?_⟩
    · have := a.2.1 e; omega
    · have := a.2.2.1 e; omega
    · have := a.2.2.2 e; omega

def Replace (xs ys : Table J) :=
  ∃ old new kept : Table J, old.length≤6 ∧ new.length≤6 ∧
    xs.Perm (old++kept) ∧ ys.Perm (new++kept)

inductive Route (G : Graph J) : Table J → Table J → Prop where
  | stay {a} : Route G a a
  | move {a b} : Reports G a b → Replace a b → (blanks a-blanks b).natAbs≤2 → Route G a b
  | join {a b c} : Route G a b → Route G b c → Route G a c

theorem Route.reports (p : Route G xs ys) : Reports G xs ys := by
  induction p with
  | stay => exact ⟨rfl,rfl,fun _ => rfl⟩
  | move h _ _ => exact h
  | join _ _ a b => exact a.trans b

theorem Route.symm (p : Route G xs ys) : Route G ys xs := by
  induction p with
  | stay => exact .stay
  | move h r e =>
    obtain ⟨a,b,c,s,t,l,m⟩ := r
    exact .move h.symm ⟨b,a,c,t,s,m,l⟩ (by omega)
  | join _ _ a b => exact .join b a

theorem Route.pin (p : Route G xs ys) (w : Row J) : Route G (w::xs) (w::ys) := by
  induction p with
  | stay => exact .stay
  | move h r e =>
    obtain ⟨a,b,c,s,t,l,m⟩ := r
    refine .move (h.cons w) ⟨a,b,w::c,s,t,?_,?_⟩ ?_
    · exact (l.cons w).trans List.perm_middle.symm
    · exact (m.cons w).trans List.perm_middle.symm
    · rw [blanks_cons,blanks_cons]; omega
  | join _ _ a b => exact .join a b

theorem route_perm (p : xs.Perm ys) : Route G xs ys :=
  .move (reports_of_same (perm_same p)) ⟨[],[],ys,by simp,by simp,p,List.Perm.refl _⟩
    (by rw [blanks_perm p]; simp)

theorem blank_le_zero (xs : Table J) : 0≤blanks xs ∧ blanks xs≤hist xs 0 := by
  induction xs with
  | nil => exact ⟨Int.le_refl 0,Int.le_refl 0⟩
  | cons p xs ih =>
    rw [blanks_cons,hist_cons]
    have inc : hit (isBlank p) ≤ atWord 0 p := by
      by_cases h : isBlank p=true
      · have k := ((blank_iff p).mp h).1
        simp [atWord,h,k]
      · rw [Bool.eq_false_iff.mpr h]
        exact hit_nonneg _
    have := hit_nonneg (isBlank p)
    omega

private theorem swap [DecidableEq J] (p : xs.Perm (v::zs)) (left : u.1=v.1) (j : J) :
    Same (u::xs) (install u j (v.2 j)::install v j (u.2 j)::zs) ∧
    Route G (u::xs) (install u j (v.2 j)::install v j (u.2 j)::zs) := by
  let a := install u j (v.2 j)
  let b := install v j (u.2 j)
  have keep := (Realization.exchange p left j).1
  refine ⟨keep,.move (reports_of_same keep)
    ⟨[u,v],[a,b],zs,by simp,by simp,p.cons u,List.Perm.refl _⟩ ?_⟩
  rw [blanks_perm (p.cons u)]
  change (blanks ([u,v]++zs) - blanks ([a,b]++zs)).natAbs ≤ 2
  rw [blanks_append,blanks_append]
  have pair (r s : Row J) : 0≤blanks [r,s] ∧ blanks [r,s]≤2 := by
    have k := List.countP_le_length (p:=isBlank) (l:=[r,s])
    simp only [List.length_cons,List.length_nil] at k
    unfold blanks
    omega
  have := pair u v
  have := pair a b
  omega

private theorem align_bits (G : Graph J) (l : List J) (left : u.1=v.1) (h : Same (u::xs) (v::ys)) :
    ∃ w zs, Route G (u::xs) (w::zs) ∧ Same (w::zs) (v::ys) ∧ w.1=v.1 ∧
      ∀ j ∈ l, w.2 j = v.2 j := by
  classical
  induction l with
  | nil => exact ⟨u,xs,.stay,h,left,by simp⟩
  | cons j l ih =>
    obtain ⟨w,zs,path,same,eq,done⟩ := ih
    by_cases matchBit : w.2 j=v.2 j
    · exact ⟨w,zs,path,same,eq,by simpa only [List.forall_mem_cons] using And.intro matchBit done⟩
    obtain ⟨a,ha,al,ar⟩ := same.pick j
    obtain ⟨bs,order⟩ := front ((List.mem_cons.mp ha).resolve_left (fun e => matchBit (e ▸ ar)))
    obtain ⟨keep,move⟩ := swap (G:=G) order (eq.trans al.symm) j
    refine ⟨_,_,.join path move,keep.symm.trans same,eq,?_⟩
    intro k hk
    by_cases e : k=j
    · simp [install,e,ar]
    · simp [install,e,done k ((List.mem_cons.mp hk).resolve_left e)]

private theorem pick_left (h : Same xs (v::ys)) : ∃ u ∈ xs, u.1=v.1 := by
  let x := code v.1
  have pos : 0<hist xs x := by
    rw [h.left,hist_cons]
    have := nonneg ys x
    have eq : atWord x v=1 := by simp [x,atWord]
    omega
  apply Classical.byContradiction
  intro bad
  have vanish : hist xs x=0 := by
    unfold hist tally
    refine (s_eq xs (g:=fun _ => 0) ?_).trans (s_zero xs)
    intro u hu
    have ne : code u.1 ≠ x := by
      intro e
      exact bad ⟨u,hu,by simpa only [x,read_code] using congrArg bits e⟩
    simp [atWord,ne]
  omega

theorem couple (G : Graph J) (l : List J) (full : ∀ j, j ∈ l) (h : Same xs ys) :
    Route G xs ys := by
  induction ys generalizing xs with
  | nil =>
    have eq := congrArg total h.left
    rw [total_hist,total_hist,Int.ofNat_inj] at eq
    have : xs=[] := List.eq_nil_of_length_eq_zero eq
    subst xs
    exact .stay
  | cons v ys ih =>
    obtain ⟨u,m,a⟩ := pick_left h
    obtain ⟨us,p⟩ := front m
    obtain ⟨w,ws,path,same,b,done⟩ := align_bits G l a ((perm_same p).symm.trans h)
    have k : w=v := Prod.ext b (funext (fun j => done j (full j)))
    subst w
    exact .join (route_perm p) (.join path ((ih same.tail).pin v))

end SurveyAffine.Bipartite.Three.Cover

#print axioms SurveyAffine.Bipartite.Three.Cover.Route.reports
#print axioms SurveyAffine.Bipartite.Three.Cover.couple
