import SurveyThreeCounts

/-!
Elementary path operations and coupling at fixed word counts and fixed
per-word column counts. Two rows with the same left word may exchange
one right bit while preserving every column count.
-/
namespace SurveyAffine.Bipartite.Three.Realization
open Sites
variable {J : Type} {xs ys zs : Table J} {u v : Row J}

theorem join (h : Path 6 xs ys) (g : Path 6 ys zs) : Path 6 xs zs := by
  induction g with
  | stay => exact h
  | step _ m ih => exact .step ih m

theorem pin (h : Path 6 xs ys) (u : Row J) : Path 6 (u::xs) (u::ys) := by
  induction h with
  | stay => exact .stay
  | step _ m ih =>
    obtain ⟨old,new,kept,lo,hi,p,q⟩ := m.replace
    refine .step ih ⟨?_,old,new,u::kept,lo,hi,?_,?_⟩
    · intro i j a b
      rw [List.countP_cons,List.countP_cons,m.same]
    · exact (p.cons u).trans List.perm_middle.symm
    · exact (q.cons u).trans List.perm_middle.symm

structure Same (xs ys : Table J) : Prop where
  left : hist xs = hist ys
  right : ∀ j, col xs j = col ys j

theorem Same.edges (h : Same xs ys) : Edges xs ys :=
  Realization.edges (congrArg obs h.left) (fun j => congrArg obs (h.right j))

theorem Same.trans (h : Same xs ys) (k : Same ys zs) : Same xs zs :=
  ⟨h.left.trans k.left,fun j => (h.right j).trans (k.right j)⟩

theorem Same.symm (h : Same xs ys) : Same ys xs :=
  ⟨h.left.symm,fun j => (h.right j).symm⟩

theorem Same.tail (h : Same (u::xs) (u::ys)) : Same xs ys := by
  constructor
  · funext x
    have a := congrFun h.left x
    rw [hist_cons,hist_cons] at a
    omega
  · intro j
    funext x
    have a := congrFun (h.right j) x
    rw [col_cons,col_cons] at a
    omega

theorem perm_sum (p : xs.Perm ys) (f : Row J → Int) : sumOn xs f = sumOn ys f := by
  induction p with
  | nil => rfl
  | cons _ _ ih => rw [s_cons,s_cons,ih]
  | swap => simp only [s_cons]; omega
  | trans _ _ ih jh => exact ih.trans jh

theorem perm_same (p : xs.Perm ys) : Same xs ys :=
  ⟨funext (fun _ => perm_sum p _),fun _ => funext (fun _ => perm_sum p _)⟩

theorem perm_path (p : xs.Perm ys) : Path 6 xs ys :=
  .step .stay ⟨(perm_same p).edges,[],[],ys,by simp,by simp,p,List.Perm.refl _⟩

theorem front (h : u ∈ xs) : ∃ zs, xs.Perm (u::zs) := by
  induction xs with
  | nil => cases h
  | cons a xs ih =>
    rcases List.mem_cons.mp h with rfl|m
    · exact ⟨_,List.Perm.refl _⟩
    · obtain ⟨zs,k⟩ := ih m
      exact ⟨a::zs,(k.cons a).trans (.swap _ _ _)⟩

def votes (xs : Table J) (x : X) (j : J) (b : Bool) :=
  sumOn xs (fun w => atWord x w * hit (w.2 j == b))

theorem votes_eq (xs : Table J) (x : X) (j : J) (b : Bool) :
    votes xs x j b = if b then col xs j x else hist xs x - col xs j x := by
  cases b <;> simp [votes,hist,col,tally,Int.mul_sub,s_sub]

theorem Same.pick (h : Same xs (v::ys)) (j : J) :
    ∃ w ∈ xs, w.1 = v.1 ∧ w.2 j = v.2 j := by
  let x := code v.1
  let b := v.2 j
  have eq : votes xs x j b = votes (v::ys) x j b := by
    rw [votes_eq,votes_eq,h.left,h.right]
  have nn : 0 ≤ votes ys x j b :=
    s_nonneg _ (fun _ _ => Int.mul_nonneg (hit_nonneg _) (hit_nonneg _))
  have vv : votes (v::ys) x j b = 1 + votes ys x j b := by
    simp [votes,x,b,atWord]
  apply Classical.byContradiction
  intro bad
  have zero : votes xs x j b = 0 := by
    refine (s_eq xs (g := fun _ => 0) ?_).trans (s_zero xs)
    intro w hw
    by_cases k : code w.1 = x
    · have left : w.1 = v.1 := by simpa only [x,read_code] using congrArg bits k
      have right : w.2 j ≠ b := fun p => bad ⟨w,hw,left,p⟩
      have z : (w.2 j == b) = false := Bool.eq_false_iff.mpr (fun on => right (beq_iff_eq.mp on))
      simp [z]
    · simp [atWord,k]
  omega

variable [DecidableEq J]

def install (u : Row J) (j : J) (a : Bool) : Row J :=
  (u.1,fun k => if k = j then a else u.2 k)

theorem exchange (p : xs.Perm (v::zs)) (left : u.1 = v.1) (j : J) :
    Same (u::xs) (install u j (v.2 j)::install v j (u.2 j)::zs) ∧
    Path 6 (u::xs) (install u j (v.2 j)::install v j (u.2 j)::zs) := by
  have h : Same (u::xs) (install u j (v.2 j)::install v j (u.2 j)::zs) := by
    apply (perm_same (p.cons u)).trans
    constructor
    · funext x
      simp only [hist_cons,atWord,install]
    · intro k
      funext x
      by_cases e : k = j <;> simp [col_cons,atWord,install,e,left] <;> omega
  exact ⟨h,.step .stay ⟨h.edges,[u,v],[install u j (v.2 j),install v j (u.2 j)],zs,
    by simp,by simp,p.cons u,List.Perm.refl _⟩⟩

theorem align (l : List J) (left : u.1 = v.1) (h : Same (u::xs) (v::ys)) :
    ∃ w zs, Path 6 (u::xs) (w::zs) ∧ Same (w::zs) (v::ys) ∧ w.1 = v.1 ∧
      ∀ j ∈ l, w.2 j = v.2 j := by
  induction l with
  | nil => exact ⟨u,xs,.stay,h,left,by simp⟩
  | cons j l ih =>
    obtain ⟨w,zs,path,same,eq,done⟩ := ih
    by_cases matchBit : w.2 j = v.2 j
    · exact ⟨w,zs,path,same,eq,by simpa only [List.forall_mem_cons] using And.intro matchBit done⟩
    obtain ⟨a,ha,al,ar⟩ := same.pick j
    have mem : a ∈ zs := (List.mem_cons.mp ha).resolve_left (fun e => matchBit (e ▸ ar))
    obtain ⟨bs,perm⟩ := front mem
    obtain ⟨keep,move⟩ := exchange perm (eq.trans al.symm) j
    refine ⟨_,_,join path move,keep.symm.trans same,eq,?_⟩
    intro k hk
    by_cases e : k = j
    · simp [install,e,ar]
    · have m := (List.mem_cons.mp hk).resolve_left e
      simp [install,e,done k m]

omit [DecidableEq J] in
theorem coupling (l : List J) (full : ∀ j, j ∈ l) (j₀ : J)
    (h : Same xs ys) : Path 6 xs ys := by
  classical
  induction ys generalizing xs with
  | nil =>
    have eq := congrArg total h.left
    rw [total_hist,total_hist,Int.ofNat_inj] at eq
    have : xs = [] := List.eq_nil_of_length_eq_zero eq
    subst xs
    exact .stay
  | cons v ys ih =>
    obtain ⟨u,m,a,_⟩ := h.pick j₀
    obtain ⟨us,p⟩ := front m
    obtain ⟨w,ws,path,same,b,done⟩ := align l a ((perm_same p).symm.trans h)
    have k : w = v := Prod.ext b (funext (fun j => done j (full j)))
    subst w
    exact join (perm_path p) (join path (pin (ih same.tail) v))

end SurveyAffine.Bipartite.Three.Realization

#print axioms SurveyAffine.Bipartite.Three.Realization.exchange
#print axioms SurveyAffine.Bipartite.Three.Realization.coupling
