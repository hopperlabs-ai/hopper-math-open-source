import SurveyThreeGapLift

/-!
A path with two simultaneous controls. It respects the budget of six
replaced rows and in addition changes the empty count by at most two.
We first connect arbitrary couplings of fixed per-word column counts.
-/
namespace SurveyAffine.Bipartite.Three.Gap
open Realization
variable {J : Type} {xs ys zs : Table J} {u v : Row J}

inductive Route {J : Type} : Table J → Table J → Prop where
  | stay {a} : Route a a
  | move {a b} : Move 6 a b → (blanks a - blanks b).natAbs ≤ 2 → Route a b
  | join {a b c} : Route a b → Route b c → Route a c

theorem Route.path (p : Route xs ys) : Path 6 xs ys := by
  induction p with
  | stay => exact .stay
  | move m _ => exact .step .stay m
  | join _ _ a b => exact Realization.join a b

theorem Route.symm (p : Route xs ys) : Route ys xs := by
  induction p with
  | stay => exact .stay
  | move m e =>
    obtain ⟨old,new,keep,a,b,l,r⟩ := m.replace
    exact .move ⟨fun i j s t => (m.same i j s t).symm,new,old,keep,b,a,r,l⟩ (by omega)
  | join _ _ a b => exact .join b a

theorem Route.pin (p : Route xs ys) (u : Row J) : Route (u::xs) (u::ys) := by
  induction p with
  | stay => exact .stay
  | move m e =>
    obtain ⟨old,new,keep,a,b,l,r⟩ := m.replace
    refine .move ⟨?_,old,new,u::keep,a,b,?_,?_⟩ ?_
    · intro i j s t
      rw [List.countP_cons,List.countP_cons,m.same]
    · exact (l.cons u).trans List.perm_middle.symm
    · exact (r.cons u).trans List.perm_middle.symm
    · rw [blanks_cons,blanks_cons]
      omega
  | join _ _ a b => exact .join a b

theorem Route.append (p : Route xs ys) (extra : Table J) :
    Route (xs ++ extra) (ys ++ extra) := by
  induction p with
  | stay => exact .stay
  | move m e =>
    obtain ⟨old,new,keep,a,b,l,r⟩ := m.replace
    refine .move ⟨?_,old,new,keep++extra,a,b,?_,?_⟩ ?_
    · intro i j s t
      rw [List.countP_append,List.countP_append,m.same]
    · simpa only [List.append_assoc] using l.append_right extra
    · simpa only [List.append_assoc] using r.append_right extra
    · rw [blanks_append,blanks_append]
      omega
  | join _ _ a b => exact .join a b

theorem perm (p : xs.Perm ys) : Route xs ys :=
  .move ⟨(perm_same p).edges,[],[],ys,by simp,by simp,p,List.Perm.refl _⟩
    (by rw [blanks_perm p]; simp)

private theorem pair_size (u v : Row J) : 0 ≤ blanks [u,v] ∧ blanks [u,v] ≤ 2 := by
  have b := List.countP_le_length (p := isBlank) (l := [u,v])
  change 0 ≤ (([u,v].countP isBlank : Nat) : Int) ∧ (([u,v].countP isBlank : Nat) : Int) ≤ 2
  simp only [List.length_cons,List.length_nil] at b
  omega

private theorem swap [DecidableEq J] (p : xs.Perm (v::zs)) (left : u.1 = v.1) (j : J) :
    Same (u::xs) (install u j (v.2 j)::install v j (u.2 j)::zs) ∧
    Route (u::xs) (install u j (v.2 j)::install v j (u.2 j)::zs) := by
  let a := install u j (v.2 j)
  let b := install v j (u.2 j)
  have keep := (Realization.exchange p left j).1
  refine ⟨keep,.move ⟨keep.edges,[u,v],[a,b],zs,by simp,by simp,p.cons u,List.Perm.refl _⟩ ?_⟩
  rw [blanks_perm (p.cons u)]
  change (blanks ([u,v] ++ zs) - blanks ([a,b] ++ zs)).natAbs ≤ 2
  rw [blanks_append,blanks_append]
  have := pair_size u v
  have := pair_size a b
  omega

private theorem align (l : List J) (left : u.1 = v.1) (h : Same (u::xs) (v::ys)) :
    ∃ w zs, Route (u::xs) (w::zs) ∧ Same (w::zs) (v::ys) ∧ w.1 = v.1 ∧
      ∀ j ∈ l, w.2 j = v.2 j := by
  classical
  induction l with
  | nil => exact ⟨u,xs,.stay,h,left,by simp⟩
  | cons j l ih =>
    obtain ⟨w,zs,path,same,eq,done⟩ := ih
    by_cases matchBit : w.2 j = v.2 j
    · exact ⟨w,zs,path,same,eq,by simpa only [List.forall_mem_cons] using And.intro matchBit done⟩
    obtain ⟨a,ha,al,ar⟩ := same.pick j
    obtain ⟨bs,order⟩ := front ((List.mem_cons.mp ha).resolve_left (fun e => matchBit (e ▸ ar)))
    obtain ⟨keep,move⟩ := swap order (eq.trans al.symm) j
    refine ⟨_,_,.join path move,keep.symm.trans same,eq,?_⟩
    intro k hk
    by_cases e : k = j
    · simp [install,e,ar]
    · simp [install,e,done k ((List.mem_cons.mp hk).resolve_left e)]

theorem couple (l : List J) (full : ∀ j, j ∈ l) (j₀ : J) (h : Same xs ys) : Route xs ys := by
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
    exact .join (perm p) (.join path ((ih same.tail).pin v))

end SurveyAffine.Bipartite.Three.Gap

#print axioms SurveyAffine.Bipartite.Three.Gap.Route.path
#print axioms SurveyAffine.Bipartite.Three.Gap.couple
