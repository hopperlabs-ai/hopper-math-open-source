import SurveyCoverRoute

/-! Native binary graph data. Count every vertex, including isolates,
and the joint 11 cell at each reported edge. The edge relation need
not contain both orientations. -/
namespace SurveyAffine.Bipartite.Three.Cover.Native
open Sites Realization

variable {I : Type} {E : I → I → Prop} {xs ys zs : List (Site I)}

def VertexCover (E : I → I → Prop) (l : List I) :=
  ∀ i j, E i j → i∈l ∨ j∈l

def AtMostThree (E : I → I → Prop) := ∃ l : List I, l.length≤3 ∧ VertexCover E l

structure Report (E : I → I → Prop) (xs ys : List (Site I)) : Prop where
  frame : xs.length=ys.length
  one (i : I) : sumOn xs (coord i)=sumOn ys (coord i)
  two (i j : I) : E i j → sumOn xs (joint i j)=sumOn ys (joint i j)

theorem Report.refl (E : I → I → Prop) (xs : List (Site I)) : Report E xs xs :=
  ⟨rfl,fun _ => rfl,fun _ _ _ => rfl⟩

theorem Report.symm (h : Report E xs ys) : Report E ys xs :=
  ⟨h.frame.symm,fun i => (h.one i).symm,fun i j e => (h.two i j e).symm⟩

theorem Report.trans (h : Report E xs ys) (k : Report E ys zs) : Report E xs zs :=
  ⟨h.frame.trans k.frame,fun i => (h.one i).trans (k.one i),
    fun i j e => (h.two i j e).trans (k.two i j e)⟩

theorem Report.flip (h : Report E xs ys) (p : Site I) :
    Report E (xs.map (Sites.flip p)) (ys.map (Sites.flip p)) := by
  have once (i) : sumOn xs (fun x => hit (x i))=sumOn ys (fun x => hit (x i)) := h.one i
  refine ⟨by simp [h.frame],?_,?_⟩
  · intro i
    cases pi : p i <;> simp [s_map,coord,Sites.flip,pi,s_one,s_sub,h.frame,once]
  · intro i j e
    have both : sumOn xs (fun x => hit (x i)*hit (x j)) =
        sumOn ys (fun x => hit (x i)*hit (x j)) := h.two i j e
    cases pi : p i <;> cases pj : p j <;>
      simp [s_map,joint,coord,Sites.flip,pi,pj,Int.sub_mul,Int.mul_sub,s_sub,s_one,h.frame,once,both]

def Changed (xs ys : List (Site I)) :=
  ∃ old new kept : List (Site I), old.length≤6 ∧ new.length≤6 ∧
    xs.Perm (old++kept) ∧ ys.Perm (new++kept)

inductive Path (E : I → I → Prop) (p : Site I) : List (Site I) → List (Site I) → Prop where
  | stay {a} : Path E p a a
  | move {a b} : Report E a b → Changed a b →
      ((multiplicity a p:Int)-multiplicity b p).natAbs≤2 → Path E p a b
  | join {a b c} : Path E p a b → Path E p b c → Path E p a c

theorem Path.report {p : Site I} (h : Path E p xs ys) : Report E xs ys := by
  induction h with
  | stay => exact Report.refl _ _
  | move m _ _ => exact m
  | join _ _ a b => exact a.trans b

theorem change_map (h : Changed xs ys) (f : Site I → Site I) :
    Changed (xs.map f) (ys.map f) := by
  obtain ⟨a,b,c,ha,hb,l,r⟩ := h
  exact ⟨a.map f,b.map f,c.map f,by simpa,by simpa,
    by simpa only [List.map_append] using l.map f,by simpa only [List.map_append] using r.map f⟩

def empty : Site I := fun _ => false

theorem Path.unflip (h : Path E empty xs ys) (p : Site I) :
    Path E p (xs.map (flip p)) (ys.map (flip p)) := by
  have count (us : List (Site I)) : multiplicity (us.map (flip p)) p=multiplicity us empty := by
    rw [←count_flipped,map_twice]
    rfl
  induction h with
  | stay => exact .stay
  | move m c j => exact .move (m.flip p) (change_map c (flip p)) (by rw [count,count]; exact j)
  | join _ _ a b => exact .join a b

theorem Path.hit {p : Site I} (h : Path E p xs ys) (k : Nat) (lo : multiplicity xs p≤k)
    (hi : k≤multiplicity ys p) :
    ∃ zs, Report E xs zs ∧ k≤multiplicity zs p ∧ multiplicity zs p≤k+1 := by
  induction h with
  | stay => exact ⟨_,Report.refl _ _,by omega,by omega⟩
  | @move a b e _ jump =>
    by_cases t : k=multiplicity a p
    · exact ⟨a,Report.refl _ _,by omega,by omega⟩
    · exact ⟨b,e,hi,by omega⟩
  | @join a b c x _ ih jh =>
    by_cases t : k≤multiplicity b p
    · exact ih lo t
    · obtain ⟨z,e,u,v⟩ := jh (by omega) hi
      exact ⟨z,x.report.trans e,u,v⟩

end SurveyAffine.Bipartite.Three.Cover.Native

#print axioms SurveyAffine.Bipartite.Three.Cover.Native.Report.flip
#print axioms SurveyAffine.Bipartite.Three.Cover.Native.Path.hit
