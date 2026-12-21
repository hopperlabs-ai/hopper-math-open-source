import SurveyCoverMinor

/-! The unrestricted fibre of the lifted six-row instance consists
of exactly two disjoint multisets. Their empty counts are zero and two. -/
namespace SurveyAffine.Bipartite.Three.Cover.Native
open Sites

variable {I : Type} {E : I → I → Prop} {xs ys zs : List (Site I)}

structure Obstruction (E : I → I → Prop) (p : Site I) (xs ys : List (Site I)) : Prop where
  length : xs.length=6
  report : Report E xs ys
  disjoint : ∀ x∈xs, x∉ys
  low : multiplicity xs p=0
  high : multiplicity ys p=2
  only : ∀ zs, Report E xs zs → zs.Perm xs ∨ zs.Perm ys

namespace K4Minor

variable (M : K4Minor E)

private theorem singles : ∀ i : Fin 4,
    sumOn Six.first (fun x => hit (flag x i))=sumOn Six.second (fun x => hit (flag x i)) := by
  decide +kernel

private theorem pairs : ∀ i j : Fin 4,
    sumOn Six.first (fun x => hit (flag x i)*hit (flag x j))=
    sumOn Six.second (fun x => hit (flag x i)*hit (flag x j)) := by
  decide +kernel

theorem equal_reports : Report E (Six.first.map M.expand) (Six.second.map M.expand) := by
  refine ⟨rfl,fun i => ?_,fun i j _ => ?_⟩
  · rw [s_map,s_map]
    cases h : M.label i with
    | none => simp [coord,expand,h]
    | some a => simp only [coord,expand,h]; exact singles a
  · rw [s_map,s_map]
    cases h : M.label i with
    | none => simp [joint,coord,expand,h]
    | some a =>
      cases k : M.label j with
      | none => simp [joint,coord,expand,k]
      | some b => simp only [joint,coord,expand,h,k]; exact pairs a b

theorem apart : ∀ z∈Six.first.map M.expand, z∉Six.second.map M.expand := by
  intro z a b
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp a
  obtain ⟨y,hy,e⟩ := List.mem_map.mp b
  have eq : y=x := by simpa only [M.read_expand] using congrArg M.read e
  subst y
  simp [Six.first,Six.second] at hx hy
  grind

def vacant : FourWord := (false,false,false,false)

theorem empty_iff (x : FourWord) : M.expand x=empty ↔ x=vacant := by
  constructor
  · intro e
    rw [←M.read_expand x,e]
    rfl
  · rintro rfl
    funext i
    cases e : M.label i with
    | none => simp [expand,e,empty]
    | some a =>
      have off : ∀ b, flag vacant b=false := by decide
      simp [expand,e,empty,off]

theorem count_empty (l : List FourWord) :
    multiplicity (l.map M.expand) empty=l.countP (fun x => decide (x=vacant)) := by
  classical
  simp [multiplicity,List.countP_map,Function.comp_def,M.empty_iff]

theorem only (zs : List (Site I)) (e : Report E (Six.first.map M.expand) zs) :
    zs.Perm (Six.first.map M.expand) ∨ zs.Perm (Six.second.map M.expand) := by
  have back := M.recover e
  have f : Report E (Six.first.map M.expand) ((zs.map M.read).map M.expand) := by rwa [back]
  rcases Six.only_rows _ ((M.preserve f).symm.trans Six.first_report) with p|p
  · left; simpa only [back] using p.map M.expand
  · right; simpa only [back] using p.map M.expand

theorem obstruction : Obstruction E empty (Six.first.map M.expand) (Six.second.map M.expand) :=
  ⟨rfl,M.equal_reports,M.apart,by rw [M.count_empty]; decide,
    by rw [M.count_empty]; decide,M.only⟩

end K4Minor

theorem Obstruction.flip (w : Obstruction E empty xs ys) (p : Site I) :
    Obstruction E p (xs.map (Sites.flip p)) (ys.map (Sites.flip p)) := by
  have count (us : List (Site I)) :
      multiplicity (us.map (Sites.flip p)) p=multiplicity us empty := by
    rw [←count_flipped,map_twice]; rfl
  refine ⟨by rw [List.length_map,w.length],w.report.flip p,?_,by rw [count,w.low],
    by rw [count,w.high],?_⟩
  · intro z hx hy
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hx
    obtain ⟨b,hb,eq⟩ := List.mem_map.mp hy
    have e : b=a := by simpa only [flip_twice] using congrArg (Sites.flip p) eq
    exact w.disjoint a ha (e ▸ hb)
  · intro zs e
    have r := e.flip p
    rw [map_twice] at r
    rcases w.only _ r with h|h
    · left; simpa only [map_twice] using h.map (Sites.flip p)
    · right; simpa only [map_twice] using h.map (Sites.flip p)

theorem K4Minor.witness (M : K4Minor E) (p : Site I) :
    ∃ xs ys : List (Site I), Obstruction E p xs ys :=
  ⟨_,_,M.obstruction.flip p⟩

theorem mult_perm {p : Site I} (h : xs.Perm ys) : multiplicity xs p=multiplicity ys p :=
  by unfold multiplicity; rw [h.countP_eq]

theorem Obstruction.only_counts {p : Site I} (w : Obstruction E p xs ys)
    (e : Report E xs zs) : multiplicity zs p=0 ∨ multiplicity zs p=2 := by
  rcases w.only _ e with h|h
  · exact Or.inl ((mult_perm h).trans w.low)
  · exact Or.inr ((mult_perm h).trans w.high)

theorem K4Minor.union_example (M : K4Minor E) :
    ∃ xs ys : List (Site I), Report E xs ys ∧ covered xs=4 ∧ covered ys=6 ∧
      ∀ zs, Report E xs zs → covered zs=4 ∨ covered zs=6 := by
  obtain ⟨a,b,w⟩ := M.witness empty
  have frame := w.report.frame
  have len := w.length
  have x := w.low
  have y := w.high
  change multiplicity a (fun _ => false)=0 at x
  change multiplicity b (fun _ => false)=2 at y
  refine ⟨b,a,w.report.symm,by unfold covered; omega,by unfold covered; omega,?_⟩
  intro zs e
  have h := w.only_counts (w.report.trans e)
  have := e.frame
  unfold empty at h
  unfold covered
  omega

end SurveyAffine.Bipartite.Three.Cover.Native

#print axioms SurveyAffine.Bipartite.Three.Cover.Native.K4Minor.obstruction
#print axioms SurveyAffine.Bipartite.Three.Cover.Native.K4Minor.witness
#print axioms SurveyAffine.Bipartite.Three.Cover.Native.K4Minor.union_example
