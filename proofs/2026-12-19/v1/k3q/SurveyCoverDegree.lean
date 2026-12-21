import SurveyCoverObstruction

/-! A degree lower bound without a jump constraint. Thus the failure
of a path of degree five cannot be caused by the chosen cell. -/
namespace SurveyAffine.Bipartite.Three.Cover.Native
open Sites

variable {I : Type} {E : I → I → Prop} {p : Site I} {d : Nat}
variable {xs ys zs : List (Site I)}

def Replacement (d : Nat) (xs ys : List (Site I)) :=
  ∃ old new kept : List (Site I), old.length≤d ∧ new.length≤d ∧
    xs.Perm (old++kept) ∧ ys.Perm (new++kept)

inductive Moves (E : I → I → Prop) (d : Nat) : List (Site I) → List (Site I) → Prop where
  | stay {a} : Moves E d a a
  | step {a b c} : Moves E d a b → Report E b c → Replacement d b c → Moves E d a c

def Universal (E : I → I → Prop) (d : Nat) :=
  ∀ xs ys, Report E xs ys → Moves E d xs ys

theorem Moves.join (h : Moves E d xs ys) (k : Moves E d ys zs) : Moves E d xs zs := by
  induction k with
  | stay => exact h
  | step _ e r ih => exact .step ih e r

theorem Moves.report (h : Moves E d xs ys) : Report E xs ys := by
  induction h with
  | stay => exact Report.refl _ _
  | step _ e _ ih => exact ih.trans e

theorem Path.moves (h : Path E p xs ys) (hd : 6≤d) : Moves E d xs ys := by
  induction h with
  | stay => exact .stay
  | move e changed _ =>
    obtain ⟨a,b,c,ha,hb,l,r⟩ := changed
    exact .step .stay e ⟨a,b,c,Nat.le_trans ha hd,Nat.le_trans hb hd,l,r⟩
  | join _ _ a b => exact a.join b

theorem Obstruction.stuck (w : Obstruction E p xs ys) (hd : d<6) (h : Moves E d xs zs) :
    zs.Perm xs := by
  induction h with
  | stay => exact List.Perm.refl _
  | @step b c prev e replace ih =>
    rcases w.only c (prev.report.trans e) with first|second
    · exact first
    obtain ⟨old,new,kept,ha,_,l,r⟩ := replace
    have eq := ih.length_eq
    have len := l.length_eq
    rw [List.length_append] at len
    have pos : kept≠[] := by
      intro empty
      have := w.length
      rw [empty,List.length_nil] at len
      omega
    obtain ⟨z,hz⟩ := List.exists_mem_of_ne_nil kept pos
    have left := ih.mem_iff.mp (l.mem_iff.mpr (List.mem_append.mpr (Or.inr hz)))
    have right := second.mem_iff.mp (r.mem_iff.mpr (List.mem_append.mpr (Or.inr hz)))
    exact False.elim (w.disjoint z left right)

theorem Obstruction.threshold (w : Obstruction E p xs ys) (d : Nat) :
    Moves E d xs ys ↔ 6≤d := by
  constructor
  · intro path
    by_cases h : d<6
    · have e : multiplicity ys p=multiplicity xs p := mult_perm (w.stuck h path)
      rw [w.low,w.high] at e
      omega
    · omega
  · intro bound
    have a := w.length
    have b := w.report.frame
    exact .step .stay w.report ⟨xs,ys,[],by omega,by omega,by simp,by simp⟩

theorem K4Minor.lower (M : K4Minor E) (p : Site I) :
    ∃ xs ys : List (Site I), Obstruction E p xs ys ∧ (∀ d, Moves E d xs ys ↔ 6≤d) ∧
      ∀ zs, Report E xs zs → multiplicity zs p=0 ∨ multiplicity zs p=2 := by
  obtain ⟨a,b,w⟩ := M.witness p
  exact ⟨a,b,w,w.threshold,fun _ => w.only_counts⟩

end SurveyAffine.Bipartite.Three.Cover.Native

#print axioms SurveyAffine.Bipartite.Three.Cover.Native.Obstruction.threshold
#print axioms SurveyAffine.Bipartite.Three.Cover.Native.K4Minor.lower
