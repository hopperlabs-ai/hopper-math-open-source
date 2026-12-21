import SurveyCoverDecode
import SurveyThreeLower

/-! A rooted branch-set model of a four-clique minor. The four
nonempty disjoint branch sets are the fibres of the optional label.
Edges can be recorded in either orientation. Vertices outside the
model are permitted, and no induced-minor hypothesis is made. -/
namespace SurveyAffine.Bipartite.Three.Cover.Native
open Sites

abbrev FourWord := SurveyWidth.Row

def Adj {I : Type} (E : I → I → Prop) (i j : I) := E i j ∨ E j i

inductive Branch {I : Type} (E : I → I → Prop) (label : I → Option (Fin 4))
    (b : Fin 4) (root : I) : I → Prop where
  | start : label root=some b → Branch E label b root root
  | step {i j} : Branch E label b root i → Adj E i j → label j=some b → Branch E label b root j

structure K4Minor {I : Type} (E : I → I → Prop) where
  label : I → Option (Fin 4)
  root : Fin 4 → I
  member : ∀ b, label (root b)=some b
  connected : ∀ b i, label i=some b → Branch E label b (root b) i
  adjacent : ∀ a b, a≠b → ∃ i j, label i=some a ∧ label j=some b ∧ Adj E i j

variable {I : Type} {E : I → I → Prop} {i j : I} {xs ys : List (Site I)}

theorem Report.joint_adj (h : Report E xs ys) (a : Adj E i j) :
    sumOn xs (joint i j)=sumOn ys (joint i j) := by
  rcases a with e|e
  · exact h.two i j e
  · rw [commuted i j xs,commuted i j ys]
    exact h.two j i e

theorem Report.force_zero (h : Report E xs ys) (off : ∀ w∈xs, w i=false) :
    ∀ w∈ys, w i=false := by
  have z : sumOn ys (coord i)=0 := by
    rw [←h.one i]
    exact (s_eq xs (g:=fun _ => 0) (fun w hw => by rw [coord,off w hw,hit_f])).trans (s_zero _)
  intro w hw
  have k := s_vanish ys (f:=coord i) (fun _ _ => hit_nonneg _) z w hw
  cases e : w i
  · rfl
  · simp [coord,e] at k

theorem Report.force_equal (h : Report E xs ys) (a : Adj E i j)
    (copy : ∀ w∈xs, w i=w j) : ∀ w∈ys, w i=w j := by
  have one (k : I) : sumOn xs (fun w => hit (w k))=sumOn ys (fun w => hit (w k)) := h.one k
  have joint' : sumOn xs (fun w => hit (w i)*hit (w j))=sumOn ys (fun w => hit (w i)*hit (w j)) :=
    h.joint_adj a
  have z : sumOn ys (fun w => disagreement (w i) (w j))=0 := by
    have same : sumOn xs (fun w => disagreement (w i) (w j))=0 :=
      (s_eq xs (g:=fun _ => 0) (fun w hw => (cost_ok _ _).2.mpr (copy w hw))).trans (s_zero _)
    simp only [disagreement,s_sub,s_add,s_scale,one,joint'] at same ⊢
    exact same
  intro w hw
  exact (cost_ok _ _).2.mp (s_vanish ys (fun _ _ => (cost_ok _ _).1) z w hw)

namespace K4Minor

def flag (x : FourWord) (i : Fin 4) :=
  match i.val with
  | 0 => x.1
  | 1 => x.2.1
  | 2 => x.2.2.1
  | _ => x.2.2.2

variable (M : K4Minor E)

def expand (x : FourWord) : Site I := fun i =>
  match M.label i with
  | none => false
  | some b => flag x b

def read (z : Site I) : FourWord := (z (M.root 0),z (M.root 1),z (M.root 2),z (M.root 3))

theorem read_expand (x : FourWord) : M.read (M.expand x)=x := by
  simp only [read,expand,M.member]
  rfl

theorem original (z : Site I) (a : Fin 4) : flag (M.read z) a=z (M.root a) := by
  have e : a=0 ∨ a=1 ∨ a=2 ∨ a=3 := by omega
  rcases e with rfl|rfl|rfl|rfl <;> rfl

theorem preserve {us vs : List FourWord} (h : Report E (us.map M.expand) (vs.map M.expand)) :
    SurveyWidth.rowReport us=SurveyWidth.rowReport vs := by
  have frame := h.frame
  rw [List.length_map,List.length_map] at frame
  have single (b : Fin 4) :
      (us.countP (fun x => flag x b):Int)=(vs.countP (fun x => flag x b):Int) := by
    have e := h.one (M.root b)
    rw [s_map,s_map] at e
    rw [←hit_count,←hit_count]
    simpa only [coord,expand,M.member] using e
  have pair (a b : Fin 4) (ne : a≠b) :
      (us.countP (fun x => flag x a && flag x b):Int)=
      (vs.countP (fun x => flag x a && flag x b):Int) := by
    obtain ⟨i,j,hi,hj,adj⟩ := M.adjacent a b ne
    have e := h.joint_adj adj
    rw [s_map,s_map] at e
    rw [←hit_count,←hit_count]
    simpa only [joint,coord,expand,hi,hj,hit_and] using e
  simp only [SurveyWidth.rowReport,List.cons.injEq,and_true]
  exact ⟨congrArg Int.ofNat frame,single 0,single 1,single 2,single 3,
    pair 0 1 (by decide),pair 0 2 (by decide),pair 0 3 (by decide),
    pair 1 2 (by decide),pair 1 3 (by decide),pair 2 3 (by decide)⟩

theorem constant_branch {us : List FourWord} (h : Report E (us.map M.expand) ys)
    {a : Fin 4} {v : I} (path : Branch E M.label a (M.root a) v) :
    M.label v=some a ∧ ∀ z∈ys, z v=z (M.root a) := by
  induction path with
  | start e => exact ⟨e,fun _ _ => rfl⟩
  | @step u v _ adj hv ih =>
    have same : ∀ x∈us.map M.expand, x u=x v := by
      intro x hx
      obtain ⟨w,_,rfl⟩ := List.mem_map.mp hx
      simp [expand,ih.1,hv]
    exact ⟨hv,fun z hz => (h.force_equal adj same z hz).symm.trans (ih.2 z hz)⟩

theorem recover {us : List FourWord} (h : Report E (us.map M.expand) ys) :
    (ys.map M.read).map M.expand=ys := by
  rw [List.map_map]
  refine Eq.trans ?_ (List.map_id ys)
  apply List.map_congr_left
  intro z hz
  change M.expand (M.read z)=z
  funext i
  cases e : M.label i with
  | none =>
    have off : ∀ x∈us.map M.expand, x i=false := by
      intro x hx
      obtain ⟨w,_,rfl⟩ := List.mem_map.mp hx
      simp [expand,e]
    simp [expand,e,h.force_zero off z hz]
  | some b =>
    have eq := (M.constant_branch h (M.connected b i e)).2 z hz
    simp only [expand,e,M.original,eq]

end K4Minor
end SurveyAffine.Bipartite.Three.Cover.Native

#print axioms SurveyAffine.Bipartite.Three.Cover.Native.K4Minor.preserve
#print axioms SurveyAffine.Bipartite.Three.Cover.Native.K4Minor.recover
