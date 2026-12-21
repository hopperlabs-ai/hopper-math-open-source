import SurveyCoverGraph

/-! Use the entire original roster as right coordinates. On the left
put the chosen cover vertices again. Each copy is forced by the 11
count with its original. Unused left places have singleton count zero. -/
namespace SurveyAffine.Bipartite.Three.Cover.Native
open Sites Realization

variable {I : Type} {E : I → I → Prop} {l : List I} {xs ys : List (Site I)}

abbrev Places (I : Type) := Fin 3 → Option I

def places (l : List I) : Places I := fun k => l[k.val]?

theorem finds {x : I} (h : x∈l) (s : l.length≤3) : ∃ k, places l k=some x := by
  obtain ⟨i,hi,e⟩ := List.getElem_of_mem h
  exact ⟨⟨i,by omega⟩,by simp [places,hi,e]⟩

def bit (o : Option I) (x : Site I) := match o with
  | none => false
  | some i => x i

def encode (c : Places I) (x : Site I) : Row I := (fun k => bit (c k) x,x)

def Touch (E : I → I → Prop) (c : Places I) (k : Fin 3) (j : I) :=
  ∃ i, c k=some i ∧ (i=j ∨ E i j ∨ E j i)

noncomputable def layout (E : I → I → Prop) (c : Places I) : Graph I := by
  classical
  exact ⟨⟨false,false,false⟩,fun j =>
    ⟨decide (Touch E c 0 j),decide (Touch E c 1 j),decide (Touch E c 2 j)⟩⟩

theorem seen (E : I → I → Prop) (c : Places I) (j : I) (p q : Moment) :
    view ((layout E c).sees j) p=view ((layout E c).sees j) q ↔
    p.n=q.n ∧ ∀ k, Touch E c k j → axis p k=axis q k := by
  classical
  rw [view_iff]
  simp only [layout,decide_eq_true_eq]
  constructor
  · rintro ⟨n,a,b,d⟩
    refine ⟨n,fun k h => ?_⟩
    have u : k=0 ∨ k=1 ∨ k=2 := by omega
    rcases u with rfl|rfl|rfl
    · exact a h
    · exact b h
    · exact d h
  · rintro ⟨n,h⟩
    exact ⟨n,h 0,h 1,h 2⟩

theorem commuted (i j : I) (xs : List (Site I)) :
    sumOn xs (joint i j)=sumOn xs (joint j i) :=
  s_all xs (fun _ => Int.mul_comm _ _)

theorem encoded {c : Places I} (h : Report E xs ys) :
    Reports (layout E c) (xs.map (encode c)) (ys.map (encode c)) := by
  classical
  constructor
  · apply by_axes
    · rw [total_hist,total_hist,List.length_map,List.length_map,h.frame]
    · intro k
      rw [axis_hist,axis_hist,s_map,s_map]
      cases o : c k with
      | none => simp [encode,o,bit]
      | some i => simp only [encode,o,bit]; exact h.one i
  · simp [pairs,layout,view]
  · intro j
    rw [readings,readings,seen]
    constructor
    · change total (col _ j)=total (col _ j)
      rw [total_col,total_col,s_map,s_map]
      exact h.one j
    · intro k t
      rw [axis_col,axis_col,s_map,s_map]
      obtain ⟨i,o,b⟩ := t
      simp only [encode,o,bit]
      rcases b with rfl|e|e
      · have id (b : Bool) : hit b*hit b=hit b := by cases b <;> rfl
        simp only [id]
        exact h.one _
      · exact h.two i j e
      · have m := h.two j i e
        rw [commuted j i xs,commuted j i ys] at m
        exact m

end SurveyAffine.Bipartite.Three.Cover.Native

#print axioms SurveyAffine.Bipartite.Three.Cover.Native.encoded
