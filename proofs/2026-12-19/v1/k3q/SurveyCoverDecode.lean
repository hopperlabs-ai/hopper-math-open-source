import SurveyCoverEncode

/-! Every row in the fibre still has the prescribed cover copies.
The disagreement cost of a copy is nonnegative and its sum is a
linear combination of the singleton and self-incidence counts. -/
namespace SurveyAffine.Bipartite.Three.Cover.Native
open Sites Realization Gap

variable {I : Type} {E : I → I → Prop} {c : Places I} {l : List I} {us vs : Table I}

def Faithful (c : Places I) (xs : Table I) :=
  ∀ z ∈ xs, ∀ k, z.1 k=bit (c k) z.2

theorem start (c : Places I) (xs : List (Site I)) : Faithful c (xs.map (encode c)) := by
  intro z h k
  obtain ⟨x,_,rfl⟩ := List.mem_map.mp h
  rfl

def disagreement (a b : Bool) := hit a+hit b-2*(hit a*hit b)

theorem cost_ok (a b : Bool) : 0≤disagreement a b ∧ (disagreement a b=0 ↔ a=b) := by
  cases a <;> cases b <;> decide

theorem cost_sum (h : Reports (layout E c) us vs) (k : Fin 3) :
    sumOn us (fun x => disagreement (x.1 k) (bit (c k) x.2)) =
    sumOn vs (fun x => disagreement (x.1 k) (bit (c k) x.2)) := by
  have left := congrArg (fun v => axis v k) h.left
  simp only [axis_hist] at left
  cases o : c k with
  | none => simp [bit,disagreement,left]
  | some i =>
    have m := (seen E c i _ _).mp (h.right i)
    have right : total (col us i)=total (col vs i) := m.1
    have both := m.2 k ⟨i,o,Or.inl rfl⟩
    rw [total_col,total_col] at right
    rw [axis_col,axis_col] at both
    simp only [bit,disagreement,s_sub,s_add,s_scale,left,right,both]

theorem forced (h : Reports (layout E c) us vs) (a : Faithful c us) : Faithful c vs := by
  intro z hz k
  have zero : sumOn vs (fun x => disagreement (x.1 k) (bit (c k) x.2))=0 := by
    rw [←cost_sum h k]
    exact (s_eq us (g:=fun _ => 0) (fun p hp => (cost_ok _ _).2.mpr (a p hp k))).trans (s_zero _)
  exact (cost_ok _ _).2.mp (s_vanish vs (fun _ _ => (cost_ok _ _).1) zero z hz)

theorem pair_axis (a : Faithful c us) (k : Fin 3) (i j : I) (eq : c k=some i) :
    sumOn (us.map Prod.snd) (joint i j)=axis (obs (col us j)) k := by
  rw [s_map,axis_col]
  apply s_eq
  intro z hz
  rw [a z hz k,eq]
  rfl

theorem pair_preserved (h : Reports (layout E c) us vs)
    (a : Faithful c us) (b : Faithful c vs) (k : Fin 3) (i j : I) (eq : c k=some i)
    (edge : E i j ∨ E j i) :
    sumOn (us.map Prod.snd) (joint i j)=sumOn (vs.map Prod.snd) (joint i j) := by
  rw [pair_axis a k i j eq,pair_axis b k i j eq]
  exact ((seen E c j _ _).mp (h.right j)).2 k ⟨i,eq,Or.inr edge⟩

theorem decoded (size : l.length≤3) (cover : VertexCover E l)
    (h : Reports (layout E (places l)) us vs) (a : Faithful (places l) us) :
    Report E (us.map Prod.snd) (vs.map Prod.snd) := by
  have b := forced h a
  constructor
  · have e : total (hist us)=total (hist vs) := congrArg Moment.n h.left
    rw [total_hist,total_hist,Int.ofNat_inj] at e
    rwa [List.length_map,List.length_map]
  · intro i
    have e : total (col us i)=total (col vs i) := ((seen E _ i _ _).mp (h.right i)).1
    rw [total_col,total_col] at e
    rw [s_map,s_map]
    exact e
  · intro i j edge
    rcases cover i j edge with x|y
    · obtain ⟨k,hk⟩ := finds x size
      exact pair_preserved h a b k i j hk (Or.inl edge)
    · obtain ⟨k,hk⟩ := finds y size
      rw [commuted i j,commuted i j (vs.map Prod.snd)]
      exact pair_preserved h a b k j i hk (Or.inr edge)

theorem no_extras (a : Faithful c us) : blanks us=(multiplicity (us.map Prod.snd) empty:Int) := by
  classical
  unfold blanks multiplicity
  rw [List.countP_map,←hit_count,←hit_count]
  apply s_eq
  intro z hz
  have iff : isBlank z=true ↔ z.2=empty := by
    rw [isBlank_iff]
    constructor
    · rintro rfl; rfl
    · intro right
      apply Prod.ext _ right
      funext k
      rw [a z hz k,right]
      cases c k <;> rfl
  have eq : isBlank z=decide (z.2=empty) := by
    by_cases e : z.2=empty
    · rw [iff.mpr e,decide_eq_true e]
    · rw [Bool.eq_false_iff.mpr (fun t => e (iff.mp t)),decide_eq_false e]
  rw [eq]
  rfl

theorem projected_replace (h : Replace us vs) : Changed (us.map Prod.snd) (vs.map Prod.snd) := by
  obtain ⟨a,b,c,ha,hb,x,y⟩ := h
  exact ⟨a.map Prod.snd,b.map Prod.snd,c.map Prod.snd,by simpa,by simpa,
    by simpa only [List.map_append] using x.map Prod.snd,
    by simpa only [List.map_append] using y.map Prod.snd⟩

theorem project (size : l.length≤3) (cover : VertexCover E l)
    (p : Cover.Route (layout E (places l)) us vs) (a : Faithful (places l) us) :
    Path E empty (us.map Prod.snd) (vs.map Prod.snd) := by
  induction p with
  | stay => exact .stay
  | move m r e =>
    rw [no_extras a,no_extras (forced m a)] at e
    exact .move (decoded size cover m a) (projected_replace r) e
  | join left _ ih jh =>
    exact .join (ih a) (jh (forced left.reports a))

end SurveyAffine.Bipartite.Three.Cover.Native

#print axioms SurveyAffine.Bipartite.Three.Cover.Native.forced
#print axioms SurveyAffine.Bipartite.Three.Cover.Native.decoded
#print axioms SurveyAffine.Bipartite.Three.Cover.Native.project
