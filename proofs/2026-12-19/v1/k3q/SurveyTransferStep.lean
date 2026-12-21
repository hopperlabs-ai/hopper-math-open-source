import SurveyGrayFibre

/-!
The bipartite report can also expose its terminal cell as the empty word.
Each flip only permutes the four binary entries of an edge. A competitor is
tested against the unconstrained edge counts before any support restriction.
-/
namespace SurveyAffine.Bipartite
open Sites Network

variable {I J A B : Type} {xs ys : List (Dual I J)} {n gap : Nat}

def blank (I J : Type) : Dual I J := (fun _ => false,fun _ => false)

noncomputable def occurrences (xs : List (Dual I J)) (v : Dual I J) : Nat := by
  classical
  exact xs.countP (fun u => decide (u = v))

noncomputable def occupied (xs : List (Dual I J)) := xs.length - occurrences xs (blank I J)

theorem occurrences_le (xs : List (Dual I J)) (v : Dual I J) :
    occurrences xs v ≤ xs.length := by
  unfold occurrences
  exact List.countP_le_length

theorem occurrences_map (f : Dual I J → Dual A B) (inj : ∀ u v, f u = f v → u = v)
    (xs : List (Dual I J)) (p : Dual I J) :
    occurrences (xs.map f) (f p) = occurrences xs p := by
  classical
  have e (u : Dual I J) : decide (f u = f p) = decide (u = p) := by
    apply Bool.eq_iff_iff.mpr
    rw [decide_eq_true_eq,decide_eq_true_eq]
    exact ⟨inj u p,congrArg f⟩
  simp only [occurrences,List.countP_map,Function.comp_def,e]

/-- Transport through an encoding and a decoder. A matching report must
    decode and re-encode exactly, which can be stricter than injectivity. -/
theorem TwoTables.transport (t : TwoTables xs ys n) (f : Dual I J → Dual A B)
    (g : Dual A B → Dual I J) (inv : ∀ u, g (f u) = u)
    (edge : Edges (xs.map f) (ys.map f))
    (back : ∀ zs, Edges (xs.map f) zs → Edges xs (zs.map g) ∧ (zs.map g).map f = zs) :
    TwoTables (xs.map f) (ys.map f) n := by
  obtain ⟨len,other,_,sep,two,_⟩ := t
  have h : (xs.map f).length = n := by simp [len]
  have disjoint : ∀ v ∈ xs.map f, v ∉ ys.map f := by
    intro v hv hw
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hv
    obtain ⟨b,hb,q⟩ := List.mem_map.mp hw
    have e : b = a := by simpa only [inv] using congrArg g q
    exact sep a ha (e ▸ hb)
  have onlyTwo (zs) (e : Edges (xs.map f) zs) :
      zs.Perm (xs.map f) ∨ zs.Perm (ys.map f) := by
    obtain ⟨a,b⟩ := back zs e
    rcases two _ a with p|p
    · left; simpa only [b] using p.map f
    · right; simpa only [b] using p.map f
  exact ⟨h,by simp [other],edge,disjoint,onlyTwo,fun d lo =>
    Marker.obstruction disjoint onlyTwo d (h.symm ▸ lo)⟩

def turnBoth (p u : Dual I J) : Dual I J := (flip p.1 u.1,flip p.2 u.2)

@[simp] theorem turn_twice (p u : Dual I J) : turnBoth p (turnBoth p u) = u := by
  simp [turnBoth]

@[simp] theorem turned_twice (p : Dual I J) (xs : List (Dual I J)) :
    (xs.map (turnBoth p)).map (turnBoth p) = xs := by simp [Function.comp_def]

theorem turn_self (p : Dual I J) : turnBoth p p = blank I J := by
  refine Prod.ext ?_ ?_
  · funext i; cases e : p.1 i <;> simp [turnBoth,Sites.flip,blank,e]
  · funext j; cases e : p.2 j <;> simp [turnBoth,Sites.flip,blank,e]

theorem Edges.turn (e : Edges xs ys) (p : Dual I J) :
    Edges (xs.map (turnBoth p)) (ys.map (turnBoth p)) := by
  intro i j a b
  have eq (u : Dual I J) :
      cell i j a b (turnBoth p u) =
      cell i j (if p.1 i then !a else a) (if p.2 j then !b else b) u := by
    have law (m x z : Bool) :
        ((if m then !x else x) == z) = (x == (if m then !z else z)) := by
      cases m <;> cases x <;> cases z <;> decide
    simp only [turnBoth,cell,Sites.flip,law]
  simp only [List.countP_map,Function.comp_def,eq]
  exact e _ _ _ _

theorem TwoTables.turn (t : TwoTables xs ys n) (p : Dual I J) :
    TwoTables (xs.map (turnBoth p)) (ys.map (turnBoth p)) n := by
  refine t.transport _ (turnBoth p) (turn_twice p) (t.2.2.1.turn p) ?_
  intro zs h
  exact ⟨by simpa only [turned_twice] using h.turn p,turned_twice p zs⟩

theorem TwoTables.reverse (t : TwoTables xs ys n) : TwoTables ys xs n := by
  obtain ⟨a,b,h,sep,two,_⟩ := t
  have d : ∀ u ∈ ys, u ∉ xs := fun u hy hx => sep u hx hy
  have k (zs) (e : Edges ys zs) : zs.Perm ys ∨ zs.Perm xs := (two _ (h.trans e)).symm
  exact ⟨b,a,fun i j p q => (h i j p q).symm,d,k,
    fun r hr => Marker.obstruction d k r (b.symm ▸ hr)⟩

structure EdgeStep (xs ys : List (Dual I J)) (n gap : Nat) : Prop where
  pair : TwoTables xs ys n
  low : occurrences xs (blank I J) = gap
  high : occurrences ys (blank I J) = 0

theorem EdgeStep.exact (p : EdgeStep xs ys n gap) :
    gap ≤ n ∧ (∀ u, (∃ zs, Edges xs zs ∧ occupied zs = u) ↔ u = n-gap ∨ u = n) := by
  have bound := occurrences_le xs (blank I J)
  rw [p.low,p.pair.1] at bound
  have a : occupied xs = n-gap := by rw [occupied,p.low,p.pair.1]
  have b : occupied ys = n := by rw [occupied,p.high,p.pair.2.1,Nat.sub_zero]
  refine ⟨bound,fun u => ?_⟩
  have occ {vs ws : List (Dual I J)} (e : vs.Perm ws) : occupied vs = occupied ws := by
    unfold occupied occurrences
    rw [e.length_eq,e.countP_eq]
  constructor
  · rintro ⟨zs,e,rfl⟩
    rcases p.pair.2.2.2.2.1 _ e with k|k
    · exact Or.inl ((occ k).trans a)
    · exact Or.inr ((occ k).trans b)
  · rintro (rfl|rfl)
    · exact ⟨xs,fun _ _ _ _ => rfl,a⟩
    · exact ⟨ys,p.pair.2.2.1,b⟩

def HasEdgeStep (p q n gap : Nat) : Prop :=
  ∃ (I J : Type) (l : List I) (r : List J) (us vs : List (Dual I J)),
    l.Nodup ∧ (∀ i, i ∈ l) ∧ l.length = p ∧
    r.Nodup ∧ (∀ j, j ∈ r) ∧ r.length = q ∧ EdgeStep us vs n gap

theorem HasEdgeStep.fibre {p q : Nat} (h : HasEdgeStep p q n gap) :
    gap ≤ n ∧ HasFibre p q n := by
  obtain ⟨I,J,l,r,us,vs,a,b,c,d,e,f,k⟩ := h
  exact ⟨k.exact.1,I,J,l,r,us,vs,a,b,c,d,e,f,k.pair⟩

namespace Coding
variable {R K X Y : Type} {D : Network R B K} (C : Coding D X Y) (w : D.Witness gap)

theorem pack_count (xs : List (Flag R B K)) (p : Flag R B K) :
    occurrences ((xs.map C.pack).map (turnBoth (C.pack p))) (blank _ _) = multiplicity xs p := by
  classical
  have inj (a b) (e : C.pack a = C.pack b) : a = b := by
    simpa only [project_pack] using congrArg project e
  have invert (a b) (e : turnBoth (C.pack p) a = turnBoth (C.pack p) b) : a = b := by
    simpa only [turn_twice] using congrArg (turnBoth (C.pack p)) e
  rw [← turn_self (C.pack p),occurrences_map _ invert]
  have eq (u : Flag R B K) : decide (C.pack u = C.pack p) = decide (u = p) := by
    apply Bool.eq_iff_iff.mpr
    rw [decide_eq_true_eq,decide_eq_true_eq]
    exact ⟨inj u p,congrArg C.pack⟩
  simp only [occurrences,multiplicity,List.countP_map,Function.comp_def,eq]

include C w in
theorem lifted (xs : List X) (ys : List Y) (xx : xs.Nodup) (yy : ys.Nodup)
    (xf : ∀ i, i ∈ xs) (yf : ∀ i, i ∈ ys) (n : Nat) (count : cost w = (n : Int)) :
    HasEdgeStep (xs.length + ys.length + 1 + D.keys.length)
      (D.rows.length + D.cols.length + 1) n gap := by
  classical
  have pair := (C.endpoints w n count).turn (C.pack w.focus)
  have m := C.pack_count w.minus w.focus
  have p := C.pack_count w.plus w.focus
  obtain ⟨a,b⟩ := w.focus_counts
  have terminal := w.terminal
  have flags (l : List (Picture R B K X Y)) (r : List (Picture R B K X Y))
      (t : EdgeStep l r n gap) :
      HasEdgeStep (xs.length + ys.length + 1 + D.keys.length)
        (D.rows.length + D.cols.length + 1) n gap := by
    refine ⟨_,_,leftNames D xs ys,rightNames D,l,r,left_nodup D xs ys xx yy,?_,?_,
      right_nodup D,?_,?_,t⟩
    · intro i; cases i <;> simp [leftNames,xf,yf,D.keyAll]
    · simp [leftNames]; omega
    · intro j; cases j <;> simp [rightNames,D.rowAll,D.colAll]
    · simp [rightNames]; omega
  by_cases sign : 0 ≤ w.val w.r₁ w.b₁
  · exact flags _ _ ⟨pair,by omega,by omega⟩
  · exact flags _ _ ⟨pair.reverse,by omega,by omega⟩

end Coding
end SurveyAffine.Bipartite

#print axioms SurveyAffine.Bipartite.TwoTables.transport
#print axioms SurveyAffine.Bipartite.EdgeStep.exact
#print axioms SurveyAffine.Bipartite.HasEdgeStep.fibre
#print axioms SurveyAffine.Bipartite.Coding.lifted
