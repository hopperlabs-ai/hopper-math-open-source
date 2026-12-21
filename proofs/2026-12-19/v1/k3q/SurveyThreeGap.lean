import SurveyThreeGapRefine
import SurveyTransferStep

/-!
Consecutive counts of any one specified word are at most two apart.
For q ≥ 3 the bound is attained, even in a two-table report.
-/
namespace SurveyAffine.Bipartite.Three.Gap
open Realization
variable {J : Type} {xs ys : Table J} {q : Nat}

theorem Route.same (p : Route xs ys) : Edges xs ys := by
  induction p with
  | stay => exact fun _ _ _ _ => rfl
  | move m _ => exact m.same
  | join _ _ a b => exact a.trans b

/-- Cross an integer cut in a route. We allow either of two consecutive
    counts, so no monotonicity of the route is required. -/
theorem Route.hit (p : Route xs ys) (k : Int) (l : blanks xs ≤ k) (r : k ≤ blanks ys) :
    ∃ zs, Edges xs zs ∧ k ≤ blanks zs ∧ blanks zs ≤ k+1 := by
  induction p with
  | @stay a => exact ⟨a,fun _ _ _ _ => rfl,r,by omega⟩
  | @move a b m e =>
    by_cases t : k ≤ blanks a
    · exact ⟨a,fun _ _ _ _ => rfl,t,by omega⟩
    · exact ⟨b,m.same,r,by omega⟩
  | @join a b c f _ ih jh =>
    by_cases t : k ≤ blanks b
    · exact ih l t
    obtain ⟨zs,e,u,v⟩ := jh (by omega) r
    exact ⟨zs,f.same.trans e,u,v⟩

theorem turned (p : Row J) (xs : Table J) :
    blanks (xs.map (turnBoth p)) = (occurrences xs p : Int) := by
  have e := occurrences_map (turnBoth p) (fun a b h => by
    simpa only [turn_twice] using congrArg (turnBoth p) h) xs p
  rw [turn_self] at e
  rw [← e]
  rfl

theorem interpolate (hq : 0 < q) (p : Row (Fin q)) {xs ys : Table (Fin q)}
    (e : Edges xs ys) (k : Nat) (l : occurrences xs p ≤ k) (r : k ≤ occurrences ys p) :
    ∃ zs, Edges xs zs ∧ k ≤ occurrences zs p ∧ occurrences zs p ≤ k+1 := by
  have path := connected hq (e.turn p)
  obtain ⟨zs,s,u,v⟩ := path.hit (k : Int) (by rw [turned]; omega) (by rw [turned]; omega)
  refine ⟨zs.map (turnBoth p),by simpa only [turned_twice] using s.turn p,?_⟩
  have f := turned p (zs.map (turnBoth p))
  rw [turned_twice] at f
  omega

def Consecutive (p : Row J) (d : Nat) : Prop :=
  0 < d ∧ ∃ xs ys : Table J, Edges xs ys ∧ occurrences ys p = occurrences xs p + d ∧
    ∀ zs, Edges xs zs → occurrences zs p ≤ occurrences xs p ∨ occurrences ys p ≤ occurrences zs p

theorem distance (hq : 0 < q) (p : Row (Fin q)) {d : Nat} (h : Consecutive p d) : d ≤ 2 := by
  obtain ⟨pos,xs,ys,e,eq,barrier⟩ := h
  obtain ⟨zs,r,lo,hi⟩ := interpolate hq p e (occurrences xs p+1) (by omega) (by omega)
  have := barrier zs r
  omega

private theorem six_occurrences (hq : 3 ≤ q) (rows : List SurveyWidth.Row) :
    occurrences (rows.map (Six.encode q)) (Bipartite.blank _ _) =
      rows.countP (fun x => decide (x = (false,false,false,false))) := by
  classical
  have zero : Six.encode q (false,false,false,false) = Bipartite.blank _ _ := by
    refine Prod.ext ?_ ?_
    · funext i
      rcases i with ⟨_|_|_,_⟩ <;> rfl
    · funext j
      rcases j with ⟨_|_|_|_,_⟩ <;> rfl
  have law (x : SurveyWidth.Row) :
      Six.encode q x = Bipartite.blank _ _ ↔ x = (false,false,false,false) := by
    constructor
    · intro e
      simpa only [Six.extract_encode] using congrArg (Six.extract hq) (e.trans zero.symm)
    · rintro rfl; exact zero
  simp only [occurrences,List.countP_map,Function.comp_def,law]

theorem attained (hq : 3 ≤ q) (p : Row (Fin q)) :
    ∃ xs ys : Table (Fin q), TwoTables xs ys 6 ∧ occurrences xs p = 0 ∧ occurrences ys p = 2 := by
  have eq (a : Table (Fin q)) : occurrences (a.map (turnBoth p)) p =
      occurrences a (Bipartite.blank _ _) := by
    have k := turned p (a.map (turnBoth p))
    rw [turned_twice] at k
    change (occurrences a (Bipartite.blank _ _) : Int) = _ at k
    exact (Int.ofNat_inj.mp k).symm
  refine ⟨_,_,(Six.two hq).turn p,?_,?_⟩
  · rw [eq,six_occurrences hq]; decide
  · rw [eq,six_occurrences hq]; decide

theorem exact_gap (hq : 3 ≤ q) (p : Row (Fin q)) :
    Consecutive p 2 ∧ ∀ d, Consecutive p d → d ≤ 2 := by
  obtain ⟨xs,ys,h,a,b⟩ := attained hq p
  refine ⟨⟨by decide,xs,ys,h.2.2.1,by omega,?_⟩,fun _ => distance (by omega) p⟩
  intro zs e
  rcases h.2.2.2.2.1 zs e with m|m
  · left; unfold occurrences; rw [m.countP_eq]; exact Nat.le_refl _
  · right; unfold occurrences; rw [m.countP_eq]; exact Nat.le_refl _

theorem union_example (hq : 3 ≤ q) :
    ∃ xs : Table (Fin q), ∀ u, (∃ ys, Edges xs ys ∧ occupied ys = u) ↔ u = 4 ∨ u = 6 := by
  obtain ⟨xs,ys,t,a,b⟩ := attained hq (Bipartite.blank _ _)
  have s : EdgeStep ys xs 6 2 := ⟨t.reverse,b,a⟩
  exact ⟨ys,s.exact.2⟩

end SurveyAffine.Bipartite.Three.Gap

#print axioms SurveyAffine.Bipartite.Three.Gap.interpolate
#print axioms SurveyAffine.Bipartite.Three.Gap.distance
#print axioms SurveyAffine.Bipartite.Three.Gap.attained
#print axioms SurveyAffine.Bipartite.Three.Gap.exact_gap
#print axioms SurveyAffine.Bipartite.Three.Gap.union_example
