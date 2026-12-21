import SurveyGrayEdges

/-!
A certified coding lifts a network witness to a bipartite report whose only
tables are the two exhibited permutation classes. The threshold below counts
rows replaced, allowing arbitrary permutations before and after each move.
-/
namespace SurveyAffine.Bipartite
open Sites Network

def TwoTables {I J : Type} (us vs : List (Dual I J)) (n : Nat) : Prop :=
  us.length = n ∧ vs.length = n ∧ Edges us vs ∧
  (∀ u ∈ us, u ∉ vs) ∧
  (∀ zs, Edges us zs → zs.Perm us ∨ zs.Perm vs) ∧
  (∀ d, d < n → ¬Path d us vs)

def HasFibre (p q n : Nat) : Prop :=
  ∃ (I J : Type) (l : List I) (r : List J) (us vs : List (Dual I J)),
    l.Nodup ∧ (∀ i, i ∈ l) ∧ l.length = p ∧
    r.Nodup ∧ (∀ j, j ∈ r) ∧ r.length = q ∧ TwoTables us vs n

namespace Coding
variable {I : Type} {xs ys : List (Site I)}

theorem perm_of_table (s : SameTable xs ys) : xs.Perm ys := by
  classical
  apply List.perm_iff_count.mpr
  intro x
  have h := s (fun p => hit (p == x))
  rw [hit_count,hit_count] at h
  rw [List.count_eq_countP,List.count_eq_countP]
  exact Int.ofNat_inj.mp h

variable {R B K X Y : Type} {D : Network R B K} (C : Coding D X Y)
variable {gap : Nat} (w : D.Witness gap)

def cost : Int :=
  sumOn D.rows (fun r => sumOn D.cols (fun b => ((w.val r b).natAbs : Int)))

section
variable [DecidableEq R] [DecidableEq B]

theorem length_minus : (w.minus.length : Int) = cost w := by
  rw [← s_one,Witness.minus,realize,cost]
  simp only [s_flat,s_append,s_rep,Int.mul_one]
  apply s_all
  intro r
  apply s_all
  intro b
  omega

theorem valid_source : C.Valid D.admit (w.minus.map C.pack) := by
  intro p hp
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hp
  obtain ⟨r,b,t,rfl⟩ := w.minus_shape x hx
  refine ⟨r,b,t,C.pack_encode r b t,?_⟩
  apply Classical.byContradiction
  intro bad
  have pos := at_member hx
    (show test r b t (D.encode r b t) = 1 by simp [D.test_encode])
  simp [Witness.minus,D.realized_mass,w.flow.supported r b bad] at pos

theorem two_only (zs : List (Picture R B K X Y)) (h : Edges (w.minus.map C.pack) zs) :
    zs.Perm (w.minus.map C.pack) ∨ zs.Perm (w.plus.map C.pack) := by
  have valid := C.valid_source w
  have proj := C.decode_edges w.r₀ valid h
  rw [C.project_list] at proj
  have recov := (C.unpack (C.recover valid h)).2
  rcases w.only _ proj with a|a
  · left
    have u := (perm_of_table a).map C.pack
    rw [recov] at u
    exact u
  · right
    have u := (perm_of_table a).map C.pack
    rw [recov] at u
    exact u

theorem endpoints (n : Nat) (count : cost w = (n : Int)) :
    TwoTables (w.minus.map C.pack) (w.plus.map C.pack) n := by
  have a : (w.minus.map C.pack).length = n := by
    rw [List.length_map]
    exact Int.ofNat_inj.mp ((length_minus w).trans count)
  have b : (w.plus.map C.pack).length = n := by rw [← a,List.length_map,List.length_map,w.report.frame]
  have sep : ∀ p ∈ w.minus.map C.pack, p ∉ w.plus.map C.pack :=
    disjoint_map (fun x y e => by simpa using congrArg project e)
      (fun x hx hy => w.disjoint x hy hx)
  exact ⟨a,b,C.encode_edges w.minus_shape w.plus_shape w.report,sep,C.two_only w,
    fun d u => Marker.obstruction sep (C.two_only w) d (a.symm ▸ u)⟩

end
open Left Right

def leftNames (D : Network R B K) (xs : List X) (ys : List Y) : List (Left X Y K) :=
  xs.map gray ++ ys.map color ++ [Left.tag] ++ D.keys.map key

def rightNames (D : Network R B K) : List (Right R B) :=
  D.rows.map row ++ D.cols.map col ++ [Right.tag]

theorem left_nodup (D : Network R B K) (xs : List X) (ys : List Y)
    (xx : xs.Nodup) (yy : ys.Nodup) : (leftNames D xs ys).Nodup := by
  have a : (xs.map (gray (Y := Y) (K := K))).Nodup :=
    List.Pairwise.map _ (fun _ _ neq eq => neq (gray.inj eq)) xx
  have b : (ys.map (color (X := X) (K := K))).Nodup :=
    List.Pairwise.map _ (fun _ _ neq eq => neq (color.inj eq)) yy
  have c : (D.keys.map (key (X := X) (Y := Y))).Nodup :=
    List.Pairwise.map _ (fun _ _ neq eq => neq (key.inj eq)) D.keyNd
  simp [leftNames,List.nodup_append,a,b,c]
  grind

theorem right_nodup (D : Network R B K) : (rightNames D).Nodup := by
  have a : (D.rows.map (row (B := B))).Nodup :=
    List.Pairwise.map _ (fun _ _ neq eq => neq (row.inj eq)) D.rowNd
  have b : (D.cols.map (col (R := R))).Nodup :=
    List.Pairwise.map _ (fun _ _ neq eq => neq (col.inj eq)) D.colNd
  simp [rightNames,List.nodup_append,a,b]
  grind

include C in
theorem fibre (xs : List X) (ys : List Y) (xx : xs.Nodup) (yy : ys.Nodup)
    (xf : ∀ i, i ∈ xs) (yf : ∀ i, i ∈ ys) (n : Nat) (count : cost w = (n : Int)) :
    HasFibre (xs.length + ys.length + 1 + D.keys.length)
      (D.rows.length + D.cols.length + 1) n := by
  classical
  refine ⟨_,_,leftNames D xs ys,rightNames D,_,_,left_nodup D xs ys xx yy,?_,?_,
    right_nodup D,?_,?_,C.endpoints w n count⟩
  · intro i; cases i <;> simp [leftNames,xf,yf,D.keyAll]
  · simp [leftNames]; omega
  · intro j; cases j <;> simp [rightNames,D.rowAll,D.colAll]
  · simp [rightNames]; omega

end Coding
end SurveyAffine.Bipartite

#print axioms SurveyAffine.Bipartite.Coding.length_minus
#print axioms SurveyAffine.Bipartite.Coding.two_only
#print axioms SurveyAffine.Bipartite.Coding.endpoints
#print axioms SurveyAffine.Bipartite.Coding.fibre
