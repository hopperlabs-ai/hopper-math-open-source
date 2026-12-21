import SurveyThreeSwap
import SurveyThreeRealize

/-!
Lift a change in a single profile. At each word reserve exactly the
absolute change in that column. Put the largest common feasible count of
every bit on the other sites. Both remainders then fit the reserved slots.
-/
namespace SurveyAffine.Bipartite.Three.Realization
open Sites
variable {J : Type} {xs ys : Table J} {u : V} {y z : J → V}

theorem assembly (a c : V) (m y : J → V) (ha : Nonneg a) (hc : Nonneg c)
    (decomp : ∀ x, u x = a x + c x) (left : ∀ j, Fits c (m j))
    (right : ∀ j, Fits a (fun x => y j x - m j x)) :
    ∃ rs : Table J, (rs.length : Int) = total a ∧ hist (rs ++ realize c m) = u ∧
      ∀ j, col (rs ++ realize c m) j = y j := by
  let p (j : J) (x : X) := y j x - m j x
  refine ⟨realize a p,?_,?_,?_⟩
  · rw [← total_hist,realize_hist ha]
  · funext x
    rw [hist_add,realize_hist ha,realize_hist hc]
    exact (decomp x).symm
  · intro j
    funext x
    rw [col_add,realize_col (y := p) j (right j),realize_col (y := m) j (left j)]
    unfold p
    omega

theorem split_column (j : J) (hy : ∀ k, Fits u (y k)) (hz : ∀ k, Fits u (z k))
    (same : ∀ k, k ≠ j → y k = z k) (small : dist (y j) (z j) ≤ 6) :
    ∃ rs ss common : Table J, rs.length ≤ 6 ∧ ss.length ≤ 6 ∧
      hist (rs++common) = u ∧ hist (ss++common) = u ∧
      (∀ k, col (rs++common) k = y k) ∧ (∀ k, col (ss++common) k = z k) := by
  let d (x : X) : Int := (y j x - z j x).natAbs
  let c (x : X) := u x - d x
  let m (k : J) (x : X) := min (c x) (min (y k x) (z k x))
  have a : Nonneg d := fun _ => Int.natCast_nonneg _
  have b : Nonneg c := by
    intro x
    obtain ⟨_,_⟩ := hy j x
    obtain ⟨_,_⟩ := hz j x
    unfold c d
    omega
  have eq (x) : u x = d x + c x := by unfold c; omega
  have fm (k) : Fits c (m k) := by
    intro x
    have := b x
    have h := hy k x
    have g := hz k x
    unfold m
    omega
  have residual (k : J) :
      Fits d (fun x => y k x - m k x) ∧ Fits d (fun x => z k x - m k x) := by
    have pair (x : X) : 0 ≤ y k x - m k x ∧ y k x - m k x ≤ d x ∧
        0 ≤ z k x - m k x ∧ z k x - m k x ≤ d x := by
      have h := hy k x
      have g := hz k x
      unfold m c d
      by_cases e : k = j
      · subst k; omega
      · rw [same k e]; omega
    exact ⟨fun x => ⟨(pair x).1,(pair x).2.1⟩,fun x => (pair x).2.2⟩
  obtain ⟨rs,r,hr,yr⟩ := assembly d c m y a b eq fm (fun k => (residual k).1)
  obtain ⟨ss,s,hs,zs⟩ := assembly d c m z a b eq fm (fun k => (residual k).2)
  have bound : total d ≤ 6 := small
  exact ⟨rs,ss,realize c m,by omega,by omega,hr,hs,yr,zs⟩

variable (rights : List J) (full : ∀ j, j ∈ rights) (j₀ : J)
include rights full j₀

theorem one_step (j : J) (h : hist xs = u) (new : ∀ k, Fits u (z k))
    (others : ∀ k, k ≠ j → col xs k = z k) (eq : obs (col xs j) = obs (z j))
    (small : dist (col xs j) (z j) ≤ 6) :
    ∃ ys, Path 6 xs ys ∧ hist ys = u ∧ ∀ k, col ys k = z k := by
  have old (k : J) : Fits u (col xs k) := h ▸ fits xs k
  obtain ⟨rs,ss,cs,a,b,l,r,ys,zs⟩ := split_column j old new others small
  have path := coupling rights full j₀ (xs := xs) (ys := rs++cs)
    ⟨h.trans l.symm,fun k => (ys k).symm⟩
  have e : Edges (rs++cs) (ss++cs) := by
    refine edges (by rw [l,r]) ?_
    intro k
    rw [ys,zs]
    by_cases v : k = j
    · subst k; exact eq
    · rw [others k v]
  exact ⟨_,.step path ⟨e,rs,ss,cs,a,b,List.Perm.refl _,List.Perm.refl _⟩,r,zs⟩

theorem column {a b : V} (j : J) (path : ColumnPath u a b) (h : hist xs = u) (cur : col xs j = a) :
    ∃ ys, Path 6 xs ys ∧ hist ys = u ∧ col ys j = b ∧ ∀ k, k ≠ j → col ys k = col xs k := by
  classical
  induction path generalizing xs with
  | @move a b _ fit eq small =>
    let z (k : J) := if k = j then b else col xs k
    have valid (k : J) : Fits u (z k) := by
      unfold z
      split
      · exact fit
      · rw [← h]; exact fits xs k
    obtain ⟨ys,p,hh,y⟩ := one_step rights full j₀ j h valid
      (fun k ne => by simp [z,ne]) (by simpa only [cur,z,ite_true] using eq)
      (by simpa only [cur,z,ite_true] using small)
    exact ⟨ys,p,hh,by simpa only [z,ite_true] using y j,fun k ne => by simp [y,z,ne]⟩
  | join _ _ ih jh =>
    obtain ⟨ys,p,hh,a,old⟩ := ih h cur
    obtain ⟨zs,q,gg,b,next⟩ := jh hh a
    exact ⟨zs,join p q,gg,b,fun k ne => (next k ne).trans (old k ne)⟩

theorem adjust (localStep : LocalConnectivity) (l : List J)
    (h : hist xs = hist ys) (k : ∀ j, obs (col xs j) = obs (col ys j)) :
    ∃ zs, Path 6 xs zs ∧ hist zs = hist ys ∧
      (∀ j ∈ l, col zs j = col ys j) ∧ (∀ j, obs (col zs j) = obs (col ys j)) := by
  induction l with
  | nil => exact ⟨xs,.stay,h,by simp,k⟩
  | cons j l ih =>
    obtain ⟨us,p,e,done,obsEq⟩ := ih
    have ok : Fits (hist ys) (col us j) := e ▸ fits us j
    have c := localStep _ _ _ ok (fits ys j) (obsEq j)
    obtain ⟨ws,q,f,b,others⟩ := column rights full j₀ j c e rfl
    refine ⟨ws,join p q,f,?_,?_⟩
    · intro a ha
      by_cases eq : a = j
      · subst a; exact b
      · exact (others a eq).trans (done a ((List.mem_cons.mp ha).resolve_left eq))
    · intro a
      by_cases eq : a = j
      · subst a; rw [b]
      · rw [others a eq,obsEq]

theorem fixed (localStep : LocalConnectivity)
    (h : hist xs = hist ys) (k : ∀ j, obs (col xs j) = obs (col ys j)) : Path 6 xs ys := by
  obtain ⟨zs,p,e,b,_⟩ := adjust rights full j₀ localStep rights h k
  exact join p (coupling rights full j₀ ⟨e,fun j => b j (full j)⟩)

end SurveyAffine.Bipartite.Three.Realization

#print axioms SurveyAffine.Bipartite.Three.Realization.split_column
#print axioms SurveyAffine.Bipartite.Three.Realization.fixed
