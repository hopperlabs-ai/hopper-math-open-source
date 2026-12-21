import SurveyCoverLocal
import SurveyCoverRoute

/-! Lift a step in one column. The moving rows at the zero cover
word are bounded by the variation of that particular entry. -/
namespace SurveyAffine.Bipartite.Three.Cover
open Realization Gap

variable {J : Type} {xs ys : Table J} {u : V} {y z : J → V}

theorem split_control (j : J) (hy : ∀ k, Fits u (y k)) (hz : ∀ k, Fits u (z k))
    (same : ∀ k, k ≠ j → y k = z k) (small : dist (y j) (z j) ≤ 6)
    (close : (y j 0-z j 0).natAbs ≤ 2) :
    ∃ rs ss common : Table J, rs.length ≤ 6 ∧ ss.length ≤ 6 ∧
      hist rs 0 ≤ 2 ∧ hist ss 0 ≤ 2 ∧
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
  have pr := congrFun hr 0
  have ps := congrFun hs 0
  rw [hist_add,realize_hist b] at pr ps
  have dr : d 0 ≤ 2 := by unfold d; omega
  have q := eq 0
  exact ⟨rs,ss,realize c m,by omega,by omega,by omega,by omega,hr,hs,yr,zs⟩

variable (G : Graph J) (rights : List J) (full : ∀ j, j ∈ rights)
include rights full

theorem one_step (j : J) (h : hist xs = u) (new : ∀ k, Fits u (z k))
    (others : ∀ k, k ≠ j → col xs k = z k)
    (eq : readings G xs j = view (G.sees j) (obs (z j)))
    (small : dist (col xs j) (z j) ≤ 6) (near : (col xs j 0-z j 0).natAbs ≤ 2) :
    ∃ ys, Route G xs ys ∧ hist ys = u ∧ ∀ k, col ys k = z k := by
  have old (k : J) : Fits u (col xs k) := h ▸ fits xs k
  obtain ⟨rs,ss,cs,a,b,pr,ps,l,r,yr,zs⟩ := split_control j old new others small near
  have path := couple G rights full (xs := xs) (ys := rs++cs)
    ⟨h.trans l.symm,fun k => (yr k).symm⟩
  have e : Reports G (rs++cs) (ss++cs) := by
    refine ⟨by rw [l,r],by rw [l,r],?_⟩
    intro k
    unfold readings
    rw [yr,zs]
    by_cases v : k=j
    · subst k; exact eq
    · rw [others k v]
  have jump : (blanks (rs++cs)-blanks (ss++cs)).natAbs ≤ 2 := by
    rw [blanks_append,blanks_append]
    have := blank_le_zero rs
    have := blank_le_zero ss
    omega
  exact ⟨_,.join path (.move e ⟨rs,ss,cs,a,b,List.Perm.refl _,List.Perm.refl _⟩ jump),r,zs⟩

theorem column {a b : V} (j : J) (path : Column (G.sees j) u a b)
    (h : hist xs=u) (cur : col xs j=a) :
    ∃ ys, Route G xs ys ∧ hist ys=u ∧ col ys j=b ∧ ∀ k, k≠j → col ys k=col xs k := by
  classical
  induction path generalizing xs with
  | stay => exact ⟨_,.stay,h,cur,fun _ _ => rfl⟩
  | @move a b _ fit eq small near =>
    let z (k : J) := if k=j then b else col xs k
    have valid (k : J) : Fits u (z k) := by
      unfold z
      split
      · exact fit
      · rw [←h]; exact fits xs k
    obtain ⟨ys,p,hh,y⟩ := one_step G rights full j h valid
      (fun k ne => by simp [z,ne]) (by simpa only [readings,cur,z,ite_true] using eq)
      (by simpa only [cur,z,ite_true] using small) (by simpa only [cur,z,ite_true] using near)
    exact ⟨ys,p,hh,by simpa only [z,ite_true] using y j,fun k ne => by simp [y,z,ne]⟩
  | join _ _ ih jh =>
    obtain ⟨ys,p,hh,a,old⟩ := ih h cur
    obtain ⟨zs,q,gg,b,next⟩ := jh hh a
    exact ⟨zs,.join p q,gg,b,fun k ne => (next k ne).trans (old k ne)⟩

theorem adjust (l : List J) (h : hist xs=hist ys) (k : ∀ j, readings G xs j=readings G ys j) :
    ∃ zs, Route G xs zs ∧ hist zs=hist ys ∧
      (∀ j ∈ l, col zs j=col ys j) ∧ (∀ j, readings G zs j=readings G ys j) := by
  induction l with
  | nil => exact ⟨xs,.stay,h,by simp,k⟩
  | cons j l ih =>
    obtain ⟨us,p,e,done,obsEq⟩ := ih
    have ok : Fits (hist ys) (col us j) := e ▸ fits us j
    have c := local_column (G.sees j) _ _ _ ok (fits ys j) (obsEq j)
    obtain ⟨ws,q,f,b,others⟩ := column G rights full j c e rfl
    refine ⟨ws,.join p q,f,?_,fun i => (q.reports.right i).symm.trans (obsEq i)⟩
    intro i hi
    by_cases eq : i=j
    · subst i; exact b
    · exact (others i eq).trans (done i ((List.mem_cons.mp hi).resolve_left eq))

theorem fixed (h : hist xs=hist ys) (k : ∀ j, readings G xs j=readings G ys j) :
    Route G xs ys := by
  obtain ⟨zs,p,e,b,_⟩ := adjust G rights full rights h k
  exact .join p (couple G rights full ⟨e,fun j => b j (full j)⟩)

end SurveyAffine.Bipartite.Three.Cover

#print axioms SurveyAffine.Bipartite.Three.Cover.split_control
#print axioms SurveyAffine.Bipartite.Three.Cover.fixed
