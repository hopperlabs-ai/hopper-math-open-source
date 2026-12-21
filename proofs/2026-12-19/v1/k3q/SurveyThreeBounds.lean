import SurveyThreeInterval

/-!
The 27 subcube requirements on each of the selected and unselected
groups imply the interval inequalities. Switching these groups then
gives the upper layer without changing the ambient capacities.
-/
namespace SurveyAffine.Bipartite.Three.Layers

set_option maxHeartbeats 4000000 in
private theorem deficits {u : V} {m : Moment} (nonneg : Nonneg u) (ok : Tests u m) :
    Deficits (u 0 - m.n + m.a + m.b) (m.a - u 1) (m.b - u 2) (u 3) m.c
      (low u m) (high u m) := by
  have g0 := nonneg 0
  have g1 := nonneg 1
  have g2 := nonneg 2
  have g3 := nonneg 3
  have g4 := nonneg 4
  have g5 := nonneg 5
  have g6 := nonneg 6
  have g7 := nonneg 7
  have a0 := ok.1 .any .any .off
  have b0 := ok.2 .any .any .off
  have a1 := ok.1 .any .off .any
  have b1 := ok.2 .any .off .any
  have a2 := ok.1 .any .off .off
  have b2 := ok.2 .any .off .off
  have a3 := ok.1 .any .on .any
  have b3 := ok.2 .any .on .any
  have a4 := ok.1 .any .on .off
  have b4 := ok.2 .any .on .off
  have a5 := ok.1 .off .any .any
  have b5 := ok.2 .off .any .any
  have a6 := ok.1 .off .any .off
  have b6 := ok.2 .off .any .off
  have a7 := ok.1 .off .off .any
  have b7 := ok.2 .off .off .any
  have a8 := ok.1 .off .off .off
  have b8 := ok.2 .off .off .off
  have a9 := ok.1 .off .on .any
  have b9 := ok.2 .off .on .any
  have a10 := ok.1 .off .on .off
  have b10 := ok.2 .off .on .off
  have a11 := ok.1 .on .any .any
  have b11 := ok.2 .on .any .any
  have a12 := ok.1 .on .any .off
  have b12 := ok.2 .on .any .off
  have a13 := ok.1 .on .off .any
  have b13 := ok.2 .on .off .any
  have a14 := ok.1 .on .off .off
  have b14 := ok.2 .on .off .off
  have a15 := ok.1 .on .on .any
  have b15 := ok.2 .on .on .any
  have a16 := ok.1 .on .on .off
  have b16 := ok.2 .on .on .off
  have a17 := ok.1 .any .any .on
  have b17 := ok.2 .any .any .on
  have a18 := ok.1 .any .off .on
  have b18 := ok.2 .any .off .on
  have a19 := ok.1 .any .on .on
  have b19 := ok.2 .any .on .on
  have a20 := ok.1 .off .any .on
  have b20 := ok.2 .off .any .on
  have a21 := ok.1 .off .off .on
  have b21 := ok.2 .off .off .on
  have a22 := ok.1 .off .on .on
  have b22 := ok.2 .off .on .on
  have a23 := ok.1 .on .any .on
  have b23 := ok.2 .on .any .on
  have a24 := ok.1 .on .off .on
  have b24 := ok.2 .on .off .on
  have a25 := ok.1 .on .on .on
  have b25 := ok.2 .on .on .on
  have a26 := ok.1 .any .any .any
  have b26 := ok.2 .any .any .any
  clear nonneg ok
  simp +decide [need,remaining,mismatch,amount,vertices,sumOn,cellCost,demand,obs,total,atom,
    show max (0:Int) 1 = 1 by decide, show max (0:Int) (-1) = 0 by decide,
    show max (0:Int) (-2) = 0 by decide]
    at a0 b0 a1 b1 a2 b2 a3 b3 a4 b4 a5 b5 a6 b6 a7 b7 a8 b8 a9 b9 a10 b10 a11 b11 a12 b12 a13 b13 a14 b14 a15 b15 a16 b16 a17 b17 a18 b18 a19 b19 a20 b20 a21 b21 a22 b22 a23 b23 a24 b24 a25 b25 a26 b26
  unfold low high
  constructor <;> omega

theorem below {u : V} {m : Moment} (nonneg : Nonneg u) (ok : Tests u m) :
    ∃ t, Within u m t ∧ least u m t ≤ m.c := by
  obtain ⟨t,inRange,le⟩ := minimize (deficits nonneg ok)
  refine ⟨t,inRange,?_⟩
  unfold least
  rw [show m.n-m.a-m.b+t-u 0 = t-(u 0-m.n+m.a+m.b) by omega,
    show m.a-t-u 1 = m.a-u 1-t by omega,show m.b-t-u 2 = m.b-u 2-t by omega]
  exact le

private theorem swap {u : V} {m : Moment} (ok : Tests u m) : Tests u (remaining u m) := by
  have h : remaining u (remaining u m) = m := by
    cases m
    simp [remaining]
    omega
  exact ⟨ok.2,by rw [h]; exact ok.1⟩

private theorem room (u : V) (m : Moment) (t : Int) :
    Within u m t ↔
      0 ≤ m.n - m.a - m.b + t ∧ m.n - m.a - m.b + t ≤ u 0 + u 4 ∧
      0 ≤ m.a - t ∧ m.a - t ≤ u 1 + u 5 ∧ 0 ≤ m.b - t ∧ m.b - t ≤ u 2 + u 6 ∧
      0 ≤ t ∧ t ≤ u 3 + u 7 := by
  simp only [Within,low,high,Int.max_le,Int.le_min]
  omega

private theorem dual (r s n : Int) :
    max 0 (r+s-n-r) + min s n = s := by omega

theorem covers {u : V} {m : Moment} (nonneg : Nonneg u) (ok : Tests u m) : Covers u m := by
  refine ⟨below nonneg ok,?_⟩
  obtain ⟨t,h,p⟩ := below nonneg (swap ok)
  let r := u 3 + u 7 - t
  have a : (remaining u m).n - (remaining u m).a - (remaining u m).b + t =
      u 0 + u 4 - (m.n-m.a-m.b+r) := by
    simp only [remaining,obs,total,r]; omega
  have b : (remaining u m).a - t = u 1 + u 5 - (m.a-r) := by
    simp only [remaining,obs,r]; omega
  have c : (remaining u m).b - t = u 2 + u 6 - (m.b-r) := by
    simp only [remaining,obs,r]; omega
  refine ⟨r,?_,?_⟩
  · rw [room] at h ⊢
    rw [a,b,c] at h
    have : r = u 3 + u 7 - t := rfl
    omega
  · unfold least at p
    rw [a,b,c,show t = u 3 + u 7 - r by unfold r; omega] at p
    have s := dual (u 0) (u 4) (m.n-m.a-m.b+r)
    have v := dual (u 1) (u 5) (m.a-r)
    have w := dual (u 2) (u 6) (m.b-r)
    have y := dual (u 3) (u 7) r
    have z : (remaining u m).c = u 4 + u 5 + u 6 + u 7 - m.c := rfl
    unfold most
    omega

end SurveyAffine.Bipartite.Three.Layers

#print axioms SurveyAffine.Bipartite.Three.Layers.below
#print axioms SurveyAffine.Bipartite.Three.Layers.covers
