import SurveyCoverConformal

/-! Contract one unreported axis. If the projection vanishes, an
opposite-sign pair on a fibre gives a two-site move. Otherwise lift
a conformal projected step using signed splits on its four fibres. -/
namespace SurveyAffine.Bipartite.Three.Cover

open Opposites

def fold_a (f : V) := pack (f 0+f 1) 0 (f 2+f 3) 0 (f 4+f 5) 0 (f 6+f 7) 0

theorem project_a (b c : Bool) (f : V) :
    view ⟨true,b,c⟩ (obs (fold_a f))=view ⟨false,b,c⟩ (obs f) := by
  rw [fold_a,axes]
  cases b <;> cases c <;> simp [view,obs,total] <;> omega

theorem descend_a (b c : Bool) (ih : Descends ⟨true,b,c⟩) : Descends ⟨false,b,c⟩ := by
  intro f e ne
  by_cases found : Step ⟨false,b,c⟩ f
  · exact found
  have nz : fold_a f ≠ (fun _ => 0) := by
    intro z
    apply ne
    have p0 : f 0+f 1=0 := congrFun z 0
    obtain ⟨h0,h1⟩ := no_cancel found 0 1 (by simp +decide [view,obs,atom,total]) p0
    have p2 : f 2+f 3=0 := congrFun z 2
    obtain ⟨h2,h3⟩ := no_cancel found 2 3 (by simp +decide [view,obs,atom,total]) p2
    have p4 : f 4+f 5=0 := congrFun z 4
    obtain ⟨h4,h5⟩ := no_cancel found 4 5 (by simp +decide [view,obs,atom,total]) p4
    have p6 : f 6+f 7=0 := congrFun z 6
    obtain ⟨h6,h7⟩ := no_cancel found 6 7 (by simp +decide [view,obs,atom,total]) p6
    funext i
    rcases eight i with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> assumption
  obtain ⟨g,r,gs,gl,g0,along⟩ := ih _ ((project_a b c f).trans e) nz
  have z1 : g 1=0 := along_zero (along 1)
  obtain ⟨q0,q1,a0,a1,u0,w0⟩ := split_signed (f 0) (f 1) (g 0) (along 0)
  have z3 : g 3=0 := along_zero (along 3)
  obtain ⟨q2,q3,a2,a3,u2,w2⟩ := split_signed (f 2) (f 3) (g 2) (along 2)
  have z5 : g 5=0 := along_zero (along 5)
  obtain ⟨q4,q5,a4,a5,u4,w4⟩ := split_signed (f 4) (f 5) (g 4) (along 4)
  have z7 : g 7=0 := along_zero (along 7)
  obtain ⟨q6,q7,a6,a7,u6,w6⟩ := split_signed (f 6) (f 7) (g 6) (along 6)
  let p := pack q0 q1 q2 q3 q4 q5 q6 q7
  have same : fold_a p=g := by
    funext i
    rcases eight i with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact u0
    · exact (z1).symm
    · exact u2
    · exact (z3).symm
    · exact u4
    · exact (z5).symm
    · exact u6
    · exact (z7).symm
  have sz : size p=size g := by
    rw [show size p = _ from size_pack q0 q1 q2 q3 q4 q5 q6 q7]
    simp only [size,total,z1,z3,z5,z7,Int.natAbs_zero]
    omega
  refine ⟨p,?_,by omega,by omega,?_,along_pack f _ _ _ _ _ _ _ _ a0 a1 a2 a3 a4 a5 a6 a7⟩
  · rw [←project_a b c,same,r]
  · change q0.natAbs ≤ 2
    omega

def fold_b (f : V) := pack (f 0+f 2) (f 1+f 3) 0 0 (f 4+f 6) (f 5+f 7) 0 0

theorem project_b (a c : Bool) (f : V) :
    view ⟨a,true,c⟩ (obs (fold_b f))=view ⟨a,false,c⟩ (obs f) := by
  rw [fold_b,axes]
  cases a <;> cases c <;> simp [view,obs,total] <;> omega

theorem descend_b (a c : Bool) (ih : Descends ⟨a,true,c⟩) : Descends ⟨a,false,c⟩ := by
  intro f e ne
  by_cases found : Step ⟨a,false,c⟩ f
  · exact found
  have nz : fold_b f ≠ (fun _ => 0) := by
    intro z
    apply ne
    have p0 : f 0+f 2=0 := congrFun z 0
    obtain ⟨h0,h2⟩ := no_cancel found 0 2 (by simp +decide [view,obs,atom,total]) p0
    have p1 : f 1+f 3=0 := congrFun z 1
    obtain ⟨h1,h3⟩ := no_cancel found 1 3 (by simp +decide [view,obs,atom,total]) p1
    have p4 : f 4+f 6=0 := congrFun z 4
    obtain ⟨h4,h6⟩ := no_cancel found 4 6 (by simp +decide [view,obs,atom,total]) p4
    have p5 : f 5+f 7=0 := congrFun z 5
    obtain ⟨h5,h7⟩ := no_cancel found 5 7 (by simp +decide [view,obs,atom,total]) p5
    funext i
    rcases eight i with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> assumption
  obtain ⟨g,r,gs,gl,g0,along⟩ := ih _ ((project_b a c f).trans e) nz
  have z2 : g 2=0 := along_zero (along 2)
  obtain ⟨q0,q2,a0,a2,u0,w0⟩ := split_signed (f 0) (f 2) (g 0) (along 0)
  have z3 : g 3=0 := along_zero (along 3)
  obtain ⟨q1,q3,a1,a3,u1,w1⟩ := split_signed (f 1) (f 3) (g 1) (along 1)
  have z6 : g 6=0 := along_zero (along 6)
  obtain ⟨q4,q6,a4,a6,u4,w4⟩ := split_signed (f 4) (f 6) (g 4) (along 4)
  have z7 : g 7=0 := along_zero (along 7)
  obtain ⟨q5,q7,a5,a7,u5,w5⟩ := split_signed (f 5) (f 7) (g 5) (along 5)
  let p := pack q0 q1 q2 q3 q4 q5 q6 q7
  have same : fold_b p=g := by
    funext i
    rcases eight i with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact u0
    · exact u1
    · exact (z2).symm
    · exact (z3).symm
    · exact u4
    · exact u5
    · exact (z6).symm
    · exact (z7).symm
  have sz : size p=size g := by
    rw [show size p = _ from size_pack q0 q1 q2 q3 q4 q5 q6 q7]
    simp only [size,total,z2,z3,z6,z7,Int.natAbs_zero]
    omega
  refine ⟨p,?_,by omega,by omega,?_,along_pack f _ _ _ _ _ _ _ _ a0 a1 a2 a3 a4 a5 a6 a7⟩
  · rw [←project_b a c,same,r]
  · change q0.natAbs ≤ 2
    omega

def fold_c (f : V) := pack (f 0+f 4) (f 1+f 5) (f 2+f 6) (f 3+f 7) 0 0 0 0

theorem project_c (a b : Bool) (f : V) :
    view ⟨a,b,true⟩ (obs (fold_c f))=view ⟨a,b,false⟩ (obs f) := by
  rw [fold_c,axes]
  cases a <;> cases b <;> simp [view,obs,total] <;> omega

theorem descend_c (a b : Bool) (ih : Descends ⟨a,b,true⟩) : Descends ⟨a,b,false⟩ := by
  intro f e ne
  by_cases found : Step ⟨a,b,false⟩ f
  · exact found
  have nz : fold_c f ≠ (fun _ => 0) := by
    intro z
    apply ne
    have p0 : f 0+f 4=0 := congrFun z 0
    obtain ⟨h0,h4⟩ := no_cancel found 0 4 (by simp +decide [view,obs,atom,total]) p0
    have p1 : f 1+f 5=0 := congrFun z 1
    obtain ⟨h1,h5⟩ := no_cancel found 1 5 (by simp +decide [view,obs,atom,total]) p1
    have p2 : f 2+f 6=0 := congrFun z 2
    obtain ⟨h2,h6⟩ := no_cancel found 2 6 (by simp +decide [view,obs,atom,total]) p2
    have p3 : f 3+f 7=0 := congrFun z 3
    obtain ⟨h3,h7⟩ := no_cancel found 3 7 (by simp +decide [view,obs,atom,total]) p3
    funext i
    rcases eight i with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> assumption
  obtain ⟨g,r,gs,gl,g0,along⟩ := ih _ ((project_c a b f).trans e) nz
  have z4 : g 4=0 := along_zero (along 4)
  obtain ⟨q0,q4,a0,a4,u0,w0⟩ := split_signed (f 0) (f 4) (g 0) (along 0)
  have z5 : g 5=0 := along_zero (along 5)
  obtain ⟨q1,q5,a1,a5,u1,w1⟩ := split_signed (f 1) (f 5) (g 1) (along 1)
  have z6 : g 6=0 := along_zero (along 6)
  obtain ⟨q2,q6,a2,a6,u2,w2⟩ := split_signed (f 2) (f 6) (g 2) (along 2)
  have z7 : g 7=0 := along_zero (along 7)
  obtain ⟨q3,q7,a3,a7,u3,w3⟩ := split_signed (f 3) (f 7) (g 3) (along 3)
  let p := pack q0 q1 q2 q3 q4 q5 q6 q7
  have same : fold_c p=g := by
    funext i
    rcases eight i with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact u0
    · exact u1
    · exact u2
    · exact u3
    · exact (z4).symm
    · exact (z5).symm
    · exact (z6).symm
    · exact (z7).symm
  have sz : size p=size g := by
    rw [show size p = _ from size_pack q0 q1 q2 q3 q4 q5 q6 q7]
    simp only [size,total,z4,z5,z6,z7,Int.natAbs_zero]
    omega
  refine ⟨p,?_,by omega,by omega,?_,along_pack f _ _ _ _ _ _ _ _ a0 a1 a2 a3 a4 a5 a6 a7⟩
  · rw [←project_c a b,same,r]
  · change q0.natAbs ≤ 2
    omega

theorem descends (d : Mask) : Descends d := by
  obtain ⟨a,b,c⟩ := d
  have first (b c : Bool) : Descends ⟨true,b,c⟩ := by
    have second (c : Bool) : Descends ⟨true,true,c⟩ := by
      cases c
      · exact descend_c true true all_descend
      · exact all_descend
    cases b
    · exact descend_b true c (second c)
    · exact second c
  cases a
  · exact descend_a b c (first b c)
  · exact first b c

end SurveyAffine.Bipartite.Three.Cover

#print axioms SurveyAffine.Bipartite.Three.Cover.descends
