import SurveyCoverSquare

/-! Assign each count of a projected table to the full words
in its cylinder. The witnesses below are supplied to Fits directly. -/
namespace SurveyAffine.Bipartite.Three.Cover

variable {u : V} {m : Moment}

theorem fill_none (hu : Nonneg u) (p : Pass ⟨false,false,false⟩ u m) :
    ProfileAt ⟨false,false,false⟩ u m := by
  have h0 := hu 0
  have h1 := hu 1
  have h2 := hu 2
  have h3 := hu 3
  have h4 := hu 4
  have h5 := hu 5
  have h6 := hu 6
  have h7 := hu 7
  have t0 := p.atMask .any .any .any (by unfold Allowed; decide)
  simp only [BandProof.formula,need,mismatch,remaining,obs,total] at t0
  obtain ⟨a,b,ha,hb,eq⟩ := pair_fill (u 0+u 1+u 2+u 3) (u 4+u 5+u 6+u 7) m.n
    (by unfold Within; omega)
  obtain ⟨q0, q1, q2, q3, l0, l1, l2, l3, e0⟩ :=
    four_fill (u 0) (u 1) (u 2) (u 3) a (by unfold Within at *; omega)
  obtain ⟨q4, q5, q6, q7, l4, l5, l6, l7, e4⟩ :=
    four_fill (u 4) (u 5) (u 6) (u 7) b (by unfold Within at *; omega)
  refine ⟨_,fits_pack u _ _ _ _ _ _ _ _ l0 l1 l2 l3 l4 l5 l6 l7,?_⟩
  rw [axes,view_iff]
  simp
  omega

theorem fill_a (hu : Nonneg u) (p : Pass ⟨true,false,false⟩ u m) :
    ProfileAt ⟨true,false,false⟩ u m := by
  have h0 := hu 0
  have h1 := hu 1
  have h2 := hu 2
  have h3 := hu 3
  have h4 := hu 4
  have h5 := hu 5
  have h6 := hu 6
  have h7 := hu 7
  have t0 := p.atMask .on .any .any (by unfold Allowed; decide)
  have t1 := p.atMask .off .any .any (by unfold Allowed; decide)
  simp only [BandProof.formula,need,mismatch,remaining,obs,total] at t0 t1
  obtain ⟨q0, q2, q4, q6, l0, l2, l4, l6, e0⟩ :=
    four_fill (u 0) (u 2) (u 4) (u 6) (m.n-m.a) (by unfold Within at *; omega)
  obtain ⟨q1, q3, q5, q7, l1, l3, l5, l7, e1⟩ :=
    four_fill (u 1) (u 3) (u 5) (u 7) m.a (by unfold Within at *; omega)
  refine ⟨_,fits_pack u _ _ _ _ _ _ _ _ l0 l1 l2 l3 l4 l5 l6 l7,?_⟩
  rw [axes,view_iff]
  simp
  omega

theorem fill_b (hu : Nonneg u) (p : Pass ⟨false,true,false⟩ u m) :
    ProfileAt ⟨false,true,false⟩ u m := by
  have h0 := hu 0
  have h1 := hu 1
  have h2 := hu 2
  have h3 := hu 3
  have h4 := hu 4
  have h5 := hu 5
  have h6 := hu 6
  have h7 := hu 7
  have t0 := p.atMask .any .on .any (by unfold Allowed; decide)
  have t1 := p.atMask .any .off .any (by unfold Allowed; decide)
  simp only [BandProof.formula,need,mismatch,remaining,obs,total] at t0 t1
  obtain ⟨q0, q1, q4, q5, l0, l1, l4, l5, e0⟩ :=
    four_fill (u 0) (u 1) (u 4) (u 5) (m.n-m.b) (by unfold Within at *; omega)
  obtain ⟨q2, q3, q6, q7, l2, l3, l6, l7, e2⟩ :=
    four_fill (u 2) (u 3) (u 6) (u 7) m.b (by unfold Within at *; omega)
  refine ⟨_,fits_pack u _ _ _ _ _ _ _ _ l0 l1 l2 l3 l4 l5 l6 l7,?_⟩
  rw [axes,view_iff]
  simp
  omega

theorem fill_c (hu : Nonneg u) (p : Pass ⟨false,false,true⟩ u m) :
    ProfileAt ⟨false,false,true⟩ u m := by
  have h0 := hu 0
  have h1 := hu 1
  have h2 := hu 2
  have h3 := hu 3
  have h4 := hu 4
  have h5 := hu 5
  have h6 := hu 6
  have h7 := hu 7
  have t0 := p.atMask .any .any .on (by unfold Allowed; decide)
  have t1 := p.atMask .any .any .off (by unfold Allowed; decide)
  simp only [BandProof.formula,need,mismatch,remaining,obs,total] at t0 t1
  obtain ⟨q0, q1, q2, q3, l0, l1, l2, l3, e0⟩ :=
    four_fill (u 0) (u 1) (u 2) (u 3) (m.n-m.c) (by unfold Within at *; omega)
  obtain ⟨q4, q5, q6, q7, l4, l5, l6, l7, e4⟩ :=
    four_fill (u 4) (u 5) (u 6) (u 7) m.c (by unfold Within at *; omega)
  refine ⟨_,fits_pack u _ _ _ _ _ _ _ _ l0 l1 l2 l3 l4 l5 l6 l7,?_⟩
  rw [axes,view_iff]
  simp
  omega

theorem fill_ab (hu : Nonneg u) (p : Pass ⟨true,true,false⟩ u m) :
    ProfileAt ⟨true,true,false⟩ u m := by
  have h0 := hu 0
  have h1 := hu 1
  have h2 := hu 2
  have h3 := hu 3
  have h4 := hu 4
  have h5 := hu 5
  have h6 := hu 6
  have h7 := hu 7
  have t0 := p.atMask .on .any .any (by unfold Allowed; decide)
  have t1 := p.atMask .off .any .any (by unfold Allowed; decide)
  have t2 := p.atMask .any .on .any (by unfold Allowed; decide)
  have t3 := p.atMask .any .off .any (by unfold Allowed; decide)
  have t4 := p.atMask .on .on .any (by unfold Allowed; decide)
  have t5 := p.atMask .on .off .any (by unfold Allowed; decide)
  have t6 := p.atMask .off .on .any (by unfold Allowed; decide)
  have t7 := p.atMask .off .off .any (by unfold Allowed; decide)
  simp only [BandProof.formula,need,mismatch,remaining,obs,total,ab] at t0 t1 t2 t3 t4 t5 t6 t7
  obtain ⟨a,b,c,d,ha,hb,hc,hd,en,ex,ey⟩ :=
    square (u 0+u 4) (u 1+u 5) (u 2+u 6) (u 3+u 7) m.n m.a m.b
      (by unfold Square Within; omega)
  obtain ⟨q0,q4,l0,l4,e0⟩ := pair_fill (u 0) (u 4) a ⟨h0,h4,ha⟩
  obtain ⟨q1,q5,l1,l5,e1⟩ := pair_fill (u 1) (u 5) b ⟨h1,h5,hb⟩
  obtain ⟨q2,q6,l2,l6,e2⟩ := pair_fill (u 2) (u 6) c ⟨h2,h6,hc⟩
  obtain ⟨q3,q7,l3,l7,e3⟩ := pair_fill (u 3) (u 7) d ⟨h3,h7,hd⟩
  refine ⟨_,fits_pack u _ _ _ _ _ _ _ _ l0 l1 l2 l3 l4 l5 l6 l7,?_⟩
  rw [axes,view_iff]
  simp
  omega

theorem fill_ac (hu : Nonneg u) (p : Pass ⟨true,false,true⟩ u m) :
    ProfileAt ⟨true,false,true⟩ u m := by
  have h0 := hu 0
  have h1 := hu 1
  have h2 := hu 2
  have h3 := hu 3
  have h4 := hu 4
  have h5 := hu 5
  have h6 := hu 6
  have h7 := hu 7
  have t0 := p.atMask .on .any .any (by unfold Allowed; decide)
  have t1 := p.atMask .off .any .any (by unfold Allowed; decide)
  have t2 := p.atMask .any .any .on (by unfold Allowed; decide)
  have t3 := p.atMask .any .any .off (by unfold Allowed; decide)
  have t4 := p.atMask .on .any .on (by unfold Allowed; decide)
  have t5 := p.atMask .on .any .off (by unfold Allowed; decide)
  have t6 := p.atMask .off .any .on (by unfold Allowed; decide)
  have t7 := p.atMask .off .any .off (by unfold Allowed; decide)
  simp only [BandProof.formula,need,mismatch,remaining,obs,total,ac] at t0 t1 t2 t3 t4 t5 t6 t7
  obtain ⟨a,b,c,d,ha,hb,hc,hd,en,ex,ey⟩ :=
    square (u 0+u 2) (u 1+u 3) (u 4+u 6) (u 5+u 7) m.n m.a m.c
      (by unfold Square Within; omega)
  obtain ⟨q0,q2,l0,l2,e0⟩ := pair_fill (u 0) (u 2) a ⟨h0,h2,ha⟩
  obtain ⟨q1,q3,l1,l3,e1⟩ := pair_fill (u 1) (u 3) b ⟨h1,h3,hb⟩
  obtain ⟨q4,q6,l4,l6,e4⟩ := pair_fill (u 4) (u 6) c ⟨h4,h6,hc⟩
  obtain ⟨q5,q7,l5,l7,e5⟩ := pair_fill (u 5) (u 7) d ⟨h5,h7,hd⟩
  refine ⟨_,fits_pack u _ _ _ _ _ _ _ _ l0 l1 l2 l3 l4 l5 l6 l7,?_⟩
  rw [axes,view_iff]
  simp
  omega

theorem fill_bc (hu : Nonneg u) (p : Pass ⟨false,true,true⟩ u m) :
    ProfileAt ⟨false,true,true⟩ u m := by
  have h0 := hu 0
  have h1 := hu 1
  have h2 := hu 2
  have h3 := hu 3
  have h4 := hu 4
  have h5 := hu 5
  have h6 := hu 6
  have h7 := hu 7
  have t0 := p.atMask .any .on .any (by unfold Allowed; decide)
  have t1 := p.atMask .any .off .any (by unfold Allowed; decide)
  have t2 := p.atMask .any .any .on (by unfold Allowed; decide)
  have t3 := p.atMask .any .any .off (by unfold Allowed; decide)
  have t4 := p.atMask .any .on .on (by unfold Allowed; decide)
  have t5 := p.atMask .any .on .off (by unfold Allowed; decide)
  have t6 := p.atMask .any .off .on (by unfold Allowed; decide)
  have t7 := p.atMask .any .off .off (by unfold Allowed; decide)
  simp only [BandProof.formula,need,mismatch,remaining,obs,total,bc] at t0 t1 t2 t3 t4 t5 t6 t7
  obtain ⟨a,b,c,d,ha,hb,hc,hd,en,ex,ey⟩ :=
    square (u 0+u 1) (u 2+u 3) (u 4+u 5) (u 6+u 7) m.n m.b m.c
      (by unfold Square Within; omega)
  obtain ⟨q0,q1,l0,l1,e0⟩ := pair_fill (u 0) (u 1) a ⟨h0,h1,ha⟩
  obtain ⟨q2,q3,l2,l3,e2⟩ := pair_fill (u 2) (u 3) b ⟨h2,h3,hb⟩
  obtain ⟨q4,q5,l4,l5,e4⟩ := pair_fill (u 4) (u 5) c ⟨h4,h5,hc⟩
  obtain ⟨q6,q7,l6,l7,e6⟩ := pair_fill (u 6) (u 7) d ⟨h6,h7,hd⟩
  refine ⟨_,fits_pack u _ _ _ _ _ _ _ _ l0 l1 l2 l3 l4 l5 l6 l7,?_⟩
  rw [axes,view_iff]
  simp
  omega

theorem proper {d : Mask} (hu : Nonneg u) (p : Pass d u m) (e : d ≠ all) :
    ProfileAt d u m := by
  obtain ⟨a,b,c⟩ := d
  cases a <;> cases b <;> cases c
  · exact fill_none hu p
  · exact fill_c hu p
  · exact fill_b hu p
  · exact fill_bc hu p
  · exact fill_a hu p
  · exact fill_ac hu p
  · exact fill_ab hu p
  · exact False.elim (e rfl)

end SurveyAffine.Bipartite.Three.Cover

#print axioms SurveyAffine.Bipartite.Three.Cover.proper
