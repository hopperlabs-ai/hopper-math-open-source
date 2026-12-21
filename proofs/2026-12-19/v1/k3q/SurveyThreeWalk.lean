import SurveyThreeAdvance

/-! Splitting a pair-quartic and assembling the projected path. -/
namespace SurveyAffine.Bipartite.Three.WalkGeometry

private theorem atomic_edge {u w : V} {s : Dir} (hu : Nonneg u) (hw : Nonneg w)
    (a : Atomic s) (e : ∀ i, w i = u i + shift s i) : Edge u w := by
  refine Or.inr ⟨fun i => min (u i) (w i), negPart s, posPart s, ?_, ?_, ?_, a.2⟩
  · intro i
    have := hu i
    have := hw i
    change 0 ≤ min (u i) (w i)
    omega
  · intro i
    have := e i
    change u i = min (u i) (w i) + max 0 (-shift s i)
    omega
  · intro i
    have := e i
    change w i = min (u i) (w i) + max 0 (shift s i)
    omega

private theorem translated {x a b : Int} (h : Between 0 a b) :
    Between x (x+a) (x+b) := by unfold Between at *; omega

/-- Put the half with positive even change first if there are enough odd
    sites. Otherwise the half with negative even change can go first. -/
theorem bypass {u : V} {s : Dir} (hu : Nonneg u) (hw : Nonneg (advance u s))
    (n : 6 < total u) (hs : Exact s) (q : Bisect s) :
    ∃ z, Inside u (advance u s) z ∧ Edge u z ∧ Edge z (advance u s) := by
  obtain ⟨hp,hm,parts,ha,hb,hc⟩ := q
  have hE : 0 ≤ even u := by
    have := hu 0
    have := hu 3
    have := hu 5
    have := hu 6
    unfold even
    omega
  have hO : 0 ≤ odd u := by
    have := hu 1
    have := hu 2
    have := hu 4
    have := hu 7
    unfold odd
    omega
  have both : 6 < even u + odd u := by
    unfold total at n
    unfold even odd
    omega
  obtain ⟨t,k,ht,hk,hmix,hab,hac,hbc,hsum⟩ :
      ∃ t k : Dir, Atomic t ∧ Atomic k ∧ Mixed (advance u t) ∧
        Between 0 t.a s.a ∧ Between 0 t.b s.b ∧ Between 0 t.c s.c ∧
        ∀ i, shift t i + shift k i = shift s i ∧ Between 0 (shift t i) (shift s i) := by
    by_cases h : 2 < odd u
    · refine ⟨hi s,lo s,hp,hm,?_,ha,hb,hc,fun i => ⟨(parts i).1,(parts i).2.1⟩⟩
      have ch := account u hp.1
      unfold Mixed
      rw [ch.evenEq,ch.oddEq]
      simp only [hi]
      omega
    · refine ⟨lo s,hi s,hm,hp,?_,ha,hb,hc,?_⟩
      · have ch := account u hm.1
        unfold Mixed
        rw [ch.evenEq,ch.oddEq]
        simp only [lo]
        omega
      · intro i
        exact ⟨(Int.add_comm _ _).trans (parts i).1,(parts i).2.2⟩
  have ct := account u ht.1
  have cs := account u hs
  have low (i) : min (u i) (advance u s i) ≤ advance u t i := by
    have h := (hsum i).2
    unfold Between at h
    unfold advance
    omega
  have hz : Nonneg (advance u t) := by
    intro i
    have := low i
    have := hu i
    have := hw i
    omega
  refine ⟨advance u t, ⟨ct.same,low,?_,?_,?_,Or.inl hmix⟩,
    atomic_edge hu hz ht (fun _ => rfl), atomic_edge hz hw hk ?_⟩
  · rw [ct.abEq,cs.abEq]
    exact translated hab
  · rw [ct.acEq,cs.acEq]
    exact translated hac
  · rw [ct.bcEq,cs.bcEq]
    exact translated hbc
  · intro i
    have := (hsum i).1
    unfold advance
    omega

/-- The proof uses feasibility only on the stated intervals and mixed
    bypasses. The other premise is the local lift of each admissible edge. -/
theorem connect {J : Type} (r : J → Moment) (u v : V)
    (hu : Feasible u r) (hv : Feasible v r) (he : obs u = obs v)
    (inside : ∀ w, Inside u v w → Feasible w r)
    (lift : ∀ a b, Feasible a r → Feasible b r → obs a = obs b → Edge a b → Lift a b r) :
    Walk r u v := by
  have build (fuel : Nat) : ∀ x, Feasible x r → obs x = obs v →
      (∀ w, Inside x v w → Feasible w r) → budget x v < fuel → Walk r x v := by
    induction fuel with
    | zero =>
      intro x _ _ _ h
      omega
    | succ fuel ih =>
      intro x hx eq within bound
      by_cases done : x = v
      · subst x
        exact .stay
      obtain ⟨s,p⟩ := pick_step eq done
      have tr := stay_inside eq p
      have next : Feasible (advance x s) r := by
        by_cases last : advance x s = v
        · rw [last]
          exact hv
        · exact within _ tr.toInside
      have rest : Walk r (advance x s) v := by
        apply ih _ next (tr.same.trans eq) (fun _ hz => within _ (tr.post hz))
        have := spend eq p
        omega
      refine .join ?_ rest
      by_cases small : total x ≤ 6
      · exact .step (lift _ _ hx next tr.same.symm (Or.inl small))
      rcases p.valid.2 with atom|bis
      · exact .step (lift _ _ hx next tr.same.symm (atomic_edge hx.1 next.1 atom (fun _ => rfl)))
      · obtain ⟨z,mid,h₁,h₂⟩ := bypass hx.1 next.1 (by omega) p.valid.1 bis
        have hz := within _ (tr.pre mid)
        exact .join (.step (lift _ _ hx hz mid.same.symm h₁))
          (.step (lift _ _ hz next (mid.same.trans tr.same.symm) h₂))
  exact build (budget u v + 1) u hu he inside (Nat.lt_succ_self _)

#print axioms SurveyAffine.Bipartite.Three.WalkGeometry.connect
end SurveyAffine.Bipartite.Three.WalkGeometry
