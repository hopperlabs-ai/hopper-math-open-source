import SurveyThreeLift

/-!
The residual part of a lift has at most six sites. The unselected sites
of a right bit have a common mass and common first counts on both sides.
Ordering the slots at 000 makes their zero sets nested across right bits.
-/
namespace SurveyAffine.Bipartite.Three.Gap
open Sites Realization

variable {J : Type}

def blank : Row J := (fun _ => false,fun _ => false)

noncomputable def isBlank (p : Row J) : Bool := by
  classical
  exact decide (p = blank)

noncomputable def blanks (xs : Table J) : Int := xs.countP isBlank

theorem isBlank_iff (p : Row J) : isBlank p = true ↔ p = blank := by
  classical
  simp [isBlank]

theorem blank_iff (p : Row J) :
    isBlank p = true ↔ code p.1 = 0 ∧ ∀ j, p.2 j = false := by
  rw [isBlank_iff]
  constructor
  · rintro rfl
    exact ⟨rfl,fun _ => rfl⟩
  · rintro ⟨h,k⟩
    apply Prod.ext
    · rw [← read_code p.1,h]
      exact read_code (fun _ => false)
    · exact funext k

theorem blanks_append (xs ys : Table J) :
    blanks (xs ++ ys) = blanks xs + blanks ys := by
  simp only [blanks, ← hit_count, s_append]

theorem blanks_cons (p : Row J) (xs : Table J) :
    blanks (p :: xs) = hit (isBlank p) + blanks xs := by
  simp only [blanks, ← hit_count, s_cons]

theorem blanks_perm {xs ys : Table J} (e : xs.Perm ys) : blanks xs = blanks ys := by
  unfold blanks
  rw [e.countP_eq]

private def weight (m : Moment) : Int := m.a + m.b + m.c

/-- The unselected nonzero words contribute between one and three
    incidences each, and occupy only nonzero slots. -/
private theorem incidence {u y : V} (h : Fits u y) :
    let k := total u - total y - (u 0 - y 0)
    let w := weight (obs u) - weight (obs y)
    k ≤ w ∧ w ≤ 3*k ∧ k ≤ total u - u 0 ∧ 0 ≤ u 0 - y 0 := by
  have h0 := h 0
  have h1 := h 1
  have h2 := h 2
  have h3 := h 3
  have h4 := h 4
  have h5 := h 5
  have h6 := h 6
  have h7 := h 7
  simp only [weight,obs,total]
  omega

/-- A difference of at least three requires at least five nonzero
    slots on one side plus at least two zero slots on the same side. -/
theorem unselected_gap {a b y z : V} (ha : Fits a y) (hb : Fits b z)
    (same : obs a = obs b) (e : obs y = obs z) (small : total a ≤ 6)
    (near : (a 0 - b 0).natAbs ≤ 1) :
    ((a 0 - y 0) - (b 0 - z 0)).natAbs ≤ 2 := by
  have l := incidence ha
  have r := incidence hb
  have m : total a = total b := congrArg Moment.n same
  have n : total y = total z := congrArg Moment.n e
  rw [same,e] at l
  have ca := ha 0
  have cb := hb 0
  omega

/-- A bounded natural-valued column statistic attains its maximum,
    even without a finite list of names. -/
private theorem maximum (j₀ : J) (f : J → Nat) (n : Nat) (bound : ∀ j, f j ≤ n) :
    ∃ j, ∀ k, f k ≤ f j := by
  induction n with
  | zero => exact ⟨j₀,fun k => Nat.le_trans (bound k) (Nat.zero_le _)⟩
  | succ n ih =>
    by_cases h : ∃ j, f j = n+1
    · obtain ⟨j,hj⟩ := h
      exact ⟨j,fun k => Nat.le_trans (bound k) (Nat.le_of_eq hj.symm)⟩
    · apply ih
      intro k
      have ne : f k ≠ n+1 := fun e => h ⟨k,e⟩
      have := bound k
      omega

/-- All one sets are initial segments at word zero. Avoiding the
    longest one set is exactly the condition for a blank at that word. -/
private theorem at_maximum (u : V) (y : J → V) (j : J)
    (best : ∀ k, (y k 0).toNat ≤ (y j 0).toNat) :
    blanks (realize u y) = hist (realize u y) 0 - col (realize u y) j 0 := by
  unfold blanks hist col tally
  rw [← hit_count, ← s_sub]
  apply s_eq
  intro row h
  obtain ⟨x,_,hx⟩ := List.mem_flatMap.mp h
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp hx
  by_cases e : x = 0
  · subst x
    by_cases lt : i < (y j 0).toNat
    · have below : (i : Int) < y j 0 := by omega
      have b : isBlank (slot y 0 i) = false := by
        apply Bool.eq_false_iff.mpr
        intro hb
        have := ((blank_iff _).mp hb).2 j
        simp [slot,below] at this
      rw [b]
      simp [atWord,slot,read_bits,below]
    · have above : ¬ (i : Int) < y j 0 := by omega
      have b : isBlank (slot y 0 i) = true := by
        apply (blank_iff _).mpr
        refine ⟨read_bits 0,fun k => ?_⟩
        have le : ¬ i < (y k 0).toNat := fun h => lt (Nat.lt_of_lt_of_le h (best k))
        simp [slot]
        omega
      rw [b]
      simp [atWord,slot,read_bits,above]
  · have b : isBlank (slot y x i) = false := by
      apply Bool.eq_false_iff.mpr
      intro hb
      exact e ((read_bits x).symm.trans ((blank_iff _).mp hb).1)
    rw [b]
    simp [atWord,slot,read_bits,e]

/-- Preserve every per-word column count and nest the zero sets at
    the all-zero left word. The smallest zero set counts the blanks. -/
theorem normalize (j₀ : J) (xs : Table J) :
    ∃ ys : Table J, Same xs ys ∧ (∃ j, blanks ys = hist ys 0 - col ys j 0) ∧
      ∀ j, blanks ys ≤ hist ys 0 - col ys j 0 := by
  let u := hist xs
  let y := col xs
  have law (j) : Fits u (y j) := fits xs j
  have cols (j) : col (realize u y) j = y j := realize_col j (law j)
  have histo := realize_hist (nonneg xs) y
  obtain ⟨j,best⟩ := maximum j₀ (fun k => (y k 0).toNat) (u 0).toNat
    (fun k => Int.toNat_le_toNat (show y k 0 ≤ u 0 from (law k 0).2))
  have head := at_maximum u y j best
  refine ⟨realize u y,⟨histo.symm,fun k => (cols k).symm⟩,⟨j,head⟩,?_⟩
  intro k
  rw [head,cols,cols]
  have a := law j 0
  have b := law k 0
  have lt : (y k 0).toNat ≤ (y j 0).toNat := best k
  omega

theorem nested (j₀ : J) {u : V} {r : J → Moment} (h : Feasible u r) :
    ∃ xs : Table J, hist xs = u ∧ (∀ j, obs (col xs j) = r j) ∧
      (∃ j, blanks xs = u 0 - col xs j 0) ∧
      ∀ j, blanks xs ≤ u 0 - col xs j 0 := by
  obtain ⟨xs,hx,cx⟩ := actual h
  obtain ⟨ys,same,eq,bound⟩ := normalize j₀ xs
  have hy := same.left.symm.trans hx
  rw [hy] at eq bound
  exact ⟨ys,hy,fun j => (congrArg obs (same.right j).symm).trans (cx j),eq,bound⟩

theorem residual (j₀ : J) {a b : V} {t : J → Moment} (ha : Feasible a t)
    (hb : Feasible b t) (same : obs a = obs b) (small : total a ≤ 6)
    (near : (a 0 - b 0).natAbs ≤ 1) :
    ∃ ps qs : Table J, hist ps = a ∧ hist qs = b ∧
    (∀ j, obs (col ps j) = t j) ∧ (∀ j, obs (col qs j) = t j) ∧
    (blanks ps - blanks qs).natAbs ≤ 2 := by
  obtain ⟨ps,hp,cp,⟨i,hi⟩,lp⟩ := nested j₀ ha
  obtain ⟨qs,hq,cq,⟨j,hj⟩,lq⟩ := nested j₀ hb
  refine ⟨ps,qs,hp,hq,cp,cq,?_⟩
  have h (k : J) : ((a 0 - col ps k 0) - (b 0 - col qs k 0)).natAbs ≤ 2 := by
    have aFit := fits ps k
    have bFit := fits qs k
    rw [hp] at aFit
    rw [hq] at bFit
    exact unselected_gap aFit bFit same ((cp k).trans (cq k).symm) small near
  have p := lp j
  have q := lq i
  have r := h i
  have s := h j
  omega

/-- Restore one common table after coupling the two short residuals. -/
theorem actual_step {u v : V} {r : J → Moment} (j₀ : J) (h : Lift u v r)
    (near : (u 0 - v 0).natAbs ≤ 1) :
    ∃ ps qs : Table J, hist ps = u ∧ hist qs = v ∧
    (∀ j, obs (col ps j) = r j) ∧ (∀ j, obs (col qs j) = r j) ∧
    Move 6 ps qs ∧ (blanks ps - blanks qs).natAbs ≤ 2 := by
  obtain ⟨c,a,b,s,t,ffc,ffa,ffb,eq,eq',d,e,small⟩ := h.parts
  obtain ⟨cs,hc,cc⟩ := actual ffc
  have near' : (a 0 - b 0).natAbs ≤ 1 := by rw [eq,eq'] at near; omega
  obtain ⟨as,bs,ha,hb,ca,cb,close⟩ := residual j₀ ffa ffb e small near'
  have x (j : J) : obs (col (as++cs) j) = r j := by
    rw [append_col,cc,ca,d]
    rfl
  have y (j : J) : obs (col (bs++cs) j) = r j := by
    rw [append_col,cc,cb,d]
    rfl
  have l : (as.length : Int) = total a := by rw [← total_hist,ha]
  have m : (bs.length : Int) = total a := by
    rw [← total_hist,hb]
    exact congrArg Moment.n e.symm
  have edge : Edges (as++cs) (bs++cs) := by
    refine edges ?_ (fun j => (x j).trans (y j).symm)
    rw [append_hist,append_hist,ha,hb,e]
  refine ⟨as++cs,bs++cs,?_,?_,x,y,
    ⟨edge,as,bs,cs,by omega,by omega,List.Perm.refl _,List.Perm.refl _⟩,?_⟩
  · funext i; rw [hist_add,ha,hc,eq,Int.add_comm]
  · funext i; rw [hist_add,hb,hc,eq',Int.add_comm]
  · rw [blanks_append,blanks_append]
    omega

end SurveyAffine.Bipartite.Three.Gap

#print axioms SurveyAffine.Bipartite.Three.Gap.blank_iff
#print axioms SurveyAffine.Bipartite.Three.Gap.unselected_gap
#print axioms SurveyAffine.Bipartite.Three.Gap.normalize
#print axioms SurveyAffine.Bipartite.Three.Gap.nested
#print axioms SurveyAffine.Bipartite.Three.Gap.residual
#print axioms SurveyAffine.Bipartite.Three.Gap.actual_step
