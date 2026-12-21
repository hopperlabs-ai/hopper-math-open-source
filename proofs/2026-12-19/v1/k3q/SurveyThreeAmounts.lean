import SurveyThreeTests

/-! A subcube is a vertex, a two-way cell, a first-order cell or the
whole cube. Thus every subcube capacity respects the lower bounds along
an inside step, and every close step changes its capacity by at most one. -/
namespace SurveyAffine.Bipartite.Three

open WalkGeometry

namespace BandProof

def formula (u : V) : Mark → Mark → Mark → Int
  | .any,.any,.any => (obs u).n
  | .off,.any,.any => (obs u).n - (obs u).a
  | .on,.any,.any => (obs u).a
  | .any,.off,.any => (obs u).n - (obs u).b
  | .any,.on,.any => (obs u).b
  | .any,.any,.off => (obs u).n - (obs u).c
  | .any,.any,.on => (obs u).c
  | .off,.off,.any => (obs u).n - (obs u).a - (obs u).b + ab u
  | .off,.on,.any => (obs u).b - ab u
  | .on,.off,.any => (obs u).a - ab u
  | .on,.on,.any => ab u
  | .off,.any,.off => (obs u).n - (obs u).a - (obs u).c + ac u
  | .off,.any,.on => (obs u).c - ac u
  | .on,.any,.off => (obs u).a - ac u
  | .on,.any,.on => ac u
  | .any,.off,.off => (obs u).n - (obs u).b - (obs u).c + bc u
  | .any,.off,.on => (obs u).c - bc u
  | .any,.on,.off => (obs u).b - bc u
  | .any,.on,.on => bc u
  | .off,.off,.off => u 0
  | .on,.off,.off => u 1
  | .off,.on,.off => u 2
  | .on,.on,.off => u 3
  | .off,.off,.on => u 4
  | .on,.off,.on => u 5
  | .off,.on,.on => u 6
  | .on,.on,.on => u 7

set_option maxHeartbeats 2000000 in
theorem amount_formula (i j k : Mark) (u : V) : amount i j k u = formula u i j k := by
  cases i <;> cases j <;> cases k <;>
    simp +decide [formula,amount,vertices,sumOn,cellCost,demand,need,mismatch,obs,total,atom,ab,ac,bc,
      show max (0:Int) 1 = 1 by decide,show max (0:Int) (-1) = 0 by decide,
      show max (0:Int) (-2) = 0 by decide] <;> omega

theorem near {u v : V} (h : Close u v) (i j k : Mark) :
    -1 ≤ amount i j k u - amount i j k v ∧ amount i j k u - amount i j k v ≤ 1 := by
  rw [amount_formula,amount_formula]
  have h1 := h.abBd
  have h2 := h.acBd
  have h3 := h.bcBd
  cases i <;> cases j <;> cases k <;> simp only [formula,h.same]
  all_goals first | exact h.single _ | omega

theorem inside_min {u v w : V} (h : Inside u v w) (e : obs u = obs v) (i j k : Mark) :
    min (amount i j k u) (amount i j k v) ≤ amount i j k w := by
  rw [amount_formula,amount_formula,amount_formula]
  have h1 := h.abBt
  have h2 := h.acBt
  have h3 := h.bcBt
  unfold Between at h1 h2 h3
  cases i <;> cases j <;> cases k <;> simp only [formula,h.same,e]
  all_goals first | exact h.lower _ | omega

theorem interpolate {u v w : V} {m : Moment} (h : Inside u v w)
    (e : obs u = obs v) (a : Tests u m) (b : Tests v m) : Tests w m := by
  constructor
  · intro i j k
    exact Int.le_trans (Int.le_min.mpr ⟨a.1 i j k,b.1 i j k⟩) (inside_min h e i j k)
  · intro i j k
    have x := a.2 i j k
    have y := b.2 i j k
    rw [remaining_eq h.same]
    rw [←remaining_eq e m] at y
    exact Int.le_trans (Int.le_min.mpr ⟨x,y⟩) (inside_min h e i j k)

theorem parity_data {u : V} (h : Nonneg u) :
    0 ≤ even u ∧ 0 ≤ odd u ∧ even u + odd u = (obs u).n := by
  have h0 := h 0
  have h1 := h 1
  have h2 := h 2
  have h3 := h 3
  have h4 := h 4
  have h5 := h 5
  have h6 := h 6
  have h7 := h 7
  simp only [obs,total,even,odd]; omega

/-- A histogram supported in one fixed parity class is determined by
its first moments. No full-rank assertion is needed outside that class. -/
theorem pure_same {u v : V} (hu : Nonneg u) (hv : Nonneg v) (e : obs u = obs v)
    (p : (even u = 0 ∧ even v = 0) ∨ (odd u = 0 ∧ odd v = 0)) : u = v := by
  have h (i : X) := And.intro (hu i) (hv i)
  have h0 := h 0
  have h1 := h 1
  have h2 := h 2
  have h3 := h 3
  have h4 := h 4
  have h5 := h 5
  have h6 := h 6
  have h7 := h 7
  simp only [obs,total,Moment.mk.injEq] at e
  unfold even odd at p
  funext i
  have cover : ∀ x : X, x=0 ∨ x=1 ∨ x=2 ∨ x=3 ∨ x=4 ∨ x=5 ∨ x=6 ∨ x=7 := by decide
  rcases cover i with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> omega

theorem endpoint {u v w : V} (h : Inside u v w) (e : obs u = obs v)
    (hu : Nonneg u) (hv : Nonneg v) (hw : Nonneg w) (pure : ¬ Mixed w) :
    w = u ∨ w = v := by
  have a := parity_data hu
  have b := parity_data hv
  have c := parity_data hw
  have p := h.parity.resolve_left pure
  unfold Between at p
  unfold Mixed at pure
  rw [h.same,e] at c
  rw [e] at a
  have choice : ((even w = 0 ∧ even u = 0) ∨ (odd w = 0 ∧ odd u = 0)) ∨
      ((even w = 0 ∧ even v = 0) ∨ (odd w = 0 ∧ odd v = 0)) := by omega
  exact choice.imp (pure_same hw hu h.same) (pure_same hw hv (h.same.trans e))

end BandProof

theorem WalkGeometry.Inside.feasible (s : MixedSuffices) {J : Type}
    {u v w : V} {r : J → Moment} (h : Inside u v w)
    (hu : Feasible u r) (hv : Feasible v r) (eq : obs u = obs v) : Feasible w r := by
  have hw : Nonneg w := fun i => Int.le_trans (Int.le_min.mpr ⟨hu.1 i,hv.1 i⟩) (h.lower i)
  by_cases hm : Mixed w
  · exact ⟨hw,fun j => s w (r j) hw hm
      (BandProof.interpolate h eq (hu.2 j).tests (hv.2 j).tests)⟩
  · rcases BandProof.endpoint h eq hu.1 hv.1 hw hm with rfl|rfl
    · exact hu
    · exact hv

end SurveyAffine.Bipartite.Three

#print axioms SurveyAffine.Bipartite.Three.BandProof.amount_formula
#print axioms SurveyAffine.Bipartite.Three.BandProof.near
#print axioms SurveyAffine.Bipartite.Three.BandProof.inside_min
#print axioms SurveyAffine.Bipartite.Three.BandProof.interpolate
#print axioms SurveyAffine.Bipartite.Three.BandProof.endpoint
#print axioms SurveyAffine.Bipartite.Three.WalkGeometry.Inside.feasible
