import SurveyThreeSelect

/-! The chosen step stays in all histogram intervals and strictly
    decreases a natural number. Only the bisection of a single step
    can visit a mixed point outside the original even-count interval. -/
namespace SurveyAffine.Bipartite.Three.WalkGeometry

def advance (u : V) (s : Dir) : V := fun i => u i + shift s i

structure Change (u w : V) (s : Dir) : Prop where
  same : obs w = obs u
  abEq : ab w = ab u + s.a
  acEq : ac w = ac u + s.b
  bcEq : bc w = bc u + s.c
  evenEq : even w = even u + 2*s.e
  oddEq : odd w = odd u - 2*s.e

theorem account (u : V) {s : Dir} (hs : Exact s) :
    Change u (advance u s) s := by
  obtain ⟨h₀,h₁,h₂,h₃,h₄,_⟩ := hs
  simp [obs, total] at h₀
  unfold ab at h₁
  unfold ac at h₂
  unfold bc at h₃
  unfold even at h₄
  constructor
  · simp [obs, total, advance]
    omega
  · unfold ab advance
    omega
  · unfold ac advance
    omega
  · unfold bc advance
    omega
  · unfold even advance
    omega
  · unfold odd advance
    omega

structure Track (u v w : V) : Prop extends Inside u v w where
  evenBt : Between (even u) (even w) (even v)

private theorem bt_pre {a b c x : Int} (h : Between a b c) (k : Between a x b) :
    Between a x c := by unfold Between at *; omega

private theorem bt_post {a b c x : Int} (h : Between a b c) (k : Between b x c) :
    Between a x c := by unfold Between at *; omega

theorem Track.pre {u v w z : V} (h : Track u v w) (k : Inside u w z) : Inside u v z := by
  refine ⟨k.same, ?_, bt_pre h.abBt k.abBt, bt_pre h.acBt k.acBt,
    bt_pre h.bcBt k.bcBt, k.parity.imp_right (bt_pre h.evenBt)⟩
  intro i
  have := h.lower i
  have := k.lower i
  omega

theorem Track.post {u v w z : V} (h : Track u v w) (k : Inside w v z) : Inside u v z := by
  refine ⟨k.same.trans h.same, ?_, bt_post h.abBt k.abBt, bt_post h.acBt k.acBt,
    bt_post h.bcBt k.bcBt, k.parity.imp_right (bt_post h.evenBt)⟩
  intro i
  have := h.lower i
  have := k.lower i
  omega

def budget (u v : V) : Nat :=
  (ab v - ab u).natAbs + (ac v - ac u).natAbs + (bc v - bc u).natAbs + (even v - even u).natAbs

private theorem add_cost {a b c : Int} (h : Between a b c) :
    (c-a).natAbs = (b-a).natAbs + (c-b).natAbs := by
  unfold Between at h
  omega

theorem Track.budget_eq {u v w : V} (h : Track u v w) :
    budget u v = budget u w + budget w v := by
  unfold budget
  rw [add_cost h.abBt, add_cost h.acBt, add_cost h.bcBt, add_cost h.evenBt]
  omega

private theorem bt_add {x y t : Int} (h : Between 0 t (y-x)) :
    Between x (x+t) y := by unfold Between at *; omega

private theorem bt_twice {x y t u : Int} (h : Between 0 t u) (e : y-x=2*u) :
    Between x (x+2*t) y := by unfold Between at *; omega

theorem stay_inside {u v : V} (h : obs u = obs v) {s : Dir} (p : Pick (delta u v) s) :
    Track u v (advance u s) := by
  have a := account u p.valid.1
  obtain ⟨kab,kac,kbc,ke⟩ := p.bt
  have he : Between (even u) (even (advance u s)) (even v) := by
    rw [a.evenEq]
    exact bt_twice ke (parity_delta u v h)
  refine ⟨⟨a.same, ?_, ?_, ?_, ?_, Or.inr he⟩, he⟩
  · intro i
    have hb := (p.valid.1.2.2.2.2.2 i).1
    have hd := p.drops i
    have hv := reconstruct u v h i
    unfold advance
    omega
  · rw [a.abEq]
    exact bt_add kab
  · rw [a.acEq]
    exact bt_add kac
  · rw [a.bcEq]
    exact bt_add kbc

theorem spend {u v : V} (h : obs u = obs v) {s : Dir} (p : Pick (delta u v) s) :
    budget (advance u s) v < budget u v := by
  have b := (stay_inside h p).budget_eq
  have live := p.live
  have a := account u p.valid.1
  have pos : 0 < budget u (advance u s) := by
    unfold budget
    rw [a.abEq,a.acEq,a.bcEq,a.evenEq]
    omega
  omega

theorem pick_step {u v : V} (h : obs u = obs v) (hne : u ≠ v) :
    ∃ s, Pick (delta u v) s := by
  have z := reconstruct u v h 0
  rw [expr0] at z
  apply select
  · omega
  · apply Classical.byContradiction
    intro hf
    have ha : (delta u v).a = 0 := by omega
    have hb : (delta u v).b = 0 := by omega
    have hc : (delta u v).c = 0 := by omega
    have he : (delta u v).e = 0 := by omega
    apply hne
    funext i
    have hi := reconstruct u v h i
    have : expr (delta u v) i = 0 := by
      unfold expr
      split <;> omega
    omega

end SurveyAffine.Bipartite.Three.WalkGeometry
