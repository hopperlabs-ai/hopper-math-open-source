import SurveyThreeReady

/-! Removing a common site reduces the induction measure. Adding it back
    to the common part of a lift changes no moving multiplicities. -/
namespace SurveyAffine.Bipartite.Three.WalkGeometry

private def put (u : V) (x : X) : V := fun i => u i + atom x i

private def putMoment (s : Moment) (x : X) (e : Bool) : Moment :=
  if e then
    let w := obs (atom x)
    ⟨s.n + w.n, s.a + w.a, s.b + w.b, s.c + w.c⟩
  else s

private theorem put_feasible {J : Type} {s : J → Moment} {c : V}
    (hc : Feasible c s) (x : X) (e : J → Bool) :
    Feasible (put c x) (fun j => putMoment (s j) x (e j)) := by
  have pos (i) : 0 ≤ atom x i := by unfold atom; split <;> omega
  constructor
  · intro i
    exact Int.add_nonneg (hc.1 i) (pos i)
  · intro j
    obtain ⟨y,hy,hs⟩ := hc.2 j
    change Profile (put c x) (putMoment (s j) x (e j))
    rw [← hs]
    cases e j
    · refine ⟨y,?_,rfl⟩
      intro i
      have := hy i
      have := pos i
      unfold put
      omega
    · refine ⟨put y x,?_,?_⟩
      · intro i
        have := hy i
        have := pos i
        unfold put
        omega
      · simp [putMoment,put,obs,total]
        omega

private theorem restore_eq {s t r : Moment} {x : X} {e : Bool}
    (h : dropMoment r x e = ⟨s.n + t.n,s.a + t.a,s.b + t.b,s.c + t.c⟩) :
    r = ⟨(putMoment s x e).n + t.n,(putMoment s x e).a + t.a,
      (putMoment s x e).b + t.b,(putMoment s x e).c + t.c⟩ := by
  cases r
  cases e <;> simp [putMoment,dropMoment] at * <;> omega

private theorem restore {J : Type} {r : J → Moment} {u v : V} {x : X}
    (e : J → Bool)
    (h : Lift (dropV u x) (dropV v x) (fun j => dropMoment (r j) x (e j))) :
    Lift u v r := by
  obtain ⟨c,a,b,s,t,hc,ha,hb,hu,hv,hr,hs,hn⟩ := h.parts
  refine ⟨⟨put c x,a,b,fun j => putMoment (s j) x (e j),t,
    put_feasible hc x e,ha,hb,?_,?_,fun j => restore_eq (hr j),hs,hn⟩⟩
  · intro i
    have h := hu i
    unfold dropV at h
    unfold put atom
    omega
  · intro i
    have h := hv i
    unfold dropV at h
    unfold put atom
    omega

private theorem small_lift {J : Type} {r : J → Moment} {u v : V}
    (hu : Feasible u r) (hv : Feasible v r) (he : obs u = obs v) (h : total u ≤ 6) :
    Lift u v r := by
  let z : V := fun _ => 0
  have hz : Feasible z (fun _ : J => obs z) := by
    refine ⟨fun _ => Int.le_refl _,fun _ => ⟨z,fun _ => ⟨Int.le_refl _,Int.le_refl _⟩,rfl⟩⟩
  refine ⟨⟨z,u,v,fun _ => obs z,r,hz,hu,hv,?_,?_,?_,he,h⟩⟩
  · simp [z]
  · simp [z]
  · intro j
    simp [z,obs,total]

private theorem shifted_eq {u v c a b : V}
    (eu : ∀ i, u i = c i + a i) (ev : ∀ i, v i = c i + b i) (h : obs a = obs b) :
    obs u = obs v := by
  simp [obs,total] at h
  simp [obs,total,eu,ev]
  omega

private theorem drop_sum {u c a : V} (x : X) (h : ∀ i, u i = c i + a i) :
    ∀ i, dropV u x i = dropV c x i + a i := by
  intro i
  unfold dropV
  rw [h]
  omega

private theorem drop_size (c : V) (x : X) : total c = total (dropV c x) + 1 := by
  have unit : ∀ y : X, total (atom y) = 1 := by decide
  have eq : ∀ i, c i = dropV c x i + atom x i := by
    intro i
    unfold dropV atom
    omega
  exact (add_total eq).trans (by rw [unit])

private theorem total_nonneg {c : V} (hc : Nonneg c) : 0 ≤ total c := by
  have := hc 0
  have := hc 1
  have := hc 2
  have := hc 3
  have := hc 4
  have := hc 5
  have := hc 6
  have := hc 7
  unfold total
  omega

theorem lift_edge (remove : Removal) {J : Type} (r : J → Moment) (u v : V)
    (hu : Feasible u r) (hv : Feasible v r) (he : obs u = obs v) (edge : Edge u v) :
    Lift u v r := by
  rcases edge with small|⟨c,a,b,hc,eu,ev,pair⟩
  · exact small_lift hu hv he small
  have peel (fuel : Nat) : ∀ (s : J → Moment) (l k m : V),
      Feasible l s → Feasible k s → Nonneg m →
      (∀ i, l i = m i + a i) → (∀ i, k i = m i + b i) →
      total m < (fuel : Int) → Lift l k s := by
    induction fuel with
    | zero =>
      intro s l k m _ _ hm _ _ bound
      have := total_nonneg hm
      omega
    | succ fuel ih =>
      intro s l k m hl hk hm el ek bound
      have same := shifted_eq el ek pair.same
      by_cases done : total l ≤ 6
      · exact small_lift hl hk same done
      obtain ⟨x,hx,ok⟩ := ready hm el ek pair (by omega)
      have pos : 0 < l x ∧ 0 < k x := by
        have := pair.bits x
        rw [el,ek]
        omega
      obtain ⟨e,left,right⟩ := remove s l k x hl hk (close_pair same el ek pair) pos.1 pos.2 ok
      refine restore e (ih _ _ _ _ left right (drop_nonneg hm hx)
        (drop_sum x el) (drop_sum x ek) ?_)
      have := drop_size m x
      omega
  exact peel ((total c).toNat + 1) r u v c hu hv hc eu ev (by omega)

#print axioms SurveyAffine.Bipartite.Three.WalkGeometry.lift_edge
end SurveyAffine.Bipartite.Three.WalkGeometry
