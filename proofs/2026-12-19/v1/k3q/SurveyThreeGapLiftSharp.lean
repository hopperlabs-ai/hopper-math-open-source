import SurveyThreeGapLift

/-!
Independent boundary check for the fixed-column estimate. We compare
prescribed allocations. This does not assert that these allocations are
forced among realizations of the same edge report.
-/
namespace SurveyAffine.Bipartite.Three.Gap.Sharp

private def weight (m : Moment) := m.a + m.b + m.c

private theorem incidence {w : V} (h : Nonneg w) :
    total w - w 0 ≤ weight (obs w) ∧ weight (obs w) ≤ 3*(total w - w 0) := by
  have h1 := h 1
  have h2 := h 2
  have h3 := h 3
  have h4 := h 4
  have h5 := h 5
  have h6 := h 6
  have h7 := h 7
  simp only [weight,obs,total]
  omega

private theorem group {w x : V} (hw : Nonneg w) (hx : Nonneg x)
    (e : obs w = obs x) :
    3*(w 0 - x 0) ≤ 2*total w ∧ 3*(x 0 - w 0) ≤ 2*total w := by
  have a := incidence hw
  have b := incidence hx
  rw [e] at a
  have n : total w = total x := congrArg Moment.n e
  have := hw 0
  have := hx 0
  omega

private def rest (u y : V) : V := fun x => u x - y x

private theorem rest_obs (u y : V) :
    obs (rest u y) = ⟨(obs u).n - (obs y).n, (obs u).a - (obs y).a,
      (obs u).b - (obs y).b, (obs u).c - (obs y).c⟩ := by
  simp [obs,total,rest]
  omega

/-- Apply the incidence constraint independently to each colour. -/
theorem rate {a b y z : V} (ha : Fits a y) (hb : Fits b z)
    (same : obs a = obs b) (e : obs y = obs z)
    (near : (a 0 - b 0).natAbs ≤ 1) :
    3 * (((a 0 - y 0) - (b 0 - z 0)).natAbs : Int) ≤ total a + 1 := by
  have s := group (fun i => (ha i).1) (fun i => (hb i).1) e
  have na : Nonneg (rest a y) := fun i => Int.sub_nonneg.mpr (ha i).2
  have nb : Nonneg (rest b z) := fun i => Int.sub_nonneg.mpr (hb i).2
  have h : obs (rest a y) = obs (rest b z) := by
    rw [rest_obs,rest_obs,same,e]
  have t := group na nb h
  have totalRest : total (rest a y) = total a - total y :=
    congrArg Moment.n (rest_obs a y)
  rw [totalRest] at t
  unfold rest at t
  omega

private def vec (a b c d e f g h : Int) : V := fun i =>
  match i.val with
  | 0 => a
  | 1 => b
  | 2 => c
  | 3 => d
  | 4 => e
  | 5 => f
  | 6 => g
  | _ => h

section
variable (a b c d e f g h : Int)

private theorem v0 : vec a b c d e f g h 0 = a := rfl
private theorem v1 : vec a b c d e f g h 1 = b := rfl
private theorem v2 : vec a b c d e f g h 2 = c := rfl
private theorem v3 : vec a b c d e f g h 3 = d := rfl
private theorem v4 : vec a b c d e f g h 4 = e := rfl
private theorem v5 : vec a b c d e f g h 5 = f := rfl
private theorem v6 : vec a b c d e f g h 6 = g := rfl
private theorem v7 : vec a b c d e f g h 7 = h := rfl
end

attribute [local simp] v0 v1 v2 v3 v4 v5 v6 v7

private theorem fits_vec {a b c d e f g h i j k l m n p q : Int}
    (bound : (0 ≤ i ∧ i ≤ a) ∧ (0 ≤ j ∧ j ≤ b) ∧ (0 ≤ k ∧ k ≤ c) ∧
      (0 ≤ l ∧ l ≤ d) ∧ (0 ≤ m ∧ m ≤ e) ∧ (0 ≤ n ∧ n ≤ f) ∧
      (0 ≤ p ∧ p ≤ g) ∧ (0 ≤ q ∧ q ≤ h)) :
    Fits (vec a b c d e f g h) (vec i j k l m n p q) := by
  intro x
  have all : ∀ x : X, x=0 ∨ x=1 ∨ x=2 ∨ x=3 ∨ x=4 ∨ x=5 ∨ x=6 ∨ x=7 := by decide
  rcases all x with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp <;> omega

def Attains (n d : Int) : Prop :=
  ∃ a b y z : V, Fits a y ∧ Fits b z ∧ obs a = obs b ∧ obs y = obs z ∧
    total a = n ∧ (a 0 - b 0).natAbs ≤ 1 ∧
    (((a 0 - y 0) - (b 0 - z 0)).natAbs : Int) = d

/-- Exact range of the unselected 000 discrepancy at a fixed mass,
    for prescribed one-column allocations with adjacent 000 capacities.
    Positive d uses d = 2t + r + 1 and p padding sites at the zero word. -/
theorem attains_iff (n d : Int) (nn : 0 ≤ n) (dd : 0 ≤ d) :
    Attains n d ↔ 3*d ≤ n+1 := by
  constructor
  · rintro ⟨a,b,y,z,ha,hb,h,e,rfl,k,rfl⟩
    exact rate ha hb h e k
  intro bound
  by_cases h : d = 0
  · subst d
    let a := vec n 0 0 0 0 0 0 0
    let y := vec 0 0 0 0 0 0 0 0
    have ok : Fits a y := fits_vec (by omega)
    exact ⟨a,a,y,y,ok,ok,rfl,rfl,by simp [a,total],by simp,by simp⟩
  let t := (d-1)/2
  let r := (d-1)%2
  let p := n-(3*d-1)
  have decomposition : d = 2*t+r+1 := by unfold r t; omega
  have ht : 0 ≤ t := by unfold t; omega
  have hr : 0 ≤ r ∧ r ≤ 1 := by unfold r; omega
  have hp : 0 ≤ p := by unfold p; omega
  have hn : n = 3*d-1+p := by unfold p; omega
  refine ⟨vec (2*t+r+1+p) (t+r) (t+r) (1-r) t 0 0 (t+r),
    vec (2*t+r+p) (t+1) (t+1) r (t+r) 0 0 t,
    vec 0 (t+r) (t+r) 0 t 0 0 0, vec (2*t+r) 0 0 r 0 0 0 t,
    fits_vec (by omega),fits_vec (by omega),?_,?_,?_,?_,?_⟩
  · simp [obs,total] <;> omega
  · simp [obs,total] <;> omega
  · simp [total] <;> omega
  · simp <;> omega
  · simp <;> omega

/-- Removing the adjacent-capacity premise allows a gap of three
    on only five sites, even if the whole column is unselected. -/
theorem distant :
    ∃ a b : V, Nonneg a ∧ Nonneg b ∧ obs a = obs b ∧ total a = 5 ∧
    (a 0 - b 0).natAbs = 3 := by
  refine ⟨vec 3 0 0 1 0 0 0 1,vec 0 2 2 0 1 0 0 0,?_⟩
  unfold Nonneg
  decide

end SurveyAffine.Bipartite.Three.Gap.Sharp

#print axioms SurveyAffine.Bipartite.Three.Gap.Sharp.rate
#print axioms SurveyAffine.Bipartite.Three.Gap.Sharp.attains_iff
#print axioms SurveyAffine.Bipartite.Three.Gap.Sharp.distant
