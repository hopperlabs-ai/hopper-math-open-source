import SurveyThreeAmounts

/-! A graph whose independent side has arbitrary neighborhoods in a
three-vertex cover. The internal mask refers, in order, to ab, ac, bc.
A bit of a column mask refers to one individual cover vertex. -/
namespace SurveyAffine.Bipartite.Three.Cover

open WalkGeometry BandProof

structure Mask where
  a : Bool
  b : Bool
  c : Bool
  deriving DecidableEq

def all : Mask := ⟨true,true,true⟩

structure Graph (J : Type) where
  internal : Mask
  sees : J → Mask

def view (d : Mask) (m : Moment) : Moment :=
  ⟨m.n, if d.a then m.a else 0, if d.b then m.b else 0, if d.c then m.c else 0⟩

@[simp] theorem view_all (m : Moment) : view all m=m := by simp [view,all]

theorem view_iff (d : Mask) (m l : Moment) : view d m=view d l ↔
    m.n=l.n ∧ (d.a=true → m.a=l.a) ∧ (d.b=true → m.b=l.b) ∧ (d.c=true → m.c=l.c) := by
  simp only [view,Moment.mk.injEq]
  grind

theorem view_rem {u v : V} (e : obs u=obs v) {d : Mask} {m l : Moment}
    (f : view d m=view d l) : view d (remaining u m)=view d (remaining v l) := by
  rw [view_iff] at f ⊢
  simp only [remaining,e]
  grind

theorem view_drop {d : Mask} {m l : Moment} (e : view d m=view d l) (x : X) (b : Bool) :
    view d (dropMoment m x b)=view d (dropMoment l x b) := by
  cases b
  · exact e
  · rw [view_iff] at e ⊢
    simp only [dropMoment,ite_true]
    grind

def pairs (p : Mask) (u : V) := view p ⟨0,ab u,ac u,bc u⟩

theorem held {u v w : V} (h : Inside u v w) {p : Mask}
    (f : pairs p u=pairs p v) : pairs p w=pairs p u := by
  unfold pairs at *
  rw [view_iff] at f ⊢
  have x := h.abBt
  have y := h.acBt
  have z := h.bcBt
  unfold Between at x y z
  simp only at f ⊢
  grind

def ProfileAt (d : Mask) (u : V) (m : Moment) :=
  ∃ y, Fits u y ∧ view d (obs y) = view d m

def Feas {J : Type} (G : Graph J) (u : V) (r : J → Moment) :=
  Nonneg u ∧ ∀ j, ProfileAt (G.sees j) u (r j)

def Allowed (d : Mask) (i j k : Mark) :=
  (d.a=true ∨ i=.any) ∧ (d.b=true ∨ j=.any) ∧ (d.c=true ∨ k=.any)

def Limits (d : Mask) (u : V) (m : Moment) :=
  ∀ i j k, Allowed d i j k → need i j k m ≤ amount i j k u

def Pass (d : Mask) (u : V) (m : Moment) :=
  Limits d u m ∧ Limits d u (remaining u m)

variable {d : Mask} {u v : V} {m l : Moment} {i j k : Mark}

theorem viewed (h : Allowed d i j k) (m : Moment) :
    need i j k (view d m)=need i j k m := by
  have clear (p : Bool) (s : Mark) (t : Int) (hs : p=true ∨ s=.any) :
      mismatch s m.n (if p then t else 0)=mismatch s m.n t := by
    rcases hs with rfl|rfl
    · rfl
    · rfl
  simp only [view,need,clear d.a i _ h.1,clear d.b j _ h.2.1,clear d.c k _ h.2.2]

theorem Limits.replace (h : Limits d u m) (e : view d m = view d l) : Limits d u l := by
  intro i j k allowed
  rw [←viewed allowed l,←e,viewed allowed]
  exact h i j k allowed

theorem ProfileAt.pass (h : ProfileAt d u m) : Pass d u m := by
  obtain ⟨y,hy,e⟩ := h
  have a := (show Profile u (obs y) from ⟨_,hy,rfl⟩).tests
  exact ⟨Limits.replace (fun i j k _ => a.1 i j k) e,
    Limits.replace (fun i j k _ => a.2 i j k) (view_rem rfl e)⟩

theorem Pass.full (h : Pass all u m) : Tests u m := by
  have any (i j k : Mark) : Allowed all i j k := by simp [Allowed,all]
  exact ⟨fun i j k => h.1 i j k (any i j k), fun i j k => h.2 i j k (any i j k)⟩

theorem Pass.inside {w : V} (h : Inside u v w) (e : obs u = obs v)
    (a : Pass d u m) (b : Pass d v m) : Pass d w m := by
  constructor
  · intro i j k ok
    exact Int.le_trans (Int.le_min.mpr ⟨a.1 i j k ok,b.1 i j k ok⟩) (inside_min h e i j k)
  · intro i j k ok
    have p := a.2 i j k ok
    have q := b.2 i j k ok
    rw [remaining_eq h.same]
    rw [←remaining_eq e m] at q
    exact Int.le_trans (Int.le_min.mpr ⟨p,q⟩) (inside_min h e i j k)

end SurveyAffine.Bipartite.Three.Cover

#print axioms SurveyAffine.Bipartite.Three.Cover.held
#print axioms SurveyAffine.Bipartite.Three.Cover.ProfileAt.pass
#print axioms SurveyAffine.Bipartite.Three.Cover.Pass.inside
