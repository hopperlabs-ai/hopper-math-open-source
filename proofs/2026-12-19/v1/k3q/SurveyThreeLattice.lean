import SurveyThreeEdge

/-! The four lattice coordinates are changes of the three pair counts
    and half the change of the even count. The Walsh sign rows are
    written explicitly in the bit order of SurveyThree. -/
namespace SurveyAffine.Bipartite.Three.WalkGeometry

structure Dir where
  a : Int
  b : Int
  c : Int
  e : Int
  deriving DecidableEq

def expr (d : Dir) (x : X) : Int :=
  match x.val with
  | 0 =>  d.a + d.b + d.c + d.e
  | 1 => -d.a - d.b + d.c - d.e
  | 2 => -d.a + d.b - d.c - d.e
  | 3 =>  d.a - d.b - d.c + d.e
  | 4 =>  d.a - d.b - d.c - d.e
  | 5 => -d.a + d.b - d.c + d.e
  | 6 => -d.a - d.b + d.c + d.e
  | _ =>  d.a + d.b + d.c - d.e

@[simp] theorem expr0 (d : Dir) : expr d 0 = d.a + d.b + d.c + d.e := rfl
@[simp] theorem expr1 (d : Dir) : expr d 1 = -d.a - d.b + d.c - d.e := rfl
@[simp] theorem expr2 (d : Dir) : expr d 2 = -d.a + d.b - d.c - d.e := rfl
@[simp] theorem expr3 (d : Dir) : expr d 3 = d.a - d.b - d.c + d.e := rfl
@[simp] theorem expr4 (d : Dir) : expr d 4 = d.a - d.b - d.c - d.e := rfl
@[simp] theorem expr5 (d : Dir) : expr d 5 = -d.a + d.b - d.c + d.e := rfl
@[simp] theorem expr6 (d : Dir) : expr d 6 = -d.a - d.b + d.c + d.e := rfl
@[simp] theorem expr7 (d : Dir) : expr d 7 = d.a + d.b + d.c - d.e := rfl

def delta (u v : V) : Dir :=
  ⟨ab v - ab u, ac v - ac u, bc v - bc u, (even v - even u) / 2⟩

theorem eight {P : X → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3)
    (h4 : P 4) (h5 : P 5) (h6 : P 6) (h7 : P 7) : ∀ i, P i := by
  intro i
  have all : ∀ i : X, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by decide
  rcases all i with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> assumption

theorem parity_delta (u v : V) (h : obs u = obs v) :
    even v - even u = 2 * (delta u v).e := by
  simp [obs, total] at h
  simp [delta, even]
  omega

theorem reconstruct (u v : V) (h : obs u = obs v) :
    ∀ i, 2 * (v i - u i) = expr (delta u v) i := by
  have hE := parity_delta u v h
  simp [obs, total] at h
  simp only [even,delta] at hE
  apply eight <;> simp [delta,ab,ac,bc,even] <;> omega

def shift (d : Dir) : V := fun i => expr d i / 2
def negPart (d : Dir) : V := fun i => max 0 (-shift d i)
def posPart (d : Dir) : V := fun i => max 0 (shift d i)
def hi (d : Dir) : Dir := ⟨d.a / 2, d.b / 2, d.c / 2, 1⟩
def lo (d : Dir) : Dir := ⟨d.a / 2, d.b / 2, d.c / 2, -1⟩

def Exact (d : Dir) : Prop :=
  obs (shift d) = ⟨0,0,0,0⟩ ∧ ab (shift d) = d.a ∧ ac (shift d) = d.b ∧
  bc (shift d) = d.c ∧ even (shift d) = 2 * d.e ∧
  ∀ i, -1 ≤ shift d i ∧ shift d i ≤ 1

def Atomic (d : Dir) : Prop := Exact d ∧ UnitPair (negPart d) (posPart d)

def Bisect (d : Dir) : Prop :=
  Atomic (hi d) ∧ Atomic (lo d) ∧
  (∀ i, shift (hi d) i + shift (lo d) i = shift d i ∧
    Between 0 (shift (hi d) i) (shift d i) ∧
    Between 0 (shift (lo d) i) (shift d i)) ∧
  Between 0 (hi d).a d.a ∧ Between 0 (hi d).b d.b ∧ Between 0 (hi d).c d.c

def Allowed (d : Dir) : Prop := Exact d ∧ (Atomic d ∨ Bisect d)

instance (l m h : Int) : Decidable (Between l m h) := by unfold Between; infer_instance
instance (d : Dir) : Decidable (Exact d) := by unfold Exact; infer_instance
instance (a b : V) : Decidable (UnitPair a b) := by
  have t : UnitPair a b ↔
      (∀ i, (a i = 0 ∧ b i = 0) ∨ (a i = 0 ∧ b i = 1) ∨ (a i = 1 ∧ b i = 0)) ∧
      obs a = obs b ∧
      (-1 ≤ ab a - ab b ∧ ab a - ab b ≤ 1) ∧
      (-1 ≤ ac a - ac b ∧ ac a - ac b ≤ 1) ∧
      (-1 ≤ bc a - bc b ∧ bc a - bc b ≤ 1) ∧
      (((total a = 2 ∨ total a = 4) ∧
       ((odd a = 0 ∧ even b = 0) ∨ (even a = 0 ∧ odd b = 0))) ∨
       (total a = 2 ∧ Mixed a ∧ Mixed b)) :=
    ⟨fun h => ⟨h.bits,h.same,h.abBd,h.acBd,h.bcBd,h.kind⟩, by
      rintro ⟨h,i,j,k,l,m⟩
      exact ⟨h,i,j,k,l,m⟩⟩
  unfold Mixed at t
  exact decidable_of_iff _ t.symm

instance (d : Dir) : Decidable (Atomic d) := by unfold Atomic; infer_instance
instance (d : Dir) : Decidable (Bisect d) := by unfold Bisect; infer_instance
instance (d : Dir) : Decidable (Allowed d) := by unfold Allowed; infer_instance


end SurveyAffine.Bipartite.Three.WalkGeometry
