import Std

namespace SurveyCircuit

variable {d n : Nat} {T U : Type}

/-- The incidence row has a one at precisely the selected positions. -/
def card (p : Fin n → Bool) : Nat := (List.finRange n).countP p

def overlap (p q : Fin n → Bool) : Nat := card (fun j => p j && q j)

structure Design (d : Nat) where
  large : 8 ≤ d
  four : d % 4 = 0
  A : Fin (d-2) → Fin d → Bool
  star : Fin d → Bool
  half (i) : card (A i) = d/2
  starHalf : card star = d/2
  pair (i k) : i ≠ k → overlap (A i) (A k) = d/4
  cross (i) : overlap (A i) star = d/4

structure Weights (d : Nat) where
  x : Fin (d-2) → Int
  y : Fin d → Int
  w : Int
  u : Int

def rate (d : Nat) : Int := (d/4 : Nat)

def before (i : Fin (d-3)) : Fin (d-2) := ⟨i.val,by omega⟩

def after (i : Fin (d-3)) : Fin (d-2) := ⟨i.val+1,by omega⟩

def sumL (l : List T) (g : T → Int) : Int := (l.map g).sum

def sumF (g : Fin n → Int) : Int := sumL (List.finRange n) g

def selected (p : Fin n → Bool) (g : Fin n → Int) : Int :=
  sumF (fun i => if p i then g i else 0)

theorem sumL_add (l : List T) (g h : T → Int) :
    sumL l (fun i => g i + h i) = sumL l g + sumL l h := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [sumL] at *; omega

theorem sumL_scale (l : List T) (a : Int) (g : T → Int) :
    sumL l (fun i => a * g i) = a * sumL l g := by
  induction l with
  | nil => simp [sumL]
  | cons i l ih => simp [sumL,Int.mul_add] at *; omega

theorem sumL_zero (l : List T) : sumL l (fun _ => 0) = 0 := by
  induction l with
  | nil => rfl
  | cons i l ih => simp [sumL] at *; omega

theorem sumL_indicator (l : List T) (p : T → Bool) (a : Int) :
    sumL l (fun i => if p i then a else 0) = (l.countP p : Int) * a := by
  induction l with
  | nil => simp [sumL]
  | cons i l ih =>
    cases h : p i <;> simp [sumL,Int.add_mul,h] at * <;> omega

private theorem swap (l : List T) (r : List U) (g : T → U → Int) :
    sumL l (fun i => sumL r (g i)) = sumL r (fun j => sumL l (fun i => g i j)) := by
  induction l with
  | nil => simp [sumL_zero, show ∀ f : T → Int, sumL [] f = 0 from fun _ => rfl]
  | cons i l ih =>
    have cons {A : Type} (a : A) (t : List A) (f : A → Int) :
        sumL (a::t) f = f a + sumL t f := by simp [sumL]
    simp only [cons,sumL_add,ih]

theorem sumF_neg (g : Fin n → Int) : sumF (fun j => -g j) = -sumF g := by
  simpa [sumF] using sumL_scale (List.finRange n) (-1) g

theorem sumDelta (k : Fin n) (a : Int) :
    sumL (List.finRange n) (fun i => if i = k then a else 0) = a := by
  have e : (List.finRange n).countP (fun j => j == k) = 1 := by
    change (List.finRange n).count k = 1
    rw [(List.nodup_finRange n).count,ite_eq_left (List.mem_finRange k)]
  have h := sumL_indicator (List.finRange n) (fun i => i == k) a
  rw [e] at h
  simpa using h

namespace Design

variable (D : Design d)

def first : Fin (d-2) := ⟨0,by have := D.large; omega⟩

def last : Fin (d-2) := ⟨d-3,by have := D.large; omega⟩

def load (x : Fin (d-2) → Int) (j : Fin d) :=
  selected (fun i => D.A i j) x

def yFrom (x : Fin (d-2) → Int) (j : Fin d) := -D.load x j

def complete (x : Fin (d-2) → Int) : Weights d :=
  let y := D.yFrom x
  let w := -selected D.star y
  ⟨x,y,w,-(sumF x + sumF y + w)⟩

def solution (a : Int) : Weights d := D.complete (fun i => rate d ^ i.val * a)

structure Balanced (v : Weights d) : Prop where
  point (j) : v.y j + D.load v.x j = 0
  special : v.w + selected D.star v.y = 0
  step (i : Fin (d-3)) : v.x (after i) + v.w + selected (D.A (before i)) v.y = 0
  total : sumF v.x + sumF v.y + v.w + v.u = 0

private theorem project (x : Fin (d-2) → Int) (g : Fin d → Bool) :
    selected g (D.yFrom x) = -sumF (fun i => (overlap (D.A i) g : Int) * x i) := by
  have col (j : Fin d) :
      (if g j then D.yFrom x j else 0) =
      -sumF (fun i => if (D.A i j && g j) then x i else 0) := by
    cases g j <;> simp [yFrom,load,selected,sumF,sumL_zero]
  unfold selected
  simp only [col,sumF_neg]
  unfold sumF
  rw [swap]
  simp only [overlap,card,sumL_indicator]

theorem starSum (x : Fin (d-2) → Int) :
    selected D.star (D.yFrom x) = -(rate d * sumF x) := by
  rw [D.project]
  simp only [D.cross,rate,sumF,sumL_scale]

theorem rowSum (x : Fin (d-2) → Int) (k : Fin (d-2)) :
    selected (D.A k) (D.yFrom x) = -(rate d * sumF x + rate d * x k) := by
  have step (i : Fin (d-2)) :
      (overlap (D.A i) (D.A k) : Int) * x i =
      rate d * x i + if i = k then rate d * x k else 0 := by
    by_cases eq : i = k
    · subst i
      have diag : overlap (D.A k) (D.A k) = d/2 := by
        simpa [overlap,card] using D.half k
      have twice : ((d/2 : Nat) : Int) = rate d + rate d := by
        have := D.four
        unfold rate
        omega
      simp only [diag,twice,Int.add_mul,ite_true]
    · simp [D.pair i k eq,eq,rate]
  rw [D.project]
  simp only [step,sumF,sumL_add,sumL_scale,sumDelta]

theorem ySum (x : Fin (d-2) → Int) :
    sumF (D.yFrom x) = -((rate d + rate d) * sumF x) := by
  have twice : ((d/2 : Nat) : Int) = rate d + rate d := by
    have := D.four
    unfold rate
    omega
  have all (k : Fin (d-2)) : overlap (D.A k) (fun _ => true) = d/2 := by
    simpa [overlap,card] using D.half k
  simpa only [selected,ite_true,all,twice,sumF,sumL_scale] using D.project x (fun _ => true)

theorem solved (x : Fin (d-2) → Int) :
    D.Balanced (D.complete x) ↔
      ∀ i : Fin (d-3), x (after i) = rate d * x (before i) := by
  have step (i : Fin (d-3)) :
      (D.complete x).x (after i) + (D.complete x).w +
        selected (D.A (before i)) (D.complete x).y = 0 ↔
      x (after i) = rate d * x (before i) := by
    simp only [complete,D.starSum,D.rowSum]
    omega
  constructor
  · exact fun h i => (step i).1 (h.step i)
  · intro h
    refine ⟨?_,?_,fun i => (step i).2 (h i),?_⟩
    · intro j
      simp only [complete,yFrom]; omega
    · simp only [complete]; omega
    · simp only [complete]; omega

variable {D} {v : Weights d}

theorem recover (h : D.Balanced v) : v = D.complete v.x := by
  have hy : v.y = D.yFrom v.x := by
    funext j
    have := h.point j
    unfold yFrom
    omega
  have hw : v.w = -selected D.star v.y := by have := h.special; omega
  have hu : v.u = -(sumF v.x + sumF v.y + v.w) := by have := h.total; omega
  cases v
  simp only [complete] at hy hw hu ⊢
  rw [hu,hw,hy]

theorem tails (h : D.Balanced v) :
    v.w = rate d * sumF v.x ∧ v.u = (rate d - 1) * sumF v.x := by
  rw [recover h]
  simp only [complete,D.starSum,D.ySum]
  constructor <;> grind

theorem recurrence (h : D.Balanced v) (i : Fin (d-3)) :
    v.x (after i) = rate d * v.x (before i) :=
  (D.solved v.x).mp (by rw [← recover h]; exact h) i

theorem power (h : D.Balanced v) (i : Fin (d-2)) :
    v.x i = rate d ^ i.val * v.x D.first := by
  rcases i with ⟨m,hm⟩
  induction m with
  | zero => simp [first]
  | succ m ih =>
    let r : Fin (d-3) := ⟨m,by omega⟩
    have prev := ih (by omega)
    have step := recurrence h r
    change v.x ⟨m+1,hm⟩ = rate d * v.x ⟨m,by omega⟩ at step
    change v.x ⟨m+1,hm⟩ = rate d ^ (m+1) * v.x D.first
    rw [step,prev,Int.pow_succ]
    grind

theorem unique (h : D.Balanced v) : v = D.solution (v.x D.first) := by
  calc
    v = D.complete v.x := recover h
    _ = _ := congrArg D.complete (funext (power h))

variable (D : Design d)

theorem balancedSolution (a : Int) : D.Balanced (D.solution a) := by
  apply (D.solved (fun i => rate d ^ i.val * a)).2
  intro i
  simp only [before,after,Int.pow_succ]
  grind

theorem unit :
    D.Balanced (D.solution 1) ∧ (D.solution 1).x D.first = 1 ∧
      (D.solution 1).x D.last = (((d/4)^(d-3) : Nat) : Int) := by
  refine ⟨D.balancedSolution 1,?_,?_⟩ <;>
    simp [solution,complete,first,last,rate,Int.natCast_pow]

end Design
end SurveyCircuit

#print axioms SurveyCircuit.Design.starSum
#print axioms SurveyCircuit.Design.rowSum
#print axioms SurveyCircuit.Design.ySum
#print axioms SurveyCircuit.Design.tails
#print axioms SurveyCircuit.Design.solved
#print axioms SurveyCircuit.Design.recover
#print axioms SurveyCircuit.Design.recurrence
#print axioms SurveyCircuit.Design.power
#print axioms SurveyCircuit.Design.unique
#print axioms SurveyCircuit.Design.balancedSolution
#print axioms SurveyCircuit.Design.unit
