import Init

set_option maxHeartbeats 1800000

-- AnnulusNat.lean
section

/-! Proof-carrying interval data for the Neumann annulus. No real functions
or root finders in the Boolean checks. Roots have one-sided witnesses. -/

namespace PlanarAnnulus.Box

def S : Nat := 10000000
def SS : Nat := S*S
def PL : Nat := 31415926
def PU : Nat := 31415927

structure RatB where
  pos : Nat
  neg : Nat
  den : Nat

def topN (a b : Nat) :=
  let x := a*a
  let y := b*b
  135135*y^3+x*(173250*y^2+x*(53487*y+2304*x))

def topD (a b : Nat) :=
  let x := a*a
  let y := b*b
  135135*y^3+x*(218295*y^2+x*(99225*y+11025*x))

def botN (a b : Nat) :=
  let x := a*a
  let y := b*b
  2027025*y^4+x*(3108105*y^3+x*(1327095*y^2+x*136431*y))

def botD (a b : Nat) :=
  let x := a*a
  let y := b*b
  2027025*y^4+x*(3783780*y^3+x*(2182950*y^2+x*(396900*y+11025*x)))

/-- Bounds on a - m S atan(a/(m S)). -/
def lower (a m : Nat) : RatB :=
  let b := m*S
  if b = 0 then ⟨a,0,1⟩
  else if a ≤ b then
    let d := topD a b
    ⟨a*d,a*topN a b,d⟩
  else
    let d := botD b a
    ⟨2*a*a*d+2*b*b*botN b a,PU*m*a*d,2*a*d⟩

def upper (a m : Nat) : RatB :=
  let b := m*S
  if b = 0 then ⟨a,0,1⟩
  else if a ≤ b then
    let d := botD a b
    ⟨a*d,a*botN a b,d⟩
  else
    let d := topD b a
    ⟨2*a*a*d+2*b*b*topN b a,PL*m*a*d,2*a*d⟩

def gap (j : Nat) (l u : RatB) : Bool :=
  decide (4*(l.pos*u.den+u.neg*l.den) ≥
    (4*j+1)*PU*l.den*u.den+4*(l.neg*u.den+u.pos*l.den))

def endpoint (C i j m a b : Nat) : Bool :=
  decide (a^2+m^2*SS ≤ i^2+C) && decide (i^2 ≤ b^2+m^2*SS) &&
  gap j (lower a m) (upper b m)

def floorRule (C u m : Nat) : Bool :=
  let y := u^2+C
  decide (m^4*SS^2 < u^2*y) ||
    decide (2*m*(m+1)*(m+3)*(3*m+4)*SS < (m+2)*(5*m+6)*y)

def firstRule (u h z m : Nat) : Bool :=
  let x := (h+u)^2
  let b := 85*x-28*(h-u)^2
  if m = 0 then decide (840*SS*x < z^2*b)
  else decide (m^2*SS*z^2*b + 840*u^2*SS*x < u^2*z^2*b)

def secondRule (u h z m : Nat) : Bool :=
  decide (h ≤ 3*u) && decide (m^2*SS*z^2+45*u^2*SS < u^2*z^2)

inductive Row where
  | trial (m : Nat)
  | phase (m a b c d : Nat)

def Row.order : Row → Nat
  | .trial m => m
  | .phase m _ _ _ _ => m

def Row.check (C u v h z j : Nat) : Row → Bool
  | .trial m =>
    match j with
    | 0 => floorRule C u m
    | 1 => firstRule u h z m
    | 2 => secondRule u h z m
    | _ => false
  | .phase m a b c d => endpoint C u j m a b && endpoint C v j m c d

def rowsOK (C u v h z : Nat) : Nat → List Row → Bool
  | _, [] => true
  | j, r :: rs => Row.check C u v h z j r && rowsOK C u v h z (j+1) rs

def mass : List Row → Nat
  | [] => 0
  | r :: rs => 2*r.order+1+mass rs

structure Leaf where
  stop : Nat
  high : Nat
  width : Nat
  rows : List Row

def Leaf.check (k C u : Nat) (l : Leaf) : Bool :=
  decide (u ≤ l.stop) && decide (u^2+C ≤ l.high^2) &&
  decide (0 < l.width) && decide (l.width^2+2*l.stop*l.width ≤ C) &&
  decide (k < mass l.rows) && rowsOK C u l.stop l.high l.width 0 l.rows

/-- The next leaf inherits its left end from the previous leaf. -/
def cover (k C : Nat) : Nat → List Leaf → Bool
  | u, [] => decide (4096*SS < u^2+C)
  | u, l :: ls => l.check k C u && cover k C l.stop ls

structure Item where
  energy : Nat
  ceil16 : Nat
  leaves : List Leaf

def targetOK (k C a : Nat) : Bool :=
  if k = 7 then decide (2*C = 49*SS)
  else if 9 ≤ k ∧ k ≤ 22 then decide (C+4*SS = 4*k*SS)
  else decide (0 < a) && decide ((a-1)^2 < 256*k) && decide (256*k ≤ a^2) &&
     decide (320*C+17*a*SS = 1280*k*SS)

def Item.check (k : Nat) (p : Item) : Bool :=
  targetOK k p.energy p.ceil16 && cover k p.energy 0 p.leaves

def batch : Nat → Nat → List Item → Bool
  | k, stop, [] => k == stop
  | k, stop, p :: rest => p.check k && batch (k+1) stop rest

def Filled (k stop : Nat) : Prop := ∀ i : Nat, k ≤ i → i < stop →
    ∃ p : Item, p.check i = true

theorem batch_filled (k stop : Nat) (xs : List Item) (h : batch k stop xs = true) :
    Filled k stop := by
  induction xs generalizing k with
  | nil =>
    simp [batch] at h
    intro i hi hj
    omega
  | cons p ps ih =>
    simp only [batch,Bool.and_eq_true] at h
    intro i hi hj
    rcases Nat.eq_or_lt_of_le hi with e | e
    · subst i; exact ⟨p,h.1⟩
    · exact ih (k+1) h.2 i e hj

theorem combine {k m stop : Nat} (a : Filled k m) (b : Filled m stop) : Filled k stop := by
  intro i hk hs
  by_cases h : i < m
  · exact a i hk h
  · exact b i (Nat.le_of_not_gt h) hs

end PlanarAnnulus.Box
end

-- Check every theorem in this unit.
#print axioms PlanarAnnulus.Box.batch_filled
#print axioms PlanarAnnulus.Box.combine
