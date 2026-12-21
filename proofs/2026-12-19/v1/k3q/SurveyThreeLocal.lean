import SurveyThree

/-! At fixed left counts, a single right column moves monotonically
toward its target. Opposite vertices form four pairs. In an integral
kernel vector their even-minus-odd differences agree, say with k.
When k ≥ 0, use a square move unless a single pair forces a cubic.
Reversing the path handles k < 0. -/
namespace SurveyAffine.Bipartite.Three
namespace Opposites

def paired (k a b c d : Int) : V := fun i =>
  match i.val with
  | 0 => a
  | 1 => d-k
  | 2 => c-k
  | 3 => b
  | 4 => b-k
  | 5 => c
  | 6 => d
  | _ => a-k

theorem eight (i : X) :
    i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by revert i; decide

def zero : Moment := ⟨0,0,0,0⟩
def size (g : V) := total (fun i => (g i).natAbs)
def Along (f g : Int) := (0 < g → g ≤ f) ∧ (g < 0 → f ≤ g)

def Small (g : V) := obs g = zero ∧ 0 < size g ∧ size g ≤ 6

def Step (f : V) := ∃ g : V, Small g ∧ ∀ i, Along (f i) (g i)

/-- Choose the four even entries of a candidate. The odd entries are then
fixed, so checking this candidate needs just four pairs of inequalities. -/
def PairOK (k a r x : Int) := Along a x ∧ Along (a-k) (x-r)

theorem takeStep {k a b c d : Int} (r x y z w : Int)
    (small : Small (paired r x y z w))
    (h : PairOK k a r x ∧ PairOK k b r y ∧ PairOK k c r z ∧ PairOK k d r w) :
    Step (paired k a b c d) := by
  refine ⟨_,small,fun i => ?_⟩
  rcases h with ⟨⟨ha,ha'⟩,⟨hb,hb'⟩,⟨hc,hc'⟩,hd,hd'⟩
  rcases eight i with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ha
  · exact hd'
  · exact hc'
  · exact hb
  · exact hb'
  · exact hc
  · exact hd
  · exact ha'

/-- If three even entries are nonpositive, the fourth is at least 2k.
Dually, if three are at least k, the fourth is at most −k. These give the
eight cubics. Otherwise assign two positive evens and two negative odds
in distinct pairs. -/
theorem positive (k a b c d : Int) (hk : 0 < k) (sum : a+b+c+d = 2*k) :
    Step (paired k a b c d) := by
  have choices :
    (b ≤ 0 ∧ c ≤ 0 ∧ d ≤ 0) ∨
    (a ≤ 0 ∧ c ≤ 0 ∧ d ≤ 0) ∨
    (a ≤ 0 ∧ b ≤ 0 ∧ d ≤ 0) ∨
    (a ≤ 0 ∧ b ≤ 0 ∧ c ≤ 0) ∨
    (k ≤ b ∧ k ≤ c ∧ k ≤ d) ∨
    (k ≤ a ∧ k ≤ c ∧ k ≤ d) ∨
    (k ≤ a ∧ k ≤ b ∧ k ≤ d) ∨
    (k ≤ a ∧ k ≤ b ∧ k ≤ c) ∨
    (0 < a ∧ 0 < b ∧ c < k ∧ d < k) ∨
    (0 < a ∧ 0 < c ∧ b < k ∧ d < k) ∨
    (0 < a ∧ 0 < d ∧ b < k ∧ c < k) ∨
    (0 < b ∧ 0 < c ∧ a < k ∧ d < k) ∨
    (0 < b ∧ 0 < d ∧ a < k ∧ c < k) ∨
    (0 < c ∧ 0 < d ∧ a < k ∧ b < k) := by grind
  rcases choices with h|h|h|h|h|h|h|h|h|h|h|h|h|h
  · apply takeStep 1 2 0 0 0 (by unfold Small; decide)
    unfold PairOK Along; omega
  · apply takeStep 1 0 2 0 0 (by unfold Small; decide)
    unfold PairOK Along; omega
  · apply takeStep 1 0 0 2 0 (by unfold Small; decide)
    unfold PairOK Along; omega
  · apply takeStep 1 0 0 0 2 (by unfold Small; decide)
    unfold PairOK Along; omega
  · apply takeStep 1 (-1) 1 1 1 (by unfold Small; decide)
    unfold PairOK Along; omega
  · apply takeStep 1 1 (-1) 1 1 (by unfold Small; decide)
    unfold PairOK Along; omega
  · apply takeStep 1 1 1 (-1) 1 (by unfold Small; decide)
    unfold PairOK Along; omega
  · apply takeStep 1 1 1 1 (-1) (by unfold Small; decide)
    unfold PairOK Along; omega
  · apply takeStep 1 1 1 0 0 (by unfold Small; decide)
    unfold PairOK Along; omega
  · apply takeStep 1 1 0 1 0 (by unfold Small; decide)
    unfold PairOK Along; omega
  · apply takeStep 1 1 0 0 1 (by unfold Small; decide)
    unfold PairOK Along; omega
  · apply takeStep 1 0 1 1 0 (by unfold Small; decide)
    unfold PairOK Along; omega
  · apply takeStep 1 0 1 0 1 (by unfold Small; decide)
    unfold PairOK Along; omega
  · apply takeStep 1 0 0 1 1 (by unfold Small; decide)
    unfold PairOK Along; omega

/-- At k=0, exchange one positive opposite pair for a negative one. -/
theorem flat (a b c d : Int) (sum : a+b+c+d = 0) (ne : ¬(a=0 ∧ b=0 ∧ c=0 ∧ d=0)) :
    Step (paired 0 a b c d) := by
  have choices :
    (0 < a ∧ b < 0) ∨
    (0 < a ∧ c < 0) ∨
    (0 < a ∧ d < 0) ∨
    (0 < b ∧ a < 0) ∨
    (0 < b ∧ c < 0) ∨
    (0 < b ∧ d < 0) ∨
    (0 < c ∧ a < 0) ∨
    (0 < c ∧ b < 0) ∨
    (0 < c ∧ d < 0) ∨
    (0 < d ∧ a < 0) ∨
    (0 < d ∧ b < 0) ∨
    (0 < d ∧ c < 0) := by grind
  rcases choices with h|h|h|h|h|h|h|h|h|h|h|h
  · apply takeStep 0 1 (-1) 0 0 (by unfold Small; decide)
    unfold PairOK Along; omega
  · apply takeStep 0 1 0 (-1) 0 (by unfold Small; decide)
    unfold PairOK Along; omega
  · apply takeStep 0 1 0 0 (-1) (by unfold Small; decide)
    unfold PairOK Along; omega
  · apply takeStep 0 (-1) 1 0 0 (by unfold Small; decide)
    unfold PairOK Along; omega
  · apply takeStep 0 0 1 (-1) 0 (by unfold Small; decide)
    unfold PairOK Along; omega
  · apply takeStep 0 0 1 0 (-1) (by unfold Small; decide)
    unfold PairOK Along; omega
  · apply takeStep 0 (-1) 0 1 0 (by unfold Small; decide)
    unfold PairOK Along; omega
  · apply takeStep 0 0 (-1) 1 0 (by unfold Small; decide)
    unfold PairOK Along; omega
  · apply takeStep 0 0 0 1 (-1) (by unfold Small; decide)
    unfold PairOK Along; omega
  · apply takeStep 0 (-1) 0 0 1 (by unfold Small; decide)
    unfold PairOK Along; omega
  · apply takeStep 0 0 (-1) 0 1 (by unfold Small; decide)
    unfold PairOK Along; omega
  · apply takeStep 0 0 0 (-1) 1 (by unfold Small; decide)
    unfold PairOK Along; omega

theorem coordinates (f : V) (hf : obs f = zero) :
    f = paired (f 0-f 7) (f 0) (f 3) (f 5) (f 6) ∧
    f 0 + f 3 + f 5 + f 6 = 2*(f 0-f 7) := by
  simp only [obs,zero,total,Moment.mk.injEq] at hf
  refine ⟨?_,by omega⟩
  funext i
  rcases eight i with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · rfl
  · change f 1 = f 6 - (f 0-f 7); omega
  · change f 2 = f 5 - (f 0-f 7); omega
  · rfl
  · change f 4 = f 3 - (f 0-f 7); omega
  · rfl
  · rfl
  · change f 7 = f 0 - (f 0-f 7); omega

theorem conformal (f : V) (hf : obs f = zero) (hk : f 7 ≤ f 0)
    (ne : f ≠ fun _ => 0) : Step f := by
  obtain ⟨p,s⟩ := coordinates f hf
  rw [p]
  by_cases h : 0 < f 0 - f 7
  · exact positive _ _ _ _ _ h s
  · have k : f 0-f 7 = 0 := by omega
    rw [k] at p ⊢
    apply flat _ _ _ _ (by omega)
    rintro ⟨e0,e3,e5,e6⟩
    rw [e0,e3,e5,e6] at p
    apply ne
    rw [p]
    funext i
    rcases eight i with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rfl

theorem sub_obs (y z : V) (e : obs y = obs z) : obs (fun i => z i-y i) = zero := by
  simp only [obs,zero,total,Moment.mk.injEq] at e ⊢
  omega

theorem add_obs (y g : V) (e : obs g = zero) : obs y = obs (fun i => y i+g i) := by
  simp only [obs,zero,total,Moment.mk.injEq] at e ⊢
  omega

theorem add_fit {u y z g : V} (hy : Fits u y) (hz : Fits u z)
    (h : ∀ i, Along (z i-y i) (g i)) : Fits u (fun i => y i+g i) := by
  intro i
  have ht := h i
  unfold Along at ht
  have := hy i
  have := hz i
  change 0 ≤ y i + g i ∧ y i + g i ≤ u i
  omega

theorem dist_reverse (y z : V) : dist z y = dist y z := by
  have h (i) : (z i-y i).natAbs = (y i-z i).natAbs := by omega
  simp only [dist,h]

theorem dist_step (y g : V) : dist y (fun i => y i+g i) = size g := by
  have h (i) : (y i - (y i+g i)).natAbs = (g i).natAbs := by omega
  simp only [dist,size,h]

theorem dist_rest {y z g : V} (h : ∀ i, Along (z i-y i) (g i)) :
    dist (fun i => y i+g i) z + size g = dist y z := by
  have h' (i) : ((y i+g i-z i).natAbs : Int) = ((y i-z i).natAbs : Int) - (g i).natAbs := by
    have := h i
    unfold Along at this
    omega
  simp only [dist,size,total,h']
  omega

theorem reverse {u y z : V} (p : ColumnPath u y z) : ColumnPath u z y := by
  induction p with
  | move h k e sz => exact .move k h e.symm (by rw [dist_reverse]; exact sz)
  | join _ _ ih jh => exact .join jh ih

theorem bounded (u : V) (n : Nat) :
    ∀ y z, Fits u y → Fits u z → obs y = obs z → dist y z ≤ (n:Int) → ColumnPath u y z := by
  induction n with
  | zero => exact fun _ _ p q e h => .move p q e (by omega)
  | succ n ih =>
    have directed (y z : V) (hy : Fits u y) (hz : Fits u z) (e : obs y = obs z)
        (h : dist y z ≤ ((n+1 : Nat):Int)) (hk : z 7 - y 7 ≤ z 0 - y 0) :
        ColumnPath u y z := by
      by_cases hd : dist y z ≤ 6
      · exact .move hy hz e hd
      have ne : (fun i => z i-y i) ≠ fun _ => 0 := by
        intro eq
        have z_eq : z = y := by
          funext i
          exact Int.sub_eq_zero.mp (congrFun eq i)
        subst z
        simp [dist,total] at hd
      obtain ⟨g,⟨obs_g,sz,small⟩,along⟩ := conformal _ (sub_obs y z e) hk ne
      have hw := add_fit hy hz along
      have eq := add_obs y g obs_g
      refine .join (.move hy hw eq (by rw [dist_step]; exact small)) ?_
      exact ih _ _ hw hz (eq.symm.trans e) (by have := dist_rest along; omega)
    intro y z hy hz e h
    by_cases hk : z 7 - y 7 ≤ z 0 - y 0
    · exact directed y z hy hz e h hk
    · exact reverse (directed z y hz hy e.symm (by rw [dist_reverse]; exact h) (by omega))

end Opposites

theorem local_moves : LocalConnectivity :=
  fun u y z hy hz e => Opposites.bounded u (dist y z).toNat y z hy hz e (by omega)

end SurveyAffine.Bipartite.Three

#print axioms SurveyAffine.Bipartite.Three.Opposites.positive
#print axioms SurveyAffine.Bipartite.Three.Opposites.flat
#print axioms SurveyAffine.Bipartite.Three.Opposites.coordinates
#print axioms SurveyAffine.Bipartite.Three.Opposites.conformal
#print axioms SurveyAffine.Bipartite.Three.local_moves
