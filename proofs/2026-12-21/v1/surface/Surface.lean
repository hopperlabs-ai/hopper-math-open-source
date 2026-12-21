import Mathlib

set_option maxHeartbeats 1800000

-- SurfaceAccounts.lean
section

/-
Face accounts in twelfths. All lengths, mark counts and corner weights are
integers. Q and W are stored in half-units. A long block may be split,
which models actual changes of opposite face. Every switch loses its corner.
-/
namespace Surface
set_option maxHeartbeats 1200000
set_option maxRecDepth 5000

def total {α : Type} (xs : List α) (v : α → Int) : Int := (xs.map v).sum

@[simp] theorem total_nil {α : Type} (f : α → Int) : total [] f = 0 := rfl
@[simp] theorem total_cons {α : Type} (x : α) (xs : List α) (f : α → Int) :
    total (x::xs) f = f x + total xs f := by simp [total]

theorem two_list {α : Type} {xs : List α} (h : xs.length = 2) :
    ∃ a b, xs = [a,b] := by
  cases xs with
  | nil => simp at h
  | cons a ys =>
    have h1 : ys.length = 1 := by simp at h; omega
    obtain ⟨b,rfl⟩ := List.length_eq_one_iff.mp h1
    exact ⟨a,b,rfl⟩

structure Block where
  dec : Bool
  size : Int
  wt : Int
  pos : 1 ≤ size
  nonneg : 0 ≤ wt
  internal : wt ≤ if dec then 2*size-2 else size-1

namespace Block

def ends (b : Block) : Int := if b.dec then 1 else 0
def fours (b : Block) : Int := if b.dec ∧ b.size = 4 then 1 else 0
def saving (b : Block) : Int := 8*b.size + 4*b.fours - 6*b.wt
def short (b : Block) : Prop := b.dec = true → b.size ≤ 4

theorem size_wt (b : Block) : b.wt ≤ 2*b.size-2 := by
  have hp := b.pos
  have hc := b.internal
  split at hc <;> omega

theorem block12 (b : Block) (h : b.short) :
    0 ≤ b.saving ∧ 2*b.wt ≤ 3*b.size ∧ b.wt ≤ 3*b.size-3 ∧
    (b.dec = false → 8 ≤ b.saving) ∧
    (b.size ≤ 2 → 4 ≤ b.saving) ∧
    (b.size = 3 → b.saving = 0 → b.dec = true ∧ b.wt = 4) := by
  have hp := b.pos
  have hc := b.internal
  unfold short at h
  unfold saving fours
  cases hd : b.dec <;> simp [hd] at hc h ⊢
  · omega
  · split <;> omega

theorem ends_low (b : Block) : 0 ≤ b.ends ∧ b.ends ≤ 1 := by
  unfold ends
  split <;> omega

theorem edge14 (b : Block) :
    b.wt-b.ends ≤ 2*b.size-2 ∧
    (b.wt-b.ends = 2*b.size-2 → b.dec = false ∧ b.size = 1) := by
  have hp := b.pos
  have hc := b.internal
  unfold ends
  cases hd : b.dec <;> simp [hd] at hc ⊢ <;> omega

end Block

/-- The decagon price rule. A discounted 3-block switches to another D. -/
def price (j : Int) (discount : Bool) : Int :=
  if j ≤ 2 then 5 else if j = 4 ∨ (j = 3 ∧ discount) then 1 else 3

theorem price_bounds (j : Int) (d : Bool) :
    1 ≤ price j d ∧ price j d ≤ 5 := by
  unfold price
  split_ifs <;> omega

/-- Each exposed end of one active interval. The coincident case is the
single run around all six remaining edges. -/
theorem active_decagon (j k : Int) (disc disc' : Bool)
    (pj : 1 ≤ j) (pk : 1 ≤ k)
    (room : j+k ≤ 6 ∨ (j = 6 ∧ k = 6)) :
    6 ≤ price j disc + price k disc' ∨
      (j = 3 ∧ k = 3 ∧ (disc = true ∨ disc' = true) ∧
        6 ≤ price j disc + price k disc' + (if disc then 2 else 0) + (if disc' then 2 else 0)) := by
  by_cases small : j ≤ 2
  · left
    have h := price_bounds k disc'
    rw [show price j disc = 5 by simp [price, small]]
    omega
  by_cases small' : k ≤ 2
  · left
    have h := price_bounds j disc
    rw [show price k disc' = 5 by simp [price, small']]
    omega
  have h : (j = 3 ∧ k = 3) ∨ (j = 6 ∧ k = 6) := by omega
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;>
    cases disc <;> cases disc' <;> decide

theorem block_totals (bs : List Block) :
    0 ≤ total bs Block.size ∧
    (total bs Block.size = 0 → bs = []) ∧
    total bs Block.wt ≤ 2*total bs Block.size - 2*(bs.length : Int) := by
  induction bs with
  | nil => simp
  | cons b bs ih =>
    have p := b.pos
    have h := b.size_wt
    simp only [total_cons, List.length_cons, Int.natCast_add, Int.natCast_one]
    constructor
    · omega
    constructor
    · intro hx
      omega
    omega

theorem block_totals12 (bs : List Block) (h : ∀ b ∈ bs, b.short) :
    0 ≤ 8*total bs Block.size + 4*total bs Block.fours - 6*total bs Block.wt ∧
    2*total bs Block.wt ≤ 3*total bs Block.size ∧
    total bs Block.wt ≤ 3*total bs Block.size ∧
    (bs.all Block.dec = false →
      8 ≤ 8*total bs Block.size + 4*total bs Block.fours - 6*total bs Block.wt) := by
  induction bs with
  | nil => simp
  | cons b bs ih =>
    have k := b.block12 (h b (by simp))
    unfold Block.saving at k
    have z := ih (fun x hx => h x (by simp [hx]))
    simp only [total_cons, List.all_cons]
    refine ⟨by omega, by omega, by omega, ?_⟩
    intro ha
    cases hd : b.dec
    · have := k.2.2.2.1 hd
      omega
    · have hz : bs.all Block.dec = false := by simpa [hd] using ha
      have := z.2.2.2 hz
      omega

/-- One marked end. The first Boolean records whether a mark occurs.
A discount can be omitted whenever the estimate permits the larger payment.
For a pure multiple run of decagons both end neighbors are decagons. -/
structure Contact (b : Block) where
  marked : Bool
  disc : Bool
  onD : marked = true → b.dec = true

namespace Contact

def count {b} (x : Contact b) : Int := if x.marked then 1 else 0
def payment {b} (x : Contact b) : Int := if x.marked then price b.size x.disc else 0
def residual {b} (x : Contact b) : Int := b.saving + 6*b.ends - x.payment

theorem bounds {b} (x : Contact b) :
    0 ≤ x.count ∧ x.count ≤ b.ends ∧ x.count ≤ 1 ∧
    0 ≤ x.payment ∧ x.payment ≤ 5*x.count := by
  have d := x.onD
  have p := price_bounds b.size x.disc
  unfold count payment Block.ends
  cases h : x.marked <;> simp [h] at d ⊢
  · split <;> omega
  · rw [d]
    simp
    omega

theorem residual_bounds {b} (x : Contact b) (h : b.short) :
    3 ≤ x.residual ∧ (b.dec = false → 8 ≤ x.residual) ∧
    (x.disc = true → 6-x.count ≤ x.residual) := by
  have d := x.onD
  have k := b.block12 h
  have hp := b.pos
  have hc := b.internal
  unfold residual payment count Block.ends
  cases hd : b.dec
  · have hx : x.marked = false := by
      cases hm : x.marked
      · rfl
      · simp [hm,hd] at d
    have hh := k.2.2.2.1 hd
    simp [hx]
    omega
  · have hh := h hd
    have hk := k.1
    have he := k.2.2.2.2.1
    cases hm : x.marked
    · simp
      omega
    · cases x.disc <;> simp [price] <;> split_ifs <;> omega

end Contact

structure Gap where
  g : Int
  w : Int
  y : Int
  marks : Int
  pay : Int

def Gap.slack (a : Gap) := 8*a.g - 10 + 4*a.y - 6*a.w - a.pay

/-- Each short face run contributes 2(j−1) half-units at most, each
long block j−1. At the two O ends, a D side spends a half-credit.
The two marked ends of one D run cannot occur at these sizes. -/
inductive Gap12 : Gap → Prop where
  | single (b : Block) (x : Contact b) (h : b.short) (wide : 2 ≤ b.size) :
      Gap12 ⟨b.size, b.wt-2*b.ends, b.fours, x.count, x.payment⟩
  | multi (b c : Block) (bs : List Block) (x : Contact b) (y : Contact c)
      (hb : b.short) (hc : c.short) (hs : ∀ a ∈ bs, a.short)
      (disc : (b.dec && c.dec && bs.all Block.dec) = true →
        x.disc = true ∧ y.disc = true) :
      Gap12 ⟨b.size + total bs Block.size + c.size,
        b.wt-b.ends + total bs Block.wt + (c.wt-c.ends),
        b.fours + total bs Block.fours + c.fours,
        x.count+y.count, x.payment+y.payment⟩

def Gap.shortLong (a : Gap) : Prop :=
  a.g = 2 ∧ a.w = 1 ∧ a.y = 0 ∧ a.marks = 0 ∧ a.pay = 0
structure GapEst12 (a : Gap) : Prop where
  width : 2 ≤ a.g
  count : 0 ≤ a.marks ∧ a.marks ≤ 2
  mid : 2*a.w ≤ 3*a.g - 4
  late : a.w ≤ 3*a.g - 5
  loss : -a.marks ≤ a.slack
  three : -1 ≤ a.slack
  good : a.g ≠ 3 → 0 ≤ a.slack
  five : a.g = 5 → a.marks ≤ 1 → 1 ≤ a.slack

theorem gap_single12 (b : Block) (x : Contact b) (h : b.short) (wide : 2 ≤ b.size) :
    GapEst12 ⟨b.size, b.wt-2*b.ends, b.fours, x.count, x.payment⟩ := by
  have hc := b.internal
  have hm := x.onD
  cases hd : b.dec
  · have hx : x.marked = false := by
      cases hx : x.marked
      · rfl
      · simp [hd,hx] at hm
    simp [hd] at hc
    constructor <;>
      simp [Gap.slack,Block.fours,Block.ends,
            Contact.payment,Contact.count,hx,hd] <;> omega
  · have hh := h hd
    simp [hd] at hc
    have hj : b.size = 2 ∨ b.size = 3 ∨ b.size = 4 := by omega
    rcases hj with hj|hj|hj <;>
      cases hm' : x.marked <;>
      constructor <;>
      simp [Gap.slack,Block.fours,Block.ends,
            Contact.payment,Contact.count,price,hm',hd,hj] <;>
      (try split) <;> omega


theorem Block.mid12 (b : Block) (h : b.short) :
    2*(b.wt-b.ends) ≤ 3*b.size-2 ∧ b.wt-b.ends ≤ 3*b.size-3 := by
  have h1 := b.block12 h
  have h2 := b.internal
  have h3 := b.pos
  unfold ends
  cases hd : b.dec <;> simp [hd] at h2 ⊢ <;> omega

theorem gap_multi12 (b c : Block) (bs : List Block) (x : Contact b) (y : Contact c)
    (hb : b.short) (hc : c.short) (hs : ∀ a ∈ bs, a.short)
    (disc : (b.dec && c.dec && bs.all Block.dec) = true →
      x.disc = true ∧ y.disc = true) :
    GapEst12 ⟨b.size + total bs Block.size + c.size,
      b.wt-b.ends + total bs Block.wt + (c.wt-c.ends),
      b.fours + total bs Block.fours + c.fours,
      x.count+y.count, x.payment+y.payment⟩ := by
  let a : Gap := ⟨b.size + total bs Block.size + c.size,
      b.wt-b.ends + total bs Block.wt + (c.wt-c.ends),
      b.fours + total bs Block.fours + c.fours,
      x.count+y.count,x.payment+y.payment⟩
  let z := 8*total bs Block.size + 4*total bs Block.fours - 6*total bs Block.wt
  have sum : a.slack = x.residual + y.residual + z - 10 := by
    dsimp [a,Gap.slack,z,Contact.residual,Block.saving]
    omega
  have len : a.g = b.size + total bs Block.size + c.size := rfl
  have m : a.marks = x.count + y.count := rfl
  have pos1 := b.pos
  have pos2 := c.pos
  have ⟨pt,zt,_⟩ := block_totals bs
  have ⟨zn,zm,zl,zd⟩ := block_totals12 bs hs
  change 0 ≤ z at zn
  change _ → 8 ≤ z at zd
  have ⟨mx,_,ux,_,_⟩ := x.bounds
  have ⟨my,_,uy,_,_⟩ := y.bounds
  have ⟨mx',lx⟩ := b.mid12 hb
  have ⟨my',ly⟩ := c.mid12 hc
  have ⟨rx,dx,px⟩ := x.residual_bounds hb
  have ⟨ry,dy,py⟩ := y.residual_bounds hc
  have money : 1 ≤ a.slack ∨ 2-a.marks ≤ a.slack := by
    by_cases pureD : (b.dec && c.dec && bs.all Block.dec) = true
    · obtain ⟨dc,dc'⟩ := disc pureD
      have t1 := px dc
      have t2 := py dc'
      omega
    · have h : b.dec = false ∨ c.dec = false ∨ bs.all Block.dec = false := by
        by_contra! bad
        exact pureD (by simp [bad.1,bad.2.1,bad.2.2])
      rcases h with h|h|h
      · have := dx h
        omega
      · have := dy h
        omega
      · have := zd h
        omega
  change GapEst12 a
  refine ⟨by omega,by omega,?_,?_,by omega,by omega,by omega,by omega⟩
  · dsimp [a]
    omega
  · dsimp [a]
    omega

theorem gap12_estimate {a : Gap} (h : Gap12 a) : GapEst12 a := by
  cases h with
  | single b x hb wide => exact gap_single12 b x hb wide
  | multi b c bs x y hb hc hs disc => exact gap_multi12 b c bs x y hb hc hs disc



end Surface
end

-- SurfaceFace12.lean
section


namespace Surface

set_option maxHeartbeats 1400000

theorem sum12 (as : List Gap) (h : ∀ a ∈ as, Gap12 a) :
    2*(as.length : Int) ≤ total as Gap.g ∧
    2*total as Gap.w ≤ 3*total as Gap.g - 4*(as.length : Int) ∧
    total as Gap.w ≤ 3*total as Gap.g - 5*(as.length : Int) ∧
    -total as Gap.marks ≤ total as Gap.slack ∧
    -(as.length : Int) ≤ total as Gap.slack ∧
    total as Gap.slack =
      8*total as Gap.g - 10*(as.length : Int) + 4*total as Gap.y -
      6*total as Gap.w - total as Gap.pay := by
  induction as with
  | nil => simp
  | cons a as ih =>
    have ih' := ih (fun v hv => h v (by simp [hv]))
    have ⟨d,_,b,c,e,f,_,_⟩ := gap12_estimate (h a (by simp))
    have r : a.slack = 8*a.g - 10 + 4*a.y - 6*a.w - a.pay := rfl
    simp only [total_cons, List.length_cons, Int.natCast_add, Int.natCast_one]
    omega

/-- When z = 0 and x = 2 the only troublesome pair is 3+5. The
5-gap saves at least one if a marked 3-gap has already used a mark. -/
theorem pair12 (a b : Gap) (ha : GapEst12 a) (hb : GapEst12 b)
    (width : a.g+b.g=8) (mark : a.marks+b.marks ≤ 2) :
    0 ≤ a.slack+b.slack := by
  have a1 := ha.loss
  have b1 := hb.loss
  have a2 := ha.three
  have b2 := hb.three
  by_cases as3 : a.g = 3
  · have b3 := hb.good (by omega)
    have b5 := hb.five (by omega)
    omega
  have a3 := ha.good as3
  by_cases bs3 : b.g = 3
  · have a5 := ha.five (by omega)
    omega
  have b3 := hb.good bs3
  omega

theorem lengths12 {as : List Gap} (h : ∀ a ∈ as, Gap12 a)
    (tight : total as Gap.g = 2*(as.length : Int)) : 0 ≤ total as Gap.slack := by
  induction as with
  | nil => simp
  | cons a as ih =>
    have hi := fun b hb => h b (List.mem_cons_of_mem a hb)
    have wa := gap12_estimate (h a (by simp))
    have pa := wa.width
    have bound := (sum12 as hi).1
    simp only [total_cons,List.length_cons,Int.natCast_add,Int.natCast_one] at tight ⊢
    have suf := ih hi (by omega)
    have p := wa.good (by omega)
    omega

theorem twelve_solvency (as : List Gap) (z x : Int)
    (h : ∀ a ∈ as, Gap12 a)
    (nonempty : as ≠ []) (nz : 0 ≤ z) (nx : 0 ≤ x)
    (oneMark : total as Gap.marks ≤ as.length)
    (parts : (as.length : Int) = z+x) (size : total as Gap.g + z+2*x = 12) :
    0 ≤ 6*z + total as Gap.slack := by
  have ⟨width,_,_,loss,floor,_⟩ := sum12 as h
  have hp : 0 < as.length := List.length_pos_iff.mpr nonempty
  by_cases positive : 1 ≤ z
  · omega
  have hz : z = 0 := by omega
  have hx : x = 1 ∨ x = 2 ∨ x = 3 := by omega
  rcases hx with hx|hx|hx
  · obtain ⟨a,rfl⟩ := List.length_eq_one_iff.mp (by omega : as.length = 1)
    have he := gap12_estimate (h a (by simp))
    simp only [total_cons,total_nil] at size ⊢
    have := he.good (by omega)
    omega
  · obtain ⟨a,b,rfl⟩ := two_list (by omega : as.length = 2)
    have ha := gap12_estimate (h a (by simp))
    have hb := gap12_estimate (h b (by simp))
    have hw : a.g+b.g = 8 := by simp at size; omega
    have hm : a.marks+b.marks ≤ 2 := by simpa using oneMark
    have good := pair12 a b ha hb hw hm
    simp only [total_cons,total_nil]
    omega
  · have := lengths12 h (by omega)
    omega

structure Account where
  u : Int
  w : Int
  x : Int
  y : Int
  pay : Int
  need : Int

/-- u is measured in twelfths and w in halves. pay is what the face owes
to other faces. need is what is due to this face from the other accounts. -/
structure Balanced (a : Account) : Prop where
  slope : 0 ≤ a.u
  four : 6*a.w + a.pay ≤ 4*a.u + 10*a.x + 4*a.y + a.need
  nineHalves : 12*a.w ≤ 9*a.u + 18*a.x
  nine : 6*a.w ≤ 9*a.u

theorem twelve_O (as : List Gap) (z x w : Int)
    (h : ∀ a ∈ as, Gap12 a)
    (nonempty : as ≠ []) (nz : 0 ≤ z) (nx : 0 ≤ x)
    (oneMark : total as Gap.marks ≤ as.length)
    (parts : (as.length : Int) = z+x) (size : total as Gap.g + z+2*x = 12)
    (mass : w ≤ 2*x + total as Gap.w) :
    Balanced ⟨24-3*(z+2*x),w,x,total as Gap.y,total as Gap.pay,0⟩ := by
  have ⟨width,mid,late,_,_,sum⟩ := sum12 as h
  have := twelve_solvency as z x h nonempty nz nx oneMark parts size
  constructor <;> dsimp <;> omega

theorem twelve_noO (bs : List Block) (w : Int)
    (h : ∀ b ∈ bs, b.short) (size : total bs Block.size = 12)
    (internal : w ≤ total bs Block.wt ∨ w ≤ 12) :
    Balanced ⟨24,w,0,total bs Block.fours,0,0⟩ := by
  have ⟨a,b,c,_⟩ := block_totals12 bs h
  have hy : ∀ xs : List Block, 0 ≤ total xs Block.fours := by
    intro xs
    induction xs with
    | nil => simp
    | cons s bs ih =>
      have hh : 0 ≤ s.fours := by unfold Block.fours; split <;> omega
      rw [total_cons]
      omega
  specialize hy bs
  constructor <;> dsimp <;> omega



end Surface
end

-- SurfaceFace14.lean
section


namespace Surface

set_option maxHeartbeats 1300000

/-- Octagon-to-octagon gap on a 14-face. A single D block may receive
two marks in this relaxation. A single L block may receive none. -/
inductive Gap14 : Gap → Prop where
  | single (b : Block) (x y : Contact b) (wide : 2 ≤ b.size) :
      Gap14 ⟨b.size,b.wt-2*b.ends,0,x.count+y.count,x.payment+y.payment⟩
  | multi (b c : Block) (bs : List Block) (x : Contact b) (y : Contact c) :
      Gap14 ⟨b.size+total bs Block.size+c.size,
          b.wt-b.ends+total bs Block.wt+(c.wt-c.ends),0,
          x.count+y.count,x.payment+y.payment⟩

def Gap.fullD (a : Gap) : Prop := a.g = 4 ∧ a.w = 4 ∧ a.pay = 0 ∧ a.marks = 0

structure GapEst14 (a : Gap) : Prop where
  width : 2 ≤ a.g
  marks : 0 ≤ a.marks
  positive : 0 ≤ a.pay
  bound : a.pay ≤ 5*a.marks
  cap : a.w ≤ 2*a.g-3
  big : 3 ≤ a.g → a.w ≤ 2*a.g-4
  two : a.g = 2 → a.w = 1 → a.shortLong
  five : a.g = 5 → a.w = 6 → a.pay ≤ 3*a.marks

theorem gap14_estimate {a : Gap} (h : Gap14 a) : GapEst14 a := by
  cases h with
  | single b x y wide =>
    have hx := x.bounds
    have hy := y.bounds
    have hw := b.internal
    have hg : b.size = 5 → x.payment+y.payment ≤ 3*(x.count+y.count) := by
      intro hj
      cases hu : x.marked <;> cases hv : y.marked <;>
        simp [Contact.payment,Contact.count,price,hj,hu,hv]
    cases hd : b.dec
    · have h1 : x.marked = false := by
        cases hm : x.marked
        · rfl
        · have := x.onD hm
          simp [hd] at this
      have h2 : y.marked = false := by
        cases hm : y.marked
        · rfl
        · have := y.onD hm
          simp [hd] at this
      simp [hd] at hw
      constructor <;> simp [Gap.shortLong,Block.ends,Contact.count,Contact.payment,hd,h1,h2] <;> omega
    · simp [hd] at hw
      constructor <;> simp [Gap.shortLong,Block.ends,hd] <;> omega
  | multi b c bs x y =>
    have hp := b.pos
    have hq := c.pos
    have hx := x.bounds
    have hy := y.bounds
    have ⟨bu,be⟩ := b.edge14
    have ⟨cu,ce⟩ := c.edge14
    have ⟨p,_,m⟩ := block_totals bs
    have s : b.wt-b.ends+total bs Block.wt+(c.wt-c.ends) =
      2*(b.size+total bs Block.size+c.size)-4 →
        b.size+total bs Block.size+c.size = 2 := by
      intro h
      have hn : bs.length = 0 := by omega
      have he := be (by omega)
      have hf := ce (by omega)
      have hz : total bs Block.size = 0 := by simp [List.length_eq_zero_iff.mp hn]
      omega
    constructor <;> dsimp [Gap.shortLong] <;> omega

theorem sum14 (as : List Gap) (h : ∀ a ∈ as, Gap14 a) :
    2*(as.length : Int) ≤ total as Gap.g ∧
    total as Gap.w ≤ 2*total as Gap.g-3*(as.length : Int) ∧
    0 ≤ total as Gap.marks ∧ total as Gap.pay ≤ 5*total as Gap.marks := by
  induction as with
  | nil => simp
  | cons a as ih =>
    have z := ih (fun v hv => h v (by simp [hv]))
    have he := gap14_estimate (h a (by simp))
    have hp := he.cap
    have hw := he.width
    have hm := he.marks
    have hb := he.bound
    simp only [total_cons,List.length_cons,Int.natCast_add,Int.natCast_one]
    omega

theorem aligned14 (a b : Gap) (ha : GapEst14 a) (hb : GapEst14 b)
    (order : a.g ≤ b.g) (o w : Int)
    (occ : 7 ≤ o ∧ o ≤ 8) (size : a.g+b.g+o=14)
    (mass : w ≤ 2*(o-2)+a.w+b.w)
    (marks : a.marks+b.marks ≤ 2)
    (clear : o = 8 → a.marks+b.marks = 0) :
    6*w+a.pay+b.pay ≤ 4*(48-3*o) ∨
      (o = 8 ∧ w = 17 ∧ a.shortLong ∧ b.fullD) := by
  have hw := ha.width
  have hm := ha.marks
  have hn := hb.marks
  have h1 := ha.cap
  have h2 := hb.cap
  have h3 := ha.bound
  have h4 := hb.bound
  have h5 := hb.big (by omega)
  by_cases sm : a.g = 2
  · by_cases full : a.w = 1
    · have hL := ha.two sm full
      have hpay : a.pay = 0 := hL.2.2.2.2
      have hmark : a.marks = 0 := hL.2.2.2.1
      by_cases occ7 : o = 7
      · have hb5 := hb.five (by omega)
        left
        omega
      · by_cases all : w = 17
        · have hclear := clear (by omega)
          have hz := hb.positive
          exact Or.inr ⟨by omega,all,hL,by unfold Gap.fullD; omega⟩
        left
        omega
    left
    omega
  have h6 := ha.big (by omega)
  left
  omega

def pairA (a b : Gap) : Prop :=
  (a.shortLong ∧ b.fullD) ∨ (b.shortLong ∧ a.fullD)

theorem pair14 (a b : Gap) (ha : GapEst14 a) (hb : GapEst14 b)
    (o w : Int) (occ : 7 ≤ o ∧ o ≤ 8) (size : a.g+b.g+o=14)
    (mass : w ≤ 2*(o-2)+a.w+b.w)
    (marks : a.marks+b.marks ≤ 2)
    (clear : o = 8 → a.marks+b.marks = 0) :
    6*w+a.pay+b.pay ≤ 4*(48-3*o) ∨ (o = 8 ∧ w = 17 ∧ pairA a b) := by
  rcases le_total a.g b.g with order|order
  · rcases aligned14 a b ha hb order o w occ size mass marks clear with h|⟨ho,hw,hs⟩
    · exact Or.inl h
    exact Or.inr ⟨ho,hw,Or.inl hs⟩
  · rcases aligned14 b a hb ha order o w occ (by omega) (by omega)
      (by omega) (by intro he; have := clear he; omega) with h|⟨ho,hw,hs⟩
    · left
      omega
    exact Or.inr ⟨ho,hw,Or.inr hs⟩

def Aword (as : List Gap) (o w : Int) : Prop :=
  o = 8 ∧ w = 17 ∧ ∃ a b, as = [a,b] ∧ pairA a b

theorem fourteen_O (as : List Gap) (o w : Int)
    (h : ∀ a ∈ as, Gap14 a)
    (many : 2 ≤ as.length)
    (oneMark : total as Gap.marks ≤ as.length)
    (clear : as.length = 2 → o = 8 → total as Gap.marks = 0)
    (runs : o ≤ 4*(as.length : Int)) (size : total as Gap.g + o = 14)
    (mass : w ≤ 2*(o-(as.length : Int))+total as Gap.w)
    :
    Balanced ⟨48-3*o,w,0,0,total as Gap.pay,0⟩ ∨
      (Aword as o w ∧ Balanced ⟨48-3*o,w,0,0,total as Gap.pay,6⟩) := by
  have ⟨width,wcap,marks,pay⟩ := sum14 as h
  by_cases count : as.length = 2
  · have nc := clear count
    by_cases high : 7 ≤ o
    · obtain ⟨a,b,rfl⟩ := two_list count
      have ha := gap14_estimate (h a (by simp))
      have hb := gap14_estimate (h b (by simp))
      simp only [total_cons,total_nil,List.length_cons,List.length_nil] at *
      rcases pair14 a b ha hb o w (by omega) (by omega) (by omega) (by omega)
          (by intro ho; have := nc ho; omega) with good|⟨ho,hw,hp⟩
      · left
        constructor <;> dsimp <;> omega
      · have := nc ho
        right
        exact ⟨⟨ho,hw,a,b,rfl,hp⟩,by constructor <;> dsimp <;> omega⟩
    left
    constructor <;> dsimp <;> omega
  left
  constructor <;> dsimp <;> omega


end Surface
end

-- SurfaceLong.lean
section


namespace Surface

set_option maxHeartbeats 1200000

def longAccount (d h o w pay relay need : Int) : Account :=
  ⟨12*(d-10)-8*h-3*o, w, 0, 0, pay+2*relay, need⟩

theorem long_easy (d h o w pay relay : Int) (positive : 0 ≤ 12*(d-10)-8*h-3*o)
    (np : 0 ≤ pay) (nr : 0 ≤ relay)
    (budget : 6*w+pay+2*relay ≤ 4*(12*(d-10)-8*h-3*o)) :
    Balanced (longAccount d h o w pay relay 0) := by
  constructor <;> dsimp [longAccount] <;> omega

theorem plain_long (d w : Int) (size : 14 ≤ d) (corners : w ≤ 2*d) :
    Balanced (longAccount d 0 0 w 0 0 0) := by
  apply long_easy <;> omega

theorem one_oct (d o w credit pay : Int) (size : 14 ≤ d)
    (overlap : o ≤ d-10) (corner : w+credit ≤ 2*d-4)
    (np : 0 ≤ pay) (marks : pay ≤ 5*credit) :
    Balanced (longAccount d 0 o w pay 0 0) := by
  apply long_easy <;> omega

theorem many_oct (d k o w credit pay : Int) (size : 16 ≤ d)
    (many : 2 ≤ k) (separation : o ≤ d-2*k) (corner : w+credit ≤ 2*d-4*k)
    (np : 0 ≤ pay) (marks : pay ≤ 5*credit)
    :
    Balanced (longAccount d 0 o w pay 0 0) := by
  apply long_easy <;> omega

theorem only_hex (d h w : Int) (size : 14 ≤ d)
    (overlap : h ≤ d-12) (corner : w ≤ 2*d-8) :
    Balanced (longAccount d h 0 w 0 0 0) := by
  apply long_easy <;> omega

theorem mixed_many (d k l h o w pay relay : Int) (size : 14 ≤ d)
    (hex : 1 ≤ l) (_oct : 1 ≤ k) (many : 3 ≤ k+l)
    (separation : h+o+2*k+6*l ≤ d) (positive : k ≤ o)
    (corner : w ≤ 2*d-14)
    (np : 0 ≤ pay) (marks : pay ≤ 5*k)
    (nr : 0 ≤ relay) (requests : relay ≤ k+l) :
    Balanced (longAccount d h o w pay relay 0) := by
  apply long_easy <;> omega

def Mword (d h o w : Int) : Prop := d = 14 ∧ h = 2 ∧ o = 4 ∧ w = 14

theorem mixed_pair (d h o w pay relay : Int) (size : 14 ≤ d)
    (even : d = 14 ∨ d = 16 ∨ 18 ≤ d)
    (overlap : h ≤ d-12) (separation : h+o+8 ≤ d)
    (corner : w ≤ 2*d-14)
    (np : 0 ≤ pay) (marks : pay ≤ 5)
    (nr : 0 ≤ relay) (requests : relay ≤ 2)
    (clear : o = 4 → pay = 0)
    (twoM : relay = 2 → pay = 0)
    (incompatible : Mword d h o w → relay = 0)
    (half : d = 14 → h = 2 → o = 4 → w = 13 → relay ≤ 1) :
    Balanced (longAccount d h o w pay relay 0) ∨
      (Mword d h o w ∧ Balanced (longAccount d h o w pay relay 4)) := by
  by_cases m : Mword d h o w
  · have r := incompatible m
    refine Or.inr ⟨m,?_⟩
    unfold Mword at m
    constructor <;> dsimp [longAccount] <;> omega
  left
  unfold Mword at m
  apply long_easy <;> omega

/-- In a gap starting or ending at a hexagon the two sides next to
that hexagon face long faces. -/
def clearSide (a : Bool) (b : Block) : Prop := a = true → b.dec = false ∧ 2 ≤ b.size
def isH (a : Bool) : Int := if a then 1 else 0
def changeKind (a b : Bool) : Int := if a = b then 0 else 1

inductive Corridor (a b : Bool) : Int → Int → Int → Prop where
  | one (x : Block) (head : clearSide a x) (tail : clearSide b x)
      (gap : 2+2*isH a+2*isH b ≤ x.size) :
      Corridor a b x.size x.wt (2*x.ends)
  | split (x y : Block) (mid : List Block) (head : clearSide a x) (tail : clearSide b y)
      (gap : 2+2*isH a+2*isH b ≤ x.size+total mid Block.size+y.size) :
      Corridor a b (x.size+total mid Block.size+y.size)
        (x.wt+total mid Block.wt+y.wt) (x.ends+y.ends)

theorem clear_block (x : Block) (a : Bool) (h : clearSide a x) :
    x.wt ≤ 2*x.size-2 ∧ (a = true → x.wt ≤ 2*x.size-3 ∧ x.ends = 0) ∧
    (x.wt-x.ends = 2*x.size-2 → x.size = 1) := by
  have e := x.edge14
  refine ⟨x.size_wt,?_,fun eq => (e.2 eq).2⟩
  intro ha
  have ⟨hx,hp⟩ := h ha
  have hc := x.internal
  simp [hx,Block.ends] at hc ⊢
  omega

theorem corridor_estimate {a b : Bool} {g q e : Int} (h : Corridor a b g q e) :
    2+2*isH a+2*isH b ≤ g ∧ 0 ≤ e ∧ q ≤ 2*g-2 ∧
    (a = true → b = true → q-e ≤ 2*g-6) ∧
    (a ≠ b → q-e ≤ 2*g-5) ∧
    (a ≠ b → g = 4 → q-e = 3 → q = 3 ∧ e = 0) := by
  cases h with
  | one x h1 h2 wide =>
    have h := x.size_wt
    have hc := x.internal
    have he := x.ends_low
    cases a <;> cases b <;>
      simp [isH,clearSide] at h1 h2 wide ⊢
    · omega
    · simp [h2.1,Block.ends] at hc ⊢
      omega
    · simp [h1.1,Block.ends] at hc ⊢
      omega
    · simp [h1.1,Block.ends] at hc ⊢
      omega
  | split x y mid h1 h2 wide =>
    obtain ⟨mx,px,ex⟩ := clear_block x _ h1
    obtain ⟨my,py,ey⟩ := clear_block y _ h2
    obtain ⟨pos,zero,cap⟩ := block_totals mid
    have nx := x.ends_low
    have ny := y.ends_low
    have xx := x.pos
    have yy := y.pos
    have sx := x.internal
    have sy := y.internal
    have nil : mid.length = 0 → total mid Block.size = 0 := by
      intro ht
      simp [List.length_eq_zero_iff.mp ht]
    refine ⟨wide,by omega,by omega,?_,?_,?_⟩
    · intro ha hb
      have hx := h1 ha
      have hy := h2 hb
      simp [hx.1] at sx
      simp [hy.1] at sy
      omega
    · intro ne
      cases a <;> cases b <;> simp_all only [Bool.false_eq_true,true_implies] <;> omega
    · intro ne size eq
      cases a <;> cases b <;> simp at ne
      · have hy := h2 rfl
        simp [hy.1] at sy
        have yy' := py rfl
        omega
      · have hx := h1 rfl
        simp [hx.1] at sx
        have xx' := px rfl
        omega

/-- A piece starts with a positive hexagon or octagon run, followed by
a gap of D and long blocks ending at the next H/O run. -/
structure Piece where
  left : Bool
  right : Bool
  j : Int
  g : Int
  fullCorners : Int
  q : Int
  credit : Int
  pos : 1 ≤ j
  run : 0 ≤ fullCorners ∧ fullCorners ≤ j-1
  corridor : Corridor left right g q credit

namespace Piece

def countH (p : Piece) := isH p.left
def countO (p : Piece) := 1-p.countH
def hex (p : Piece) := if p.left then p.j else 0
def oct (p : Piece) := if p.left then 0 else p.j
def width (p : Piece) := p.j+p.g
def weight (p : Piece) := 2*p.fullCorners+p.q-p.credit
def tr (p : Piece) := changeKind p.left p.right

theorem local_estimate (p : Piece) :
    0 ≤ p.countH ∧ p.countH ≤ 1 ∧ p.countH+p.countO = 1 ∧
    p.countH ≤ p.hex ∧ p.countO ≤ p.oct ∧ 0 ≤ p.credit ∧
    p.hex+p.oct+2+2*p.countH+2*isH p.right ≤ p.width ∧
    p.weight+p.credit ≤ 2*p.width-4 ∧
    p.weight ≤ 2*p.width-4-3*p.tr ∧
    (p.left = true → p.right = true → p.weight ≤ 2*p.width-8) := by
  have h := p.pos
  have hc := p.run
  have ⟨w,e,q,hh,ho,_⟩ := corridor_estimate p.corridor
  unfold width hex oct countO countH weight tr changeKind
  cases ha : p.left <;> cases hb : p.right <;>
    simp [ha,hb,isH] at w hh ho ⊢ <;> omega

/-- Source data for a cyclic arrangement. The closing condition uses
the same endpoint kind at start and finish. -/
inductive Chain : Bool → List Piece → Bool → Prop where
 | nil (a) : Chain a [] a
 | step (p : Piece) {ps b} (tail : Chain p.right ps b) : Chain p.left (p::ps) b

theorem chain_count {a b} {ps : List Piece} (h : Chain a ps b) :
    total ps countH + total ps countO = ps.length ∧
    0 ≤ total ps countH ∧ 0 ≤ total ps countO ∧
    total ps countH ≤ total ps hex ∧ total ps countO ≤ total ps oct ∧
    0 ≤ total ps credit ∧
    total ps hex+total ps oct+2*(ps.length : Int)+4*total ps countH+
        2*isH b-2*isH a ≤ total ps width ∧
    total ps weight+total ps credit ≤ 2*total ps width-4*(ps.length : Int) ∧
    total ps weight ≤ 2*total ps width-4*(ps.length : Int)-3*total ps tr := by
  induction h with
  | nil a => simp
  | step p tail ih =>
    rcases local_estimate p with ⟨h1,h2,h3,h4,h5,h6,h7,h8,h9,h10⟩
    have e : p.countH = isH p.left := rfl
    simp only [total_cons,List.length_cons,Int.natCast_add,Int.natCast_one]
    omega

theorem transitions {a b} {ps : List Piece} (h : Chain a ps b) :
    0 ≤ total ps tr ∧ (a ≠ b → 1 ≤ total ps tr) ∧
    (a = b → total ps tr < 2 →
      ((a = true ∧ total ps countO = 0) ∨ (a = false ∧ total ps countH = 0))) := by
  induction h with
  | nil a => cases a <;> simp
  | @step p ps b tail ih =>
    rcases ih with ⟨hn,ht,hi⟩
    simp only [total_cons]
    cases ha : p.left <;> cases hb : p.right <;> cases b <;>
      simp [ha,hb,tr,changeKind,countH,countO,isH] at * <;> omega

theorem runs_totals (ps : List Piece) (d : Int) (h : ∀ p ∈ ps,
      (p.left = true → p.j ≤ d-12) ∧ (p.left = false → p.j ≤ d-10)) :
    total ps hex ≤ (d-12)*total ps countH ∧
    total ps oct ≤ (d-10)*total ps countO := by
  induction ps with
  | nil => simp
  | cons p ps ih =>
    have h0 := h p (by simp)
    have h1 := ih (fun q hq => h q (by simp [hq]))
    simp only [total_cons,mul_add]
    cases h2 : p.left <;> simp [hex,oct,countH,countO,isH,h2] at h0 ⊢ <;> omega


theorem only_h_weight (ps : List Piece) (start : Bool) (h : Chain start ps start)
    (nz : ps ≠ []) (octs : total ps countO = 0) :
    total ps weight ≤ 2*total ps width-8 := by
  have ⟨_,_,_,_,_,nc,_,base,_⟩ := chain_count h
  by_cases many : ps.length ≥ 2
  · omega
  have pos : 0 < ps.length := List.length_pos_iff.mpr nz
  obtain ⟨p,rfl⟩ := List.length_eq_one_iff.mp (by omega : ps.length = 1)
  have terminal (a b : Bool) (q : Chain a [] b) : a = b := by cases q; rfl
  have e : p.left = p.right := by
    cases h with
    | step _ tail => exact (terminal _ _ tail).symm
  have x : p.left = true := by
    cases hr : p.left
    · simp [countO,countH,isH,hr] at octs
    rfl
  have ⟨_,_,_,_,_,_,_,_,_,hh⟩ := p.local_estimate
  simpa using hh x (e ▸ x)

theorem mixed_weight (ps : List Piece) (start : Bool) (h : Chain start ps start)
    (octs : 1 ≤ total ps countO) (hexs : 1 ≤ total ps countH) :
    total ps weight ≤ 2*total ps width-14 := by
  have ⟨n,_,_,_,_,_,_,_,e⟩ := chain_count h
  have ⟨_,_,tr⟩ := transitions h
  have ht : 2 ≤ total ps Piece.tr := by
    by_contra ht
    have hx := tr rfl (by omega)
    rcases hx with ⟨_,zero⟩|⟨_,zero⟩ <;> omega
  omega

/-- With both 4-side gaps paying as full long blocks, the two run
weights are even and the two gap weights add to six half-units. -/
theorem two_full_even (ps : List Piece) (size : ps.length = 2)
    (full : ∀ p ∈ ps, p.q-p.credit = 3) :
    total ps weight ≠ 13 := by
  obtain ⟨x,y,rfl⟩ := two_list size
  have e := full x (by simp)
  have f := full y (by simp)
  simp only [total_cons,total_nil,weight]
  omega

end Piece

open Piece

/-- Boundary data left after deriving the short-incidence restrictions.
The two special sizes with at least two O runs but no H are handled by
the gap proofs. At an H/O boundary marks and incoming requests respect
the incidence restrictions listed here. -/
structure LongFrame (ps : List Piece) (d pay relay : Int) : Prop where
  cyclic : ∃ start, Chain start ps start
  nonempty : ps ≠ []
  range : d = 14 ∨ d = 16 ∨ 18 ≤ d
  width : total ps Piece.width = d
  runs : ∀ p ∈ ps, (p.left = true → p.j ≤ d-12) ∧ (p.left = false → p.j ≤ d-10)
  separate14 : d = 14 → total ps countH = 0 → total ps countO ≤ 1
  np : 0 ≤ pay
  nr : 0 ≤ relay
  credit : pay ≤ 5*total ps Piece.credit
  oneMark : pay ≤ 5*total ps countO
  oneGap : relay ≤ ps.length
  noO : total ps countO = 0 → relay = 0
  noHex : total ps countH = 0 → relay = 0
  singleO : total ps countO = 1 → total ps oct = 4 → pay = 0
  noMM : Mword d (total ps hex) (total ps oct) (total ps weight) → relay = 0
  fullM : ps.length = 2 → relay = 2 → ∀ p ∈ ps, p.q = 3 ∧ p.credit = 0

theorem long_frame (ps : List Piece) (d pay relay : Int) (h : LongFrame ps d pay relay) :
    Balanced (longAccount d (total ps hex) (total ps oct) (total ps weight) pay relay 0) ∨
    (Mword d (total ps hex) (total ps oct) (total ps weight) ∧
      Balanced (longAccount d (total ps hex) (total ps oct) (total ps weight) pay relay 4)) := by
  obtain ⟨start,chain⟩ := h.cyclic
  have n0 := h.nonempty
  have len : 0 < ps.length := List.length_pos_iff.mpr n0
  obtain ⟨n,nh,no,hl,ol,nc,size,mass,_⟩ := chain_count chain
  obtain ⟨hr,orr⟩ := runs_totals ps d h.runs
  have wide := h.width
  have range := h.range
  have np := h.np
  have nr := h.nr
  have req := h.oneGap
  have priced := h.credit
  have earned := h.oneMark
  have minsize : 14 ≤ d := by omega
  by_cases noHex : total ps countH = 0
  · rw [noHex,mul_zero] at hr
    have h0 : total ps hex = 0 := by omega
    rw [h0,h.noHex noHex]
    left
    by_cases uniqueO : total ps countO = 1
    · rw [uniqueO,mul_one] at orr
      exact one_oct d _ _ (total ps Piece.credit) _ minsize orr (by omega) np priced
    have long : 16 ≤ d := by
      by_contra small
      have := h.separate14 (by omega) noHex
      omega
    exact many_oct d (total ps countO) _ _ (total ps Piece.credit) _
      long (by omega) (by omega) (by omega) np priced
  have hexBound : total ps hex ≤ d-12 := by
    by_cases one : total ps countH = 1
    · rw [one,mul_one] at hr
      exact hr
    omega
  by_cases noOct : total ps countO = 0
  · rw [noOct,mul_zero] at orr
    have o0 : total ps oct = 0 := by omega
    have p0 : pay = 0 := by omega
    have c := only_h_weight ps start chain n0 noOct
    rw [o0,p0,h.noO noOct]
    exact Or.inl (only_hex _ _ _ minsize hexBound (by omega))
  have bound := mixed_weight ps start chain (by omega) (by omega)
  by_cases many : 3 ≤ ps.length
  · exact Or.inl (mixed_many d (total ps countO) (total ps countH) _ _ _ _ _
      minsize (by omega) (by omega) (by omega) (by omega) ol (by omega)
        np earned nr (by omega))
  have n2 : ps.length = 2 := by omega
  have k1 : total ps countO = 1 := by omega
  have clear2 : relay = 2 → pay = 0 := by
    intro rr
    have full := h.fullM n2 rr
    obtain ⟨p,q,rfl⟩ := two_list n2
    have e := (full p (by simp)).2
    have f := (full q (by simp)).2
    simp [e,f] at priced
    omega
  apply mixed_pair _ _ _ _ _ _ minsize range hexBound (by omega) (by omega)
    np (by omega) nr (by omega) (h.singleO k1) clear2 h.noMM
  intro d14 h2 o4 w13
  by_contra bad
  have fill := h.fullM n2 (by omega)
  apply two_full_even ps n2 _ w13
  intro p hp
  obtain ⟨e,f⟩ := fill p hp
  omega


end Surface
end

-- SurfaceSector.lean
section


namespace Surface

inductive Sector where
 | hex | oct | dec | long
 deriving DecidableEq, Repr

namespace Sector

def allowed (x y : Sector) : Bool :=
  x == long || y == long || (x == dec && y == dec)

def OD (x z : Sector) : Bool :=
  (x == oct && z == dec) || (x == dec && z == oct)

def towardLong (x z : Sector) : Bool :=
  ((x == hex || x == oct) && z == long) ||
  ((z == hex || z == oct) && x == long)

/-- Six-twelfth slots used by a long corner. At degree four O-D takes
a credit and cannot ask for another slot at that same corner.
A D-D switch may receive two separate requests of size at most two. -/
def slots (p : Nat) (x y z : Sector) : Int :=
  if p < 4 || y != long then 0
  else if OD x z then if p ≥ 5 then 2 else 1
  else if towardLong x z || (x == dec && z == dec) then 1 else 0

def cost (p : Nat) (a b : Sector) : Sector → Sector → List Sector → Int
  | x,y,[] => slots p x y a + slots p y a b
  | x,y,z::zs => slots p x y z + cost p a b y z zs

def legal (a : Sector) : Sector → Sector → List Sector → Bool
  | x,y,[] => allowed x y && allowed y a
  | x,y,z::zs => allowed x y && legal a y z zs

def flag (a : Sector) : Int := if a == long then 0 else 1

theorem slot_local (p : Nat) (x y z : Sector) : slots p x y z ≤ 1 + flag x - flag y := by
  unfold slots
  by_cases hl : y = long
  · subst y
    by_cases hx : x = long
    · simp [hx,flag,OD]
      split_ifs <;> omega
    · simp [flag,hx]
      split_ifs <;> omega
  · simp [hl,flag]
    split <;> omega

theorem cost_bound (p : Nat) (a b x y : Sector) (zs : List Sector) :
    cost p a b x y zs ≤ zs.length + 2 + flag x - flag a := by
  induction zs generalizing x y with
  | nil =>
    have h := slot_local p x y a
    have k := slot_local p y a b
    simp only [cost,List.length_nil,Int.natCast_zero]
    omega
  | cons z zs ih =>
    have h := slot_local p x y z
    have k := ih y z
    simp only [cost,List.length_cons,Int.natCast_add,Int.natCast_one]
    omega

theorem cost_zero (p : Nat) (hp : p < 4) (a b x y : Sector) (zs : List Sector) :
    cost p a b x y zs = 0 := by
  induction zs generalizing x y with
  | nil => simp [cost,slots,hp]
  | cons z zs ih => simp [cost,ih,slots,hp]

def all (f : Sector → Bool) : Bool := f hex && f oct && f dec && f long

theorem all_use {f : Sector → Bool} (h : all f = true) (x : Sector) : f x = true := by
  simp only [all,Bool.and_eq_true] at h
  cases x <;> tauto

set_option maxRecDepth 12000 in
set_option maxHeartbeats 12000000 in
theorem four_check :
    (all fun a => all fun b => all fun c => all fun d =>
      !(legal a a b [c,d]) || decide (cost 4 a b a b [c,d] ≤ 2)) = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 12000000 in
theorem five_check :
    (all fun a => all fun b => all fun c => all fun d => all fun e =>
      !(legal a a b [c,d,e]) || decide (cost 5 a b a b [c,d,e] ≤ 4)) = true := by
  decide +kernel

theorem small4 (a b c d : Sector) (h : legal a a b [c,d] = true) :
    cost 4 a b a b [c,d] ≤ 2 := by
  have z := all_use (all_use (all_use (all_use four_check a) b) c) d
  simpa only [h,Bool.not_true,Bool.false_or,decide_eq_true_eq] using z

theorem small5 (a b c d e : Sector) (h : legal a a b [c,d,e] = true) :
    cost 5 a b a b [c,d,e] ≤ 4 := by
  have z := all_use (all_use (all_use (all_use (all_use five_check a) b) c) d) e
  simpa only [h,Bool.not_true,Bool.false_or,decide_eq_true_eq] using z

/-- All cyclic star words, including vertex degrees larger than any face cap. -/
theorem vertex_budget (a b : Sector) (zs : List Sector) (p : Nat)
    (degree : p = zs.length+2) (ok : legal a a b zs = true) :
    6*cost p a b a b zs ≤ 12*((p-3 : Nat) : Int) := by
  by_cases low : p < 4
  · rw [cost_zero p low]
    omega
  by_cases high : 6 ≤ p
  · have := cost_bound p a b a b zs
    omega
  have hp : p = 4 ∨ p = 5 := by omega
  rcases hp with rfl|rfl
  · obtain ⟨c,d,rfl⟩ := two_list (by omega : zs.length = 2)
    have h := small4 a b c d ok
    omega
  · cases zs with
    | nil => simp at degree
    | cons c cs =>
      have hc : cs.length = 2 := by simp at degree; omega
      obtain ⟨d,e,rfl⟩ := two_list hc
      have h := small5 a b c d e ok
      omega



end Sector

structure Vertex where
  first : Sector
  second : Sector
  rest : List Sector
  legal : Sector.legal first first second rest = true

namespace Vertex

def valence (v : Vertex) := v.rest.length+2
def degree (v : Vertex) : Int := v.valence
def excess (v : Vertex) : Int := ((v.valence-3 : Nat) : Int)
def low (v : Vertex) : Int := if v.valence = 2 then 1 else 0
def slots (v : Vertex) := Sector.cost v.valence v.first v.second v.first v.second v.rest

theorem single (v : Vertex) :
    v.low = 3-v.degree+v.excess ∧ 6*v.slots ≤ 12*v.excess := by
  constructor
  · unfold low degree excess valence
    split <;> omega
  · exact Sector.vertex_budget _ _ v.rest _ rfl v.legal

theorem all_vertices (vs : List Vertex) :
    total vs low = 3*(vs.length : Int)-total vs degree+total vs excess ∧
    6*total vs slots ≤ 12*total vs excess := by
  induction vs with
  | nil => simp
  | cons v vs ih =>
    have h := single v
    simp only [total_cons,List.length_cons,Int.natCast_add,Int.natCast_one]
    omega


end Vertex
end Surface
end

-- SurfaceIncidence.lean
section


/-!
Closed graph maps, small supports and the required injections.
An edge set determines its vertex support, with no induced-subgraph requirement.
Condition H is expressed by |E'| ≤ |V'| on support of size ≤ 16. Applying this
to each connected component gives the usual local pseudoforest condition.
-/
namespace Surface

open Finset

set_option maxHeartbeats 900000

variable {V E : Type} [DecidableEq V] [DecidableEq E]

structure Graph (V E : Type) [DecidableEq V] where
  ends : E → Finset V
  two : ∀ e, (ends e).card = 2
  simple : Function.Injective ends

namespace Graph

variable (G : Graph V E)

def supp (s : Finset E) := s.biUnion G.ends
def edgeStar (s : Finset E) (v : V) := s.filter (fun e => v ∈ G.ends e)
def deg (s : Finset E) (v : V) := (G.edgeStar s v).card
def Sparse (k : ℕ) : Prop := ∀ s : Finset E, (G.supp s).card ≤ k → s.card ≤ (G.supp s).card

def Joined (s : Finset E) : Prop :=
  ∀ a ⊂ s, a.Nonempty → ∃ v ∈ G.supp a, v ∈ G.supp (s \ a)

structure Circuit (s : Finset E) : Prop where
  nonempty : s.Nonempty
  connected : G.Joined s
  regular : ∀ v ∈ G.supp s, G.deg s v = 2

structure Path (s : Finset E) : Prop where
  nonempty : s.Nonempty
  connected : G.Joined s
  linear : ∀ v ∈ G.supp s, G.deg s v ≤ 2
  size : (G.supp s).card = s.card+1

omit [DecidableEq E] in
@[simp] theorem mem_supp (v : V) (s : Finset E) :
    v ∈ G.supp s ↔ ∃ e ∈ s, v ∈ G.ends e := by simp [supp]

@[simp] theorem supp_union (s t : Finset E) :
    G.supp (s ∪ t) = G.supp s ∪ G.supp t := by simp [supp,Finset.union_biUnion]

omit [DecidableEq E] in
theorem supp_mono {s t : Finset E} (h : s ⊆ t) : G.supp s ⊆ G.supp t := by
  intro v hv
  obtain ⟨e,he,hr⟩ := (G.mem_supp v s).mp hv
  exact (G.mem_supp v t).mpr ⟨e,h he,hr⟩

omit [DecidableEq E] in
theorem deg_mono {s t : Finset E} (h : s ⊆ t) (v : V) :
    G.deg s v ≤ G.deg t v := by
  apply card_le_card
  intro e he
  exact mem_filter.mpr ⟨h (mem_filter.mp he).1,(mem_filter.mp he).2⟩

theorem deg_strict {s t : Finset E} (h : s ⊆ t) {v : V}
    (hv : v ∈ G.supp (t \ s)) : G.deg s v < G.deg t v := by
  obtain ⟨e,he,hr⟩ := (G.mem_supp v _).mp hv
  obtain ⟨et,es⟩ := mem_sdiff.mp he
  apply card_lt_card
  rw [Finset.ssubset_iff_of_subset (show G.edgeStar s v ⊆ G.edgeStar t v from by
    intro a ha
    exact mem_filter.mpr ⟨h (mem_filter.mp ha).1,(mem_filter.mp ha).2⟩)]
  exact ⟨e,mem_filter.mpr ⟨et,hr⟩,fun hm => es (mem_filter.mp hm).1⟩

omit [DecidableEq E] in
theorem handshake (s : Finset E) :
    ∑ v ∈ G.supp s, G.deg s v = 2*s.card := by
  calc
    _ = ∑ v ∈ G.supp s, ∑ e ∈ s, if v ∈ G.ends e then 1 else 0 := by
      simp [deg,edgeStar]
    _ = ∑ e ∈ s, ∑ v ∈ G.supp s, if v ∈ G.ends e then 1 else 0 := by
      rw [sum_comm]
    _ = ∑ _e ∈ s, 2 := by
      apply sum_congr rfl
      intro e he
      have h : (G.supp s).filter (fun v => v ∈ G.ends e) = G.ends e := by
        ext v
        simp only [mem_filter]
        exact ⟨And.right,fun hv => ⟨(G.mem_supp _ _).mpr ⟨e,he,hv⟩,hv⟩⟩
      simp only [← sum_filter,sum_const,smul_eq_mul,mul_one,h,G.two]
    _ = _ := by simp [Nat.mul_comm]

variable {G} {s t u : Finset E}

theorem Circuit.card (h : G.Circuit s) : (G.supp s).card = s.card := by
  have eq := G.handshake s
  have hh : ∑ v ∈ G.supp s, G.deg s v = ∑ _v ∈ G.supp s, 2 :=
    sum_congr rfl h.regular
  simp only [sum_const,nsmul_eq_mul,Nat.cast_id] at hh
  omega

/-- Any proper nonempty edge subset of a cycle is a linear forest. -/
theorem Circuit.forest (h : G.Circuit s) (sub : t ⊂ s) (ne : t.Nonempty) :
    t.card < (G.supp t).card := by
  obtain ⟨v,hv,hr⟩ := h.connected t sub ne
  have lt : ∑ x ∈ G.supp t, G.deg t x < ∑ _x ∈ G.supp t, 2 := by
    apply Finset.sum_lt_sum
    · intro x hx
      exact (G.deg_mono sub.1 x).trans (h.regular x (G.supp_mono sub.1 hx)).le
    · exact ⟨v,hv,(G.deg_strict sub.1 hr).trans_eq (h.regular v (G.supp_mono sub.1 hv))⟩
  rw [G.handshake] at lt
  simp only [sum_const,nsmul_eq_mul,Nat.cast_id] at lt
  omega

theorem Circuit.anti (hs : G.Circuit s) (ht : G.Circuit t) (sub : t ⊆ s) : t = s := by
  by_contra ne
  have h := hs.forest (Finset.ssubset_iff_subset_ne.mpr ⟨sub,ne⟩) ht.nonempty
  rw [ht.card] at h
  omega

theorem Circuit.common (hs : G.Circuit s) (ht : G.Circuit t) (ne : s ≠ t)
    (touch : (G.supp s ∩ G.supp t).Nonempty) :
    (s ∩ t).card < (G.supp s ∩ G.supp t).card := by
  by_cases nz : (s ∩ t).Nonempty
  · have sub : s ∩ t ⊂ s := by
      refine Finset.ssubset_iff_subset_ne.mpr ⟨inter_subset_left,?_⟩
      intro eq
      exact ne (ht.anti hs (show s ⊆ t by
        intro e he
        have he' : e ∈ s ∩ t := by rw [eq]; exact he
        exact (mem_inter.mp he').2))
    have h := hs.forest sub nz
    have sm : G.supp (s ∩ t) ⊆ G.supp s ∩ G.supp t := by
      intro v hv
      exact mem_inter.mpr ⟨G.supp_mono inter_subset_left hv,G.supp_mono inter_subset_right hv⟩
    exact h.trans_le (card_le_card sm)
  · have z := Finset.card_pos.mpr touch
    have hz : ¬ 0 < (s ∩ t).card := fun h => nz (Finset.card_pos.mp h)
    omega

theorem pair_excess (hs : G.Circuit s) (ht : G.Circuit t) (ne : s ≠ t)
    (touch : (G.supp s ∩ G.supp t).Nonempty) :
    (G.supp (s ∪ t)).card < (s ∪ t).card := by
  rw [G.supp_union]
  have a := hs.common ht ne touch
  have b := card_union_add_card_inter (G.supp s) (G.supp t)
  have c := card_union_add_card_inter s t
  rw [hs.card,ht.card] at b
  omega

theorem pair_span (H : G.Sparse 16) (hs : G.Circuit s) (ht : G.Circuit t) (ne : s ≠ t)
    (touch : (G.supp s ∩ G.supp t).Nonempty) :
    17 ≤ (G.supp (s ∪ t)).card ∧ 18 ≤ (s ∪ t).card ∧
      (G.supp s ∩ G.supp t).card + 17 ≤ s.card + t.card ∧
      (s ∩ t).card + 18 ≤ s.card + t.card := by
  have d := pair_excess hs ht ne touch
  have hi : 17 ≤ (G.supp (s ∪ t)).card := by
    by_contra le'
    have := H (s ∪ t) (by omega)
    omega
  have b := card_union_add_card_inter (G.supp s) (G.supp t)
  have c := card_union_add_card_inter s t
  rw [hs.card,ht.card,← G.supp_union] at b
  omega

/-- Common paths saturating the overlap leave no other shared vertices
or edges. The theta is counted by its union even if chords exist. -/
theorem saturates (H : G.Sparse 16) (hs : G.Circuit s) (ht : G.Circuit t) (ne : s ≠ t)
    (p : G.Path u) (shared : u ⊆ s ∩ t)
    (length : u.card+18 = s.card+t.card) :
    s ∩ t = u ∧ G.supp s ∩ G.supp t = G.supp u ∧
    (s ∪ t).card = 18 ∧ (G.supp (s ∪ t)).card = 17 := by
  have hs' : u ⊆ s := shared.trans inter_subset_left
  have ht' : u ⊆ t := shared.trans inter_subset_right
  have hv : G.supp u ⊆ G.supp s ∩ G.supp t := by
    intro v h
    exact mem_inter.mpr ⟨G.supp_mono hs' h,G.supp_mono ht' h⟩
  have hpp := p.size
  have touch : (G.supp s ∩ G.supp t).Nonempty :=
    (Finset.card_pos.mp (by omega : 0 < (G.supp u).card)).mono hv
  have ⟨h1,h2,h3,h4⟩ := pair_span H hs ht ne touch
  have c := card_union_add_card_inter s t
  have e := card_le_card shared
  have hc := pair_excess hs ht ne touch
  exact ⟨(Finset.eq_of_subset_of_card_le shared (by omega)).symm,
    (Finset.eq_of_subset_of_card_le hv (by omega)).symm, by omega, by omega⟩

/-- A third circuit in such a union contains both complementary arcs.
No circuit of length at most 12 can be an ambiguous second choice when
the two generating lengths total at most 22. -/
theorem short_unique (H : G.Sparse 16) (hs : G.Circuit s) (ht : G.Circuit t)
    (hc : G.Circuit u) (z : (s ∪ t).card = 18)
    (sub : u ⊆ s ∪ t) (len : s.card+t.card ≤ 22) (small : u.card ≤ 12) :
    u = s ∨ u = t := by
  by_contra h
  push Not at h
  have lt : (G.supp s ∩ G.supp u).Nonempty := by
    by_contra no
    have su : u ⊆ t := by
      intro e he
      rcases mem_union.mp (sub he) with a|a
      · obtain ⟨v,hv⟩ := Finset.card_pos.mp (show 0 < (G.ends e).card by rw [G.two]; decide)
        exact False.elim (no ⟨v,mem_inter.mpr
          ⟨(G.mem_supp _ _).mpr ⟨e,a,hv⟩,(G.mem_supp _ _).mpr ⟨e,he,hv⟩⟩⟩)
      exact a
    exact h.2 (ht.anti hc su)
  have rt : (G.supp t ∩ G.supp u).Nonempty := by
    by_contra no
    have su : u ⊆ s := by
      intro e he
      rcases mem_union.mp (sub he) with a|a
      · exact a
      obtain ⟨v,hv⟩ := Finset.card_pos.mp (show 0 < (G.ends e).card by rw [G.two]; decide)
      exact False.elim (no ⟨v,mem_inter.mpr
        ⟨(G.mem_supp _ _).mpr ⟨e,a,hv⟩,(G.mem_supp _ _).mpr ⟨e,he,hv⟩⟩⟩)
    exact h.1 (hs.anti hc su)
  have left := (pair_span H hs hc (Ne.symm h.1) lt).2.1
  have right := (pair_span H ht hc (Ne.symm h.2) rt).2.1
  have sl : s ∪ u = s ∪ t := Finset.eq_of_subset_of_card_le
    (union_subset subset_union_left sub) (by omega)
  have sr : t ∪ u = s ∪ t := Finset.eq_of_subset_of_card_le
    (union_subset subset_union_right sub) (by omega)
  have su : ((s ∪ t) \ s) ∪ ((s ∪ t) \ t) ⊆ u := by
    intro e he
    rcases mem_union.mp he with x|x
    · have hx := mem_sdiff.mp x
      have y : e ∈ s ∪ u := by rw [sl]; exact hx.1
      exact (mem_union.mp y).resolve_left hx.2
    · have hx := mem_sdiff.mp x
      have y : e ∈ t ∪ u := by rw [sr]; exact hx.1
      exact (mem_union.mp y).resolve_left hx.2
  have dis : Disjoint ((s ∪ t) \ s) ((s ∪ t) \ t) := by
    rw [disjoint_left]
    intro e h1 h2
    have ha := mem_sdiff.mp h1
    have hb := mem_sdiff.mp h2
    exact hb.2 ((mem_union.mp ha.1).resolve_left ha.2)
  have nb := card_le_card su
  rw [card_union_eq_card_add_card.mpr dis,
    card_sdiff_of_subset subset_union_left,card_sdiff_of_subset subset_union_right] at nb
  omega




/-- Repetition-free vertex supports suffice for controlling all excursions.
The support of a nonbacktracking boundary, at vertices away from its
endpoints, has minimum degree at least two. At a touched endpoint it adds
at least one incidence. This form also works for a walk with repetitions. -/
structure Excursion (G : Graph V E) (s u : Finset E) (d : ℕ) : Prop where
  exterior : Disjoint s u
  meets : (G.supp u ∩ G.supp s).Nonempty
  interior : ∀ v ∈ G.supp u \ G.supp s, 2 ≤ G.deg u v
  length : u.card ≤ d

omit [DecidableEq E] in
theorem excursion_excess {d : ℕ} (hx : G.Excursion s u d) :
    (G.supp u \ G.supp s).card < u.card := by
  obtain ⟨v,hv⟩ := hx.meets
  obtain ⟨vu,vs⟩ := mem_inter.mp hv
  have hp : 0 < G.deg u v := by
    obtain ⟨e,he,ht⟩ := (G.mem_supp _ _).mp vu
    exact Finset.card_pos.mpr ⟨e,mem_filter.mpr ⟨he,ht⟩⟩
  have extra : ∑ a ∈ G.supp u \ G.supp s, G.deg u a < 2*u.card := by
    rw [← G.handshake]
    exact Finset.sum_lt_sum_of_subset
      (show G.supp u \ G.supp s ⊆ G.supp u from sdiff_subset)
      vu (fun x => (mem_sdiff.mp x).2 vs) hp (fun _ _ _ => Nat.zero_le _)
  have le : ∑ _v ∈ G.supp u \ G.supp s, 2 ≤ ∑ v ∈ G.supp u \ G.supp s, G.deg u v :=
    Finset.sum_le_sum hx.interior
  simp only [sum_const,nsmul_eq_mul,Nat.cast_id] at le
  omega

theorem return_bound (H : G.Sparse 16) {d : ℕ} (hx : G.Excursion s u d)
    (base : (G.supp s).card = s.card) :
    18 ≤ s.card+d := by
  have h := excursion_excess hx
  have hv : (G.supp (s ∪ u)).card = s.card+(G.supp u \ G.supp s).card := by
    rw [G.supp_union, ← base, union_comm, ← Finset.card_sdiff_add_card, add_comm]
  have he := Finset.card_union_eq_card_add_card.mpr hx.exterior
  have len := hx.length
  by_contra lt
  have := H (s ∪ u) (by omega)
  omega

theorem gap_bound (H : G.Sparse 16) {d : ℕ}
    (hs : G.Circuit s) (ht : G.Circuit t)
    (hx : G.Excursion (s ∪ t) u d) :
    18 ≤ s.card+t.card+d := by
  by_cases eq : s = t
  · subst t
    simp only [Finset.union_idempotent] at hx
    have := return_bound H hx hs.card
    omega
  by_cases meet : (G.supp s ∩ G.supp t).Nonempty
  · have h := (pair_span H hs ht eq meet).2.2.2
    omega
  have d1 : Disjoint (G.supp s) (G.supp t) :=
    disjoint_left.mpr (fun _ h1 h2 => meet ⟨_,mem_inter.mpr ⟨h1,h2⟩⟩)
  have d2 : Disjoint s t := by
    rw [disjoint_left]
    intro e h1 h2
    obtain ⟨v,hv⟩ := Finset.card_pos.mp (show 0 < (G.ends e).card by rw [G.two]; decide)
    exact (disjoint_left.mp d1) ((G.mem_supp _ _).mpr ⟨e,h1,hv⟩)
      ((G.mem_supp _ _).mpr ⟨e,h2,hv⟩)
  have hb : (G.supp (s ∪ t)).card = (s ∪ t).card := by
    rw [G.supp_union,card_union_eq_card_add_card.mpr d1,
        card_union_eq_card_add_card.mpr d2,hs.card,ht.card]
  have := return_bound H hx hb
  rw [card_union_eq_card_add_card.mpr d2] at this
  exact this

/-- A nonreversing facial support has at least degree two at every vertex.
If its length is small, H forces every such degree to be exactly two. -/
theorem circuit_of_closed (H : G.Sparse 16) (small : s.card ≤ 16)
    (nz : s.Nonempty) (conn : G.Joined s)
    (low : ∀ v ∈ G.supp s, 2 ≤ G.deg s v) : G.Circuit s := by
  have cap : (G.supp s).card ≤ s.card := by
    have h : ∑ _v ∈ G.supp s, 2 ≤ ∑ v ∈ G.supp s, G.deg s v := Finset.sum_le_sum low
    rw [G.handshake] at h
    simp only [sum_const,nsmul_eq_mul,Nat.cast_id] at h
    omega
  have hs := H s (by omega)
  refine ⟨nz,conn,?_⟩
  intro v hv
  have l := low v hv
  by_contra ne
  have strict : ∑ _v ∈ G.supp s, 2 < ∑ v ∈ G.supp s, G.deg s v :=
    Finset.sum_lt_sum low ⟨v,hv,by omega⟩
  rw [G.handshake] at strict
  simp only [sum_const,nsmul_eq_mul,Nat.cast_id] at strict
  omega

/-- Definition by the two shorter circuits and their common branch.
The intersection support on both circuits is exactly the common path. -/
def HasTheta (G : Graph V E) (a b c : ℕ) (carrier : Finset E) : Prop :=
  ∃ i j : Finset E, G.Circuit i ∧ G.Circuit j ∧
    i.card = a+b ∧ j.card = a+c ∧ i ∪ j = carrier ∧
    G.Path (i ∩ j) ∧ (i ∩ j).card = a ∧ G.supp i ∩ G.supp j = G.supp (i ∩ j)

theorem theta_of_contact (H : G.Sparse 16) (hs : G.Circuit s) (ht : G.Circuit t) (ne : s ≠ t)
    (p : G.Path u) (shared : u ⊆ s ∩ t) {a b c : ℕ}
    (branch : u.card = a) (len1 : s.card = a+b) (len2 : t.card = a+c)
    (size : a+b+c=18) :
    G.HasTheta a b c (s ∪ t) := by
  obtain ⟨he,hv,_,_⟩ := saturates H hs ht ne p shared (by omega)
  exact ⟨s,t,hs,ht,len1,len2,rfl,by rw [he]; exact p,by rw [he]; exact branch,by rw [he]; exact hv⟩

structure ContactPair (G : Graph V E) (a b c : ℕ) (s t : Finset E) : Prop where
  left : G.Circuit s
  right : G.Circuit t
  distinct : s ≠ t
  length1 : s.card = a+b
  length2 : t.card = a+c
  common : G.Path (s ∩ t)
  overlap : (s ∩ t).card = a

theorem contact_injection (H : G.Sparse 16) {a b c : ℕ} {s' t' : Finset E}
    (hs : G.ContactPair a b c s t) (ht : G.ContactPair a b c s' t')
    (size : a+b+c=18) (left : a+b ≤ 12) (right : a+c ≤ 12)
    (tot : 2*a+b+c ≤ 22) (same : s ∪ t = s' ∪ t') :
    (s = s' ∧ t = t') ∨ (s = t' ∧ t = s') := by
  have l := hs.length1
  have r := hs.length2
  have l' := ht.length1
  have r' := ht.length2
  have ct := hs.overlap
  have cap := card_union_add_card_inter s t
  have h1 : s' ⊆ s ∪ t := by rw [same]; exact subset_union_left
  have h2 : t' ⊆ s ∪ t := by rw [same]; exact subset_union_right
  have f := short_unique H hs.left hs.right ht.left (by omega) h1 (by omega) (by omega)
  have g := short_unique H hs.left hs.right ht.right (by omega) h2 (by omega) (by omega)
  have ne := ht.distinct
  rcases f with f|f <;> rcases g with g|g
  · exact False.elim (ne (f.trans g.symm))
  · exact Or.inl ⟨f.symm,g.symm⟩
  · exact Or.inr ⟨g.symm,f.symm⟩
  exact False.elim (ne (f.trans g.symm))




end Graph
end Surface
end

-- SurfaceTransfer.lean
section


namespace Surface.Graph

open Finset

set_option maxHeartbeats 1200000

variable {V E : Type} [DecidableEq V] [DecidableEq E]
variable (G : Graph V E)

omit [DecidableEq E] in
theorem positive_iff (s : Finset E) (v : V) : 0 < G.deg s v ↔ v ∈ G.supp s := by
  rw [deg,card_pos,G.mem_supp]
  simp [Finset.Nonempty,edgeStar]

omit [DecidableEq E] in
theorem outside {s : Finset E} {v : V} (h : v ∉ G.supp s) : G.deg s v = 0 := by
  have := mt (G.positive_iff s v).mp h
  omega

theorem avoid {s t : Finset E} {v : V} (h : v ∉ G.supp t) :
    G.deg (s \ t) v = G.deg s v := by
  have eq : G.edgeStar (s \ t) v = G.edgeStar s v := by
    ext e
    simp only [edgeStar,mem_filter,mem_sdiff]
    exact ⟨fun m => ⟨m.1.1,m.2⟩,
      fun m => ⟨⟨m.1,fun he => h ((G.mem_supp _ _).mpr ⟨e,he,m.2⟩)⟩,m.2⟩⟩
  unfold deg
  rw [eq]

def xorEdges (s t : Finset E) := (s ∪ t) \ (s ∩ t)

theorem xor_degrees (s t : Finset E) (v : V) :
    G.deg (xorEdges s t) v + 2*G.deg (s ∩ t) v = G.deg s v + G.deg t v := by
  let a := G.edgeStar s v
  let b := G.edgeStar t v
  have h1 : G.edgeStar (s ∩ t) v = a ∩ b := by
    simp [a,b,edgeStar,filter_inter_distrib]
  have h2 : G.edgeStar (xorEdges s t) v = (a ∪ b) \ (a ∩ b) := by
    ext e
    simp only [a,b,edgeStar,xorEdges,mem_filter,mem_sdiff,mem_union,mem_inter]
    tauto
  have h3 := card_union_add_card_inter a b
  have h4 := card_sdiff_add_card_eq_card (show a ∩ b ⊆ a ∪ b from
    (inter_subset_left).trans subset_union_left)
  unfold deg
  rw [h1,h2]
  change _ = a.card+b.card
  omega

/-- The parity property used here applies to any open trail. -/
structure Arc (s : Finset E) (x y : V) : Prop where
  different : x ≠ y
  joined : G.Joined s
  parity : ∀ v, G.deg s v % 2 = 1 ↔ v = x ∨ v = y

variable {G} {C D R S : Finset E} {a b c x y z : V}

theorem Arc.left (h : G.Arc R x y) : x ∈ G.supp R := by
  rw [← G.positive_iff]
  have := (h.parity x).mpr (Or.inl rfl)
  omega

theorem Arc.right (h : G.Arc R x y) : y ∈ G.supp R := by
  rw [← G.positive_iff]
  have := (h.parity y).mpr (Or.inr rfl)
  omega

/-- A nonempty even subgraph cannot be properly contained in a cycle. -/
theorem even_inside (hc : G.Circuit C) (sub : R ⊆ C)
    (even : ∀ v, G.deg R v % 2 = 0) : R = ∅ ∨ R = C := by
  by_cases nz : R.Nonempty
  · right
    by_contra ne
    have cap := hc.forest (Finset.ssubset_iff_subset_ne.mpr ⟨sub,ne⟩) nz
    have q : ∑ _v ∈ G.supp R, 2 ≤ ∑ v ∈ G.supp R, G.deg R v := by
      apply Finset.sum_le_sum
      intro v hv
      have := (G.positive_iff R v).mpr hv
      have := even v
      omega
    rw [G.handshake] at q
    simp only [sum_const,nsmul_eq_mul,Nat.cast_id] at q
    omega
  · exact Or.inl (not_nonempty_iff_eq_empty.mp nz)

/-- Equal endpoints and fewer total edges than the circumference
force two arcs in a cycle to be the very same edge set. -/
theorem unique_short_arc (hc : G.Circuit C) (hr : G.Arc R x y) (hs : G.Arc S x y)
    (subR : R ⊆ C) (subS : S ⊆ C) (short : R.card+S.card < C.card) : R = S := by
  have sh : xorEdges R S ⊆ R ∪ S := sdiff_subset
  have sub : xorEdges R S ⊆ C := sh.trans (union_subset subR subS)
  have even : ∀ v, G.deg (xorEdges R S) v % 2 = 0 := by
    intro v
    have same := (hr.parity v).trans (hs.parity v).symm
    have := G.xor_degrees R S v
    omega
  have le := (card_le_card sh).trans (card_union_le R S)
  rcases even_inside hc sub even with eq|eq
  · ext e
    have h : e ∉ xorEdges R S := by simp [eq]
    simp only [xorEdges,mem_sdiff,mem_union,mem_inter] at h
    tauto
  rw [eq] at le
  omega

/-- There is no short off-cycle excursion between vertices of C.
This proof allows an alternative path to reuse some edges of C. -/
theorem no_detour (H : G.Sparse 16) (hc : G.Circuit C)
    (hr : G.Arc R x y) (hx : x ∈ G.supp C) (hy : y ∈ G.supp C)
    (short : C.card+R.card ≤ 17) : R ⊆ C := by
  by_contra non
  have nz := sdiff_nonempty.mpr non
  have touch : (G.supp (R \ C) ∩ G.supp C).Nonempty := by
    by_cases eq : R \ C = R
    · exact ⟨x,mem_inter.mpr ⟨by rw [eq]; exact hr.left,hx⟩⟩
    have sub : R \ C ⊂ R := Finset.ssubset_iff_subset_ne.mpr ⟨sdiff_subset,eq⟩
    obtain ⟨v,hv,vh⟩ := hr.joined _ sub nz
    have rem : R \ (R \ C) ⊆ C := by
      intro e he
      simp only [mem_sdiff] at he
      tauto
    exact ⟨v,mem_inter.mpr ⟨hv,G.supp_mono rem vh⟩⟩
  have ex : G.Excursion C (R \ C) R.card := by
    refine ⟨?_,touch,?_,card_le_card sdiff_subset⟩
    · exact disjoint_left.mpr (fun _ h1 h2 => (mem_sdiff.mp h2).2 h1)
    intro v hv
    obtain ⟨pos,off⟩ := mem_sdiff.mp hv
    have p := (G.positive_iff _ _).mpr pos
    have bx : v ≠ x := by intro e; subst v; contradiction
    have by' : v ≠ y := by intro e; subst v; contradiction
    have h : G.deg R v % 2 ≠ 1 := fun q => ((hr.parity v).mp q).elim bx by'
    have e := G.avoid (s := R) off
    omega
  have := return_bound H ex hc.card
  omega

/-- Any four-edge connector closing up an active decagon is the original
connector. The two already used incidences then forbid a third face. -/
theorem active_A_connector (H : G.Sparse 16) (hc : G.Circuit D)
    (len : D.card = 10) (hr : G.Arc R x y) (hs : G.Arc S x y)
    (arc : R ⊆ D) (r4 : R.card = 4) (s4 : S.card = 4) : R = S := by
  have sub := no_detour H hc hs (G.supp_mono arc hr.left) (G.supp_mono arc hr.right) (by omega)
  exact unique_short_arc hc hr hs arc sub (by omega)

/-- Two disjoint arcs leaving the same vertex exhaust a cycle just when
the complementary ends agree. The direction needed for octagons follows. -/
theorem complementary_end (hc : G.Circuit C) (hr : G.Arc R x y) (hs : G.Arc S x z)
    (part : R ∪ S = C) (dis : Disjoint R S) : y = z := by
  by_contra ne
  have hy := hr.left
  have yC : y ∈ G.supp C := by
    rw [← part,G.supp_union]
    exact mem_union_left _ hr.right
  have deg := hc.regular y yC
  have same : xorEdges R S = C := by
    simp [xorEdges,Finset.disjoint_iff_inter_eq_empty.mp dis,part]
  have h1 := (hr.parity y).mpr (Or.inr rfl)
  have h2 : G.deg S y % 2 ≠ 1 := fun q => ((hs.parity y).mp q).elim (Ne.symm hr.different) ne
  have h3 := G.xor_degrees R S y
  have hxy := hr.different
  rw [same] at h3
  omega

theorem separated_hex_ends (hc : G.Circuit C) (len : C.card = 6)
    (hr : G.Arc R x y) (hs : G.Arc S x z) (subR : R ⊆ C) (subS : S ⊆ C)
    (r : R.card = 2) (s : S.card = 2) (dis : Disjoint R S) : y ≠ z := by
  intro eq
  subst z
  have := unique_short_arc hc hr hs subR subS (by omega)
  subst S
  have hr0 : R = ∅ := disjoint_self.mp dis
  simp [hr0] at r

/-- Distinct hexagon endpoints joined to the same octagon endpoint are
impossible. The symmetric difference of the tails works even if the tails
overlap, so this argument needs no disjoint-interior premise. -/
theorem incompatible_M (H : G.Sparse 16) (hc : G.Circuit C) (len : C.card = 6)
    (hr : G.Arc R x y) (hs : G.Arc S x z) (hy : y ∈ G.supp C)
    (hz : z ∈ G.supp C) (ne : y ≠ z) (dr : Disjoint C R) (ds : Disjoint C S)
    (r4 : R.card = 4) (s4 : S.card = 4) : False := by
  have sh : xorEdges R S ⊆ R ∪ S := sdiff_subset
  have ex : G.Excursion C (xorEdges R S) 8 := by
    refine ⟨?_,?_,?_,?_⟩
    · apply disjoint_left.mpr
      intro e he hu
      rcases mem_union.mp (sh hu) with f|f
      · exact disjoint_left.mp dr he f
      exact disjoint_left.mp ds he f
    · refine ⟨y,mem_inter.mpr ⟨?_,hy⟩⟩
      rw [← G.positive_iff]
      have h1 := (hr.parity y).mpr (Or.inr rfl)
      have h2 : G.deg S y % 2 ≠ 1 := fun q => ((hs.parity y).mp q).elim (Ne.symm hr.different) ne
      have h3 := G.xor_degrees R S y
      have diff := hr.different
      omega
    · intro v hv
      obtain ⟨pos,off⟩ := mem_sdiff.mp hv
      have p := (G.positive_iff _ _).mpr pos
      have by' : v ≠ y := by intro e; subst v; contradiction
      have bz : v ≠ z := by intro e; subst v; contradiction
      have h1 : G.deg R v % 2 = 1 ↔ v = x := by simpa [by'] using hr.parity v
      have h2 : G.deg S v % 2 = 1 ↔ v = x := by simpa [bz] using hs.parity v
      have eq := h1.trans h2.symm
      have h3 := G.xor_degrees R S v
      omega
    · have le := (card_le_card sh).trans (card_union_le R S)
      omega
  have := return_bound H ex hc.card
  omega






end Surface.Graph
end

-- SurfaceMap.lean
section


namespace Surface.Graph

open Finset

set_option maxHeartbeats 1300000

variable {V E F : Type} [DecidableEq V] [DecidableEq E] [DecidableEq F] [Fintype E] [Fintype F]
variable (G : Graph V E)

/-- The support and length of a closed facial walk from the number of
uses of each edge. A side is counted with multiplicity. -/
def supportOf (uses : E → ℕ) := univ.filter (fun e => 0 < uses e)
def perimeter (uses : E → ℕ) := ∑ e, uses e

/-- Local data of polygonal maps. Each sector connects distinct incident
edges. A face using e once contributes exactly one sector touching e at
each end of e. An unordered pair of distinct edges in a cyclic link of
length ≥ 3 determines at most one sector. The sector matrix is symmetric,
so twisting an edge in a nonorientable map makes no difference here. -/
structure Polygonal (F : Type) [DecidableEq F] [Fintype F] where
  uses : F → E → ℕ
  angle : F → V → E → E → ℕ
  connected : G.Joined univ
  noncycle : ¬ G.Circuit univ
  occupied : ∀ f, (supportOf (uses f)).Nonempty
  boundary : ∀ f, G.Joined (supportOf (uses f))
  twice : ∀ e, ∑ f, uses f e = 2
  face_size : ∀ f, 6 ≤ perimeter (uses f) ∧ 2 ∣ perimeter (uses f)
  rows : ∀ f v e, v ∈ G.ends e → ∑ t, angle f v e t = uses f e
  symmetry : ∀ f v e t, angle f v e t = angle f v t e
  reduced : ∀ f v e, angle f v e e = 0
  incident : ∀ f v e t, 0 < angle f v e t → v ∈ G.ends e
  unique : ∀ v e t, 3 ≤ G.deg univ v → ∑ f, angle f v e t ≤ 1

variable {G} (P : G.Polygonal F)

namespace Polygonal

def edges (f : F) := supportOf (P.uses f)
def len (f : F) := perimeter (P.uses f)

@[simp] theorem mem_edges {f : F} {e : E} :
    e ∈ P.edges f ↔ 0 < P.uses f e := by simp [edges,supportOf]

theorem total_sides : ∑ f, P.len f = 2 * Fintype.card E := by
  unfold len perimeter
  rw [sum_comm]
  simp [P.twice,Nat.mul_comm]

theorem sum_boundary (f : F) : ∑ e ∈ P.edges f, P.uses f e = P.len f := by
  apply Finset.sum_subset (subset_univ _)
  intro e _ h
  rw [P.mem_edges] at h
  omega

theorem support_len (f : F) : (P.edges f).card ≤ P.len f := by
  have le : ∑ _e ∈ P.edges f, 1 ≤ ∑ e ∈ P.edges f, P.uses f e := by
    apply sum_le_sum
    exact fun e he => (P.mem_edges.mp he)
  rw [P.sum_boundary] at le
  simpa using le

theorem adjacent {f : F} {v : V} {e t : E} (h : 0 < P.angle f v e t) :
    t ∈ G.edgeStar (P.edges f) v ∧ e ≠ t := by
  have hi := P.incident f v t e ((P.symmetry f v e t) ▸ h)
  have hl : P.angle f v t e ≤ ∑ r, P.angle f v t r :=
    single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ e)
  rw [P.rows f v t hi,← P.symmetry f v e t] at hl
  refine ⟨mem_filter.mpr ⟨P.mem_edges.mpr (by omega),hi⟩,?_⟩
  intro eq
  subst e
  rw [P.reduced] at h
  omega

theorem lower (f : F) (v : V) (hv : v ∈ G.supp (P.edges f)) : 2 ≤ G.deg (P.edges f) v := by
  obtain ⟨e,he,ve⟩ := (G.mem_supp v _).mp hv
  have pos := P.mem_edges.mp he
  have neigh : ∃ t, 0 < P.angle f v e t := by
    by_contra no
    have z : ∀ t, P.angle f v e t = 0 := by
      intro t
      have k : ¬ 0 < P.angle f v e t := fun h => no ⟨t,h⟩
      omega
    have h := P.rows f v e ve
    simp [z] at h
    omega
  obtain ⟨t,ht⟩ := neigh
  obtain ⟨mt,ne⟩ := P.adjacent ht
  exact Finset.one_lt_card.mpr ⟨e,mem_filter.mpr ⟨he,ve⟩,t,mt,ne⟩

theorem short_circuit (H : G.Sparse 16) {f : F} (h : P.len f ≤ 16) :
    G.Circuit (P.edges f) :=
  circuit_of_closed H ((P.support_len f).trans h) (P.occupied f) (P.boundary f) (P.lower f)

include P in
theorem high_on_circuit {s : Finset E} (hs : G.Circuit s) :
    ∃ v ∈ G.supp s, 3 ≤ G.deg univ v := by
  have sub : s ⊂ univ := by
    refine Finset.ssubset_iff_subset_ne.mpr ⟨subset_univ _,?_⟩
    intro e
    rw [e] at hs
    exact P.noncycle hs
  obtain ⟨v,hv,he⟩ := P.connected s sub hs.nonempty
  have lt := G.deg_strict sub.1 he
  have reg := hs.regular v hv
  exact ⟨v,hv,by omega⟩

theorem angle_of_pair {f : F} {v : V} {e t : E}
    (star : G.edgeStar (P.edges f) v = {e,t}) :
    P.angle f v e t = P.uses f e := by
  have hv : e ∈ G.edgeStar (P.edges f) v := by simp [star]
  have he := (mem_filter.mp hv).2
  rw [← P.rows f v e he]
  symm
  apply sum_eq_single_of_mem t (mem_univ _)
  intro j _ ne
  by_contra nz
  have ⟨hj,hn⟩ := P.adjacent (show 0 < P.angle f v e j by omega)
  rw [star] at hj
  simp at hj
  exact ne (hj.resolve_left (Ne.symm hn))

theorem angle_propagation {f : F} (hs : G.Circuit (P.edges f)) {v : V}
    {e t : E} (he : e ∈ G.edgeStar (P.edges f) v) (ht : t ∈ G.edgeStar (P.edges f) v)
    (ne : e ≠ t) : P.uses f e = P.uses f t := by
  have hv : v ∈ G.supp (P.edges f) :=
    (G.mem_supp v _).mpr ⟨e,(mem_filter.mp he).1,(mem_filter.mp he).2⟩
  have sub : ({e,t} : Finset E) ⊆ G.edgeStar (P.edges f) v := by
    intro u h
    simp at h
    rcases h with rfl|rfl <;> assumption
  have star : G.edgeStar (P.edges f) v = {e,t} :=
    (Finset.eq_of_subset_of_card_le sub (by
      have h : (G.edgeStar (P.edges f) v).card = 2 := hs.regular v hv
      simp [h,ne])).symm
  have rev : G.edgeStar (P.edges f) v = {t,e} := by rw [star,Finset.pair_comm]
  rw [← P.angle_of_pair star, P.symmetry, P.angle_of_pair rev]

theorem simple_uses {f : F} (hs : G.Circuit (P.edges f))
    (e : E) (he : e ∈ P.edges f) : P.uses f e = 1 := by
  have pos := P.mem_edges.mp he
  by_contra bad
  let heavy := (P.edges f).filter (fun u => 2 ≤ P.uses f u)
  have he' : e ∈ heavy := mem_filter.mpr ⟨he,by omega⟩
  have all : heavy = P.edges f := by
    by_contra partial'
    have ss := Finset.ssubset_iff_subset_ne.mpr
      (show heavy ⊆ P.edges f ∧ heavy ≠ P.edges f from ⟨filter_subset _ _,partial'⟩)
    obtain ⟨v,hv,vv⟩ := hs.connected heavy ss ⟨e,he'⟩
    obtain ⟨i,hi,vi⟩ := (G.mem_supp _ _).mp hv
    obtain ⟨j,hj,vj⟩ := (G.mem_supp _ _).mp vv
    have ⟨ei,hi'⟩ := mem_filter.mp hi
    have ⟨ej,hj'⟩ := mem_sdiff.mp hj
    have ne : i ≠ j := by intro e; subst j; exact hj' hi
    have same := P.angle_propagation hs (v := v)
      (mem_filter.mpr ⟨ei,vi⟩) (mem_filter.mpr ⟨ej,vj⟩) ne
    exact hj' (mem_filter.mpr ⟨ej,by omega⟩)
  obtain ⟨v,hv,big⟩ := P.high_on_circuit hs
  obtain ⟨i,j,_,pair⟩ := Finset.card_eq_two.mp (show (G.edgeStar (P.edges f) v).card = 2 from
    hs.regular v hv)
  have le : P.angle f v i j ≤ ∑ u, P.angle u v i j :=
    single_le_sum (f := fun u => P.angle u v i j) (fun _ _ => Nat.zero_le _) (mem_univ f)
  have one := le.trans (P.unique _ _ _ big)
  rw [P.angle_of_pair pair] at one
  have hi : i ∈ G.edgeStar (P.edges f) v := by simp [pair]
  have hi' : i ∈ heavy := by rw [all]; exact (mem_filter.mp hi).1
  have two := (mem_filter.mp hi').2
  omega

theorem simple_length {f : F} (hs : G.Circuit (P.edges f)) :
    P.len f = (P.edges f).card := by
  rw [← P.sum_boundary]
  have e : ∑ e ∈ P.edges f, P.uses f e = ∑ _e ∈ P.edges f, 1 :=
    sum_congr rfl (P.simple_uses hs)
  simpa using e

theorem distinct (H : G.Sparse 16) {f g : F}
    (hf : P.len f ≤ 16) (hg : P.len g ≤ 16) (ne : f ≠ g) : P.edges f ≠ P.edges g := by
  intro eq
  have hs := P.short_circuit H hf
  have ht := P.short_circuit H hg
  obtain ⟨v,hv,big⟩ := P.high_on_circuit hs
  obtain ⟨i,j,_,pair⟩ := Finset.card_eq_two.mp (show (G.edgeStar (P.edges f) v).card = 2 from
    hs.regular v hv)
  have pair' : G.edgeStar (P.edges g) v = {i,j} := by rw [← eq]; exact pair
  have hi : i ∈ G.edgeStar (P.edges f) v := by simp [pair]
  have he := (mem_filter.mp hi).1
  have hg' : i ∈ P.edges g := eq ▸ he
  have le : ∑ k ∈ ({f,g} : Finset F), P.angle k v i j ≤ ∑ k, P.angle k v i j :=
    Finset.sum_le_sum_of_subset (subset_univ _)
  have z := le.trans (P.unique _ _ _ big)
  rw [Finset.sum_pair ne,P.angle_of_pair pair,P.angle_of_pair pair',
      P.simple_uses hs i he,P.simple_uses ht i hg'] at z
  omega

theorem overlap (H : G.Sparse 16) {f g : F}
    (hf : P.len f ≤ 16) (hg : P.len g ≤ 16) (ne : f ≠ g)
    (shared : (P.edges f ∩ P.edges g).Nonempty) :
    (P.edges f ∩ P.edges g).card+18 ≤ P.len f+P.len g := by
  have hs := P.short_circuit H hf
  have ht := P.short_circuit H hg
  obtain ⟨e,he⟩ := shared
  obtain ⟨x,y⟩ := mem_inter.mp he
  obtain ⟨v,hv⟩ := Finset.card_pos.mp (show 0 < (G.ends e).card by rw [G.two]; decide)
  have touch : (G.supp (P.edges f) ∩ G.supp (P.edges g)).Nonempty :=
    ⟨v,mem_inter.mpr ⟨(G.mem_supp _ _).mpr ⟨e,x,hv⟩,(G.mem_supp _ _).mpr ⟨e,y,hv⟩⟩⟩
  rw [P.simple_length hs,P.simple_length ht]
  exact (pair_span H hs ht (P.distinct H hf hg ne) touch).2.2.2

theorem short_neighbors (H : G.Sparse 16) {f g : F}
    (hf : P.len f ≤ 8) (ne : f ≠ g) (shared : (P.edges f ∩ P.edges g).Nonempty) :
    12 ≤ P.len g := by
  by_contra lt
  have cap := P.overlap H (by omega : P.len f ≤ 16) (by omega : P.len g ≤ 16) ne shared
  have pos := Finset.card_pos.mpr shared
  obtain ⟨k,hk⟩ := (P.face_size g).2
  change P.len g = 2*k at hk
  omega





end Polygonal
end Surface.Graph
end

-- SurfaceLink.lean
section



namespace Surface.Graph.Polygonal
open Finset

set_option maxHeartbeats 1300000

variable {V E F : Type} [DecidableEq V] [DecidableEq E] [DecidableEq F]
    [Fintype E] [Fintype F] {G : Graph V E} (P : G.Polygonal F)

/-- Each edge has exactly two sides even on a nonorientable surface. -/
theorem third_side {a b c : F} {e : E}
    (ha : e ∈ P.edges a) (hb : e ∈ P.edges b) (hc : e ∈ P.edges c)
    (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) : False := by
  have le : ∑ f ∈ ({a,b,c} : Finset F), P.uses f e ≤ ∑ f, P.uses f e :=
    sum_le_sum_of_subset (subset_univ _)
  rw [sum_insert (by simp [ab,ac]),sum_pair bc,P.twice] at le
  rw [P.mem_edges] at ha hb hc
  omega

/-- Two long faces meeting an octagon use disjoint octagon edges. -/
theorem different_contacts {a b c : F} {R S : Finset E}
    (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c)
    (hr : R ⊆ P.edges a ∩ P.edges b) (hs : S ⊆ P.edges a ∩ P.edges c) :
    Disjoint R S := by
  rw [disjoint_left]
  intro e er es
  have ⟨ea,eb⟩ := mem_inter.mp (hr er)
  have ec := (mem_inter.mp (hs es)).2
  exact P.third_side ea eb ec ab ac bc

theorem complete_octagon {f b c : F} {R S : Finset E} {x y z : V}
    (H : G.Sparse 16) (len : P.len f = 8)
    (fb : f ≠ b) (fc : f ≠ c) (bc : b ≠ c)
    (hr : R ⊆ P.edges f ∩ P.edges b) (hs : S ⊆ P.edges f ∩ P.edges c)
    (r4 : R.card = 4) (s4 : S.card = 4) (p : G.Arc R x y) (q : G.Arc S x z) :
    y = z := by
  have dis := P.different_contacts fb fc bc hr hs
  have hf := P.short_circuit H (f := f) (by omega)
  have h := P.simple_length hf
  have sub : R ∪ S ⊆ P.edges f :=
    union_subset (hr.trans inter_subset_left) (hs.trans inter_subset_left)
  have eq := Finset.eq_of_subset_of_card_le sub (by
    rw [card_union_eq_card_add_card.mpr dis]
    omega)
  exact complementary_end hf p q eq dis

theorem active_A_impossible (H : G.Sparse 16)
    {d f g : F} {R S : Finset E} {x y : V}
    (len : P.len d = 10) (d1 : d ≠ f) (d2 : d ≠ g) (fg : f ≠ g)
    (hr : R ⊆ P.edges d ∩ P.edges f) (hs : S ⊆ P.edges g)
    (r4 : R.card = 4) (s4 : S.card = 4) (p : G.Arc R x y) (q : G.Arc S x y) :
    False := by
  have hd := P.short_circuit H (f := d) (by omega)
  have hl : (P.edges d).card = 10 := (P.simple_length hd).symm.trans len
  have eq := active_A_connector H hd hl p q (hr.trans inter_subset_left) r4 s4
  obtain ⟨e,he⟩ := card_pos.mp (show 0 < R.card by omega)
  have ⟨ed,ef⟩ := mem_inter.mp (hr he)
  have eg := hs (eq ▸ he)
  exact P.third_side ed ef eg d1 d2 fg

/-- At a trivalent vertex each pair of edges delimits a sector. The
argument uses the two side counts and uniqueness of that pair. -/
theorem cubic_sector {v : V} {e t : E} (deg : G.deg univ v = 3)
    (he : v ∈ G.ends e) (ht : v ∈ G.ends t) (ne : e ≠ t) :
    ∃ f, 0 < P.angle f v e t := by
  let star := G.edgeStar univ v
  have em : e ∈ star := mem_filter.mpr ⟨mem_univ _,he⟩
  have tm : t ∈ star := mem_filter.mpr ⟨mem_univ _,ht⟩
  have tm' : t ∈ star.erase e := mem_erase.mpr ⟨Ne.symm ne,tm⟩
  have count : ((star.erase e).erase t).card = 1 := by
    rw [card_erase_of_mem tm',card_erase_of_mem em]
    change star.card = 3 at deg
    omega
  obtain ⟨x,only⟩ := card_eq_one.mp count
  by_contra no
  have row (f : F) : P.angle f v e x = P.uses f e := by
    rw [← P.rows f v e he]
    symm
    apply Finset.sum_eq_single_of_mem x (mem_univ _)
    intro u _ nx
    by_contra nz
    have h : 0 < P.angle f v e u := by omega
    have ⟨hu,nu⟩ := P.adjacent h
    have uh : u ∈ star := mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hu).2⟩
    have nt : u ≠ t := by
      intro eq
      subst u
      exact no ⟨f,h⟩
    have ux : u ∈ (star.erase e).erase t :=
      mem_erase.mpr ⟨nt,mem_erase.mpr ⟨Ne.symm nu,uh⟩⟩
    rw [only,mem_singleton] at ux
    contradiction
  have full := P.unique v e x deg.ge
  simp only [row,P.twice] at full
  omega

/-- The third long face across a full path at a cubic endpoint is the
one between the two remaining darts. -/
theorem cubic_transfer {v : V} {e t u : E} {f g : F}
    (deg : G.deg univ v = 3) (he : v ∈ G.ends e) (hu : v ∈ G.ends u)
    (ne : e ≠ u) (nt : u ≠ t)
    (a : 0 < P.angle f v e t)
    (b : e ∈ P.edges g) (fg : f ≠ g)
    (unique : P.uses f e = 1) :
    0 < P.angle g v e u := by
  obtain ⟨r,k⟩ := P.cubic_sector deg he hu ne
  have hf : e ∈ P.edges f := P.mem_edges.mpr (by omega)
  have hr := (mem_filter.mp (P.adjacent (show 0 < P.angle r v u e by
    rw [P.symmetry]; exact k)).1).1
  by_cases eq : r = g
  · subst r
    exact k
  by_cases fr : f = r
  · subst r
    have le : ∑ d ∈ ({u,t} : Finset E), P.angle f v e d ≤ ∑ d, P.angle f v e d :=
      sum_le_sum_of_subset (subset_univ _)
    rw [sum_pair nt,P.rows f v e he] at le
    omega
  exact False.elim (P.third_side hf b hr fg fr (Ne.symm eq))




end Surface.Graph.Polygonal
end

-- SurfaceLedger.lean
section




namespace Surface

set_option maxHeartbeats 2000000

/-- A face description carries the actual lengths and multiplicities.
Only M and A can receive a nonzero claim. The receipt type below
checks the individual prices and split payments. -/
inductive Description : Int → Int → Int → Account → Prop where
  | empty12 (bs : List Block) (w : Int)
      (h : ∀ b ∈ bs, b.short) (size : total bs Block.size = 12)
      (internal : w ≤ total bs Block.wt ∨ w ≤ 12) :
      Description 12 0 0 ⟨24,w,0,total bs Block.fours,0,0⟩
  | oct12 (as : List Gap) (z x w : Int)
      (h : ∀ a ∈ as, Gap12 a) (nz : as ≠ []) (hz : 0 ≤ z) (hx : 0 ≤ x)
      (oneMark : total as Gap.marks ≤ as.length) (parts : (as.length : Int) = z+x)
      (size : total as Gap.g+z+2*x = 12) (mass : w ≤ 2*x+total as Gap.w)
      : Description 12 0 (z+2*x)
        ⟨24-3*(z+2*x),w,x,total as Gap.y,total as Gap.pay,0⟩
  | emptyLong (d w : Int) (size : 14 ≤ d) (ordinary : w ≤ 2*d) :
      Description d 0 0 (longAccount d 0 0 w 0 0 0)
  | oct14 (as : List Gap) (o w need : Int)
      (h : ∀ a ∈ as, Gap14 a) (many : 2 ≤ as.length)
      (oneMark : total as Gap.marks ≤ as.length)
      (clear : as.length = 2 → o = 8 → total as Gap.marks = 0)
      (runs : o ≤ 4*(as.length : Int)) (size : total as Gap.g+o = 14)
      (mass : w ≤ 2*(o-(as.length : Int))+total as Gap.w)
      (claim : (Aword as o w ∧ need = 6) ∨ (¬ Aword as o w ∧ need = 0)) :
      Description 14 0 o ⟨48-3*o,w,0,0,total as Gap.pay,need⟩
  | frame (ps : List Piece) (d pay relay need : Int) (frame : LongFrame ps d pay relay)
      (claim : (Mword d (total ps Piece.hex) (total ps Piece.oct) (total ps Piece.weight) ∧ need = 4) ∨
        (¬ Mword d (total ps Piece.hex) (total ps Piece.oct) (total ps Piece.weight) ∧ need = 0)) :
      Description d (total ps Piece.hex) (total ps Piece.oct)
        (longAccount d (total ps Piece.hex) (total ps Piece.oct) (total ps Piece.weight) pay relay need)

theorem adjust {u w x y price n m : Int} (h : Balanced ⟨u,w,x,y,price,n⟩) (le : n ≤ m) :
    Balanced ⟨u,w,x,y,price,m⟩ := by
  obtain ⟨a,b,c,d⟩ := h
  constructor <;> dsimp at * <;> omega

theorem description_balance {d h o : Int} {a : Account} (hd : Description d h o a) :
    Balanced a ∧ a.u = 12*(d-10)-8*h-3*o := by
  constructor
  · cases hd with
    | empty12 bs w h size internal => exact twelve_noO bs w h size internal
    | oct12 as z x w h nz hz hx oneMark parts size mass =>
      exact twelve_O as z x w h nz hz hx oneMark parts size mass
    | emptyLong d w size ordinary => exact plain_long d w size ordinary
    | oct14 as o w need h many oneMark clear runs size mass claim =>
      rcases fourteen_O as o w h many oneMark clear runs size mass with b|⟨k,b⟩
      · exact adjust b (by rcases claim with h|h <;> omega)
      · exact adjust b (by rcases claim with h|h; omega; exact False.elim (h.1 k))
    | frame ps d pay relay need frame claim =>
      rcases long_frame ps d pay relay frame with b|⟨k,b⟩
      · exact adjust b (by rcases claim with h|h <;> omega)
      · exact adjust b (by rcases claim with h|h; omega; exact False.elim (h.1 k))
  · cases hd <;> dsimp [longAccount]

/-- Payments are recorded individually. A split M issues two requests.
Only an active A may need a payment at a D-to-D switch. -/
inductive Receipts : Int → List Int → Prop where
  | none : Receipts 0 []
  | M : Receipts 4 [2,2]
  | A : Receipts 6 [6]
  | active (j k : Int) (x y : Bool) (hj : 1 ≤ j) (hk : 1 ≤ k)
      (fit : j+k ≤ 6 ∨ (j = 6 ∧ k = 6))
      (paid : 6 ≤ price j x + price k y) :
      Receipts 6 [price j x,price k y]
  | activeSwitch (x y : Bool) (discount : x = true ∨ y = true) :
      Receipts 6 ([price 3 x,price 3 y] ++ (if x then [2] else []) ++ (if y then [2] else []))

theorem active_assignment (j k : Int) (x y : Bool)
    (hj : 1 ≤ j) (hk : 1 ≤ k) (fit : j+k ≤ 6 ∨ (j = 6 ∧ k = 6)) :
    Receipts 6 [price j x,price k y] ∨
    (j = 3 ∧ k = 3 ∧ Receipts 6 ([price j x,price k y] ++ (if x then [2] else []) ++ (if y then [2] else []))) := by
  rcases active_decagon j k x y hj hk fit with paid|⟨rfl,rfl,disc,_⟩
  · exact Or.inl (.active j k x y hj hk fit paid)
  · exact Or.inr ⟨rfl,rfl,.activeSwitch x y disc⟩

theorem receipts_cover {n : Int} {xs : List Int} (h : Receipts n xs) : n ≤ xs.sum := by
  cases h with
  | none => decide
  | M => decide
  | A => decide
  | active j k x y hj hk fit paid => simpa using paid
  | activeSwitch x y h =>
    cases x <;> cases y <;> decide

inductive Slot where
  | unused | credit | small | twoSwitches | full

def Slot.paid : Slot → List Int
  | .unused | .credit => []
  | .small => [2]
  | .twoSwitches => [2,2]
  | .full => [6]

def Slot.credits : Slot → Int
  | .credit => 1
  | _ => 0

theorem slot_budget (xs : List Slot) :
    (xs.flatMap Slot.paid).sum + 6*total xs Slot.credits ≤ 6*(xs.length : Int) := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    cases a <;> simp only [List.flatMap_cons,List.sum_append,List.sum_cons,List.sum_nil,
      total_cons,Slot.paid,Slot.credits,List.length_cons,Int.natCast_add,Int.natCast_one] <;> omega

/-- Each vertex of degree two contributes one pair of half-units.
The first case gives both to the midpoint of a D-D path for s. -/
inductive Distribution : Int → Int → List Int → Prop where
  | decagons : Distribution 1 1 []
  | single : Distribution 1 0 [2]
  | both : Distribution 1 0 [1,1]
  | branch : Distribution 0 0 []

structure Node where
  star : Vertex
  slots : List Slot
  limit : (slots.length : Int) = star.slots
  midpoint : Int
  shares : List Int
  assignment : Distribution star.low midpoint shares

namespace Node

def degree (v : Node) := v.star.degree
def excess (v : Node) := v.star.excess
def credits (v : Node) := total v.slots Slot.credits
def paid (v : Node) := v.slots.flatMap Slot.paid

theorem ledger (vs : List Node) :
    6*(vs.length : Int)-2*total vs degree+2*total vs excess =
      2*total vs midpoint + (vs.flatMap shares).sum ∧
    (vs.flatMap paid).sum + 6*total vs credits ≤ 12*total vs excess ∧
    0 ≤ total vs credits := by
  induction vs with
  | nil => simp
  | cons v vs ih =>
    obtain ⟨eq,bound⟩ := v.star.single
    have lim := v.limit
    have p := slot_budget v.slots
    have dist : 2*v.star.low = 2*v.midpoint+v.shares.sum := by
      have hd := v.assignment
      generalize v.star.low = k at hd ⊢
      generalize v.midpoint = x at hd ⊢
      generalize v.shares = s at hd ⊢
      cases hd <;> decide
    have nc : 0 ≤ total v.slots Slot.credits := by
      have aux (zs : List Slot) : 0 ≤ total zs Slot.credits := by
        induction zs with
        | nil => simp
        | cons a zs h => cases a <;> simp [Slot.credits] <;> omega
      apply aux
    simp only [List.flatMap_cons,List.sum_append,total_cons,List.length_cons,Int.natCast_add,
      Int.natCast_one]
    change 2*v.star.low = 2*v.midpoint+v.shares.sum at dist
    have d1 : v.degree = v.star.degree := rfl
    have d2 : v.excess = v.star.excess := rfl
    have d3 : v.credits = total v.slots Slot.credits := rfl
    have d4 : v.paid = v.slots.flatMap Slot.paid := rfl
    rw [d1,d2,d3,d4]
    omega

end Node

structure LongFace where
  d : Int
  h : Int
  o : Int
  account : Account
  descr : Description d h o account
  outgoing : List Int
  incoming : List Int
  shares : List Int
  credits : Int
  price : outgoing.sum = account.pay
  receipts : Receipts account.need incoming
  received : shares.sum = account.w + credits

namespace LongFace

def ticks (a : LongFace) := a.account.u
def twos (a : LongFace) := a.account.x
def fours (a : LongFace) := a.account.y

theorem ledger (fs : List LongFace) :
    0 ≤ total fs ticks ∧
    total fs ticks = 12*total fs d-120*(fs.length : Int)-8*total fs h-3*total fs o ∧
    6*(fs.flatMap shares).sum-6*total fs credits+(fs.flatMap outgoing).sum ≤
       4*total fs ticks+10*total fs twos+4*total fs fours+(fs.flatMap incoming).sum ∧
    12*(fs.flatMap shares).sum-12*total fs credits ≤ 9*total fs ticks+18*total fs twos ∧
    6*(fs.flatMap shares).sum-6*total fs credits ≤ 9*total fs ticks := by
  induction fs with
  | nil => simp
  | cons a fs ih =>
    obtain ⟨⟨np,b4,b45,b9⟩,u⟩ := description_balance a.descr
    have k := a.received
    have p := a.price
    have q := receipts_cover a.receipts
    simp only [List.flatMap_cons,List.sum_append,total_cons,List.length_cons,
      Int.natCast_add,Int.natCast_one]
    have e1 : a.ticks = a.account.u := rfl
    have e2 : a.twos = a.account.x := rfl
    have e3 : a.fours = a.account.y := rfl
    rw [e1,e2,e3]
    omega

end LongFace

/-- These permutations match the actual shares and transfers. A credit
and a cash payment occupy separate slots at the vertex. -/
structure Routing (vs : List Node) (fs : List LongFace) : Prop where
  shares : (vs.flatMap Node.shares).Perm (fs.flatMap LongFace.shares)
  transfer : (vs.flatMap Node.paid ++ fs.flatMap LongFace.outgoing).Perm
    (fs.flatMap LongFace.incoming)
  credits : total vs Node.credits = total fs LongFace.credits

def Endpoints (n m chi s t r : Int) : Prop :=
  0 ≤ 10*n-8*m-10*chi ∧
  180*m+240*chi ≤ 222*n+6*s+5*t+2*r ∧
  136*m+180*chi ≤ 168*n+4*s+3*t ∧
  70*m+90*chi ≤ 87*n+s

theorem account_endpoints (vs : List Node) (fs : List LongFace)
    (n m chi s t r H O D : Int) (routed : Routing vs fs)
    (vertices : n = vs.length) (degrees : total vs Node.degree = 2*m)
    (euler : n-m+H+O+D+(fs.length : Int) = chi)
    (twice : 6*H+8*O+10*D+total fs LongFace.d = 2*m)
    (hex : total fs LongFace.h = 6*H) (oct : total fs LongFace.o = 8*O)
    (midpoints : total vs Node.midpoint ≤ s)
    (pairs : total fs LongFace.twos ≤ t) (quads : total fs LongFace.fours ≤ r) :
    Endpoints n m chi s t r := by
  obtain ⟨v1,v2,v3⟩ := Node.ledger vs
  obtain ⟨f1,f2,f3,f4,f5⟩ := LongFace.ledger fs
  have m1 := routed.shares.sum_eq
  have m2 := routed.transfer.sum_eq
  have m3 := routed.credits
  rw [List.sum_append] at m2
  have nonneg : 0 ≤ (vs.flatMap Node.paid).sum := by
    have aux (us : List Slot) : 0 ≤ (us.flatMap Slot.paid).sum := by
      induction us with
      | nil => simp
      | cons a us ih =>
        cases a <;> simp only [List.flatMap_cons,List.sum_append,Slot.paid,
          List.sum_cons,List.sum_nil] <;> omega
    have add (ws : List Node) : 0 ≤ (ws.flatMap Node.paid).sum := by
      induction ws with
      | nil => simp
      | cons v ws ih =>
        rw [List.flatMap_cons,List.sum_append]
        exact add_nonneg (aux v.slots) ih
    apply add
  have u : total fs LongFace.ticks = 12*(10*n-8*m-10*chi) := by omega
  unfold Endpoints
  omega



end Surface
end

-- SurfaceBridge.lean
section


namespace Surface

namespace Graph

open Finset

variable {V E : Type} [DecidableEq V] [DecidableEq E]

/-- A unit of a marked copy is a pair of circuit edge sets. The only
multiplicity condition is distinctness of the unordered pair of circuits.
Uniqueness inside the union is proved from H. -/
structure Choices (G : Graph V E) (a b c : ℕ) (k : Int) where
  left : Fin k.toNat → Finset E
  right : Fin k.toNat → Finset E
  contact : ∀ i, G.ContactPair a b c (left i) (right i)
  nodup : ∀ i j, ((left i = left j ∧ right i = right j) ∨
        (left i = right j ∧ right i = left j)) → i = j

noncomputable def copies (G : Graph V E) (a b c : ℕ) : Int :=
  (Nat.card {s : Finset E // G.HasTheta a b c s} : Int)

theorem choices_bound [Fintype E] {G : Graph V E} {a b c : ℕ} {k : Int}
    (choices : G.Choices a b c k) (H : G.Sparse 16)
    (size : a+b+c=18) (left : a+b ≤ 12) (right : a+c ≤ 12)
    (tot : 2*a+b+c ≤ 22) : k ≤ G.copies a b c := by
  let f : Fin k.toNat → {s : Finset E // G.HasTheta a b c s} := fun i =>
    let p := choices.contact i
    ⟨choices.left i ∪ choices.right i,
      theta_of_contact H p.left p.right p.distinct p.common
        (Finset.Subset.refl _) p.overlap p.length1 p.length2 size⟩
  have inj : Function.Injective f := by
    intro i j e
    have same : choices.left i ∪ choices.right i = choices.left j ∪ choices.right j :=
      congrArg Subtype.val e
    exact choices.nodup i j
      (contact_injection H (choices.contact i) (choices.contact j) size left right tot same)
  have hc := Nat.card_le_card_of_injective f inj
  rw [Nat.card_fin] at hc
  unfold copies
  omega

end Graph

open Finset

variable {V E : Type} [DecidableEq V] [DecidableEq E] [Fintype E]

/-- A discharging certificate for a fixed graph. This type retains the face
words, sector stars, payments and choices. It is not a proof that every
embedding yields such a certificate. -/
structure Certificate (G : Graph V E) (chi : Int) where
  vs : List Node
  fs : List LongFace
  H : Nat
  O : Nat
  D : Nat
  routing : Routing vs fs
  vertices : (vs.length : Int) = (G.supp univ).card
  degrees : total vs Node.degree = (∑ v ∈ G.supp univ, G.deg univ v : Nat)
  euler : (vs.length : Int)-(Fintype.card E : Int)+H+O+D+(fs.length : Int) = chi
  sides : 6*(H : Int)+8*O+10*D+total fs LongFace.d = 2*(Fintype.card E : Int)
  hex : total fs LongFace.h = 6*(H : Int)
  oct : total fs LongFace.o = 8*(O : Int)
  mid : G.Choices 2 8 8 (total vs Node.midpoint)
  dbl : G.Choices 2 6 10 (total fs LongFace.twos)
  quad : G.Choices 4 6 8 (total fs LongFace.fours)

theorem certified_endpoints {G : Graph V E} {chi : Int} (H : G.Sparse 16)
    (pack : Certificate G chi) :
    Endpoints ((G.supp univ).card : Int) (Fintype.card E : Int) chi
      (G.copies 2 8 8) (G.copies 2 6 10) (G.copies 4 6 8) := by
  have d := pack.degrees
  rw [G.handshake,Finset.card_univ] at d
  push_cast at d
  have e := pack.euler
  rw [pack.vertices] at e
  exact account_endpoints pack.vs pack.fs _ _ _ _ _ _ pack.H pack.O pack.D
    pack.routing pack.vertices.symm d e pack.sides pack.hex pack.oct
    (Graph.choices_bound pack.mid H (by decide) (by decide) (by decide) (by decide))
    (Graph.choices_bound pack.dbl H (by decide) (by decide) (by decide) (by decide))
    (Graph.choices_bound pack.quad H (by decide) (by decide) (by decide) (by decide))

theorem certified_q_free {G : Graph V E} {chi : Int} (H : G.Sparse 16)
    (pack : Certificate G chi) :
    180*(Fintype.card E : Int) + 240*chi ≤
      222*((G.supp univ).card : Int) + 6*G.copies 2 8 8 +
        5*G.copies 2 6 10 + 2*G.copies 4 6 8 :=
  (certified_endpoints H pack).2.1





end Surface
end

-- SurfaceShort.lean
section



namespace Surface.Graph

open Finset

set_option maxHeartbeats 1200000

variable {V E F : Type} [DecidableEq V] [DecidableEq E] [DecidableEq F] [Fintype E] [Fintype F]
variable (G : Graph V E)

/-- The star of a vertex of degree two is a two-edge path. Simplicity
is used to rule out two parallel edges with the same two endpoints. -/
theorem low_path {v : V} (h : G.deg univ v = 2) : G.Path (G.edgeStar univ v) := by
  have hc : (G.edgeStar univ v).card = 2 := h
  have base : ∀ e ∈ G.edgeStar univ v, v ∈ G.ends e :=
    fun _ he => (mem_filter.mp he).2
  constructor
  · exact card_pos.mp (by omega)
  · intro t sub nz
    obtain ⟨e,he⟩ := nz
    obtain ⟨f,hf⟩ := Finset.sdiff_nonempty.mpr sub.2
    exact ⟨v,(G.mem_supp _ _).mpr ⟨e,he,base e (sub.1 he)⟩,
      (G.mem_supp _ _).mpr ⟨f,hf,base f (mem_sdiff.mp hf).1⟩⟩
  · intro x _
    exact (card_filter_le _ _).trans hc.le
  · obtain ⟨e,t,ne,eq⟩ := Finset.card_eq_two.mp hc
    have et : G.ends e ≠ G.ends t := fun a => ne (G.simple a)
    have m : v ∈ G.ends e ∩ G.ends t := mem_inter.mpr
      ⟨base e (by simp [eq]),base t (by simp [eq])⟩
    have pos := Finset.card_pos.mpr (show (G.ends e ∩ G.ends t).Nonempty from ⟨v,m⟩)
    have lt : (G.ends e ∩ G.ends t).card < 2 := by
      by_contra bad
      have a : G.ends e ∩ G.ends t = G.ends e :=
        eq_of_subset_of_card_le inter_subset_left (by rw [G.two]; omega)
      have b : G.ends e ∩ G.ends t = G.ends t :=
        eq_of_subset_of_card_le inter_subset_right (by rw [G.two]; omega)
      exact et (a.symm.trans b)
    have count := card_union_add_card_inter (G.ends e) (G.ends t)
    rw [G.two,G.two] at count
    have su : G.supp {e,t} = G.ends e ∪ G.ends t := by ext x; simp [mem_supp]
    rw [hc,eq,su]
    omega

theorem star_injective {v w : V} (h : G.deg univ v = 2)
    (same : G.edgeStar univ v = G.edgeStar univ w) : v = w := by
  by_contra ne
  obtain ⟨e,t,distinct,eq⟩ := Finset.card_eq_two.mp (show (G.edgeStar univ v).card = 2 from h)
  have edges : ∀ a ∈ G.edgeStar univ v, G.ends a = {v,w} := by
    intro a ha
    have hv := (mem_filter.mp ha).2
    rw [same] at ha
    have hw := (mem_filter.mp ha).2
    symm
    apply eq_of_subset_of_card_le
    · intro x hx
      simp at hx
      rcases hx with rfl|rfl <;> assumption
    · simp [G.two,ne]
  exact distinct (G.simple ((edges e (by simp [eq])).trans (edges t (by simp [eq])).symm))

variable {G} (P : G.Polygonal F)

namespace Polygonal

def noLong (v : V) : Prop :=
  G.deg univ v = 2 ∧ ∀ f, v ∈ G.supp (P.edges f) → P.len f ≤ 10

theorem low_star {v : V} (h : G.deg univ v = 2) {f : F}
    (hv : v ∈ G.supp (P.edges f)) : G.edgeStar univ v ⊆ P.edges f := by
  have h1 := P.lower f v hv
  have sub : G.edgeStar (P.edges f) v ⊆ G.edgeStar univ v := by
    intro e he
    exact mem_filter.mpr ⟨mem_univ e,(mem_filter.mp he).2⟩
  have eq := Finset.eq_of_subset_of_card_le sub (h.le.trans h1)
  rw [← eq]
  exact Finset.filter_subset _ _

theorem two_short (H : G.Sparse 16) {v : V} (small : P.noLong v) :
    ∃ f g, f ≠ g ∧ v ∈ G.supp (P.edges f) ∧ v ∈ G.supp (P.edges g) := by
  have path := G.low_path small.1
  obtain ⟨e,he⟩ := path.nonempty
  have ve := (mem_filter.mp he).2
  have eq := P.twice e
  have hf : ∃ f, 0 < P.uses f e := by
    by_contra no
    have z : ∀ f, P.uses f e = 0 := by
      intro f
      have h0 : ¬ 0 < P.uses f e := fun x => no ⟨f,x⟩
      omega
    simp [z] at eq
  obtain ⟨f,hf⟩ := hf
  have vf := (G.mem_supp v _).mpr ⟨e,P.mem_edges.mpr hf,ve⟩
  have len := small.2 f vf
  have one := P.simple_uses (P.short_circuit H (f := f) (by omega)) e (P.mem_edges.mpr hf)
  have hg : ∃ g, f ≠ g ∧ 0 < P.uses g e := by
    by_contra no
    have s : ∑ g, P.uses g e = P.uses f e := by
      apply Finset.sum_eq_single_of_mem f (mem_univ _)
      intro g _ ne
      have hn : ¬ 0 < P.uses g e := fun h => no ⟨g,Ne.symm ne,h⟩
      omega
    omega
  obtain ⟨g,ne,hg⟩ := hg
  exact ⟨f,g,ne,vf,(G.mem_supp v _).mpr ⟨e,P.mem_edges.mpr hg,ve⟩⟩

theorem decagons (H : G.Sparse 16) {v : V} (small : P.noLong v) :
    ∃ f g, P.len f = 10 ∧ P.len g = 10 ∧
      P.edges f ∩ P.edges g = G.edgeStar univ v ∧
      G.ContactPair 2 8 8 (P.edges f) (P.edges g) := by
  obtain ⟨f,g,ne,hf,hg⟩ := P.two_short H small
  have l := small.2 f hf
  have r := small.2 g hg
  have hs := P.short_circuit H (f := f) (by omega)
  have ht := P.short_circuit H (f := g) (by omega)
  have ds := P.distinct H (f := f) (g := g) (by omega) (by omega) ne
  have sub : G.edgeStar univ v ⊆ P.edges f ∩ P.edges g := by
    intro e he
    exact mem_inter.mpr ⟨P.low_star small.1 hf he,P.low_star small.1 hg he⟩
  have m : (G.edgeStar univ v).card = 2 := small.1
  have cap := card_le_card sub
  have span := (pair_span H hs ht ds ⟨v,mem_inter.mpr ⟨hf,hg⟩⟩).2.2.2
  have ef := P.simple_length hs
  have eg := P.simple_length ht
  have eq := (Finset.eq_of_subset_of_card_le sub (by omega)).symm
  exact ⟨f,g,by omega,by omega,eq,hs,ht,ds,by omega,by omega,
    by rw [eq]; exact G.low_path small.1,by omega⟩

theorem noLong_le_s [Fintype V] (H : G.Sparse 16) :
    (Nat.card {v // P.noLong v} : Int) ≤ G.copies 2 8 8 := by
  classical
  choose f g cf cg star pairs using fun v : {v // P.noLong v} => P.decagons H v.property
  let inj : {v // P.noLong v} → {u : Finset E // G.HasTheta 2 8 8 u} :=
    fun v => ⟨P.edges (f v) ∪ P.edges (g v),
      theta_of_contact H (pairs v).left (pairs v).right (pairs v).distinct (pairs v).common
        (Finset.Subset.refl _) (pairs v).overlap (pairs v).length1 (pairs v).length2 (by decide)⟩
  have hinj : Function.Injective inj := by
    intro x y e
    have same : P.edges (f x) ∪ P.edges (g x) = P.edges (f y) ∪ P.edges (g y) :=
      congrArg Subtype.val e
    apply Subtype.ext
    apply G.star_injective x.property.1
    rw [← star x,← star y]
    rcases contact_injection H (pairs x) (pairs y) (by decide) (by decide)
        (by decide) (by decide) same with ⟨s,t⟩|⟨s,t⟩
    · rw [s,t]
    rw [s,t,inter_comm]
  have count := Nat.card_le_card_of_injective inj hinj
  unfold copies
  omega

theorem neighbor_long {f : F} (H : G.Sparse 16) (hf : P.len f ≤ 8) {e : E}
    (he : e ∈ P.edges f) :
    ∑ g, (if 12 ≤ P.len g then P.uses g e else 0) = 1 := by
  have hf' := P.short_circuit H (f := f) (by omega)
  have one := P.simple_uses hf' e he
  have h : ∑ g, (if 12 ≤ P.len g then 0 else P.uses g e) = 1 := by
    rw [Finset.sum_eq_single_of_mem f (mem_univ _)]
    · simpa [show ¬ 12 ≤ P.len f by omega] using one
    intro g _ ne
    split
    · rfl
    by_contra bad
    have hg := P.mem_edges.mpr (show 0 < P.uses g e by omega)
    have := P.short_neighbors H hf (Ne.symm ne) ⟨e,mem_inter.mpr ⟨he,hg⟩⟩
    omega
  have total :
      (∑ g, if 12 ≤ P.len g then P.uses g e else 0) +
      (∑ g, if 12 ≤ P.len g then 0 else P.uses g e) = 2 := by
    rw [← Finset.sum_add_distrib,← P.twice e]
    apply Finset.sum_congr rfl
    intro g _
    split <;> omega
  omega

theorem twelve_pair (H : G.Sparse 16) {f g : F} {u : Finset E}
    (hf : P.len f = 12)
    (len : (P.len g = 8 ∧ u.card = 2) ∨ (P.len g = 10 ∧ u.card = 4))
    (p : G.Path u) (shared : u ⊆ P.edges f ∩ P.edges g) :
    G.ContactPair u.card (P.len g-u.card) (12-u.card) (P.edges g) (P.edges f) := by
  have hf' := P.short_circuit H (f := f) (by omega)
  have hg' := P.short_circuit H (f := g) (by omega)
  have ne : g ≠ f := by intro eq; subst g; omega
  have distinct := P.distinct H (f := g) (g := f) (by omega) (by omega) ne
  have c := P.simple_length hf'
  have c' := P.simple_length hg'
  rw [inter_comm] at shared
  have eq := (saturates H hg' hf' distinct p shared (by omega)).1
  exact ⟨hg',hf',distinct,by omega,by omega,by rw [eq]; exact p,by rw [eq]⟩





end Polygonal
end Surface.Graph
end

-- SurfaceTotals.lean
section


namespace Surface.Graph.Polygonal
open Finset

set_option maxHeartbeats 1500000

variable {V E F : Type} [DecidableEq V] [DecidableEq E] [DecidableEq F]
    [Fintype E] [Fintype V] [Fintype F] {G : Graph V E} (P : G.Polygonal F)

def sizeClass (a : ℕ) : Finset F := univ.filter fun f => P.len f = a
def large : Finset F := univ.filter fun f => 12 ≤ P.len f
def opposite (a : ℕ) (f : F) : ℤ :=
  ∑ g ∈ P.sizeClass a, ∑ e ∈ P.edges g, (P.uses f e : ℤ)

omit [Fintype V] in
theorem cut_faces (p : F → ℤ) :
    ∑ f, p f = (∑ f ∈ P.sizeClass 6, p f) + (∑ f ∈ P.sizeClass 8, p f) +
       (∑ f ∈ P.sizeClass 10, p f) + (∑ f ∈ P.large, p f) := by
  simp only [sizeClass,large,sum_filter,← sum_add_distrib]
  apply sum_congr rfl
  intro f _
  have low : 6 ≤ P.len f := (P.face_size f).1
  obtain ⟨k,hk⟩ := (P.face_size f).2
  change P.len f = 2*k at hk
  split_ifs <;> omega

omit [Fintype V] in
theorem face_card :
    (Fintype.card F : ℤ) = ((P.sizeClass 6).card : ℤ) + (P.sizeClass 8).card +
      (P.sizeClass 10).card + P.large.card := by
  simpa using P.cut_faces (fun _ => 1)

omit [Fintype V] in
theorem class_count (a : ℕ) :
    ∑ f ∈ P.sizeClass a, (P.len f : ℤ) = (a:ℤ)*(P.sizeClass a).card := by
  calc
    _ = ∑ _f ∈ P.sizeClass a, (a:ℤ) := by
      apply sum_congr rfl
      intro f hf
      rw [show P.len f = a from (mem_filter.mp hf).2]
    _ = _ := by simp [mul_comm]

omit [Fintype V] in
theorem side_count :
    6*((P.sizeClass 6).card : ℤ)+8*(P.sizeClass 8).card+10*(P.sizeClass 10).card+
      (∑ f ∈ P.large, (P.len f : ℤ)) = 2*(Fintype.card E : ℤ) := by
  have h := P.cut_faces (fun f => (P.len f : ℤ))
  rw [P.class_count 6,P.class_count 8,P.class_count 10] at h
  have q : ∑ f, (P.len f : ℤ) = 2*(Fintype.card E : ℤ) := by exact_mod_cast P.total_sides
  omega

omit [Fintype V] in
theorem opposite_count (H : G.Sparse 16) (a : ℕ) (small : a ≤ 8) :
    ∑ f ∈ P.large, P.opposite a f = (a:ℤ)*(P.sizeClass a).card := by
  unfold opposite
  rw [sum_comm,← P.class_count]
  apply sum_congr rfl
  intro g hg
  have hlen : P.len g = a := (mem_filter.mp hg).2
  have short : P.len g ≤ 8 := hlen.le.trans small
  rw [sum_comm,P.simple_length (P.short_circuit H (f := g) (by omega))]
  calc
    _ = ∑ _e ∈ P.edges g, (1:ℤ) := by
      apply sum_congr rfl
      intro e he
      have h : ∑ f ∈ P.large, P.uses f e = 1 := by
        rw [large,sum_filter]
        exact P.neighbor_long H short he
      exact_mod_cast h
    _ = _ := by simp

/-- Only ordered pairs of actual face labels are marked. Their theta
edge sets need not be supplied. -/
structure Markers (a b c : ℕ) (count : ℤ) where
  first : Fin count.toNat → F
  second : Fin count.toNat → F
  common : Fin count.toNat → Finset E
  size1 : ∀ i, P.len (first i) = a+b
  size2 : ∀ i, P.len (second i) = a+c
  arc : ∀ i, G.Path (common i)
  length : ∀ i, (common i).card = a
  shared : ∀ i, common i ⊆ P.edges (first i) ∩ P.edges (second i)
  once : ∀ i j, first i = first j → second i = second j → i = j

omit [Fintype V] in
theorem marker_count (H : G.Sparse 16) {a b c : ℕ} {k : ℤ}
    (M : P.Markers a b c k) (total : a+b+c = 18) (asym : b < c)
    (limit : a+c ≤ 12) (small : 2*a+b+c ≤ 22) :
    k ≤ G.copies a b c := by
  have l (i) : P.len (M.first i) ≤ 16 := by have := M.size1 i; omega
  have r (i) : P.len (M.second i) ≤ 16 := by have := M.size2 i; omega
  have s (i) : (P.edges (M.first i)).card = a+b :=
    (P.simple_length (P.short_circuit H (l i))).symm.trans (M.size1 i)
  have t (i) : (P.edges (M.second i)).card = a+c :=
    (P.simple_length (P.short_circuit H (r i))).symm.trans (M.size2 i)
  have contact (i) : G.ContactPair a b c (P.edges (M.first i)) (P.edges (M.second i)) := by
    have x := s i
    have y := t i
    have z := M.length i
    have ne : P.edges (M.first i) ≠ P.edges (M.second i) := by
      intro h
      rw [h] at x
      omega
    have hs := P.short_circuit H (l i)
    have ht := P.short_circuit H (r i)
    have he := (saturates H hs ht ne (M.arc i) (M.shared i) (by omega)).1
    exact ⟨hs,ht,ne,x,y,by rw [he]; exact M.arc i,by rw [he]; exact z⟩
  apply Graph.choices_bound (a := a) (b := b) (c := c) _ H total (by omega) limit small
  refine ⟨fun i => P.edges (M.first i),fun i => P.edges (M.second i),contact,?_⟩
  intro i j h
  rcases h with ⟨x,y⟩|⟨x,_⟩
  · exact M.once i j
      (Classical.byContradiction fun h => P.distinct H (l i) (l j) h x)
      (Classical.byContradiction fun h => P.distinct H (r i) (r j) h y)
  have hx := s i
  have hy := t j
  rw [x] at hx
  omega

theorem total_map {α β : Type} (s : Finset α) (f : α → β) (v : β → ℤ) :
    total (s.toList.map f) v = ∑ a ∈ s, v (f a) := by
  simp only [total,List.map_map,Function.comp_def,Finset.sum_map_toList]

/-- Explicit local data that remain to be assembled on an arbitrary
polygonal map. All global counts are taken from the actual face and
vertex carriers of P. -/
structure Allocation where
  node : V → Node
  face : F → LongFace
  degree : ∀ v, (node v).degree = (G.deg univ v : ℤ)
  midpoint : ∀ v, (P.noLong v ∧ (node v).midpoint = 1) ∨
    (¬ P.noLong v ∧ (node v).midpoint = 0)
  size : ∀ f ∈ P.large, (face f).d = (P.len f : ℤ)
  hex : ∀ f ∈ P.large, (face f).h = P.opposite 6 f
  oct : ∀ f ∈ P.large, (face f).o = P.opposite 8 f
  trans : Routing (univ.toList.map node) (P.large.toList.map face)
  doubles : P.Markers 2 6 10 (total (P.large.toList.map face) LongFace.twos)
  fours : P.Markers 4 6 8 (total (P.large.toList.map face) LongFace.fours)

theorem under_allocation (H : G.Sparse 16) (occupied : G.supp univ = univ) (a : P.Allocation) :
    Endpoints (Fintype.card V : ℤ) (Fintype.card E : ℤ)
      ((Fintype.card V : ℤ)-Fintype.card E+Fintype.card F)
      (G.copies 2 8 8) (G.copies 2 6 10) (G.copies 4 6 8) := by
  classical
  apply account_endpoints (univ.toList.map a.node) (P.large.toList.map a.face)
      _ _ _ _ _ _ (P.sizeClass 6).card (P.sizeClass 8).card (P.sizeClass 10).card a.trans
  · simp
  · rw [total_map]
    simp only [a.degree]
    have h := G.handshake univ
    rw [occupied,Finset.card_univ] at h
    exact_mod_cast h
  · have h := P.face_card
    simp only [List.length_map,Finset.length_toList]
    omega
  · rw [total_map,Finset.sum_congr rfl a.size]
    exact P.side_count
  · rw [total_map,Finset.sum_congr rfl a.hex]
    exact P.opposite_count H 6 (by decide)
  · rw [total_map,Finset.sum_congr rfl a.oct]
    exact P.opposite_count H 8 (by decide)
  · rw [total_map]
    have eq : ∑ v, (a.node v).midpoint = ∑ v, (if P.noLong v then (1:ℤ) else 0) := by
      apply sum_congr rfl
      intro v _
      rcases a.midpoint v with ⟨h,k⟩|⟨h,k⟩ <;> simp [h,k]
    rw [eq]
    have h := P.noLong_le_s H
    rw [Nat.card_eq_fintype_card,Fintype.card_subtype] at h
    simpa using h
  · exact P.marker_count H a.doubles (by decide) (by decide) (by decide) (by decide)
  · exact P.marker_count H a.fours (by decide) (by decide) (by decide) (by decide)




end Surface.Graph.Polygonal
end

-- SurfaceParity.lean
section


/-!
The short-cycle test for the extremal construction. No connectedness,
orientability, or face assumptions are used. The proof avoids any
enumeration of arbitrary sets of seventeen vertices.
-/
namespace Surface.Graph
open Finset

set_option maxHeartbeats 1500000

variable {V E : Type} [DecidableEq V] [DecidableEq E]
variable (G : Graph V E)

def EvenSet (s : Finset E) := s.Nonempty ∧ ∀ v, G.deg s v % 2 = 0

def oddPositions (w : Finset V) (l : Finset E) := w.filter (fun v => G.deg l v % 2 = 1)

omit [DecidableEq E] in
theorem basepoint {s : Finset E} (h : s.Nonempty) : (G.supp s).Nonempty := by
  obtain ⟨e,he⟩ := h
  obtain ⟨v,hv⟩ := Finset.card_pos.mp (show 0 < (G.ends e).card by rw [G.two]; decide)
  exact ⟨v,(G.mem_supp _ _).mpr ⟨e,he,hv⟩⟩

theorem match_parity {L R : Finset E} {w : Finset V} {z : V}
    (left : G.supp L ⊆ w) (right : G.supp R ⊆ w)
    (ne : L ≠ R)
    (equal : G.oddPositions (w.erase z) L = G.oddPositions (w.erase z) R) :
    G.EvenSet (xorEdges L R) := by
  have nz : (xorEdges L R).Nonempty := by
    by_contra no
    apply ne
    ext e
    have h : e ∉ xorEdges L R := fun m => no ⟨e,m⟩
    simp only [xorEdges,mem_sdiff,mem_union,mem_inter] at h
    tauto
  have even : ∀ v, v ≠ z → G.deg (xorEdges L R) v % 2 = 0 := by
    intro v nv
    have parity : G.deg L v % 2 = 1 ↔ G.deg R v % 2 = 1 := by
      by_cases hw : v ∈ w
      · have hh : v ∈ G.oddPositions (w.erase z) L ↔ v ∈ G.oddPositions (w.erase z) R := by
          rw [equal]
        simpa [oddPositions,nv,hw] using hh
      · rw [G.outside (fun h => hw (left h)),G.outside (fun h => hw (right h))]
    have := G.xor_degrees L R v
    omega
  refine ⟨nz,?_⟩
  intro v
  by_cases nv : v = z
  · subst v
    by_cases hv : z ∈ G.supp (xorEdges L R)
    · have h : 2 ∣ ∑ v ∈ (G.supp (xorEdges L R)).erase z, G.deg (xorEdges L R) v := by
        exact Finset.dvd_sum (fun v h => Nat.dvd_of_mod_eq_zero (even v (mem_erase.mp h).1))
      have q := Finset.sum_erase_add _ (G.deg (xorEdges L R)) hv
      rw [G.handshake] at q
      omega
    · rw [G.outside hv]
  exact even v nv

theorem even_subset {s : Finset E} (nz : s.Nonempty) (bound : (G.supp s).card ≤ s.card) :
    ∃ t ⊆ s, G.EvenSet t := by
  obtain ⟨v,hv⟩ := G.basepoint nz
  let w := (G.supp s).erase v
  have lt : w.powerset.card < s.powerset.card := by
    have hn : w.card + 1 = (G.supp s).card := card_erase_add_one hv
    rw [card_powerset,card_powerset]
    exact pow_lt_pow_right₀ (by decide : (1:ℕ) < 2) (by omega)
  obtain ⟨l,hl,r,hr,ne,hh⟩ :=
    Finset.exists_ne_map_eq_of_card_lt_of_maps_to (f := G.oddPositions w) lt
      (fun _ _ => mem_powerset.mpr (filter_subset _ _))
  have sl := mem_powerset.mp hl
  have sr := mem_powerset.mp hr
  refine ⟨xorEdges l r,?_,G.match_parity (G.supp_mono sl) (G.supp_mono sr) ne hh⟩
  exact (show xorEdges l r ⊆ l ∪ r from sdiff_subset).trans (union_subset sl sr)

variable {G} {s t : Finset E}

theorem EvenSet.contains (h : G.EvenSet s) : ∃ a ⊆ s, G.Circuit a := by
  classical
  let T := s.powerset.filter G.EvenSet
  have ht : s ∈ T := mem_filter.mpr ⟨mem_powerset.mpr (Subset.rfl),h⟩
  obtain ⟨a,ha,small⟩ := T.exists_min_image Finset.card ⟨s,ht⟩
  obtain ⟨hs,he⟩ := mem_filter.mp ha
  have sub := mem_powerset.mp hs
  have least (b : Finset E) (hab : b ⊆ a) (eb : G.EvenSet b) : a.card ≤ b.card :=
    small b (mem_filter.mpr ⟨mem_powerset.mpr (hab.trans sub),eb⟩)
  have min (v) (hv : v ∈ G.supp a) : 2 ≤ G.deg a v := by
    have := (G.positive_iff a v).mpr hv
    have := he.2 v
    omega
  refine ⟨a,sub,he.1,?_,?_⟩
  · intro b proper ne
    by_contra no
    apply (Nat.not_le.mpr (card_lt_card proper)) (least b proper.1 ⟨ne,?_⟩)
    intro v
    by_cases hv : v ∈ G.supp b
    · have out : v ∉ G.supp (a \ b) := fun h => no ⟨v,hv,h⟩
      have same : G.edgeStar b v = G.edgeStar a v := by
        ext e
        simp only [edgeStar,mem_filter]
        exact ⟨fun h => ⟨proper.1 h.1,h.2⟩,fun h =>
          ⟨Classical.byContradiction (fun hn => out ((G.mem_supp _ _).mpr
            ⟨e,mem_sdiff.mpr ⟨h.1,hn⟩,h.2⟩)), h.2⟩⟩
      unfold deg
      rw [same]
      exact he.2 v
    · rw [G.outside hv]
  · intro v hv
    by_contra bad
    have high : ∑ _v ∈ G.supp a, 2 < ∑ v ∈ G.supp a, G.deg a v := by
      apply sum_lt_sum min
      exact ⟨v,hv,lt_of_le_of_ne (min v hv) (Ne.symm bad)⟩
    rw [G.handshake] at high
    simp only [sum_const,nsmul_eq_mul,Nat.cast_id] at high
    obtain ⟨e,mem⟩ := he.1
    have eq := card_erase_add_one mem
    have pos := Finset.card_pos.mpr (G.basepoint he.1)
    have le := card_le_card (G.supp_mono (erase_subset e a))
    obtain ⟨b,hb,ev⟩ := G.even_subset (s := a.erase e) (card_pos.mp (by omega)) (by omega)
    have := least b (hb.trans (erase_subset _ _)) ev
    have := card_le_card hb
    omega

theorem small_even (g : ℕ) (girth : ∀ c, G.Circuit c → g ≤ c.card)
    (h : G.EvenSet s) (le : s.card < 2*g) : G.Circuit s := by
  obtain ⟨a,sub,ca⟩ := h.contains
  by_cases eq : a = s
  · rw [← eq]
    exact ca
  have ne : (s \ a).Nonempty := sdiff_nonempty.mpr (fun h => eq (Subset.antisymm sub h))
  have hs : G.EvenSet (s \ a) := by
    refine ⟨ne,?_⟩
    intro v
    have aa : G.deg a v % 2 = 0 := by
      by_cases ha : v ∈ G.supp a
      · rw [ca.regular _ ha]
      rw [G.outside ha]
    have d := G.xor_degrees s a v
    rw [xorEdges,union_eq_left.mpr sub,inter_eq_right.mpr sub] at d
    have := h.2 v
    omega
  obtain ⟨b,sub',cb⟩ := hs.contains
  have := girth a ca
  have := girth b cb
  have := card_le_card sub'
  have := card_sdiff_add_card_eq_card sub
  omega

theorem xor_triangle {L R D : Finset E} :
    xorEdges (xorEdges L R) (xorEdges L D) = xorEdges R D := by
  ext e
  by_cases hl : e ∈ L <;> by_cases hr : e ∈ R <;> by_cases hd : e ∈ D <;>
    simp [xorEdges,hl,hr,hd]

theorem xor_card (a b : Finset E) :
    a.card+b.card+(xorEdges a b).card = 2*(a ∪ b).card := by
  have hu := card_union_add_card_inter a b
  have hi := card_sdiff_add_card_eq_card
    (show a ∩ b ⊆ a ∪ b from inter_subset_left.trans subset_union_left)
  unfold xorEdges
  omega

/-- Every edge set of positive excess contains a binary cycle space of
dimension at least two. The three nonzero vectors are the crucial witnesses. -/
theorem two_cycles (h : (G.supp s).card < s.card) :
    ∃ a b : Finset E, a ⊆ s ∧ b ⊆ s ∧ G.EvenSet a ∧ G.EvenSet b ∧ G.EvenSet (xorEdges a b) := by
  obtain ⟨v,hv⟩ := G.basepoint (show s.Nonempty from card_pos.mp (by omega))
  let w := (G.supp s).erase v
  have lt : w.powerset.card * 2 < s.powerset.card := by
    have hn : w.card + 1 = (G.supp s).card := card_erase_add_one hv
    rw [card_powerset,card_powerset,← pow_succ]
    exact pow_lt_pow_right₀ (by decide : (1:ℕ) < 2) (by omega)
  obtain ⟨y,_,hy⟩ := Finset.exists_lt_card_fiber_of_mul_lt_card_of_maps_to
    (f := G.oddPositions w) (s := s.powerset) (t := w.powerset)
    (fun _ _ => mem_powerset.mpr (filter_subset _ _)) lt
  obtain ⟨l,r,d,hl,hr,hd,p,q,u⟩ := two_lt_card_iff.mp hy
  simp only [mem_filter,mem_powerset] at hl hr hd
  have xl : xorEdges l r ⊆ s :=
    (show xorEdges l r ⊆ l ∪ r from sdiff_subset).trans (union_subset hl.1 hr.1)
  have xr : xorEdges l d ⊆ s :=
    (show xorEdges l d ⊆ l ∪ d from sdiff_subset).trans (union_subset hl.1 hd.1)
  refine ⟨_,_,xl,xr,?_,?_,?_⟩
  · exact G.match_parity (G.supp_mono hl.1) (G.supp_mono hr.1) p (hl.2.trans hr.2.symm)
  · exact G.match_parity (G.supp_mono hl.1) (G.supp_mono hd.1) q (hl.2.trans hd.2.symm)
  · rw [xor_triangle]
    exact G.match_parity (G.supp_mono hr.1) (G.supp_mono hd.1) u (hr.2.trans hd.2.symm)

theorem two_short {k g : ℕ} (girth : ∀ c, G.Circuit c → g ≤ c.card)
    (few : 2*(k+1) < g+28) (large : 13 < 2*g)
    (nv : (G.supp s).card ≤ k) (ex : (G.supp s).card < s.card) :
    ∃ a b : Finset E, G.Circuit a ∧ G.Circuit b ∧ a ≠ b ∧
      a.card ≤ 13 ∧ b.card ≤ 13 ∧ (a ∪ b).card ≤ k+1 ∧ (G.supp (a ∪ b)).card ≤ k ∧ a ∪ b ⊆ s := by
  obtain ⟨t,sub,size⟩ := exists_subset_card_eq (show (G.supp s).card+1 ≤ s.card by omega)
  have lt := card_le_card (G.supp_mono sub)
  obtain ⟨a,b,ha,hb,aa,bb,cc⟩ := two_cycles (G := G) (s := t) (by omega)
  let c := xorEdges a b
  have hc : c ⊆ t := (show c ⊆ a ∪ b from sdiff_subset).trans (union_subset ha hb)
  have ab : a ≠ b := by
    intro eq
    have := cc.1
    simp [eq,xorEdges] at this
  have ac : a ≠ c := by
    intro eq
    obtain ⟨e,he⟩ := bb.1
    have mem : e ∈ a ↔ e ∈ c := by rw [eq]
    simp [c,xorEdges,he] at mem
  have bc : b ≠ c := by
    intro eq
    obtain ⟨e,he⟩ := aa.1
    have mem : e ∈ b ↔ e ∈ c := by rw [eq]
    simp [c,xorEdges,he] at mem
  have min (r : Finset E) (hr : G.EvenSet r) : g ≤ r.card := by
    obtain ⟨w,hw,cw⟩ := hr.contains
    exact (girth w cw).trans (card_le_card hw)
  have ma := min a aa
  have mb := min b bb
  have mc := min c cc
  have count : a.card+b.card+c.card = 2*(a ∪ b).card := xor_card a b
  have both (x y : Finset E) (hx : x ⊆ t) (hy : y ⊆ t) :
      (x ∪ y).card ≤ k+1 ∧ (G.supp (x ∪ y)).card ≤ k ∧ x ∪ y ⊆ s :=
    ⟨(card_le_card (union_subset hx hy)).trans (by omega),
      (card_le_card (G.supp_mono ((union_subset hx hy).trans sub))).trans nv,(union_subset hx hy).trans sub⟩
  have cap := (both a b ha hb).1
  have cases' : (a.card ≤ 13 ∧ b.card ≤ 13) ∨ (a.card ≤ 13 ∧ c.card ≤ 13) ∨
      (b.card ≤ 13 ∧ c.card ≤ 13) := by omega
  rcases cases' with ⟨x,y⟩|⟨x,y⟩|⟨x,y⟩
  · exact ⟨a,b,small_even g girth aa (by omega),small_even g girth bb (by omega),
      ab,x,y,both a b ha hb⟩
  · exact ⟨a,c,small_even g girth aa (by omega),small_even g girth cc (by omega),
      ac,x,y,both a c ha hc⟩
  · exact ⟨b,c,small_even g girth bb (by omega),small_even g girth cc (by omega),
      bc,x,y,both b c hb hc⟩

theorem sparse17 (girth : ∀ c, G.Circuit c → 10 ≤ c.card)
    (short : ∀ a b, G.Circuit a → G.Circuit b → a ≠ b → a.card ≤ 13 → b.card ≤ 13 →
      (a ∩ b).card + 19 ≤ a.card+b.card) : G.Sparse 17 := by
  intro s nv
  by_contra bad
  obtain ⟨a,b,ca,cb,ab,x,y,bound,_⟩ := two_short girth (by decide) (by decide) nv (by omega)
  have := short a b ca cb ab x y
  have := card_union_add_card_inter a b
  omega




end Surface.Graph
end

-- SurfaceEquivalence.lean
section

namespace Surface.Graph
open Finset
set_option maxHeartbeats 750000

variable {V E : Type} [DecidableEq V] [DecidableEq E] (G : Graph V E)

/-- Every connected subgraph on at most k vertices has at most one cycle.
All subgraphs are selected by edge sets, so chords need not be included. -/
def OneCycle (k : ℕ) : Prop :=
  ∀ s : Finset E, G.Joined s → (G.supp s).card ≤ k →
    ∀ a b : Finset E, a ⊆ s → b ⊆ s → G.Circuit a → G.Circuit b → a = b

variable {G} {k : ℕ}

theorem OneCycle.connected (h : G.OneCycle k) {s : Finset E}
    (j : G.Joined s) (small : (G.supp s).card ≤ k) : s.card ≤ (G.supp s).card := by
  by_contra! bad
  obtain ⟨x,y,a,b,ex,ey,ez⟩ := two_cycles bad
  obtain ⟨p,px,cp⟩ := ex.contains
  obtain ⟨q,qy,cq⟩ := ey.contains
  obtain ⟨r,rz,cr⟩ := ez.contains
  have rs : r ⊆ s := rz.trans (sdiff_subset.trans (union_subset a b))
  have pq := h s j small p q (px.trans a) (qy.trans b) cp cq
  have pr := h s j small p r (px.trans a) rs cp cr
  subst q
  subst r
  obtain ⟨e,me⟩ := cp.nonempty
  exact (mem_sdiff.mp (rz me)).2 (mem_inter.mpr ⟨px me,qy me⟩)

theorem OneCycle.sparse (h : G.OneCycle k) : G.Sparse k := by
  have induction_step (n : ℕ) (s : Finset E) (size : s.card ≤ n)
      (small : (G.supp s).card ≤ k) : s.card ≤ (G.supp s).card := by
    induction n generalizing s with
    | zero => omega
    | succ n ih =>
      by_cases join : G.Joined s
      · exact h.connected join small
      unfold Joined at join
      push Not at join
      obtain ⟨a,sub,nz,sep⟩ := join
      have dis : Disjoint (G.supp a) (G.supp (s \ a)) :=
        disjoint_left.mpr fun v hv hv' => sep v hv hv'
      have ea := card_lt_card sub
      have la := card_pos.mpr nz
      have count := card_sdiff_add_card_eq_card sub.1
      have ia := ih a (by omega) ((card_le_card (G.supp_mono sub.1)).trans small)
      have ib := ih (s \ a) (by omega) ((card_le_card (G.supp_mono sdiff_subset)).trans small)
      have combined := card_union_eq_card_add_card.mpr dis
      rw [← G.supp_union,union_sdiff_of_subset sub.1] at combined
      omega
  exact fun s small => induction_step _ s le_rfl small

theorem Sparse.oneCycle (h : G.Sparse k) : G.OneCycle k := by
  intro s j size a b sa sb ca cb
  by_contra ne
  have small (t : Finset E) (ht : t ⊆ s) : t.card ≤ (G.supp t).card :=
    h t ((card_le_card (G.supp_mono ht)).trans size)
  have dis : Disjoint a b := by
    apply disjoint_left.mpr
    intro e ea eb
    obtain ⟨v,hv⟩ := card_pos.mp (show 0 < (G.ends e).card by rw [G.two]; decide)
    have hit := pair_excess ca cb ne
      ⟨v,mem_inter.mpr ⟨(G.mem_supp _ _).mpr ⟨e,ea,hv⟩,(G.mem_supp _ _).mpr ⟨e,eb,hv⟩⟩⟩
    exact (Nat.not_le.mpr hit) (small _ (union_subset sa sb))
  let T := s.powerset.filter fun t => t.Nonempty ∧ Disjoint t b ∧ (G.supp t).card ≤ t.card
  have m : a ∈ T := mem_filter.mpr ⟨mem_powerset.mpr sa,ca.nonempty,dis,ca.card.le⟩
  obtain ⟨t,mt,maximal⟩ := T.exists_max_image Finset.card ⟨a,m⟩
  obtain ⟨ms,nz,away,dense⟩ := mem_filter.mp mt
  have sub := mem_powerset.mp ms
  have strict : t ⊂ s := by
    refine ⟨sub,?_⟩
    intro rev
    obtain ⟨e,me⟩ := cb.nonempty
    exact disjoint_left.mp away (rev (sb me)) me
  obtain ⟨v,vt,vx⟩ := j _ strict nz
  obtain ⟨e,me,ve⟩ := (G.mem_supp _ _).mp vx
  obtain ⟨es,et⟩ := mem_sdiff.mp me
  by_cases eb : e ∈ b
  · have seen : 0 < (G.supp t ∩ G.supp b).card :=
      card_pos.mpr ⟨v,mem_inter.mpr ⟨vt,(G.mem_supp _ _).mpr ⟨e,eb,ve⟩⟩⟩
    have le := small _ (union_subset sub sb)
    rw [G.supp_union,card_union_eq_card_add_card.mpr away] at le
    have count := card_union_add_card_inter (G.supp t) (G.supp b)
    rw [cb.card] at count
    omega
  have n : (insert e t).card = t.card+1 := card_insert_of_notMem et
  have hit : 0 < (G.supp t ∩ G.ends e).card :=
    card_pos.mpr ⟨v,mem_inter.mpr ⟨vt,ve⟩⟩
  have cost : (G.supp (insert e t)).card ≤ (insert e t).card := by
    have eq : insert e t = t ∪ {e} := by simp
    have one : G.supp {e} = G.ends e := by simp [supp]
    rw [n,eq,G.supp_union,one]
    have count := card_union_add_card_inter (G.supp t) (G.ends e)
    rw [G.two] at count
    omega
  have fresh : Disjoint (insert e t) b := by
    apply disjoint_left.mpr
    intro d md mb
    rcases mem_insert.mp md with rfl|m
    · contradiction
    exact disjoint_left.mp away m mb
  have found : insert e t ∈ T := mem_filter.mpr
    ⟨mem_powerset.mpr (insert_subset es sub),insert_nonempty _ _,fresh,cost⟩
  have := maximal _ found
  omega

theorem oneCycle_iff : G.OneCycle k ↔ G.Sparse k :=
  ⟨OneCycle.sparse,Sparse.oneCycle⟩


end Surface.Graph
end

-- SurfaceOverlap.lean
section



namespace Surface.Graph
open Finset

set_option maxHeartbeats 1100000

variable {V E F : Type} [DecidableEq V] [DecidableEq E] [DecidableEq F] [Fintype E] [Fintype F]
    {G : Graph V E} {s t u : Finset E}

omit [Fintype E] in
/-- A nonempty proper edge subset of one circuit with one more vertex
than edge is a single path. -/
theorem Circuit.path_of_count (hs : G.Circuit s) (sub : u ⊂ s)
    (nz : u.Nonempty) (order : (G.supp u).card = u.card+1) : G.Path u := by
  refine ⟨nz,?_,fun v hv => (G.deg_mono sub.1 v).trans (hs.regular v (G.supp_mono sub.1 hv)).le,order⟩
  intro a ha na
  by_contra bad
  have dis : Disjoint (G.supp a) (G.supp (u \ a)) :=
    disjoint_left.mpr (fun v h1 h2 => bad ⟨v,h1,h2⟩)
  have eq : a ∪ (u \ a) = u := by
    ext e
    simp only [mem_union,mem_sdiff]
    exact ⟨Or.rec (fun h => ha.1 h) And.left,fun m => by tauto⟩
  have c1 := hs.forest (ha.trans sub) na
  have c2 := hs.forest (show u \ a ⊂ s from
    ⟨sdiff_subset.trans sub.1,fun h => sub.2 (h.trans sdiff_subset)⟩)
    (sdiff_nonempty.mpr ha.2)
  have v := card_union_eq_card_add_card.mpr dis
  rw [← G.supp_union,eq] at v
  have := card_sdiff_add_card_eq_card ha.1
  omega

omit [Fintype E] in
theorem overlap_path (H : G.Sparse 16) (hs : G.Circuit s) (ht : G.Circuit t)
    (ne : s ≠ t) (nz : (s ∩ t).Nonempty)
    (sat : (s ∩ t).card+18 = s.card+t.card) : G.Path (s ∩ t) := by
  have sub : s ∩ t ⊂ s := by
    refine ⟨inter_subset_left,?_⟩
    intro h
    exact ne (ht.anti hs (h.trans inter_subset_right))
  have both : G.supp (s ∩ t) ⊆ G.supp s ∩ G.supp t :=
    fun _ h => mem_inter.mpr ⟨G.supp_mono inter_subset_left h,G.supp_mono inter_subset_right h⟩
  have cap := (pair_span H hs ht ne ((G.basepoint nz).mono both)).2.2.1
  have := card_le_card both
  have := hs.forest sub nz
  exact hs.path_of_count sub nz (by omega)

omit [Fintype E] in
/-- Count internal degree-two vertices in any proper subset of a
circuit. Several disjoint shared arcs only improve this bound. -/
theorem Circuit.internal_bound (hs : G.Circuit s) (sub : u ⊂ s) (nz : u.Nonempty)
    (w : Finset V) (inside : ∀ v ∈ w, 2 ≤ G.deg u v) : w.card < u.card := by
  have low (v) (hv : v ∈ G.supp u) :
      1 + (if v ∈ w then 1 else 0) ≤ G.deg u v := by
    split
    · exact inside v (by assumption)
    · exact (G.positive_iff u v).mpr hv
  have h := sum_le_sum low
  rw [G.handshake,sum_add_distrib] at h
  have ws : w ⊆ G.supp u := fun v m => (G.positive_iff u v).mp (by have := inside v m; omega)
  have filt : (G.supp u).filter (fun v => v ∈ w) = w := by
    ext v
    exact ⟨fun he => (mem_filter.mp he).2,fun he => mem_filter.mpr ⟨ws he,he⟩⟩
  simp only [← sum_filter,filt,sum_const,smul_eq_mul,mul_one] at h
  have := hs.forest sub nz
  omega

omit [Fintype E] [DecidableEq E] in
theorem two_degree_bound (u : Finset E) (w : Finset V)
    (inside : ∀ v ∈ w, 2 ≤ G.deg u v) : w.card ≤ u.card := by
  have bound : ∑ _v ∈ w, 2 ≤ ∑ v ∈ w, G.deg u v := sum_le_sum inside
  have sub : w ⊆ G.supp u := fun v m => (G.positive_iff u v).mp (by have := inside v m; omega)
  have le : ∑ v ∈ w, G.deg u v ≤ ∑ v ∈ G.supp u, G.deg u v := sum_le_sum_of_subset sub
  rw [G.handshake] at le
  simp only [sum_const,nsmul_eq_mul,Nat.cast_id] at bound
  omega

variable (P : G.Polygonal F)

namespace Polygonal

theorem no_three {f g k : F} (fg : f ≠ g) (fk : f ≠ k) (gk : g ≠ k)
    {e : E} (ef : e ∈ P.edges f) (eg : e ∈ P.edges g) (ek : e ∈ P.edges k) : False := by
  have x := P.mem_edges.mp ef
  have y := P.mem_edges.mp eg
  have z := P.mem_edges.mp ek
  have le : ∑ i ∈ ({f,g,k} : Finset F), P.uses i e ≤ ∑ i, P.uses i e :=
    sum_le_sum_of_subset (subset_univ _)
  simp [fg,fk,gk,P.twice] at le
  omega

def commonLow (f g : F) := (G.supp (P.edges f) ∩ G.supp (P.edges g)).filter
  (fun v => G.deg univ v = 2)

theorem commonLow_deg {f g : F} (v) (h : v ∈ P.commonLow f g) :
    2 ≤ G.deg (P.edges f ∩ P.edges g) v := by
  obtain ⟨hg,low⟩ := mem_filter.mp h
  obtain ⟨vf,vg⟩ := mem_inter.mp hg
  have sub : G.edgeStar univ v ⊆ G.edgeStar (P.edges f ∩ P.edges g) v := by
    intro e he
    exact mem_filter.mpr ⟨mem_inter.mpr ⟨P.low_star low vf he,P.low_star low vg he⟩,
      (mem_filter.mp he).2⟩
  exact low.ge.trans (card_le_card sub)

theorem twelve_dec (H : G.Sparse 16) {f g : F} (hf : P.len f = 12) (hg : P.len g = 10) :
    let m := (P.commonLow f g).card
    let e := (P.edges f ∩ P.edges g).card
    3*m ≤ 2*e+(if e = 4 then 1 else 0) ∧ 4*m ≤ 3*e := by
  have n := two_degree_bound _ (P.commonLow f g) P.commonLow_deg
  by_cases nz : (P.edges f ∩ P.edges g).Nonempty
  · have h := P.short_circuit H (f := f) (by omega)
    have ne : f ≠ g := by intro eq; subst g; omega
    have w := P.overlap H (hf.le.trans (by decide)) (hg.le.trans (by decide)) ne nz
    have sub : P.edges f ∩ P.edges g ⊂ P.edges f := by
      refine ⟨inter_subset_left,?_⟩
      intro full
      have le := card_le_card full
      have := P.simple_length h
      omega
    have bound := h.internal_bound sub nz (P.commonLow f g) P.commonLow_deg
    dsimp only
    split <;> omega
  have n0 : (P.edges f ∩ P.edges g).card = 0 := by
    by_contra bad
    exact nz (card_pos.mp (by omega))
  dsimp only
  split <;> omega


end Polygonal
end Surface.Graph
end

-- SurfaceDecagons.lean
section


/-!
A direct incidence proof of all endpoints when no face is smaller
than a decagon. This avoids all assumptions about account allocations.
-/
namespace Surface.Graph.Polygonal
open Finset

set_option maxHeartbeats 1800000

variable {V E F : Type} [DecidableEq V] [DecidableEq E] [DecidableEq F]
    [Fintype E] [Fintype V] [Fintype F] {G : Graph V E} (P : G.Polygonal F)

def covered (f : F) :=
  (P.sizeClass 10).biUnion (fun g => P.edges f ∩ P.edges g)

def available (f : F) := P.edges f \ P.covered f

def lone (f : F) :=
  (G.supp (P.edges f)).filter (fun v =>
    G.deg univ v = 2 ∧ ∀ g ∈ P.sizeClass 10, v ∉ G.supp (P.edges g))

def full (f : F) :=
  (P.sizeClass 10).filter (fun g => (P.edges f ∩ P.edges g).card = 4)

omit [Fintype V] in
theorem covered_count (f : F) (hf : 12 ≤ P.len f) :
    (P.covered f).card = ∑ g ∈ P.sizeClass 10, (P.edges f ∩ P.edges g).card := by
  apply card_biUnion
  intro i hi j hj ne
  have il : P.len i = 10 := (mem_filter.mp hi).2
  have jl : P.len j = 10 := (mem_filter.mp hj).2
  have fi : f ≠ i := by intro x; subst i; omega
  have fj : f ≠ j := by intro x; subst j; omega
  apply disjoint_left.mpr
  intro e he he'
  exact P.no_three fi fj ne (mem_inter.mp he).1 (mem_inter.mp he).2 (mem_inter.mp he').2

omit [Fintype V] in
theorem lone_bound (f : F) :
    (P.lone f).card ≤ (P.available f).card := by
  apply Graph.two_degree_bound (G := G)
  intro v m
  obtain ⟨vf,low,absent⟩ := mem_filter.mp m
  have sub : G.edgeStar univ v ⊆ G.edgeStar (P.available f) v := by
    intro e he
    have ve := (mem_filter.mp he).2
    refine mem_filter.mpr ⟨mem_sdiff.mpr ⟨P.low_star low vf he,?_⟩,ve⟩
    intro hx
    obtain ⟨g,hg,h⟩ := mem_biUnion.mp hx
    exact absent g hg ((G.mem_supp _ _).mpr ⟨e,(mem_inter.mp h).2,ve⟩)
  exact low.ge.trans (card_le_card sub)

omit [Fintype V] in
theorem sum_common (H : G.Sparse 16) (f : F) (hf : P.len f = 12) :
    let c := ∑ g ∈ P.sizeClass 10, (P.commonLow f g).card
    3*c ≤ 2*(P.covered f).card+(P.full f).card ∧
    4*c ≤ 3*(P.covered f).card := by
  dsimp only
  rw [P.covered_count f hf.ge]
  have full : (P.full f).card =
      ∑ g ∈ P.sizeClass 10, if (P.edges f ∩ P.edges g).card = 4 then 1 else 0 := by
    simp [full]
  rw [full]
  simp only [mul_sum,← sum_add_distrib]
  constructor
  · exact sum_le_sum fun g hg => (P.twelve_dec H hf (g := g) (mem_filter.mp hg).2).1
  · exact sum_le_sum fun g hg => (P.twelve_dec H hf (g := g) (mem_filter.mp hg).2).2

omit [Fintype V] in
theorem decagon_budget (H : G.Sparse 16) (f : F) (hf : P.len f = 12) :
    let q := 2*(∑ g ∈ P.sizeClass 10, (P.commonLow f g).card)+(P.lone f).card
    3*q ≤ 48+2*(P.full f).card ∧ q ≤ 18 := by
  have sub : P.covered f ⊆ P.edges f := by
    intro e h
    obtain ⟨g,_,m⟩ := mem_biUnion.mp h
    exact (mem_inter.mp m).1
  have eq : (P.available f).card + (P.covered f).card = 12 :=
    (card_sdiff_add_card_eq_card sub).trans ((P.simple_length 
      (P.short_circuit H (f := f) (by omega))).symm.trans hf)
  have w := P.lone_bound f
  have b := P.sum_common H f hf
  dsimp only at b ⊢
  omega

def markedPairs : Finset (Σ _ : F, F) := (P.sizeClass 12).sigma P.full

omit [Fintype V] in
theorem mark_shape (x : ↥P.markedPairs) :
    P.len x.val.1 = 12 ∧ P.len x.val.2 = 10 ∧
    (P.edges x.val.1 ∩ P.edges x.val.2).card = 4 := by
  obtain ⟨hf,hg⟩ := Finset.mem_sigma.mp x.property
  obtain ⟨a,b⟩ := mem_filter.mp hg
  exact ⟨(mem_filter.mp hf).2,(mem_filter.mp a).2,b⟩

omit [Fintype V] in
theorem mark_contact (H : G.Sparse 16) (x : ↥P.markedPairs) :
    G.ContactPair 4 6 8 (P.edges x.val.2) (P.edges x.val.1) := by
  obtain ⟨a,b,c⟩ := P.mark_shape x
  have f := P.short_circuit H (f := x.val.1) (by omega)
  have g := P.short_circuit H (f := x.val.2) (by omega)
  have ne : x.val.2 ≠ x.val.1 := by
    intro h
    rw [h] at b
    omega
  have nd := P.distinct H (by omega : P.len x.val.2 ≤ 16) (by omega : P.len x.val.1 ≤ 16) ne
  rw [inter_comm] at c
  have h1 := P.simple_length f
  have h2 := P.simple_length g
  have pa := Graph.overlap_path H g f nd (card_pos.mp (by omega)) (by omega)
  exact ⟨g,f,nd,by omega,by omega,pa,c⟩

omit [Fintype V] in
theorem unequal_pair (x y : ↥P.markedPairs) (H : G.Sparse 16)
    (same : P.edges x.val.2 ∪ P.edges x.val.1 = P.edges y.val.2 ∪ P.edges y.val.1) : x = y := by
  have ⟨x1,x2,_⟩ := P.mark_shape x
  have ⟨y1,y2,_⟩ := P.mark_shape y
  rcases contact_injection H (P.mark_contact H x) (P.mark_contact H y) (by decide)
      (by decide) (by decide) (by decide) same with ⟨g,f⟩|⟨g,_⟩
  · have af : x.val.1 = y.val.1 :=
      Classical.byContradiction fun h => P.distinct H (by omega) (by omega) h f
    have ag : x.val.2 = y.val.2 :=
      Classical.byContradiction fun h => P.distinct H (by omega) (by omega) h g
    exact Subtype.ext (Sigma.ext af (heq_of_eq ag))
  have e : x.val.2 = y.val.1 :=
    Classical.byContradiction fun h => P.distinct H (by omega) (by omega) h g
  rw [e] at x2
  omega

omit [Fintype V] in
theorem mark_bound (H : G.Sparse 16) :
    (∑ f ∈ P.sizeClass 12, ((P.full f).card : ℤ)) ≤ G.copies 4 6 8 := by
  let phi : ↥P.markedPairs → {s : Finset E // G.HasTheta 4 6 8 s} := fun x =>
    let p := P.mark_contact H x
    ⟨P.edges x.val.2 ∪ P.edges x.val.1,
      theta_of_contact H p.left p.right p.distinct p.common (Finset.Subset.refl _)
        p.overlap p.length1 p.length2 (by decide)⟩
  have inj : Function.Injective phi := by
    intro x y e
    exact P.unequal_pair x y H (congrArg Subtype.val e)
  have h := Nat.card_le_card_of_injective phi inj
  rw [Nat.card_eq_fintype_card,Fintype.card_coe,markedPairs,Finset.card_sigma] at h
  unfold Graph.copies
  exact_mod_cast h

def debit (f : F) (v : V) : ℕ :=
  if P.len f = 12 then
    2*(∑ g ∈ P.sizeClass 10, if v ∈ P.commonLow f g then 1 else 0) +
      (if v ∈ P.lone f then 1 else 0)
  else
    2*(if v ∈ G.supp (P.edges f) then 1 else 0)

theorem debit_sum (f : F) (hf : P.len f = 12) :
    ∑ v, P.debit f v =
       2*(∑ g ∈ P.sizeClass 10, (P.commonLow f g).card)+(P.lone f).card := by
  simp only [debit,hf,ite_true,sum_add_distrib,← mul_sum]
  rw [sum_comm]
  simp

theorem debit_long (f : F) (hf : 14 ≤ P.len f) :
    ∑ v, P.debit f v ≤ 2*P.len f := by
  have size := Graph.two_degree_bound (G := G) (P.edges f) (G.supp (P.edges f)) (P.lower f)
  have size' := P.support_len f
  have ne : P.len f ≠ 12 := by omega
  have eq : univ.filter (fun v => v ∈ G.supp (P.edges f)) = G.supp (P.edges f) := by ext; simp
  simp only [debit,ite_eq_right ne,← mul_sum,← sum_filter,eq,sum_const,smul_eq_mul,mul_one]
  omega

omit [Fintype V] in
theorem has_debit (v : V) (low : G.deg univ v = 2) (f : F)
    (sup : v ∈ G.supp (P.edges f)) :
    1 ≤ P.debit f v ∧
      (P.len f ≠ 12 → 2 ≤ P.debit f v) ∧
      ((∃ g ∈ P.sizeClass 10, v ∈ G.supp (P.edges g)) → 2 ≤ P.debit f v) := by
  by_cases eq : P.len f = 12
  · have big (h : ∃ g ∈ P.sizeClass 10, v ∈ G.supp (P.edges g)) : 2 ≤ P.debit f v := by
      obtain ⟨g,hg,m⟩ := h
      have cm : v ∈ P.commonLow f g := mem_filter.mpr ⟨mem_inter.mpr ⟨sup,m⟩,low⟩
      have pos : 1 ≤ ∑ g ∈ P.sizeClass 10, if v ∈ P.commonLow f g then 1 else 0 := by
        have le : (if v ∈ P.commonLow f g then 1 else 0) ≤
            ∑ i ∈ P.sizeClass 10, if v ∈ P.commonLow f i then 1 else 0 :=
          single_le_sum (f := fun i => if v ∈ P.commonLow f i then 1 else 0) (fun _ _ => Nat.zero_le _) hg
        simpa only [cm,ite_true] using le
      simp only [debit,eq,ite_true]
      omega
    refine ⟨?_,fun h => False.elim (h eq),big⟩
    by_cases any : ∃ g ∈ P.sizeClass 10, v ∈ G.supp (P.edges g)
    · exact le_trans (by decide) (big any)
    have lone : v ∈ P.lone f := mem_filter.mpr
      ⟨sup,low,fun g hg h => any ⟨g,hg,h⟩⟩
    simp [debit,eq,lone]
  simp [debit,eq,sup]

omit [Fintype V] in
theorem second_face (H : G.Sparse 16) {v : V} {f : F}
    (sup : v ∈ G.supp (P.edges f)) (hf : P.len f ≤ 16) :
    ∃ g, f ≠ g ∧ v ∈ G.supp (P.edges g) := by
  obtain ⟨e,he,ve⟩ := (G.mem_supp v _).mp sup
  have one := P.simple_uses (P.short_circuit H hf) e he
  by_contra no
  have s : ∑ g, P.uses g e = P.uses f e := by
    apply Finset.sum_eq_single_of_mem f (mem_univ _)
    intro g _ ne
    by_contra bad
    exact no ⟨g,Ne.symm ne,(G.mem_supp _ _).mpr ⟨e,P.mem_edges.mpr (by omega),ve⟩⟩
  rw [P.twice,one] at s
  contradiction

omit [Fintype V] in
theorem size_split (noSmall : ∀ f, 10 ≤ P.len f) (g : F) :
    g ∈ P.sizeClass 10 ∨ g ∈ P.large := by
  have := noSmall g
  obtain ⟨k,hk⟩ := (P.face_size g).2
  change P.len g = 2*k at hk
  simp only [sizeClass,large,mem_filter,mem_univ,true_and]
  omega

omit [Fintype V] in
theorem vertex_debit (H : G.Sparse 16) (noSmall : ∀ f, 10 ≤ P.len f)
    (v : V) (low : G.deg univ v = 2) (here : ¬ P.noLong v) :
    2 ≤ ∑ f ∈ P.large, P.debit f v := by
  have anyLarge : ∃ f ∈ P.large, v ∈ G.supp (P.edges f) := by
    by_contra no
    exact here ⟨low,fun g h => by
      have := (P.size_split noSmall g).resolve_right (fun m => no ⟨g,m,h⟩)
      exact (show P.len g = 10 from (mem_filter.mp this).2).le⟩
  obtain ⟨f,hf,cf⟩ := anyLarge
  have ⟨fa,fb,fc⟩ := P.has_debit v low f cf
  have pays : P.debit f v ≤ ∑ g ∈ P.large, P.debit g v :=
    single_le_sum (f := fun g => P.debit g v) (fun _ _ => Nat.zero_le _) hf
  by_cases twelve : P.len f = 12
  · obtain ⟨g,ne,cg⟩ := P.second_face H cf (by omega)
    rcases P.size_split noSmall g with d|l
    · exact (fc ⟨g,d,cg⟩).trans pays
    have le : ∑ h ∈ ({f,g} : Finset F), P.debit h v ≤ ∑ h ∈ P.large, P.debit h v := by
      apply sum_le_sum_of_subset
      intro h m
      simp at m
      rcases m with rfl|rfl <;> assumption
    rw [sum_pair ne] at le
    have := (P.has_debit v low g cg).1
    omega
  exact (fb twelve).trans pays

def spend (f : F) : ℤ :=
  if 12 ≤ P.len f then ∑ v, (P.debit f v : ℤ) else 0
def budget (f : F) : ℤ := P.len f - (10:ℤ)
def bonus (f : F) : ℤ := if P.len f = 12 then ((P.full f).card : ℤ) else 0

theorem face_costs (H : G.Sparse 16) (noSmall : ∀ f, 10 ≤ P.len f) (f : F) :
    0 ≤ P.budget f ∧ 3*P.spend f ≤ 24*P.budget f + 2*P.bonus f ∧
    P.spend f ≤ 9*P.budget f := by
  have := noSmall f
  unfold spend budget bonus
  obtain ⟨k,hk⟩ := (P.face_size f).2
  change P.len f = 2*k at hk
  by_cases tw : P.len f = 12
  · have cap := P.decagon_budget H f tw
    have eq := P.debit_sum f tw
    rw [ite_eq_left (by omega : 12 ≤ P.len f),ite_eq_left tw,← Nat.cast_sum]
    dsimp only at cap
    omega
  by_cases large : 12 ≤ P.len f
  · have := P.debit_long f (by omega)
    rw [ite_eq_left large,ite_eq_right tw,← Nat.cast_sum]
    omega
  rw [ite_eq_right large,ite_eq_right tw]
  omega

omit [Fintype V] in
theorem budgets :
    ∑ f, P.budget f = 2*(Fintype.card E : ℤ)-10*Fintype.card F := by
  have total : ∑ f, (P.len f : ℤ) = 2*(Fintype.card E : ℤ) := by exact_mod_cast P.total_sides
  simp [budget,sum_sub_distrib,total,mul_comm]

theorem sum_costs (H : G.Sparse 16) (noSmall : ∀ f, 10 ≤ P.len f) :
    0 ≤ 2*(Fintype.card E : ℤ)-10*Fintype.card F ∧
    3*(∑ f, P.spend f) ≤ 24*(2*(Fintype.card E : ℤ)-10*Fintype.card F)+2*G.copies 4 6 8 ∧
    (∑ f, P.spend f) ≤ 9*(2*(Fintype.card E : ℤ)-10*Fintype.card F) := by
  have bonus : ∑ f, P.bonus f ≤ G.copies 4 6 8 := by
    simpa only [sizeClass,sum_filter,Polygonal.bonus] using P.mark_bound H
  have cost := P.face_costs H noSmall
  have b : 0 ≤ ∑ f, P.budget f := sum_nonneg fun f _ => (cost f).1
  have x : ∑ f, 3*P.spend f ≤ ∑ f, (24*P.budget f + 2*P.bonus f) :=
    sum_le_sum fun f _ => (cost f).2.1
  have y : ∑ f, P.spend f ≤ ∑ f, 9*P.budget f := sum_le_sum fun f _ => (cost f).2.2
  rw [sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum,← Finset.mul_sum] at x
  rw [← Finset.mul_sum] at y
  rw [← P.budgets]
  omega

omit [Fintype V] in
include P in
theorem minimum {v : V} (hv : v ∈ G.supp univ) : 2 ≤ G.deg univ v := by
  obtain ⟨e,_,ve⟩ := (G.mem_supp _ _).mp hv
  have some_face : ∃ f, 0 < P.uses f e := by
    by_contra no
    have zero : ∀ f, P.uses f e = 0 := by
      intro f
      by_contra bad
      exact no ⟨f,by omega⟩
    have x := P.twice e
    simp [zero] at x
  obtain ⟨f,he⟩ := some_face
  have l := P.lower f v ((G.mem_supp _ _).mpr ⟨e,P.mem_edges.mpr he,ve⟩)
  exact l.trans (G.deg_mono (subset_univ _) v)

theorem total_debit (H : G.Sparse 16) (noSmall : ∀ f, 10 ≤ P.len f)
    (occupied : G.supp univ = univ) :
    6*(Fintype.card V : ℤ)-4*Fintype.card E ≤ 2*G.copies 2 8 8 + ∑ f, P.spend f := by
  classical
  have one (v : V) :
      6 - 2*(G.deg univ v : ℤ) ≤ 2*(if P.noLong v then (1:ℤ) else 0) +
         ∑ f ∈ P.large, (P.debit f v : ℤ) := by
    have deg := P.minimum (v := v) (by rw [occupied]; exact mem_univ v)
    have nonneg : 0 ≤ ∑ f ∈ P.large, (P.debit f v : ℤ) :=
      Finset.sum_nonneg fun f _ => Int.natCast_nonneg _
    by_cases h : P.noLong v
    · rw [ite_eq_left h]
      omega
    rw [ite_eq_right h]
    by_cases low : G.deg univ v = 2
    · have := P.vertex_debit H noSmall v low h
      rw [← Nat.cast_sum]
      omega
    omega
  have all :
      ∑ v, (6 - 2*(G.deg univ v : ℤ)) ≤
        ∑ v, (2*(if P.noLong v then (1:ℤ) else 0)+ ∑ f ∈ P.large, (P.debit f v : ℤ)) :=
    sum_le_sum fun v _ => one v
  have ns : ∑ v, (if P.noLong v then (1:ℤ) else 0) ≤ G.copies 2 8 8 := by
    have ss := P.noLong_le_s H
    rw [Nat.card_eq_fintype_card,Fintype.card_subtype] at ss
    simpa using ss
  have hs : ∑ v, ∑ f ∈ P.large, (P.debit f v : ℤ) = ∑ f, P.spend f := by
    rw [sum_comm]
    simp only [large,sum_filter,spend]
  have hd : ∑ v, (G.deg univ v : ℤ) = 2*(Fintype.card E : ℤ) := by
    have x := G.handshake univ
    rw [occupied,Finset.card_univ] at x
    exact_mod_cast x
  rw [sum_sub_distrib,sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum,hs,hd] at all
  simp only [sum_const,card_univ,nsmul_eq_mul] at all
  omega

/-- All four endpoint inequalities, with no allocation data and without
restricting genus, orientability, repeated long-face visits or vertex degrees.
The only extra hypothesis is that every face has length at least ten. -/
theorem from_decagons (H : G.Sparse 16) (noSmall : ∀ f, 10 ≤ P.len f)
    (occupied : G.supp univ = univ) :
    Surface.Endpoints (Fintype.card V : ℤ) (Fintype.card E : ℤ)
      ((Fintype.card V : ℤ)-Fintype.card E+Fintype.card F)
      (G.copies 2 8 8) (G.copies 2 6 10) (G.copies 4 6 8) := by
  have le := P.total_debit H noSmall occupied
  obtain ⟨i,j,k⟩ := P.sum_costs H noSmall
  have nt : 0 ≤ G.copies 2 6 10 := Int.natCast_nonneg _
  unfold Surface.Endpoints
  omega





end Surface.Graph.Polygonal
end

-- SurfaceLayers.lean
section


/-! Closed neighborhoods of short circuits. The radius calculation
accounts for interrupted and repeated visits by long faces. -/
namespace Surface.Graph
open Finset

variable {k0 : ℕ}
set_option maxHeartbeats 1500000

variable {V E : Type} [DecidableEq V] [DecidableEq E]
variable (G : Graph V E)

omit [DecidableEq E] in
theorem Sparse.weaken {G : Graph V E} {k l : ℕ} (h : G.Sparse k) (le : l ≤ k) :
    G.Sparse l := fun s n => h s (n.trans le)

omit [DecidableEq E] in
theorem ends_pair {x y : V} {e : E} (he : x ∈ G.ends e) (hy : y ∈ G.ends e) (ne : x ≠ y) :
    G.ends e = {x,y} := by
  symm
  apply eq_of_subset_of_card_le
  · intro v m
    simp at m
    rcases m with rfl|rfl <;> assumption
  · simp [G.two,ne]

omit [DecidableEq E] in
theorem other_end {x : V} {e : E} (he : x ∈ G.ends e) : ∃ y ∈ G.ends e, y ≠ x := by
  have c := card_erase_add_one he
  rw [G.two] at c
  obtain ⟨y,hy⟩ := card_pos.mp (show 0 < ((G.ends e).erase x).card by omega)
  exact ⟨y,(mem_erase.mp hy).2,(mem_erase.mp hy).1⟩

theorem supp_insert (s : Finset E) {e : E} {x y : V} (hx : x ∈ G.supp s)
    (ex : x ∈ G.ends e) (ey : y ∈ G.ends e) (ne : x ≠ y) :
    G.supp (insert e s) = insert y (G.supp s) := by
  have eq := G.ends_pair ex ey ne
  have cm : insert e s = ({e} : Finset E) ∪ s := by simp
  rw [cm,G.supp_union]
  have sg : G.supp {e} = G.ends e := by simp [supp]
  rw [sg,eq]
  ext v
  simp only [mem_union,mem_insert,mem_singleton]
  constructor
  · rintro ((rfl|rfl)|h)
    · exact Or.inr hx
    · exact Or.inl rfl
    · exact Or.inr h
  · tauto

/-- Add a chord to a saturated or supercritical edge set. -/
theorem no_extra (H : G.Sparse k0) {s : Finset E} (dense : (G.supp s).card ≤ s.card)
    (small : (G.supp s).card ≤ k0) {e : E} (sub : G.ends e ⊆ G.supp s) : e ∈ s := by
  by_contra ne
  have seq : G.supp (insert e s) = G.supp s := by
    symm
    apply Subset.antisymm (G.supp_mono (subset_insert _ _))
    intro v h
    obtain ⟨t,ht,vt⟩ := (G.mem_supp _ _).mp h
    rcases mem_insert.mp ht with h|h
    · subst t
      exact sub vt
    exact (G.mem_supp _ _).mpr ⟨t,h,vt⟩
  have h := H (insert e s) (by rw [seq]; exact small)
  rw [seq,card_insert_of_notMem ne] at h
  omega

def Near (C : Finset E) : ℕ → V → Prop
  | 0, x => x ∈ G.supp C
  | r+1, x => Near C r x ∨ ∃ e y, y ∈ G.ends e ∧ x ∈ G.ends e ∧ Near C r y

variable {G} {C D s : Finset E} {x y : V} {r t : ℕ}

omit [DecidableEq E] in
theorem Near.mono (h : G.Near C r x) (le : r ≤ t) : G.Near C t x := by
  induction le with
  | refl => exact h
  | step _ ih => exact Or.inl ih

omit [DecidableEq E] in
theorem Near.next (h : G.Near C r x) {e : E} (ex : x ∈ G.ends e) (ey : y ∈ G.ends e) :
    G.Near C (r+1) y := Or.inr ⟨e,x,ex,ey,h⟩

/-- Adjoining a witnessing path costs at most r edges and never
decreases the excess. Every newly added point other than the target
is already within radius r−1. -/
theorem Near.fill (h : G.Near C r x) (start : C ⊆ s) :
    ∃ u, s ⊆ u ∧ x ∈ G.supp u ∧ u.card ≤ s.card+r ∧
      (G.supp u).card + s.card ≤ (G.supp s).card + u.card ∧
      ∀ w ∈ G.supp u, w ∈ G.supp s ∨ w = x ∨ G.Near C (r-1) w := by
  induction r generalizing x with
  | zero =>
    have hx : x ∈ G.supp C := h
    exact ⟨s,Subset.rfl,G.supp_mono start hx,by omega,by omega,fun _ m => Or.inl m⟩
  | succ r ih =>
    rcases h with hx|⟨e,y,ey,ex,hy⟩
    · obtain ⟨u,su,m,k,d,w⟩ := ih hx
      refine ⟨u,su,m,by omega,d,?_⟩
      intro v hv
      rcases w v hv with a|a|a
      · exact Or.inl a
      · exact Or.inr (Or.inl a)
      exact Or.inr (Or.inr (a.mono (by omega)))
    obtain ⟨u,su,m,k,d,w⟩ := ih hy
    have near (v) (hv : v ∈ G.supp u) :
        v ∈ G.supp s ∨ v = x ∨ G.Near C (r+1-1) v := by
      rcases w v hv with a|a|a
      · exact Or.inl a
      · subst v
        exact Or.inr (Or.inr hy)
      exact Or.inr (Or.inr (a.mono (by omega)))
    by_cases yes : x ∈ G.supp u
    · exact ⟨u,su,yes,by omega,d,near⟩
    have ne : y ≠ x := by intro hh; subst x; contradiction
    have out : e ∉ u := fun he => yes ((G.mem_supp _ _).mpr ⟨e,he,ex⟩)
    have eq := G.supp_insert u m ey ex ne
    refine ⟨insert e u,su.trans (subset_insert _ _),by rw [eq]; exact mem_insert_self _ _,
      ?_,?_,?_⟩
    · rw [card_insert_of_notMem out]
      omega
    · rw [eq,card_insert_of_notMem out,card_insert_of_notMem yes]
      omega
    · intro v hv
      rw [eq] at hv
      rcases mem_insert.mp hv with h|h
      · exact Or.inr (Or.inl h)
      exact near v h

/-- Neighboring edges from an outer-level point cannot both end in
the ball. If they did, adding both after the two witnessing paths
would create positive excess on at most seventeen vertices. -/
theorem at_most_one (H : G.Sparse k0) (hc : G.Circuit C)
    (small : C.card + 2*(r+1) + 1 ≤ k0)
    (out : ¬ G.Near C r x) {e d : E} {y z : V}
    (xe : x ∈ G.ends e) (xd : x ∈ G.ends d)
    (ye : y ∈ G.ends e) (zd : z ∈ G.ends d) (ny : y ≠ x) (nz : z ≠ x)
    (hy : G.Near C (r+1) y) (hz : G.Near C (r+1) z) : e = d := by
  obtain ⟨a,ac,ya,ea,va,wa⟩ := hy.fill (s := C) Subset.rfl
  have xa : x ∉ G.supp a := by
    intro ha
    rcases wa x ha with m|m|m
    · exact out (Near.mono (r := 0) (show G.Near C 0 x from m) (Nat.zero_le _))
    · exact ny (Eq.symm m)
    exact out m
  obtain ⟨b,ab,zb,eb,vb,wb⟩ := hz.fill ac
  have xb : x ∉ G.supp b := by
    intro hb
    rcases wb x hb with m|m|m
    · exact xa m
    · exact nz (Eq.symm m)
    exact out m
  have ee : e ∉ b := fun he => xb ((G.mem_supp _ _).mpr ⟨e,he,xe⟩)
  have eq := G.supp_insert b (G.supp_mono ab ya) ye xe ny
  have le := hc.card
  have dense : (G.supp (insert e b)).card ≤ (insert e b).card := by
    rw [eq,card_insert_of_notMem ee,card_insert_of_notMem xb]
    omega
  have size : (G.supp (insert e b)).card ≤ k0 := by
    rw [eq,card_insert_of_notMem xb]
    omega
  have interior : G.ends d ⊆ G.supp (insert e b) := by
    rw [G.ends_pair zd xd nz,eq]
    intro v m
    simp at m
    rcases m with rfl|rfl <;> simp [zb]
  rcases mem_insert.mp (G.no_extra H dense size interior) with h|h
  · exact h.symm
  exact False.elim (xb ((G.mem_supp _ _).mpr ⟨d,h,xd⟩))

/-- Two distinct short circuits cannot have intersecting neighborhoods
if their lengths and radii total at most eighteen. -/
theorem off_cycle (H : G.Sparse k0) (hc : G.Circuit C) (hd : G.Circuit D)
    (ne : C ≠ D) (cap : C.card+D.card+r ≤ k0+1) :
    ∀ x, G.Near C r x → x ∉ G.supp D := by
  induction r with
  | zero =>
    intro x hx xd
    have touch : (G.supp C ∩ G.supp D).Nonempty := ⟨x,mem_inter.mpr ⟨hx,xd⟩⟩
    have ex := pair_excess hc hd ne touch
    have count := card_union_add_card_inter (G.supp C) (G.supp D)
    rw [hc.card,hd.card,← G.supp_union] at count
    have := card_pos.mpr touch
    have := H (C ∪ D) (by omega)
    omega
  | succ r ih =>
    have prev := ih (by omega)
    intro x hx xd
    rcases hx with h|⟨e,y,ey,ex,hy⟩
    · exact prev x h xd
    obtain ⟨u,cu,yu,eu,vu,wu⟩ := hy.fill (s := C) Subset.rfl
    have dis : Disjoint (G.supp u) (G.supp D) := by
      rw [disjoint_left]
      intro v hv m
      apply prev v _ m
      rcases wu v hv with h|h|h
      · exact Near.mono (r := 0) (show G.Near C 0 v from h) (Nat.zero_le _)
      · subst v
        exact hy
      exact h.mono (by omega)
    have dd : Disjoint u D := by
      rw [disjoint_left]
      intro t a b
      obtain ⟨v,ve⟩ := card_pos.mp (show 0 < (G.ends t).card by rw [G.two]; decide)
      exact disjoint_left.mp dis ((G.mem_supp _ _).mpr ⟨t,a,ve⟩) ((G.mem_supp _ _).mpr ⟨t,b,ve⟩)
    have nv : y ≠ x := by intro h; subst x; exact disjoint_left.mp dis yu xd
    have e1 := hc.card
    have e2 := hd.card
    have dense : (G.supp (u ∪ D)).card ≤ (u ∪ D).card := by
      rw [G.supp_union,card_union_eq_card_add_card.mpr dis,card_union_eq_card_add_card.mpr dd]
      omega
    have few : (G.supp (u ∪ D)).card ≤ k0 := by
      rw [G.supp_union,card_union_eq_card_add_card.mpr dis]
      omega
    have sub : G.ends e ⊆ G.supp (u ∪ D) := by
      rw [G.ends_pair ey ex nv,G.supp_union]
      intro v h
      simp at h
      rcases h with rfl|rfl
      · exact mem_union.mpr (Or.inl yu)
      exact mem_union.mpr (Or.inr xd)
    rcases mem_union.mp (G.no_extra H dense few sub) with h|h
    · exact disjoint_left.mp dis ((G.mem_supp _ _).mpr ⟨e,h,ex⟩) xd
    exact disjoint_left.mp dis yu ((G.mem_supp _ _).mpr ⟨e,h,ey⟩)

theorem separate (H : G.Sparse k0) (hc : G.Circuit C) (hd : G.Circuit D)
    (ne : C ≠ D) (cap : C.card+D.card+r+t ≤ k0+1)
    (hx : G.Near C r x) (hy : G.Near D t x) : False := by
  induction t generalizing r x with
  | zero => exact off_cycle H hc hd ne (by omega : C.card+D.card+r ≤ k0+1) x hx hy
  | succ t ih =>
    rcases hy with h|⟨e,z,ez,ex,hz⟩
    · exact ih (by omega) hx h
    exact ih (r := r+1) (by omega) (hx.next ex ez) hz



end Surface.Graph
end

-- SurfaceCatalogue.lean
section

namespace Surface.Graph
open Finset
set_option maxHeartbeats 700000

variable {V E I : Type} [DecidableEq V] [DecidableEq E] {G : Graph V E}

/-- An adjacency list may overapproximate incident edges. A catalogue
row is a circuit. Entries in starts select the rows that can certify
a return to the initial vertex of a particular edge. -/
structure Catalogue (G : Graph V E) (I : Type) where
  left : E → V
  right : E → V
  ends : ∀ e, G.ends e = {left e,right e}
  out : V → List E
  complete : ∀ e v, v ∈ G.ends e → e ∈ out v
  rank : E → ℕ
  row : I → List E
  starts : E → List I
  circuit : ∀ i, G.Circuit (row i).toFinset

namespace Catalogue
variable (A : G.Catalogue I)
def next (v : V) (e : E) := if v = A.left e then A.right e else A.left e

def search (root : E) : ℕ → E → V → List E → List V → Bool
  | 0, _, _, _, _ => true
  | fuel+1, prev, current, path, blocked =>
    (A.out current).all fun e =>
      if e = prev ∨ A.rank e < A.rank root then true
      else
        let w := A.next current e
        if w = A.left root then (A.starts root).any (fun i => A.row i == e::path)
        else if w ∈ blocked then true
        else search root fuel e w (e::path) (current::blocked)

def verify (bound : ℕ) (root : E) :=
  A.search root (bound-1) root (A.right root) [root] []

theorem walk_edge (e : E) (v : V) (m : v ∈ G.ends e) :
    A.next v e ∈ G.ends e ∧ A.next v e ≠ v := by
  have ne : A.left e ≠ A.right e := by
    intro eq
    have n := G.two e
    simp [A.ends,eq] at n
  rw [A.ends,mem_insert,mem_singleton] at m
  rcases m with rfl|rfl <;> simp [next,A.ends,ne,Ne.symm ne]

theorem raise_at {T : Finset E} {e : E} {v : V}
    (fresh : e ∉ T) (m : v ∈ G.ends e) : G.deg (insert e T) v = G.deg T v + 1 := by
  have eq : G.edgeStar (insert e T) v = insert e (G.edgeStar T v) := by
    simp [edgeStar,filter_insert,m]
  unfold deg
  rw [eq,card_insert_of_notMem (show e ∉ G.edgeStar T v from fun h => fresh (mem_filter.mp h).1)]

/-- At a degree-one endpoint of an unfinished circuit there is a fresh
edge in that circuit. Re-entering a blocked vertex by this edge would
give it degree at least three. -/
theorem extend {s T : Finset E} {v : V}
    (cs : G.Circuit s) (sub : T ⊆ s) (one : G.deg T v = 1) :
    ∃ e ∈ s, e ∉ T ∧ v ∈ G.ends e := by
  have vs := G.supp_mono sub ((G.positive_iff _ _).mp (show 0 < G.deg T v by omega))
  have hi := cs.regular v vs
  have n : ¬ G.edgeStar s v ⊆ G.edgeStar T v := by
    intro le
    have : G.deg s v ≤ G.deg T v := card_le_card le
    omega
  obtain ⟨e,m⟩ := sdiff_nonempty.mpr n
  obtain ⟨h,b⟩ := mem_sdiff.mp m
  obtain ⟨he,ve⟩ := mem_filter.mp h
  exact ⟨e,he,fun t => b (mem_filter.mpr ⟨t,ve⟩),ve⟩

theorem finds {s : Finset E} (cs : G.Circuit s) {root : E}
    (least : ∀ e ∈ s, A.rank root ≤ A.rank e)
    {fuel : ℕ} {prev : E} {current : V} {path : List E} {blocked : List V}
    (sub : path.toFinset ⊆ s) (card : s.card ≤ path.toFinset.card + fuel)
    (used : prev ∈ path.toFinset) (one : G.deg path.toFinset current = 1)
    (full : ∀ w ∈ blocked, 2 ≤ G.deg path.toFinset w)
    (seen : ∀ w ∈ G.supp path.toFinset, w = A.left root ∨ w = current ∨ w ∈ blocked)
    (check : A.search root fuel prev current path blocked = true) :
    ∃ i, (A.row i).toFinset = s := by
  induction fuel generalizing prev current path blocked with
  | zero =>
    have eq : path.toFinset = s := eq_of_subset_of_card_le sub (by omega)
    rw [eq] at one
    have curr := (G.positive_iff _ _).mp (show 0 < G.deg s current by omega)
    have := cs.regular current curr
    omega
  | succ fuel ih =>
    obtain ⟨e,he,fresh,ve⟩ := extend cs sub one
    have sub' := insert_subset he sub
    have np : e ≠ prev := by intro eq; subst e; contradiction
    have ok := least e he
    rw [search,List.all_eq_true] at check
    have b := check e (A.complete e current ve)
    simp only [ite_eq_right (show ¬ (e = prev ∨ A.rank e < A.rank root)
      from fun h => h.elim np (not_lt.mpr ok))] at b
    obtain ⟨we,wn⟩ := A.walk_edge e current ve
    let w := A.next current e
    by_cases base : w = A.left root
    · have k : (A.starts root).any (fun i => A.row i == e::path) = true := by
        simpa only [w,ite_eq_left base] using b
      obtain ⟨i,_,eq⟩ := List.any_eq_true.mp k
      have h : A.row i = e::path := by simpa using eq
      refine ⟨i,cs.anti (A.circuit i) ?_⟩
      rw [h,List.toFinset_cons]
      exact sub'
    have free : w ∉ blocked := by
      intro m
      have low := full w m
      have up := G.deg_mono sub' w
      have high : G.deg s w = 2 := cs.regular w ((G.mem_supp _ _).mpr ⟨e,he,we⟩)
      have we' : w ∈ G.ends e := we
      rw [raise_at fresh we'] at up
      omega
    have out : w ∉ G.supp path.toFinset := fun h =>
      (seen w h).elim base (fun k => k.elim wn free)
    have nextCheck : A.search root fuel e w (e::path) (current::blocked) = true := by
      have base' : A.next current e ≠ A.left root := base
      have free' : A.next current e ∉ blocked := free
      simpa only [ite_eq_right base',ite_eq_right free'] using b
    apply ih (path := e::path) (blocked := current::blocked)
      (prev := e) (current := w) _ _ _ _ _ _ nextCheck
    · rw [List.toFinset_cons]; exact sub'
    · rw [List.toFinset_cons,card_insert_of_notMem fresh]; omega
    · simp
    · rw [List.toFinset_cons,raise_at fresh we,G.outside out]
    · intro x hx
      rw [List.toFinset_cons]
      rcases List.mem_cons.mp hx with rfl|h
      · rw [raise_at fresh ve,one]
      exact (full x h).trans (G.deg_mono (subset_insert _ _) _)
    · intro x hx
      rw [List.toFinset_cons] at hx
      obtain ⟨i,mi,xi⟩ := (G.mem_supp _ _).mp hx
      rcases mem_insert.mp mi with ei|hi
      · subst i
        rw [G.ends_pair we ve wn,mem_insert,mem_singleton] at xi
        rcases xi with rfl|rfl <;> simp [w]
      rcases seen x ((G.mem_supp _ _).mpr ⟨i,hi,xi⟩) with h|h|h
      · exact Or.inl h
      · exact Or.inr (Or.inr (List.mem_cons.mpr (Or.inl h)))
      exact Or.inr (Or.inr (List.mem_cons.mpr (Or.inr h)))

theorem exhaustive {radius : ℕ} (check : ∀ e, A.verify radius e = true)
    {s : Finset E} (cs : G.Circuit s) (small : s.card ≤ radius) :
    ∃ i, (A.row i).toFinset = s := by
  obtain ⟨e,he,least⟩ := s.exists_min_image A.rank cs.nonempty
  have c := A.ends e
  have re : A.right e ∈ G.ends e := by simp [c]
  apply A.finds cs least _ _ _ _ _ _ (check e)
  · simpa using he
  · simp; omega
  · simp
  · simp [deg,edgeStar,filter_singleton,re]
  · simp
  intro w hw
  simp [c] at hw
  simpa using hw


end Catalogue
end Surface.Graph
end

-- SurfaceCertify.lean
section

namespace Surface.Graph.Catalogue
open Finset
set_option maxHeartbeats 700000

variable {V E I : Type} [DecidableEq V] [DecidableEq E] {G : Graph V E}
  (A : G.Catalogue I)

def circuitSet (i : I) := (A.row i).toFinset

/-- A pair of disjoint short cycles can together occupy the entire
vertex budget. Verify that no further edge has both endpoints there. -/
def pairSafe (k : ℕ) (i j : I) : Prop :=
  let U := A.circuitSet i ∪ A.circuitSet j
  A.circuitSet i = A.circuitSet j ∨ k+2 ≤ U.card ∨
    (k ≤ (G.supp U).card ∧ U.card ≤ (G.supp U).card ∧
      ∀ e, G.ends e ⊆ G.supp U → e ∈ U)

instance [Fintype E] (k : ℕ) (i j : I) : Decidable (A.pairSafe k i j) := by
  unfold pairSafe
  infer_instance

theorem sparse {k g : ℕ} (params : (k = 16 ∧ g = 8) ∨ (k = 17 ∧ g = 10))
    (all : ∀ e, A.verify 14 e = true)
    (lens : ∀ i, g ≤ (A.circuitSet i).card)
    (pairs : ∀ i j, A.pairSafe k i j) : G.Sparse k := by
  have girth (s : Finset E) (c : G.Circuit s) : g ≤ s.card := by
    by_cases short : s.card ≤ 14
    · obtain ⟨i,rfl⟩ := A.exhaustive all c short
      exact lens i
    omega
  intro s n
  by_contra bad
  obtain ⟨a,b,ca,cb,ne,x,y,bound,size,sub⟩ := two_short girth (by omega) (by omega) n (by omega)
  obtain ⟨i,ei⟩ := A.exhaustive all ca (by omega)
  obtain ⟨j,ej⟩ := A.exhaustive all cb (by omega)
  have p := pairs i j
  unfold pairSafe circuitSet at p
  dsimp only at p
  rw [ei,ej] at p
  rcases p with eq|large|⟨h,l,cover⟩
  · contradiction
  · omega
  have z : G.supp (a ∪ b) = G.supp s := eq_of_subset_of_card_le (G.supp_mono sub) (by omega)
  have rev : s ⊆ a ∪ b := by
    intro e he
    apply cover
    rw [z]
    exact fun _ hv => (G.mem_supp _ _).mpr ⟨e,he,hv⟩
  rw [z] at l
  have := card_le_card rev
  omega

variable [Fintype I] [DecidableEq I]

/-- Enumerate unordered candidate edge carriers. Applying image after
filtering removes copies repeated by interchanging equal-length cycles. -/
def carriers (a b c : ℕ) : Finset (Finset E) :=
  (univ.filter (fun q : I × I =>
    (A.circuitSet q.1).card = a+b ∧ (A.circuitSet q.2).card = a+c ∧
    (A.circuitSet q.1 ∩ A.circuitSet q.2).card = a)).image
    (fun q => A.circuitSet q.1 ∪ A.circuitSet q.2)

omit [DecidableEq I] in
theorem under [Fintype E] {a b c : ℕ} (all : ∀ e, A.verify 14 e = true)
    (x : a+b ≤ 14) (y : a+c ≤ 14) : G.copies a b c ≤ (A.carriers a b c).card := by
  have sub (s : Finset E) (hs : G.HasTheta a b c s) : s ∈ A.carriers a b c := by
    obtain ⟨l,r,cl,cr,sl,sr,eq,_,shared,_⟩ := hs
    obtain ⟨i,ei⟩ := A.exhaustive all cl (by omega)
    obtain ⟨j,ej⟩ := A.exhaustive all cr (by omega)
    change A.circuitSet i = l at ei
    change A.circuitSet j = r at ej
    refine mem_image.mpr ⟨(i,j),mem_filter.mpr ⟨mem_univ _,?_⟩,?_⟩
    · dsimp only
      rw [ei,ej]
      exact ⟨sl,sr,shared⟩
    dsimp only
    rw [ei,ej,eq]
  let f : {s : Finset E // G.HasTheta a b c s} → ↥(A.carriers a b c) :=
    fun s => ⟨s.val,sub s.val s.property⟩
  have inj : Function.Injective f := by
    intro x y h
    exact Subtype.ext (congrArg (fun z : ↥(A.carriers a b c) => z.val) h)
  have le := Nat.card_le_card_of_injective f inj
  rw [Nat.card_eq_fintype_card (α := ↥(A.carriers a b c)),Fintype.card_coe] at le
  unfold Graph.copies
  exact_mod_cast le



end Surface.Graph.Catalogue
end

-- SurfaceReach.lean
section

namespace Surface.Graph
open Finset
set_option maxHeartbeats 620000
variable {V E : Type} [DecidableEq V] [DecidableEq E] {G : Graph V E}
  {s t : Finset E}

def Uniform (G : Graph V E) (s : Finset E) (p : E → Prop) : Prop :=
  ∀ e ∈ s, ∀ d ∈ s, (G.ends e ∩ G.ends d).Nonempty → (p e ↔ p d)

omit [DecidableEq E] in
theorem Uniform.sub {p : E → Prop} (u : G.Uniform s p) (st : t ⊆ s) :
    G.Uniform t p :=
  fun e he d hd => u e (st he) d (st hd)

theorem Joined.constant (j : G.Joined s) {p : E → Prop} (u : G.Uniform s p)
    {e d : E} (me : e ∈ s) (md : d ∈ s) (he : p e) : p d := by
  classical
  by_contra no
  have sub : s.filter p ⊂ s := by
    refine ⟨filter_subset _ _,?_⟩
    exact fun h => no (mem_filter.mp (h md)).2
  obtain ⟨v,hv,w⟩ := j _ sub ⟨e,mem_filter.mpr ⟨me,he⟩⟩
  obtain ⟨a,ma,va⟩ := (G.mem_supp _ _).mp hv
  obtain ⟨b,mb,vb⟩ := (G.mem_supp _ _).mp w
  obtain ⟨sa,pa⟩ := mem_filter.mp ma
  obtain ⟨sb,pb⟩ := mem_sdiff.mp mb
  exact pb (mem_filter.mpr ⟨sb,(u a sa b sb ⟨v,mem_inter.mpr ⟨va,vb⟩⟩).mp pa⟩)

theorem joined_of_uniform (h : ∀ p : E → Prop, G.Uniform s p →
    ∀ e ∈ s, ∀ d ∈ s, p e → p d) : G.Joined s := by
  intro a ha nz
  by_contra no
  have uniform : G.Uniform s (fun e => e ∈ a) := by
    intro e me d md touch
    obtain ⟨v,m⟩ := touch
    obtain ⟨ve,vd⟩ := mem_inter.mp m
    constructor
    · intro member
      by_contra out
      exact no ⟨v,(G.mem_supp _ _).mpr ⟨e,member,ve⟩,
        (G.mem_supp _ _).mpr ⟨d,mem_sdiff.mpr ⟨md,out⟩,vd⟩⟩
    intro member
    by_contra out
    exact no ⟨v,(G.mem_supp _ _).mpr ⟨d,member,vd⟩,
      (G.mem_supp _ _).mpr ⟨e,mem_sdiff.mpr ⟨me,out⟩,ve⟩⟩
  obtain ⟨e,me⟩ := nz
  exact ha.2 fun d md => h _ uniform e (ha.1 me) d md me

theorem joined_chain {l : List E}
    (chain : l.IsChain (fun e d => (G.ends e ∩ G.ends d).Nonempty)) :
    G.Joined l.toFinset := by
  apply joined_of_uniform
  intro p u e he d hd m
  have ne : l ≠ [] := fun k => by simp [k] at he
  have ch : l.IsChain (fun a b => p a ↔ p b) :=
    chain.imp_of_mem_imp (fun a b ha hb => u a (List.mem_toFinset.mpr ha) b
      (List.mem_toFinset.mpr hb))
  have eq : ∀ a ∈ l, p (l.head ne) ↔ p a :=
    ch.induction (fun a => p (l.head ne) ↔ p a) _ (fun {_ _} h i => i.trans h) (fun _ => Iff.rfl)
  exact (eq d (List.mem_toFinset.mp hd)).mp ((eq e (List.mem_toFinset.mp he)).mpr m)

theorem Joined.combine (a : G.Joined s) (b : G.Joined t)
    (touch : (s ∩ t).Nonempty) : G.Joined (s ∪ t) := by
  obtain ⟨x,hx⟩ := touch
  obtain ⟨xs,xt⟩ := mem_inter.mp hx
  apply joined_of_uniform
  intro p u e he d hd m
  have us := u.sub subset_union_left
  have ut := u.sub subset_union_right
  have px : p x := (mem_union.mp he).elim
    (fun k => a.constant us k xs m) (fun k => b.constant ut k xt m)
  exact (mem_union.mp hd).elim (fun k => a.constant us xs k px)
    (fun k => b.constant ut xt k px)

theorem Joined.image {W D : Type} [DecidableEq W] [DecidableEq D]
    {K : Graph W D} {f : E → D} (join : G.Joined s)
    (map : ∀ e d, (G.ends e ∩ G.ends d).Nonempty → (K.ends (f e) ∩ K.ends (f d)).Nonempty) :
    K.Joined (s.image f) := by
  apply joined_of_uniform
  intro p u a ha b hb pa
  obtain ⟨e,me,rfl⟩ := mem_image.mp ha
  obtain ⟨d,md,rfl⟩ := mem_image.mp hb
  have same : G.Uniform s (fun e => p (f e)) :=
    fun i mi j mj h => u _ (mem_image_of_mem _ mi) _ (mem_image_of_mem _ mj) (map i j h)
  exact join.constant same me md pa



end Surface.Graph
end

-- SurfaceBranches.lean
section





/-!
The two-circuit description of a carrier is equivalent, in every simple
graph, to having three internally disjoint paths between two vertices.
This argument does not use sparsity or any embedding.
-/
namespace Surface.Graph
open Finset
set_option maxHeartbeats 850000
variable {V E : Type} [DecidableEq V] [DecidableEq E] {G : Graph V E}
  {p q r s : Finset E}

def terminals (G : Graph V E) (p : Finset E) :=
  (G.supp p).filter fun v => G.deg p v = 1

theorem Path.two_terminals (path : G.Path p) : (G.terminals p).card = 2 := by
  have split : ∑ v ∈ G.supp p, (G.deg p v + if G.deg p v = 1 then 1 else 0) =
      ∑ _v ∈ G.supp p, 2 := by
    apply sum_congr rfl
    intro v hv
    have := (G.positive_iff p v).mpr hv
    have := path.linear v hv
    split_ifs <;> omega
  rw [sum_add_distrib,G.handshake,← sum_filter] at split
  simp only [sum_const,nsmul_eq_mul,Nat.cast_id,mul_one,path.size] at split
  unfold terminals
  omega

theorem deg_union_disjoint (G : Graph V E) (h : Disjoint p q) (v : V) :
    G.deg (p ∪ q) v = G.deg p v + G.deg q v := by
  unfold deg edgeStar
  rw [filter_union]
  exact card_union_eq_card_add_card.mpr (h.mono (filter_subset _ _) (filter_subset _ _))

theorem Circuit.junction (c : G.Circuit (p ∪ q)) (d : Disjoint p q) :
    G.supp p ∩ G.supp q = G.terminals p := by
  ext v
  rw [terminals,mem_inter,mem_filter]
  apply and_congr_right
  intro vp
  have h := c.regular v (G.supp_mono subset_union_left vp)
  rw [G.deg_union_disjoint d] at h
  have := (G.positive_iff p v).mpr vp
  rw [← G.positive_iff q v]
  omega

theorem Circuit.remainder (c : G.Circuit s) (u : G.Path p) (sub : p ⊆ s) :
    G.Path (s \ p) ∧ G.supp p ∩ G.supp (s \ p) = G.terminals p ∧
      G.terminals (s \ p) = G.terminals p := by
  have eq : p ∪ (s \ p) = s := by
    ext e
    simp only [mem_union,mem_sdiff]
    exact ⟨Or.rec (fun m => sub m) And.left,fun m => by tauto⟩
  have d : Disjoint p (s \ p) :=
    disjoint_left.mpr (fun _ m g => (mem_sdiff.mp g).2 m)
  have c1 : G.Circuit (p ∪ (s \ p)) := eq.symm ▸ c
  have c2 : G.Circuit ((s \ p) ∪ p) := by rw [union_comm]; exact c1
  have links := c1.junction d
  refine ⟨?_,links,?_⟩
  · have proper : s \ p ⊂ s := by
      refine ⟨sdiff_subset,?_⟩
      obtain ⟨e,me⟩ := u.nonempty
      exact fun h => (mem_sdiff.mp (h (sub me))).2 me
    have nz : (s \ p).Nonempty := by
      apply sdiff_nonempty.mpr
      intro rev
      have e := Subset.antisymm sub rev
      have h := u.size
      rw [e,c.card] at h
      omega
    apply c.path_of_count proper nz
    have h := card_union_add_card_inter (G.supp p) (G.supp (s \ p))
    rw [← G.supp_union,eq,c.card,links,u.two_terminals,u.size] at h
    have := card_sdiff_add_card_eq_card sub
    omega
  rw [← c2.junction d.symm,inter_comm,links]

theorem Joined.at_vertex (a : G.Joined p) (b : G.Joined q)
    (touch : (G.supp p ∩ G.supp q).Nonempty) : G.Joined (p ∪ q) := by
  obtain ⟨v,hv⟩ := touch
  obtain ⟨vp,vq⟩ := mem_inter.mp hv
  obtain ⟨x,hx,vx⟩ := (G.mem_supp _ _).mp vp
  obtain ⟨y,hy,vy⟩ := (G.mem_supp _ _).mp vq
  apply joined_of_uniform
  intro z u e he d hd m
  have us := u.sub subset_union_left
  have ut := u.sub subset_union_right
  have swap := u x (mem_union_left _ hx) y (mem_union_right _ hy) ⟨v,mem_inter.mpr ⟨vx,vy⟩⟩
  have px : z x := (mem_union.mp he).elim
    (fun k => a.constant us k hx m) (fun k => swap.mpr (b.constant ut k hy m))
  exact (mem_union.mp hd).elim (fun k => a.constant us hx k px)
    (fun k => b.constant ut hy k (swap.mp px))

theorem Path.away (u : G.Path p) {v : V} (vp : v ∈ G.supp p)
    (nt : v ∉ G.terminals p) : G.deg p v = 2 := by
  have ne : G.deg p v ≠ 1 := fun h => nt (mem_filter.mpr ⟨vp,h⟩)
  have := u.linear v vp
  have := (G.positive_iff p v).mpr vp
  omega

theorem Path.pair (u : G.Path p) (w : G.Path q) (d : Disjoint p q)
    (tips : G.terminals q = G.terminals p) (join : G.supp p ∩ G.supp q = G.terminals p) :
    G.Circuit (p ∪ q) := by
  have touched : (G.supp p ∩ G.supp q).Nonempty := by
    rw [join,← card_pos,u.two_terminals]
    decide
  refine ⟨u.nonempty.mono subset_union_left,u.connected.at_vertex w.connected touched,?_⟩
  intro v hv
  rw [G.supp_union,mem_union] at hv
  rw [G.deg_union_disjoint d]
  by_cases t : v ∈ G.terminals p
  · have t' : v ∈ G.terminals q := tips.symm ▸ t
    rw [(mem_filter.mp t).2,(mem_filter.mp t').2]
  have out : v ∉ G.supp p ∩ G.supp q := by rw [join]; exact t
  rcases hv with h|h
  · have nh : v ∉ G.supp q := fun hm => out (mem_inter.mpr ⟨h,hm⟩)
    rw [u.away h t,G.outside nh,add_zero]
  have nh : v ∉ G.supp p := fun hm => out (mem_inter.mpr ⟨hm,h⟩)
  rw [G.outside nh,w.away h (by rw [tips]; exact t),zero_add]

/-- Carrier edge sets, with no multiplicity from equal lengths,
orientations or path order. -/
def ThreeBranches (G : Graph V E) (a b c : ℕ) (s : Finset E) : Prop :=
  ∃ p q r : Finset E, G.Path p ∧ G.Path q ∧ G.Path r ∧
    p.card = a ∧ q.card = b ∧ r.card = c ∧ p ∪ q ∪ r = s ∧
    Disjoint p q ∧ Disjoint p r ∧ Disjoint q r ∧
    G.terminals q = G.terminals p ∧ G.terminals r = G.terminals p ∧
    G.supp p ∩ G.supp q = G.terminals p ∧ G.supp p ∩ G.supp r = G.terminals p ∧
    G.supp q ∩ G.supp r = G.terminals p

theorem theta_branches {a b c : ℕ} : G.HasTheta a b c s ↔ G.ThreeBranches a b c s := by
  constructor
  · rintro ⟨i,j,ci,cj,ni,nj,rfl,u,n,shared⟩
    let p := i ∩ j
    have pi : p ⊆ i := inter_subset_left
    have pj : p ⊆ j := inter_subset_right
    obtain ⟨w,iw,tw⟩ := ci.remainder u pi
    obtain ⟨z,iz,tz⟩ := cj.remainder u pj
    refine ⟨p,i \ p,j \ p,u,w,z,n,?_,?_,?_,?_,?_,?_,tw,tz,iw,iz,?_⟩
    · have := card_sdiff_add_card_eq_card pi
      change p.card = a at n
      omega
    · have := card_sdiff_add_card_eq_card pj
      change p.card = a at n
      omega
    · ext e
      simp only [p,mem_union,mem_sdiff,mem_inter]
      tauto
    · exact disjoint_left.mpr (fun _ m g => (mem_sdiff.mp g).2 m)
    · exact disjoint_left.mpr (fun _ m g => (mem_sdiff.mp g).2 m)
    · refine disjoint_left.mpr ?_
      intro e me he
      exact (mem_sdiff.mp me).2 (mem_inter.mpr ⟨(mem_sdiff.mp me).1,(mem_sdiff.mp he).1⟩)
    ext v
    rw [mem_inter]
    constructor
    · intro h
      have m : v ∈ G.supp i ∩ G.supp j :=
        mem_inter.mpr ⟨G.supp_mono sdiff_subset h.1,G.supp_mono sdiff_subset h.2⟩
      rw [shared] at m
      rw [← iw]
      exact mem_inter.mpr ⟨m,h.1⟩
    intro h
    have mw : v ∈ G.supp p ∩ G.supp (i \ p) := by rw [iw]; exact h
    have mz : v ∈ G.supp p ∩ G.supp (j \ p) := by rw [iz]; exact h
    exact ⟨(mem_inter.mp mw).2,(mem_inter.mp mz).2⟩
  rintro ⟨p,q,r,u,w,z,np,nq,nr,rfl,dq,dr,dqr,tq,tr,ip,ir,jr⟩
  have same : (p ∪ q) ∩ (p ∪ r) = p := by
    ext e
    simp only [mem_inter,mem_union]
    have cut : e ∈ q → e ∉ r := fun h => disjoint_left.mp dqr h
    tauto
  refine ⟨p ∪ q,p ∪ r,u.pair w dq tq ip,u.pair z dr tr ir,?_,?_,?_,?_,?_,?_⟩
  · rw [card_union_eq_card_add_card.mpr dq,np,nq]
  · rw [card_union_eq_card_add_card.mpr dr,np,nr]
  · ext e
    simp only [mem_union]
    tauto
  · rw [same]
    exact u
  · rw [same,np]
  rw [same,G.supp_union,G.supp_union]
  ext v
  have both : v ∈ G.supp q → v ∈ G.supp r → v ∈ G.supp p := by
    intro mq mr
    have m : v ∈ G.supp q ∩ G.supp r := mem_inter.mpr ⟨mq,mr⟩
    rw [jr] at m
    exact (mem_filter.mp m).1
  simp only [mem_inter,mem_union]
  tauto

theorem copies_eq_branches (G : Graph V E) (a b c : ℕ) :
    G.copies a b c = (Nat.card {s : Finset E // G.ThreeBranches a b c s} : ℤ) := by
  have eq : G.HasTheta a b c = G.ThreeBranches a b c :=
    funext fun _ => propext theta_branches
  unfold copies
  rw [eq]




end Surface.Graph
end

-- SurfaceLayout.lean
section




namespace Surface
open Finset

/-- Finite input data. The verifier checks every edge, vertex, catalogue
row and sector locally, including completeness of both incidence tables. -/
structure Layout (V E F I : Type) where
  x : E → V
  y : E → V
  adj : V → List E
  side : E → List F
  cycle : I → List E
  face : F → I
  names : E → List I
  rank : E → ℕ
  parent : E → E
  root : E
  pole : V

namespace Layout
set_option maxHeartbeats 800000
variable {V E F I : Type} [DecidableEq V] [DecidableEq E] [DecidableEq F]
  (L : Layout V E F I)

def ends (e : E) : Finset V := {L.x e,L.y e}
def star (v : V) := (L.adj v).toFinset
def sides (e : E) := (L.side e).toFinset
def ring (i : I) := (L.cycle i).toFinset
def rim (f : F) := L.ring (L.face f)

def edgeOK (e : E) : Prop :=
  L.x e ≠ L.y e ∧ (∀ v ∈ L.ends e, e ∈ L.star v) ∧
  (∀ a ∈ L.star (L.x e), L.ends e = L.ends a → e = a) ∧
  (e = L.root ∨ (L.rank (L.parent e) < L.rank e ∧
    (L.ends e ∩ L.ends (L.parent e)).Nonempty)) ∧
  (L.sides e).card = 2 ∧ (∀ f ∈ L.sides e, e ∈ L.rim f)

def vertexOK (v : V) : Prop :=
  (L.star v).Nonempty ∧ (∀ e ∈ L.star v, v ∈ L.ends e) ∧
  (3 ≤ (L.star v).card → ∀ e ∈ L.star v, ∀ t ∈ L.star v, e ≠ t →
    (L.sides e ∩ L.sides t).card ≤ 1)

def cycleOK (i : I) : Prop :=
  (L.ring i).Nonempty ∧
  (L.cycle i).IsChain (fun e d => (L.ends e ∩ L.ends d).Nonempty) ∧
  (∀ e ∈ L.ring i, ∀ v ∈ L.ends e, (L.star v ∩ L.ring i).card = 2)

def faceOK (f : F) : Prop :=
  6 ≤ (L.rim f).card ∧ 2 ∣ (L.rim f).card ∧
  ∀ e ∈ L.rim f, f ∈ L.sides e

instance (e : E) : Decidable (L.edgeOK e) := by unfold edgeOK; infer_instance
instance (v : V) : Decidable (L.vertexOK v) := by unfold vertexOK; infer_instance
instance (i : I) : Decidable (L.cycleOK i) := by unfold cycleOK; infer_instance
instance (f : F) : Decidable (L.faceOK f) := by unfold faceOK; infer_instance

def Valid : Prop := 3 ≤ (L.star L.pole).card ∧
  (∀ e, L.edgeOK e) ∧ (∀ v, L.vertexOK v) ∧
  (∀ i, L.cycleOK i) ∧ (∀ f, L.faceOK f)

instance [Fintype V] [Fintype E] [Fintype F] [Fintype I] :
    Decidable L.Valid := by unfold Valid; infer_instance

variable (h : L.Valid)

def graph (h : L.Valid) : Graph V E where
  ends := L.ends
  two e := by simp [ends,(h.2.1 e).1,card_insert_of_notMem]
  simple := by
    intro e a ha
    apply (h.2.1 e).2.2.1 a _ ha
    apply (h.2.1 a).2.1
    rw [← ha]
    simp [ends]

theorem edgeStar (s : Finset E) (v : V) :
    (L.graph h).edgeStar s v = L.star v ∩ s := by
  ext e
  rw [Graph.edgeStar,mem_filter,mem_inter]
  exact ⟨fun k => ⟨(h.2.1 e).2.1 v k.2,k.1⟩,
    fun k => ⟨k.2,(h.2.2.1 v).2.1 e k.1⟩⟩

theorem ringJoined (i : I) : (L.graph h).Joined (L.ring i) :=
  Graph.joined_chain (G := L.graph h) (h.2.2.2.1 i).2.1

theorem circuit (i : I) : (L.graph h).Circuit (L.ring i) := by
  refine ⟨(h.2.2.2.1 i).1,L.ringJoined h i,?_⟩
  intro v hv
  obtain ⟨e,me,ve⟩ := ((L.graph h).mem_supp _ _).mp hv
  rw [Graph.deg,L.edgeStar]
  exact (h.2.2.2.1 i).2.2 e me v ve

def catalogue (h : L.Valid) : (L.graph h).Catalogue I where
  left := L.x
  right := L.y
  ends _ := rfl
  out := L.adj
  complete e v hv := List.mem_toFinset.mp ((h.2.1 e).2.1 v hv)
  rank := L.rank
  row := L.cycle
  starts := L.names
  circuit := L.circuit h


end Layout
end Surface
end

-- SurfaceEmbedding.lean
section

namespace Surface.Layout
open Finset Surface.Graph
set_option maxHeartbeats 800000
variable {V E F I : Type} [DecidableEq V] [DecidableEq E] [DecidableEq F]
  [Fintype V] [Fintype E] [Fintype F] (L : Layout V E F I) (h : L.Valid)

omit [Fintype V] [Fintype F] in
theorem connected : (L.graph h).Joined univ := by
  intro s sub used
  by_contra no
  have shift (a : Finset E) (ha : a.Nonempty) (root : L.root ∉ a) :
      ∃ v ∈ (L.graph h).supp a, v ∈ (L.graph h).supp (univ \ a) := by
    obtain ⟨e,me,least⟩ := a.exists_min_image L.rank ha
    rcases (h.2.1 e).2.2.2.1 with eq|⟨lt,v,hv⟩
    · exact (root (eq ▸ me)).elim
    have m : L.parent e ∉ a := fun h => (not_lt.mpr (least _ h)) lt
    obtain ⟨ve,vt⟩ := mem_inter.mp hv
    exact ⟨v,((L.graph h).mem_supp _ _).mpr ⟨e,me,ve⟩,
      ((L.graph h).mem_supp _ _).mpr ⟨L.parent e,mem_sdiff.mpr ⟨mem_univ _,m⟩,vt⟩⟩
  by_cases r : L.root ∈ s
  · obtain ⟨v,other,this⟩ := shift (univ \ s) (sdiff_nonempty.mpr sub.2)
      (fun m => (mem_sdiff.mp m).2 r)
    have eq : univ \ (univ \ s) = s := by ext; simp
    rw [eq] at this
    exact no ⟨v,this,other⟩
  exact no (shift s used r)

omit [Fintype F] in
theorem occupied : (L.graph h).supp univ = univ := by
  apply eq_univ_of_forall
  intro v
  obtain ⟨e,he⟩ := (h.2.2.1 v).1
  exact ((L.graph h).mem_supp _ _).mpr ⟨e,mem_univ _,(h.2.2.1 v).2.1 e he⟩

omit [Fintype F] in
theorem noncycle : ¬ (L.graph h).Circuit univ := by
  intro c
  have eq := c.regular L.pole (by rw [L.occupied]; exact mem_univ _)
  rw [Graph.deg,L.edgeStar,inter_univ] at eq
  have low := h.1
  omega

def uses (f : F) (e : E) : ℕ := if f ∈ L.sides e then 1 else 0

def sector (f : F) (v : V) (e t : E) : ℕ :=
  if e ≠ t ∧ v ∈ L.ends e ∧ v ∈ L.ends t ∧ f ∈ L.sides e ∧ f ∈ L.sides t then 1 else 0

omit [Fintype V] [Fintype E] [Fintype F] in
include h in
theorem correspondence (e : E) (f : F) : f ∈ L.sides e ↔ e ∈ L.rim f :=
  ⟨(h.2.1 e).2.2.2.2.2 f,(h.2.2.2.2 f).2.2 e⟩

omit [Fintype V] [Fintype F] in
include h in
theorem support (f : F) : supportOf (L.uses f) = L.rim f := by
  ext e
  simp only [supportOf,mem_filter,mem_univ,true_and,uses,L.correspondence h]
  by_cases m : e ∈ L.rim f <;> simp [m]

omit [Fintype V] [Fintype F] in
include h in
theorem size (f : F) : perimeter (L.uses f) = (L.rim f).card := by
  unfold perimeter uses
  simp only [L.correspondence h]
  simp

omit [Fintype V] [Fintype F] in
theorem row (f : F) (v : V) (e : E) (ve : v ∈ (L.graph h).ends e) :
    ∑ t, L.sector f v e t = L.uses f e := by
  change v ∈ L.ends e at ve
  by_cases m : f ∈ L.sides e
  · have re := (L.correspondence h e f).mp m
    have mv : v ∈ (L.graph h).supp (L.rim f) :=
      ((L.graph h).mem_supp _ _).mpr ⟨e,re,ve⟩
    have deg := (L.circuit h (L.face f)).regular v mv
    change ((L.graph h).edgeStar (L.rim f) v).card = 2 at deg
    have me : e ∈ (L.graph h).edgeStar (L.rim f) v := mem_filter.mpr ⟨re,ve⟩
    have eq : univ.filter (fun t => e ≠ t ∧ v ∈ L.ends e ∧ v ∈ L.ends t ∧
        f ∈ L.sides e ∧ f ∈ L.sides t) = ((L.graph h).edgeStar (L.rim f) v).erase e := by
      ext t
      simp only [mem_filter,mem_erase,mem_univ,true_and,Graph.edgeStar,ve,m]
      change (e ≠ t ∧ (v ∈ L.ends t ∧ f ∈ L.sides t)) ↔
        t ≠ e ∧ t ∈ L.rim f ∧ v ∈ L.ends t
      rw [L.correspondence h,ne_comm]
      tauto
    unfold sector uses
    rw [← sum_filter,eq,sum_const,card_erase_of_mem me,deg,ite_eq_left m]
    decide
  simp [sector,uses,m]

omit [Fintype V] in
theorem unique (v : V) (e t : E) (hi : 3 ≤ (L.graph h).deg univ v) :
    ∑ f, L.sector f v e t ≤ 1 := by
  by_cases eq : e = t
  · simp [sector,eq]
  by_cases ve : v ∈ L.ends e
  · by_cases vt : v ∈ L.ends t
    · rw [Graph.deg,L.edgeStar,inter_univ] at hi
      have cap := (h.2.2.1 v).2.2 hi e ((h.2.1 e).2.1 v ve)
        t ((h.2.1 t).2.1 v vt) eq
      have matchSet : univ.filter (fun f => f ∈ L.sides e ∧ f ∈ L.sides t) =
          L.sides e ∩ L.sides t := by ext; simp
      simp only [sector,eq,ve,vt,true_and,ne_eq,not_false_eq_true,← sum_filter,
        matchSet,sum_const,smul_eq_mul,mul_one]
      exact cap
    simp [sector,vt]
  simp [sector,ve]

def map (h : L.Valid) : (L.graph h).Polygonal F where
  uses := L.uses
  angle := L.sector
  connected := L.connected h
  noncycle := L.noncycle h
  occupied f := by rw [L.support h]; exact (L.circuit h _).nonempty
  boundary f := by rw [L.support h]; exact (L.circuit h _).connected
  twice e := by simp [uses,(h.2.1 e).2.2.2.2.1]
  face_size f := by
    rw [L.size h]
    exact ⟨(h.2.2.2.2 f).1,(h.2.2.2.2 f).2.1⟩
  rows := L.row h
  symmetry f v e t := by
    unfold sector
    have eq : (e ≠ t ∧ v ∈ L.ends e ∧ v ∈ L.ends t ∧ f ∈ L.sides e ∧ f ∈ L.sides t) ↔
        t ≠ e ∧ v ∈ L.ends t ∧ v ∈ L.ends e ∧ f ∈ L.sides t ∧ f ∈ L.sides e := by
      rw [ne_comm]
      tauto
    simp only [eq]
  reduced f v e := by simp [sector]
  incident f v e t m := by
    unfold sector at m
    split at m
    · rename_i he
      exact he.2.1
    omega
  unique := L.unique h


end Surface.Layout
end

-- SurfaceDecode.lean
section

namespace Surface.Layout

def byte (x i : ℕ) := (x >>> (8*i)) % 256

def readEntry {n : ℕ} [NeZero n] (x i : ℕ) : Fin n :=
  ⟨byte x i % n,Nat.mod_lt _ (NeZero.pos n)⟩

def entry {m n : ℕ} [NeZero n] (x : ℕ) (i : Fin m) : Fin n :=
  readEntry x i.val

def segment {n : ℕ} [NeZero n] (x i : ℕ) : ℕ → List (Fin n)
  | 0 => []
  | k+1 => readEntry x i :: segment x (i+1) k

def line {m n : ℕ} [NeZero n] (d x : ℕ) (i : Fin m) : List (Fin n) :=
  segment x (d*i.val+1) (byte x (d*i.val))

end Surface.Layout
end

-- SurfaceCells.lean
section


namespace Surface.Graph
open Finset
set_option maxHeartbeats 750000

variable {V E F : Type} [DecidableEq V] [DecidableEq E] [DecidableEq F]
  [Fintype E] [Fintype F] (G : Graph V E)

/-- A circuit description of the cells of a subcubic map. -/
structure Cells (F : Type) [DecidableEq F] [Fintype F] where
  rim : F → Finset E
  connected : G.Joined univ
  proper : ¬ G.Circuit univ
  regular : ∀ f, G.Circuit (rim f)
  occupied : ∀ e, (univ.filter fun f => e ∈ rim f).card = 2
  subcubic : ∀ v, G.deg univ v ≤ 3
  size : ∀ f, 6 ≤ (rim f).card ∧ 2 ∣ (rim f).card

variable {G}
namespace Cells
variable (P : G.Cells F)

def around (e : E) := univ.filter fun f => e ∈ P.rim f

@[simp] theorem mem_around {e : E} {f : F} : f ∈ P.around e ↔ e ∈ P.rim f := by
  simp [around]

theorem joint (v : V) (e t : E) (ve : v ∈ G.ends e) (vt : v ∈ G.ends t)
    (ne : e ≠ t) (hi : 3 ≤ G.deg univ v) :
    (P.around e ∩ P.around t).card ≤ 1 := by
  by_contra large
  have ce : (P.around e).card = 2 := P.occupied e
  have ct : (P.around t).card = 2 := P.occupied t
  have eq : P.around e = P.around t := by
    have a : P.around e ∩ P.around t = P.around e :=
      eq_of_subset_of_card_le inter_subset_left (by omega)
    have b : P.around e ∩ P.around t = P.around t :=
      eq_of_subset_of_card_le inter_subset_right (by omega)
    exact a.symm.trans b
  have size : (G.edgeStar univ v).card = 3 := le_antisymm (P.subcubic v) hi
  have more : ¬ G.edgeStar univ v ⊆ ({e,t} : Finset E) := by
    intro h
    have bad := card_le_card h
    simp [ne,size] at bad
  obtain ⟨u,m⟩ := sdiff_nonempty.mpr more
  obtain ⟨mem,out⟩ := mem_sdiff.mp m
  obtain ⟨ue,ut⟩ : u ≠ e ∧ u ≠ t := by simpa using out
  have star : G.edgeStar univ v = {u,e,t} := by
    symm
    refine eq_of_subset_of_card_le ?_ ?_
    · intro a ha
      simp at ha
      rcases ha with rfl|rfl|rfl
      · exact mem
      · exact mem_filter.mpr ⟨mem_univ _,ve⟩
      exact mem_filter.mpr ⟨mem_univ _,vt⟩
    simp [size,ne,ue,ut]
  have count : (P.around u).card = 2 := P.occupied u
  obtain ⟨f,hf⟩ := card_pos.mp (show 0 < (P.around u).card by omega)
  have fu := P.mem_around.mp hf
  have vu := (mem_filter.mp mem).2
  have n : (G.edgeStar (P.rim f) v).card = 2 :=
    (P.regular f).regular v ((G.mem_supp _ _).mpr ⟨u,fu,vu⟩)
  have equiv : e ∈ P.rim f ↔ t ∈ P.rim f := by rw [← P.mem_around,eq,P.mem_around]
  by_cases used : e ∈ P.rim f
  · have all : G.edgeStar univ v ⊆ G.edgeStar (P.rim f) v := by
      rw [star]
      intro a ma
      simp at ma
      rcases ma with rfl|rfl|rfl
      · exact mem_filter.mpr ⟨fu,vu⟩
      · exact mem_filter.mpr ⟨used,ve⟩
      exact mem_filter.mpr ⟨equiv.mp used,vt⟩
    have := card_le_card all
    omega
  have sub : G.edgeStar (P.rim f) v ⊆ {u} := by
    intro a ma
    have av := (mem_filter.mp ma).2
    have af := (mem_filter.mp ma).1
    have m : a ∈ G.edgeStar univ v := mem_filter.mpr ⟨mem_univ _,av⟩
    rw [star] at m
    simp at m
    rcases m with h|h|h
    · exact mem_singleton.mpr h
    · subst a
      contradiction
    subst a
    exact False.elim (used (equiv.mpr af))
  have := card_le_card sub
  rw [card_singleton] at this
  omega

def uses (f : F) (e : E) : ℕ := if e ∈ P.rim f then 1 else 0

def sector (f : F) (v : V) (e t : E) : ℕ :=
  if e ≠ t ∧ e ∈ G.edgeStar (P.rim f) v ∧ t ∈ G.edgeStar (P.rim f) v then 1 else 0

theorem support (f : F) : supportOf (P.uses f) = P.rim f := by
  ext e
  constructor
  · intro m
    have pos : 0 < P.uses f e := (mem_filter.mp m).2
    by_contra bad
    simp [uses,bad] at pos
  intro m
  exact mem_filter.mpr ⟨mem_univ e,show 0 < P.uses f e by simp [uses,m]⟩

theorem row (f : F) (v : V) (e : E) (ve : v ∈ G.ends e) :
    ∑ t, P.sector f v e t = P.uses f e := by
  by_cases ef : e ∈ P.rim f
  · have em : e ∈ G.edgeStar (P.rim f) v := mem_filter.mpr ⟨ef,ve⟩
    have n : (G.edgeStar (P.rim f) v).card = 2 :=
      (P.regular f).regular v ((G.mem_supp _ _).mpr ⟨e,ef,ve⟩)
    have matchSet : univ.filter (fun t => e ≠ t ∧ e ∈ G.edgeStar (P.rim f) v ∧
        t ∈ G.edgeStar (P.rim f) v) = (G.edgeStar (P.rim f) v).erase e := by
      ext t
      simp [em,ne_comm]
    unfold sector uses
    rw [← sum_filter,matchSet,sum_const,card_erase_of_mem em,n,ite_eq_left ef]
    decide
  simp [sector,uses,edgeStar,ef]

theorem unique (v : V) (e t : E) (hi : 3 ≤ G.deg univ v) :
    ∑ f, P.sector f v e t ≤ 1 := by
  have sub : univ.filter (fun f => e ≠ t ∧ e ∈ G.edgeStar (P.rim f) v ∧
      t ∈ G.edgeStar (P.rim f) v) ⊆ P.around e ∩ P.around t := by
    intro f hf
    obtain ⟨_,a,b⟩ := (mem_filter.mp hf).2
    exact mem_inter.mpr ⟨P.mem_around.mpr (mem_filter.mp a).1,
      P.mem_around.mpr (mem_filter.mp b).1⟩
  by_cases ok : e ≠ t ∧ v ∈ G.ends e ∧ v ∈ G.ends t
  · unfold sector
    rw [← sum_filter,sum_const,smul_eq_mul,mul_one]
    exact (card_le_card sub).trans (P.joint v e t ok.2.1 ok.2.2 ok.1 hi)
  have zero (f : F) : P.sector f v e t = 0 := by
    unfold sector
    apply ite_eq_right
    exact fun c => ok ⟨c.1,(mem_filter.mp c.2.1).2,(mem_filter.mp c.2.2).2⟩
  simp [zero]

def map : G.Polygonal F where
  uses := P.uses
  angle := P.sector
  connected := P.connected
  noncycle := P.proper
  occupied f := by rw [P.support]; exact (P.regular f).nonempty
  boundary f := by rw [P.support]; exact (P.regular f).connected
  twice e := by simpa [uses] using P.occupied e
  face_size f := by simpa [perimeter,uses] using P.size f
  rows := P.row
  symmetry f v e t := by simp [sector,ne_comm,and_comm]
  reduced f v e := by simp [sector]
  incident f v e t m := by
    unfold sector at m
    split at m
    · rename_i h
      exact (mem_filter.mp h.2.1).2
    omega
  unique := P.unique


end Cells
end Surface.Graph
end

-- SurfaceFaithful.lean
section



/-!
The local discharging hypotheses allow a relaxation of cellular embeddings.
For the lower bounds we check that all facial polygons are simple and that
the sectors around each vertex form one connected link. Gluing the two
sides of each edge then gives a closed combinatorial surface.
-/
namespace Surface
open Finset Surface.Graph
set_option maxHeartbeats 550000
variable {V E F I : Type} [DecidableEq V] [DecidableEq E] [DecidableEq F]
  [Fintype E] [Fintype F] {G : Graph V E}

namespace Graph.Polygonal
variable (P : G.Polygonal F)

/-- No partition of a vertex link into two nonempty parts separates
all incident sectors. The vertices of the link are the incident edges. -/
def ConnectedLink (v : V) : Prop :=
  ∀ a ⊂ G.edgeStar univ v, a.Nonempty →
    ∃ e ∈ a, ∃ t ∈ G.edgeStar univ v \ a, ∃ f, 0 < P.angle f v e t

/-- All facial boundaries are simple circuits, and each vertex has one
link. The two sides and sector row sums are part of Polygonal. -/
def RegularMap : Prop :=
  (∀ f, G.Circuit (P.edges f)) ∧ ∀ v, P.ConnectedLink v

theorem incident_sector {v : V} {e : E} (he : e ∈ G.edgeStar univ v) :
    ∃ t ∈ G.edgeStar univ v, e ≠ t ∧ ∃ f, 0 < P.angle f v e t := by
  have sum : ∑ f, ∑ t, P.angle f v e t = 2 := by
    simp only [fun f => P.rows f v e (mem_filter.mp he).2,P.twice]
  by_contra no
  have zero (f : F) (t : E) : P.angle f v e t = 0 := by
    by_contra! nz
    have pos := Nat.pos_of_ne_zero nz
    obtain ⟨mt,ne⟩ := P.adjacent pos
    exact no ⟨t,mem_filter.mpr ⟨mem_univ _,(mem_filter.mp mt).2⟩,ne,f,pos⟩
  simp [zero] at sum

theorem link_of_subcubic {v : V} (low : G.deg univ v ≤ 3) : P.ConnectedLink v := by
  intro a sub nonempty
  obtain ⟨e,ea⟩ := nonempty
  obtain ⟨t,mt⟩ := sdiff_nonempty.mpr sub.2
  obtain ⟨et,met,ne,f,hf⟩ := P.incident_sector (sub.1 ea)
  obtain ⟨tt,mtt,nt,g,hg⟩ := P.incident_sector (mem_sdiff.mp mt).1
  by_cases first : et ∈ a
  · by_cases second : tt ∈ a
    · exact ⟨tt,second,t,mt,g,by rw [P.symmetry]; exact hg⟩
    have l : 1 < a.card := one_lt_card.mpr ⟨e,ea,et,first,ne⟩
    have r : 1 < (G.edgeStar univ v \ a).card :=
      one_lt_card.mpr ⟨t,mt,tt,mem_sdiff.mpr ⟨mtt,second⟩,nt⟩
    have := card_sdiff_add_card_eq_card sub.1
    unfold deg at low
    omega
  exact ⟨e,ea,et,mem_sdiff.mpr ⟨met,first⟩,f,hf⟩

theorem regular_side (h : P.RegularMap) (f : F) (e : E) (m : e ∈ P.edges f) :
    P.uses f e = 1 := P.simple_uses (h.1 f) e m


end Graph.Polygonal

theorem Layout.regularMap [Fintype V] (L : Layout V E F I) (h : L.Valid)
    (small : ∀ v, (L.star v).card ≤ 3) : (L.map h).RegularMap := by
  constructor
  · intro f
    change (L.graph h).Circuit (supportOf (L.uses f))
    rw [L.support h]
    exact L.circuit h (L.face f)
  intro v
  apply (L.map h).link_of_subcubic
  rw [Graph.deg,L.edgeStar,inter_univ]
  exact small v

theorem Graph.Cells.regularMap (C : G.Cells F) : C.map.RegularMap := by
  constructor
  · intro f
    change G.Circuit (supportOf (C.uses f))
    rw [C.support]
    exact C.regular f
  exact fun v => C.map.link_of_subcubic (C.subcubic v)



end Surface
end

-- SurfaceCellular.lean
section


namespace Surface.Graph
open Finset
set_option maxHeartbeats 750000

variable {V E F : Type} [DecidableEq V] [DecidableEq E] [DecidableEq F]
  [Fintype E] [Fintype F] (G : Graph V E)

/-- A polygonal presentation of a closed surface with simple faces and connected links. -/
structure Cellular (F : Type) [DecidableEq F] [Fintype F] where
  rim : F → Finset E
  connected : G.Joined univ
  proper : ¬ G.Circuit univ
  regular : ∀ f, G.Circuit (rim f)
  occupied : ∀ e, (univ.filter fun f => e ∈ rim f).card = 2
  link : ∀ v, ∀ a ⊂ G.edgeStar univ v, a.Nonempty →
    ∃ e ∈ a, ∃ t ∈ G.edgeStar univ v \ a, ∃ f, e ∈ rim f ∧ t ∈ rim f
  size : ∀ f, 6 ≤ (rim f).card ∧ 2 ∣ (rim f).card

variable {G}
namespace Cellular
variable (P : G.Cellular F)

def around (e : E) := univ.filter fun f => e ∈ P.rim f

@[simp] theorem mem_around {e : E} {f : F} : f ∈ P.around e ↔ e ∈ P.rim f := by
  simp [around]

theorem joint (v : V) (e t : E) (ve : v ∈ G.ends e) (vt : v ∈ G.ends t)
    (ne : e ≠ t) (hi : 3 ≤ G.deg univ v) :
    (P.around e ∩ P.around t).card ≤ 1 := by
  by_contra large
  have ce : (P.around e).card = 2 := P.occupied e
  have ct : (P.around t).card = 2 := P.occupied t
  have eq : P.around e = P.around t := by
    have a : P.around e ∩ P.around t = P.around e :=
      eq_of_subset_of_card_le inter_subset_left (by omega)
    have b : P.around e ∩ P.around t = P.around t :=
      eq_of_subset_of_card_le inter_subset_right (by omega)
    exact a.symm.trans b
  have sub : ({e,t} : Finset E) ⊂ G.edgeStar univ v := by
    constructor
    · exact insert_subset (mem_filter.mpr ⟨mem_univ _,ve⟩)
        (singleton_subset_iff.mpr (mem_filter.mpr ⟨mem_univ _,vt⟩))
    intro all
    have bad := card_le_card all
    unfold deg at hi
    simp [ne] at bad
    omega
  obtain ⟨a,ma,b,mb,f,af,bf⟩ := P.link v _ sub (insert_nonempty _ _)
  have vb : v ∈ G.ends b := (mem_filter.mp (mem_sdiff.mp mb).1).2
  have eb : e ≠ b := by
    intro h
    exact (mem_sdiff.mp mb).2 (mem_insert.mpr (Or.inl h.symm))
  have tb : t ≠ b := by
    intro h
    exact (mem_sdiff.mp mb).2 (mem_insert.mpr (Or.inr (mem_singleton.mpr h.symm)))
  have equiv : e ∈ P.rim f ↔ t ∈ P.rim f := by rw [← P.mem_around,eq,P.mem_around]
  have ef : e ∈ P.rim f := by
    simp only [mem_insert,mem_singleton] at ma
    rcases ma with rfl|rfl
    · exact af
    exact equiv.mpr af
  have full : ({e,t,b} : Finset E) ⊆ G.edgeStar (P.rim f) v :=
    insert_subset (mem_filter.mpr ⟨ef,ve⟩) (insert_subset (mem_filter.mpr ⟨equiv.mp ef,vt⟩)
      (singleton_subset_iff.mpr (mem_filter.mpr ⟨bf,vb⟩)))
  have len : (G.edgeStar (P.rim f) v).card = 2 :=
    (P.regular f).regular v ((G.mem_supp _ _).mpr ⟨e,ef,ve⟩)
  have := card_le_card full
  simp [ne,eb,tb,len] at this

def uses (f : F) (e : E) : ℕ := if e ∈ P.rim f then 1 else 0

def sector (f : F) (v : V) (e t : E) : ℕ :=
  if e ≠ t ∧ e ∈ G.edgeStar (P.rim f) v ∧ t ∈ G.edgeStar (P.rim f) v then 1 else 0

theorem support (f : F) : supportOf (P.uses f) = P.rim f := by
  ext e
  constructor
  · intro m
    have pos : 0 < P.uses f e := (mem_filter.mp m).2
    by_contra bad
    simp [uses,bad] at pos
  intro m
  exact mem_filter.mpr ⟨mem_univ e,show 0 < P.uses f e by simp [uses,m]⟩

theorem row (f : F) (v : V) (e : E) (ve : v ∈ G.ends e) :
    ∑ t, P.sector f v e t = P.uses f e := by
  by_cases ef : e ∈ P.rim f
  · have em : e ∈ G.edgeStar (P.rim f) v := mem_filter.mpr ⟨ef,ve⟩
    have n : (G.edgeStar (P.rim f) v).card = 2 :=
      (P.regular f).regular v ((G.mem_supp _ _).mpr ⟨e,ef,ve⟩)
    have matchSet : univ.filter (fun t => e ≠ t ∧ e ∈ G.edgeStar (P.rim f) v ∧
        t ∈ G.edgeStar (P.rim f) v) = (G.edgeStar (P.rim f) v).erase e := by
      ext t
      simp [em,ne_comm]
    unfold sector uses
    rw [← sum_filter,matchSet,sum_const,card_erase_of_mem em,n,ite_eq_left ef]
    decide
  simp [sector,uses,edgeStar,ef]

theorem unique (v : V) (e t : E) (hi : 3 ≤ G.deg univ v) :
    ∑ f, P.sector f v e t ≤ 1 := by
  have sub : univ.filter (fun f => e ≠ t ∧ e ∈ G.edgeStar (P.rim f) v ∧
      t ∈ G.edgeStar (P.rim f) v) ⊆ P.around e ∩ P.around t := by
    intro f hf
    obtain ⟨_,a,b⟩ := (mem_filter.mp hf).2
    exact mem_inter.mpr ⟨P.mem_around.mpr (mem_filter.mp a).1,
      P.mem_around.mpr (mem_filter.mp b).1⟩
  by_cases ok : e ≠ t ∧ v ∈ G.ends e ∧ v ∈ G.ends t
  · unfold sector
    rw [← sum_filter,sum_const,smul_eq_mul,mul_one]
    exact (card_le_card sub).trans (P.joint v e t ok.2.1 ok.2.2 ok.1 hi)
  have zero (f : F) : P.sector f v e t = 0 := by
    unfold sector
    apply ite_eq_right
    exact fun c => ok ⟨c.1,(mem_filter.mp c.2.1).2,(mem_filter.mp c.2.2).2⟩
  simp [zero]

def map : G.Polygonal F where
  uses := P.uses
  angle := P.sector
  connected := P.connected
  noncycle := P.proper
  occupied f := by rw [P.support]; exact (P.regular f).nonempty
  boundary f := by rw [P.support]; exact (P.regular f).connected
  twice e := by simpa [uses] using P.occupied e
  face_size f := by simpa [perimeter,uses] using P.size f
  rows := P.row
  symmetry f v e t := by simp [sector,ne_comm,and_comm]
  reduced f v e := by simp [sector]
  incident f v e t m := by
    unfold sector at m
    split at m
    · rename_i h
      exact (mem_filter.mp h.2.1).2
    omega
  unique := P.unique


end Cellular
end Surface.Graph
end

-- SurfaceCellLinks.lean
section


namespace Surface.Graph.Cellular
open Finset
variable {V E F : Type} [DecidableEq V] [DecidableEq E] [DecidableEq F]
  [Fintype E] [Fintype F] {G : Graph V E} (P : G.Cellular F)

theorem regularMap : P.map.RegularMap := by
  constructor
  · intro f
    change G.Circuit (supportOf (P.uses f))
    rw [P.support]
    exact P.regular f
  intro v a sub nz
  obtain ⟨e,me,t,mt,f,ef,tf⟩ := P.link v a sub nz
  have ve := (mem_filter.mp (sub.1 me)).2
  have vt := (mem_filter.mp (mem_sdiff.mp mt).1).2
  have ne : e ≠ t := fun eq => (mem_sdiff.mp mt).2 (eq ▸ me)
  refine ⟨e,me,t,mt,f,?_⟩
  change 0 < P.sector f v e t
  unfold sector
  rw [ite_eq_left ⟨ne,mem_filter.mpr ⟨ef,ve⟩,mem_filter.mpr ⟨tf,vt⟩⟩]
  decide


end Surface.Graph.Cellular
end

-- SurfaceFlags.lean
section



/-!
A flag is one endpoint of a facial side. The edge reversal and corner
involutions describe a closed facial walk. The two flags of a fixed
vertex-edge incidence are the two sides of the edge there. Links are
connected in the graph whose vertices are the incident edges and whose
adjacencies are the corner involutions. Twisting is allowed.
-/
namespace Surface.Graph
open Finset
set_option maxHeartbeats 720000
variable {V E F D : Type} [DecidableEq V] [DecidableEq E] [DecidableEq F]
  [DecidableEq D] [Fintype E] [Fintype F] [Fintype D] (G : Graph V E)

structure Flags (F D : Type) [DecidableEq F] [Fintype F] [DecidableEq D] [Fintype D] where
  edge : D → E
  vertex : D → V
  face : D → F
  along : D → D
  corner : D → D
  connected : G.Joined univ
  proper : ¬ G.Circuit univ
  minimum : ∀ v, 2 ≤ G.deg univ v
  incidence : ∀ d, vertex d ∈ G.ends (edge d)
  along_inv : Function.Involutive along
  different : ∀ d, vertex (along d) ≠ vertex d
  same_edge : ∀ d, edge (along d) = edge d
  same_side : ∀ d, face (along d) = face d
  corner_inv : Function.Involutive corner
  moved : ∀ d, corner d ≠ d
  same_vertex : ∀ d, vertex (corner d) = vertex d
  same_face : ∀ d, face (corner d) = face d
  two : ∀ v e, v ∈ G.ends e →
    (univ.filter fun d => vertex d = v ∧ edge d = e).card = 2
  links : ∀ v, ∀ a ⊂ G.edgeStar univ v, a.Nonempty →
    ∃ d, vertex d = v ∧ edge d ∈ a ∧ edge (corner d) ∉ a
  facial : ∀ f, ∀ a ⊂ univ.filter (fun d => face d = f), a.Nonempty →
    ∃ d ∈ a, along d ∉ a ∨ corner d ∉ a
  perimeter : ∀ f,
    12 ≤ (univ.filter fun d => face d = f).card ∧
    4 ∣ (univ.filter fun d => face d = f).card

namespace Flags
variable {G} (M : G.Flags F D)
noncomputable section

def around (v : V) (e : E) := univ.filter (fun d => M.vertex d = v ∧ M.edge d = e)
def whole (f : F) := univ.filter (fun d => M.face d = f)
def side (f : F) (v : V) (e : E) := (M.around v e).filter (fun d => M.face d = f)
def corners (f : F) (v : V) (e t : E) :=
  (M.side f v e).filter (fun d => M.edge (M.corner d) = t)
def angle (f : F) (v : V) (e t : E) := (M.corners f v e t).card

@[simp] theorem mem_around {v : V} {e : E} {d : D} :
    d ∈ M.around v e ↔ M.vertex d = v ∧ M.edge d = e := by simp [around]

@[simp] theorem mem_side {v : V} {e : E} {f : F} {d : D} :
    d ∈ M.side f v e ↔ (M.vertex d = v ∧ M.edge d = e) ∧ M.face d = f := by
  simp [side]

@[simp] theorem mem_whole {f : F} {d : D} :
    d ∈ M.whole f ↔ M.face d = f := by simp [whole]

def base (G : Graph V E) (e : E) : V :=
  Classical.choose (card_pos.mp (show 0 < (G.ends e).card by rw [G.two]; decide))

omit [DecidableEq E] [Fintype E] in
theorem base_mem (e : E) : base G e ∈ G.ends e :=
  Classical.choose_spec (card_pos.mp (show 0 < (G.ends e).card by rw [G.two]; decide))

def uses (f : F) (e : E) := (M.side f (base G e) e).card

theorem along_move {f : F} {e : E} {v w : V} (ve : v ∈ G.ends e) (we : w ∈ G.ends e)
    (ne : v ≠ w) (d : D) (m : d ∈ M.side f v e) : M.along d ∈ M.side f w e := by
  obtain ⟨⟨x,y⟩,z⟩ := M.mem_side.mp m
  have a := M.incidence (M.along d)
  rw [M.same_edge,y,G.ends_pair ve we ne,mem_insert,mem_singleton] at a
  have b : M.vertex (M.along d) = w := a.resolve_left (fun h => M.different d (h.trans x.symm))
  exact M.mem_side.mpr ⟨⟨b,(M.same_edge d).trans y⟩,(M.same_side d).trans z⟩

theorem side_count (f : F) (v : V) (e : E) (ve : v ∈ G.ends e) :
    (M.side f v e).card = M.uses f e := by
  unfold uses
  by_cases eq : v = base G e
  · rw [eq]
  exact card_bij' (fun d _ => M.along d) (fun d _ => M.along d)
    (M.along_move ve (base_mem e) eq) (M.along_move (base_mem e) ve (Ne.symm eq))
    (fun d _ => M.along_inv d) (fun d _ => M.along_inv d)

theorem twice (e : E) : ∑ f, M.uses f e = 2 := by
  unfold uses side
  rw [sum_card_fiberwise_eq_card_filter]
  simpa [around] using M.two (base G e) e (base_mem e)

theorem rows (f : F) (v : V) (e : E) (ve : v ∈ G.ends e) :
    ∑ t, M.angle f v e t = M.uses f e := by
  unfold angle corners
  rw [sum_card_fiberwise_eq_card_filter]
  simpa using M.side_count f v e ve

theorem face_edge (f : F) (e : E) :
    ((M.whole f).filter fun d => M.edge d = e).card = 2*M.uses f e := by
  let s := (M.whole f).filter fun d => M.edge d = e
  have bound : s.filter (fun d => M.vertex d ∈ G.ends e) = s := by
    apply filter_true_of_mem
    intro d md
    rw [← (mem_filter.mp md).2]
    exact M.incidence d
  have count := sum_card_fiberwise_eq_card_filter s (G.ends e) M.vertex
  rw [bound] at count
  change s.card = _
  rw [← count]
  calc
    _ = ∑ _ ∈ G.ends e, M.uses f e := by
      refine sum_congr rfl ?_
      intro v hv
      have eq : s.filter (fun d => M.vertex d = v) = M.side f v e := by
        ext d
        simp [s,and_assoc,and_comm,and_left_comm]
      rw [eq,M.side_count f v e hv]
    _ = _ := by rw [sum_const,G.two,smul_eq_mul]

theorem length (f : F) : (M.whole f).card = 2*Graph.perimeter (M.uses f) := by
  have count := sum_card_fiberwise_eq_card_filter (M.whole f) univ M.edge
  simp only [M.face_edge,mem_univ,filter_true,← mul_sum] at count
  exact count.symm

theorem sizes (f : F) : 6 ≤ Graph.perimeter (M.uses f) ∧ 2 ∣ Graph.perimeter (M.uses f) := by
  have len := M.length f
  have bd : 12 ≤ (M.whole f).card ∧ 4 ∣ (M.whole f).card := M.perimeter f
  omega

theorem support {f : F} {e : E} :
    e ∈ supportOf (M.uses f) ↔ ∃ d ∈ M.whole f, M.edge d = e := by
  have len := M.face_edge f e
  simp only [supportOf,mem_filter,mem_univ,true_and]
  constructor
  · intro he
    obtain ⟨d,md⟩ := card_pos.mp (show 0 < ((M.whole f).filter fun d => M.edge d = e).card by omega)
    exact ⟨d,mem_filter.mp md⟩
  rintro ⟨d,m,w⟩
  have nz := card_pos.mpr (show ((M.whole f).filter fun d => M.edge d = e).Nonempty from
    ⟨d,mem_filter.mpr ⟨m,w⟩⟩)
  omega

theorem occupied (f : F) : (supportOf (M.uses f)).Nonempty := by
  have h : 12 ≤ (M.whole f).card := (M.perimeter f).1
  obtain ⟨d,md⟩ := card_pos.mp (show 0 < (M.whole f).card by omega)
  exact ⟨M.edge d,M.support.mpr ⟨d,md,rfl⟩⟩

theorem boundary (f : F) : G.Joined (supportOf (M.uses f)) := by
  intro a sub nz
  let s := (M.whole f).filter fun d => M.edge d ∈ a
  obtain ⟨e,me⟩ := nz
  obtain ⟨d,md,ed⟩ := M.support.mp (sub.1 me)
  have used : s.Nonempty := ⟨d,mem_filter.mpr ⟨md,ed.symm ▸ me⟩⟩
  have lt : s ⊂ M.whole f := by
    refine ⟨filter_subset _ _,?_⟩
    intro rev
    apply sub.2
    intro t ht
    obtain ⟨u,mu,rfl⟩ := M.support.mp ht
    exact (mem_filter.mp (rev mu)).2
  obtain ⟨u,m,off⟩ := M.facial f s lt used
  obtain ⟨fm,em⟩ := mem_filter.mp m
  have along_ok : M.along u ∈ s :=
    mem_filter.mpr ⟨M.mem_whole.mpr ((M.same_side u).trans (M.mem_whole.mp fm)),by rw [M.same_edge];exact em⟩
  have cn := off.resolve_left (fun h => h along_ok)
  have t : M.corner u ∈ M.whole f :=
    M.mem_whole.mpr ((M.same_face u).trans (M.mem_whole.mp fm))
  have edge : M.edge (M.corner u) ∈ supportOf (M.uses f) \ a :=
    mem_sdiff.mpr ⟨M.support.mpr ⟨_,t,rfl⟩,fun h => cn (mem_filter.mpr ⟨t,h⟩)⟩
  exact ⟨M.vertex u,(G.mem_supp _ _).mpr ⟨_,em,M.incidence u⟩,
    (G.mem_supp _ _).mpr ⟨_,edge,by rw [← M.same_vertex u]; exact M.incidence _⟩⟩




end
end Flags
end Surface.Graph
end

-- SurfaceFlagLinks.lean
section


namespace Surface.Graph.Flags
open Finset
set_option maxHeartbeats 700000
variable {V E F D : Type} [DecidableEq V] [DecidableEq E] [DecidableEq F]
  [DecidableEq D] [Fintype E] [Fintype F] [Fintype D] {G : Graph V E} (M : G.Flags F D)
noncomputable section

theorem change_edge (d : D) : M.edge (M.corner d) ≠ M.edge d := by
  intro eq
  let v := M.vertex d
  let e := M.edge d
  have ve : v ∈ G.ends e := M.incidence d
  have sub : ({e} : Finset E) ⊂ G.edgeStar univ v := by
    refine ⟨singleton_subset_iff.mpr (mem_filter.mpr ⟨mem_univ _,ve⟩),?_⟩
    intro rev
    have count := card_le_card rev
    rw [card_singleton] at count
    have deg : 2 ≤ (G.edgeStar univ v).card := M.minimum _
    omega
  have all : ({M.corner d,d} : Finset D) = M.around v e := by
    refine eq_of_subset_of_card_le ?_ ?_
    · exact insert_subset (M.mem_around.mpr ⟨M.same_vertex d,eq⟩)
        (singleton_subset_iff.mpr (M.mem_around.mpr ⟨rfl,rfl⟩))
    have n : (M.around v e).card = 2 := M.two v e ve
    simp [n,M.moved]
  obtain ⟨w,x,y,out⟩ := M.links v _ sub (singleton_nonempty _)
  have m : w ∈ M.around v e := M.mem_around.mpr ⟨x,mem_singleton.mp y⟩
  rw [← all,mem_insert,mem_singleton] at m
  apply out
  rcases m with rfl|rfl
  · rw [M.corner_inv d]
    exact mem_singleton.mpr rfl
  exact mem_singleton.mpr eq

theorem flip {f : F} {v : V} {e t : E} (d : D) (m : d ∈ M.corners f v e t) :
    M.corner d ∈ M.corners f v t e := by
  obtain ⟨h,ed⟩ := mem_filter.mp m
  obtain ⟨⟨vd,md⟩,fd⟩ := M.mem_side.mp h
  exact mem_filter.mpr ⟨M.mem_side.mpr ⟨⟨(M.same_vertex d).trans vd,ed⟩,
    (M.same_face d).trans fd⟩,by rw [M.corner_inv d]; exact md⟩

theorem symmetry (f : F) (v : V) (e t : E) : M.angle f v e t = M.angle f v t e :=
  card_bij' (fun d _ => M.corner d) (fun d _ => M.corner d)
    M.flip M.flip (fun d _ => M.corner_inv d) (fun d _ => M.corner_inv d)

theorem incident (f : F) (v : V) (e t : E) (pos : 0 < M.angle f v e t) :
    v ∈ G.ends e := by
  obtain ⟨d,m⟩ := card_pos.mp (show 0 < (M.corners f v e t).card from pos)
  obtain ⟨⟨vd,ed⟩,_⟩ := M.mem_side.mp (mem_filter.mp m).1
  rw [← vd,← ed]
  exact M.incidence d

theorem reduced (f : F) (v : V) (e : E) : M.angle f v e e = 0 := by
  apply Nat.eq_zero_of_not_pos
  intro pos
  obtain ⟨d,m⟩ := card_pos.mp (show 0 < (M.corners f v e e).card from pos)
  obtain ⟨h,k⟩ := mem_filter.mp m
  exact M.change_edge d (k.trans (M.mem_side.mp h).1.2.symm)

theorem full_pair {v : V} {e t : E} (many : 2 ≤ ∑ f, M.angle f v e t) :
    v ∈ G.ends e ∧ ∀ d, M.vertex d = v → M.edge d = e → M.edge (M.corner d) = t := by
  let s := (M.around v e).filter fun d => M.edge (M.corner d) = t
  have count : (∑ f, M.angle f v e t) = s.card := by
    have eq (f : F) : M.corners f v e t = s.filter (fun d => M.face d = f) := by
      ext d
      simp [corners,s,and_assoc,and_comm,and_left_comm]
    simp only [angle,eq,sum_card_fiberwise_eq_card_filter,mem_univ,filter_true]
  rw [count] at many
  obtain ⟨d,m⟩ := card_pos.mp (show 0 < s.card by omega)
  obtain ⟨vd,ed⟩ := M.mem_around.mp (mem_filter.mp m).1
  have ve : v ∈ G.ends e := by rw [← vd,← ed]; exact M.incidence _
  have eq : s = M.around v e :=
    eq_of_subset_of_card_le (filter_subset _ _) ((M.two v e ve).le.trans many)
  refine ⟨ve,?_⟩
  intro w vw ew
  have h : w ∈ s := by rw [eq]; exact M.mem_around.mpr ⟨vw,ew⟩
  exact (mem_filter.mp h).2

theorem uniqueness (v : V) (e t : E) (high : 3 ≤ G.deg univ v) :
    ∑ f, M.angle f v e t ≤ 1 := by
  by_contra! many
  have rev : 2 ≤ ∑ f, M.angle f v t e := by
    have eq : ∑ f, M.angle f v t e = ∑ f, M.angle f v e t :=
      sum_congr rfl (fun f _ => M.symmetry f v t e)
    rw [eq]
    exact many
  obtain ⟨ve,first⟩ := M.full_pair many
  obtain ⟨vt,second⟩ := M.full_pair rev
  have sub : ({e,t} : Finset E) ⊂ G.edgeStar univ v := by
    refine ⟨insert_subset (mem_filter.mpr ⟨mem_univ _,ve⟩)
      (singleton_subset_iff.mpr (mem_filter.mpr ⟨mem_univ _,vt⟩)),?_⟩
    intro le
    have small : ({e,t} : Finset E).card ≤ 2 := by
      by_cases h : e = t <;> simp [h]
    have := (card_le_card le).trans small
    unfold deg at high
    omega
  obtain ⟨d,vd,m,off⟩ := M.links v _ sub (insert_nonempty _ _)
  apply off
  simp only [mem_insert,mem_singleton] at m ⊢
  exact m.elim (fun h => Or.inr (first d vd h)) (fun h => Or.inl (second d vd h))

def map : G.Polygonal F where
  uses := M.uses
  angle := M.angle
  connected := M.connected
  noncycle := M.proper
  occupied := M.occupied
  boundary := M.boundary
  twice := M.twice
  face_size := M.sizes
  rows := M.rows
  symmetry := M.symmetry
  reduced := M.reduced
  incident := M.incident
  unique := M.uniqueness

include M in
theorem occupied_vertices [Fintype V] : G.supp univ = univ := by
  apply eq_univ_of_forall
  intro v
  have lower : 2 ≤ G.deg univ v := M.minimum v
  exact (G.positive_iff _ _).mp (by omega)




end
end Surface.Graph.Flags
end

-- SurfaceConstructFlags.lean
section



/-!
Construct a flag map from the lower-bound examples. In a regular
polygonal map a flag is simply a triple (face, edge, endpoint).
-/
namespace Surface.Graph.Polygonal
open Finset
noncomputable section
set_option maxHeartbeats 750000
namespace PairChoice
variable {X : Type} [DecidableEq X] {s : Finset X} {x y : X} (n : s.card = 2) (m : x ∈ s)

def other (size : s.card = 2) (mem : x ∈ s) : X :=
  Classical.choose (card_pos.mp (show 0 < (s.erase x).card by
    rw [card_erase_of_mem mem,size]; decide))

theorem spec : other n m ≠ x ∧ other n m ∈ s :=
  mem_erase.mp (Classical.choose_spec (card_pos.mp (show 0 < (s.erase x).card by
    rw [card_erase_of_mem m,n]; decide)))

theorem unique (my : y ∈ s) (ne : y ≠ x) : other n m = y := by
  have low : (s.erase x).card ≤ 1 := by rw [card_erase_of_mem m,n]
  exact card_le_one_iff.mp low (mem_erase.mpr (spec n m)) (mem_erase.mpr ⟨ne,my⟩)

end PairChoice
open PairChoice

variable {V E F : Type} [DecidableEq V] [DecidableEq E] [DecidableEq F]
  [Fintype E] [Fintype F] {G : Graph V E} (P : G.Polygonal F)

abbrev Flag := {p : F × E × V // p.2.1 ∈ P.edges p.1 ∧ p.2.2 ∈ G.ends p.2.1}

def flagFace (d : P.Flag) := d.val.1
def flagEdge (d : P.Flag) := d.val.2.1
def flagVertex (d : P.Flag) := d.val.2.2

theorem flag_ext {d z : P.Flag} (a : P.flagFace d = P.flagFace z)
    (b : P.flagEdge d = P.flagEdge z) (c : P.flagVertex d = P.flagVertex z) : d = z :=
  Subtype.ext (Prod.ext a (Prod.ext b c))

theorem at_edge (d : P.Flag) : P.flagVertex d ∈ G.ends (P.flagEdge d) := d.property.2
theorem on_face (d : P.Flag) : P.flagEdge d ∈ P.edges (P.flagFace d) := d.property.1

def reversal (d : P.Flag) : P.Flag :=
  ⟨(P.flagFace d,P.flagEdge d,other (G.two _) (P.at_edge d)),
    P.on_face d,(spec (G.two _) (P.at_edge d)).2⟩

@[simp] theorem rev_face (d : P.Flag) : P.flagFace (P.reversal d) = P.flagFace d := rfl
@[simp] theorem rev_edge (d : P.Flag) : P.flagEdge (P.reversal d) = P.flagEdge d := rfl

theorem rev_diff (d : P.Flag) : P.flagVertex (P.reversal d) ≠ P.flagVertex d :=
  (spec (G.two _) (P.at_edge d)).1

theorem rev_unique (d : P.Flag) (v : V) (m : v ∈ G.ends (P.flagEdge d))
    (ne : v ≠ P.flagVertex d) : P.flagVertex (P.reversal d) = v :=
  PairChoice.unique (G.two _) (P.at_edge d) m ne

theorem rev_inv : Function.Involutive P.reversal := by
  intro d
  exact P.flag_ext rfl rfl (P.rev_unique (P.reversal d) _ (P.at_edge d) (Ne.symm (P.rev_diff d)))

theorem at_sector (d : P.Flag) :
    P.flagEdge d ∈ G.edgeStar (P.edges (P.flagFace d)) (P.flagVertex d) :=
  mem_filter.mpr ⟨P.on_face d,P.at_edge d⟩

variable (reg : P.RegularMap)
include reg in
theorem two_at_sector (d : P.Flag) :
    (G.edgeStar (P.edges (P.flagFace d)) (P.flagVertex d)).card = 2 :=
  (reg.1 (P.flagFace d)).regular _ ((G.mem_supp _ _).mpr ⟨_,P.on_face d,P.at_edge d⟩)

def stepFace (reg : P.RegularMap) (d : P.Flag) : P.Flag :=
  let t := other (P.two_at_sector reg d) (P.at_sector d)
  let m := mem_filter.mp (spec (P.two_at_sector reg d) (P.at_sector d)).2
  ⟨(P.flagFace d,t,P.flagVertex d),m.1,m.2⟩

@[simp] theorem step_face (d : P.Flag) : P.flagFace (P.stepFace reg d) = P.flagFace d := rfl
@[simp] theorem step_vertex (d : P.Flag) : P.flagVertex (P.stepFace reg d) = P.flagVertex d := rfl

theorem step_diff (d : P.Flag) : P.flagEdge (P.stepFace reg d) ≠ P.flagEdge d :=
  (spec (P.two_at_sector reg d) (P.at_sector d)).1

theorem step_unique (d : P.Flag) (e : E)
    (m : e ∈ G.edgeStar (P.edges (P.flagFace d)) (P.flagVertex d)) (ne : e ≠ P.flagEdge d) :
    P.flagEdge (P.stepFace reg d) = e :=
  PairChoice.unique (P.two_at_sector reg d) (P.at_sector d) m ne

theorem step_inv : Function.Involutive (P.stepFace reg) := by
  intro d
  exact P.flag_ext rfl (P.step_unique reg (P.stepFace reg d) _
    (P.at_sector d) (Ne.symm (P.step_diff reg d))) rfl

theorem step_moved (d : P.Flag) : P.stepFace reg d ≠ d :=
  fun eq => P.step_diff reg d (congrArg P.flagEdge eq)

include reg in
theorem links_at (v : V) (a : Finset E) (sub : a ⊂ G.edgeStar univ v) (nz : a.Nonempty) :
    ∃ d, P.flagVertex d = v ∧ P.flagEdge d ∈ a ∧ P.flagEdge (P.stepFace reg d) ∉ a := by
  obtain ⟨e,ea,t,mt,f,pos⟩ := reg.2 v _ sub nz
  obtain ⟨tf,ne⟩ := P.adjacent pos
  obtain ⟨ef,_⟩ := P.adjacent ((P.symmetry f v e t) ▸ pos)
  let d : P.Flag := ⟨(f,e,v),mem_filter.mp ef⟩
  have eq : P.flagEdge (P.stepFace reg d) = t := P.step_unique reg d t tf (Ne.symm ne)
  exact ⟨d,rfl,ea,by rw [eq]; exact (mem_sdiff.mp mt).2⟩

variable [Fintype V]
theorem align {a : Finset P.Flag} {f : F}
    (sub : a ⊆ univ.filter fun d => P.flagFace d = f)
    (closed : ∀ d ∈ a, P.reversal d ∈ a) {v : V} {e : E}
    (m : e ∈ a.image P.flagEdge) (ve : v ∈ G.ends e) :
    ∃ d ∈ a, P.flagFace d = f ∧ P.flagEdge d = e ∧ P.flagVertex d = v := by
  obtain ⟨d,md,rfl⟩ := mem_image.mp m
  have face := (mem_filter.mp (sub md)).2
  by_cases eq : v = P.flagVertex d
  · exact ⟨d,md,face,rfl,eq.symm⟩
  exact ⟨P.reversal d,closed _ md,face,rfl,P.rev_unique d v ve eq⟩

include reg in
theorem one_boundary (f : F) (a : Finset P.Flag)
    (lt : a ⊂ univ.filter fun d => P.flagFace d = f) (nz : a.Nonempty) :
    ∃ d ∈ a, P.reversal d ∉ a ∨ P.stepFace reg d ∉ a := by
  by_contra no
  have rev (d : P.Flag) (md : d ∈ a) : P.reversal d ∈ a := by
    by_contra bad
    exact no ⟨d,md,Or.inl bad⟩
  have step (d : P.Flag) (md : d ∈ a) : P.stepFace reg d ∈ a := by
    by_contra bad
    exact no ⟨d,md,Or.inr bad⟩
  let s := a.image P.flagEdge
  have sub : s ⊆ P.edges f := by
    intro e me
    obtain ⟨d,m,rfl⟩ := mem_image.mp me
    rw [← (mem_filter.mp (lt.1 m)).2]
    exact P.on_face d
  have all : P.edges f ⊆ s := by
    by_contra bad
    obtain ⟨v,va,vb⟩ := P.boundary f s ⟨sub,bad⟩ (nz.image _)
    obtain ⟨e,me,ve⟩ := (G.mem_supp v _).mp va
    obtain ⟨t,mt,vt⟩ := (G.mem_supp v _).mp vb
    obtain ⟨d,md,fd,ed,vd⟩ := P.align lt.1 rev me ve
    have eq : P.flagEdge (P.stepFace reg d) = t := by
      apply P.step_unique
      · rw [fd,vd]
        exact mem_filter.mpr ⟨(mem_sdiff.mp mt).1,vt⟩
      intro h
      exact (mem_sdiff.mp mt).2 ((h.trans ed).symm ▸ me)
    exact (mem_sdiff.mp mt).2 (mem_image.mpr ⟨_,step d md,eq⟩)
  apply lt.2
  intro d m
  have face := (mem_filter.mp m).2
  have edge : P.flagEdge d ∈ P.edges f := by rw [← face];exact P.on_face d
  obtain ⟨z,mz,fz,ez,vz⟩ := P.align lt.1 rev (all edge) (P.at_edge d)
  exact (P.flag_ext (fz.trans face.symm) ez vz) ▸ mz



end
end Surface.Graph.Polygonal
end

-- SurfacePolygonFlags.lean
section

namespace Surface.Graph.Polygonal
open Finset
noncomputable section
set_option maxHeartbeats 790000
variable {V E F : Type} [DecidableEq V] [DecidableEq E] [DecidableEq F]
  [Fintype V] [Fintype E] [Fintype F] {G : Graph V E} (P : G.Polygonal F) (reg : P.RegularMap)

omit [Fintype V] in
include reg in
theorem each_edge (e : E) :
    (univ.filter fun f => e ∈ P.edges f).card = 2 := by
  have eq (f : F) : P.uses f e = if e ∈ P.edges f then 1 else 0 := by
    by_cases m : e ∈ P.edges f
    · rw [ite_eq_left m]
      exact P.regular_side reg f e m
    rw [ite_eq_right m]
    exact Nat.eq_zero_of_not_pos (fun h => m (P.mem_edges.mpr h))
  calc
    _ = ∑ f, if e ∈ P.edges f then 1 else 0 := by
      rw [← sum_filter,sum_const,nsmul_eq_mul,Nat.cast_id,mul_one]
    _ = ∑ f, P.uses f e := sum_congr rfl (fun f _ => (eq f).symm)
    _ = 2 := P.twice e

include reg in
theorem two_flags (v : V) (e : E) (ve : v ∈ G.ends e) :
    (univ.filter fun d : P.Flag => P.flagVertex d = v ∧ P.flagEdge d = e).card = 2 := by
  rw [← P.each_edge reg e]
  apply card_bij (fun d _ => P.flagFace d)
  · intro d md
    have edge := (mem_filter.mp md).2.2
    exact mem_filter.mpr ⟨mem_univ _,edge ▸ P.on_face d⟩
  · intro d md z mz same
    obtain ⟨vd,ed⟩ := (mem_filter.mp md).2
    obtain ⟨vz,ez⟩ := (mem_filter.mp mz).2
    exact P.flag_ext same (ed.trans ez.symm) (vd.trans vz.symm)
  intro f mf
  let d : P.Flag := ⟨(f,e,v),(mem_filter.mp mf).2,ve⟩
  exact ⟨d,mem_filter.mpr ⟨mem_univ _,rfl,rfl⟩,rfl⟩

theorem flag_edge_count (f : F) (e : E) (ef : e ∈ P.edges f) :
    ((univ.filter fun d : P.Flag => P.flagFace d = f).filter fun d => P.flagEdge d = e).card = 2 := by
  rw [← G.two e]
  apply card_bij (fun d _ => P.flagVertex d)
  · intro d md
    rw [← (mem_filter.mp md).2]
    exact P.at_edge d
  · intro d md z mz same
    obtain ⟨hd,ed⟩ := mem_filter.mp md
    obtain ⟨hz,ez⟩ := mem_filter.mp mz
    exact P.flag_ext ((mem_filter.mp hd).2.trans (mem_filter.mp hz).2.symm) (ed.trans ez.symm) same
  intro v ve
  let d : P.Flag := ⟨(f,e,v),ef,ve⟩
  exact ⟨d,mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,rfl⟩,rfl⟩,rfl⟩

include reg in
theorem flag_length (f : F) :
    (univ.filter fun d : P.Flag => P.flagFace d = f).card = 2*P.len f := by
  let s := univ.filter fun d : P.Flag => P.flagFace d = f
  have bound : s.filter (fun d => P.flagEdge d ∈ P.edges f) = s := by
    apply filter_true_of_mem
    intro d m
    rw [← (mem_filter.mp m).2]
    exact P.on_face d
  have count := sum_card_fiberwise_eq_card_filter s (P.edges f) P.flagEdge
  rw [bound] at count
  change s.card = _
  rw [← count]
  calc
    _ = ∑ _ ∈ P.edges f, 2 := sum_congr rfl (fun e m => P.flag_edge_count f e m)
    _ = _ := by rw [sum_const,smul_eq_mul,P.simple_length (reg.1 f),mul_comm]

include reg in
theorem flag_perimeter (f : F) :
    12 ≤ (univ.filter fun d : P.Flag => P.flagFace d = f).card ∧
    4 ∣ (univ.filter fun d : P.Flag => P.flagFace d = f).card := by
  rw [P.flag_length reg]
  have len : 6 ≤ P.len f ∧ 2 ∣ P.len f := P.face_size f
  omega

include P in
theorem minimum_degree (occupied : G.supp univ = univ) (v : V) : 2 ≤ G.deg univ v := by
  have m : v ∈ G.supp univ := by rw [occupied];exact mem_univ _
  obtain ⟨e,he,ve⟩ := (G.mem_supp v _).mp m
  have me : e ∈ G.edgeStar univ v := mem_filter.mpr ⟨he,ve⟩
  obtain ⟨t,mt,ne,_⟩ := P.incident_sector me
  exact one_lt_card.mpr ⟨e,me,t,mt,ne⟩

def flags (reg : P.RegularMap) (occupied : G.supp univ = univ) : G.Flags F P.Flag where
  edge := P.flagEdge
  vertex := P.flagVertex
  face := P.flagFace
  along := P.reversal
  corner := P.stepFace reg
  connected := P.connected
  proper := P.noncycle
  minimum := P.minimum_degree occupied
  incidence := P.at_edge
  along_inv := P.rev_inv
  different := P.rev_diff
  same_edge := P.rev_edge
  same_side := P.rev_face
  corner_inv := P.step_inv reg
  moved := P.step_moved reg
  same_vertex := P.step_vertex reg
  same_face := P.step_face reg
  two := P.two_flags reg
  links := P.links_at reg
  facial := P.one_boundary reg
  perimeter := P.flag_perimeter reg




end
end Surface.Graph.Polygonal
end

-- SurfaceImmersion.lean
section


/-! Local pseudoforests pull back under graph immersions. The proof
uses multiplicity level sets and works at every integer threshold. -/
namespace Surface.Graph
open Finset

variable {V E W D : Type} [DecidableEq V] [DecidableEq E] [DecidableEq W] [DecidableEq D]

structure Immersion (G : Graph V E) (K : Graph W D) where
  vertex : V → W
  edge : E → D
  incidence : ∀ e, (G.ends e).image vertex = K.ends (edge e)
  locally : ∀ v e d, v ∈ G.ends e → v ∈ G.ends d → edge e = edge d → e = d

namespace Immersion
set_option maxHeartbeats 650000
variable {X Y : Type} [DecidableEq Y]

def level (f : X → Y) (s : Finset X) (n : ℕ) :=
  (s.image f).filter fun y => n < (s.filter fun x => f x = y).card

theorem level_sum (f : X → Y) (s : Finset X) {N : ℕ} (sz : s.card ≤ N) :
    ∑ n ∈ range N, (level f s n).card = s.card := by
  calc
    _ = ∑ n ∈ range N, ∑ y ∈ s.image f,
        if n < (s.filter fun x => f x = y).card then 1 else 0 := by simp [level]
    _ = ∑ y ∈ s.image f, ∑ n ∈ range N,
        if n < (s.filter fun x => f x = y).card then 1 else 0 := sum_comm
    _ = ∑ y ∈ s.image f, (s.filter fun x => f x = y).card := by
      apply sum_congr rfl
      intro y _
      let c := (s.filter fun x => f x = y).card
      have cn : c ≤ N := (card_filter_le _ _).trans sz
      have eq : (range N).filter (fun n => n < c) = range c := by
        ext n
        simp
        omega
      change (∑ n ∈ range N, if n < c then 1 else 0) = c
      rw [← sum_filter,eq]
      simp
    _ = _ := (card_eq_sum_card_image f s).symm

variable {G : Graph V E} {K : Graph W D} (p : Immersion G K)

omit [DecidableEq E] in
theorem supports (s : Finset E) (n : ℕ) :
    K.supp (level p.edge s n) ⊆ level p.vertex (G.supp s) n := by
  intro w hw
  obtain ⟨d,m,x⟩ := (K.mem_supp _ _).mp hw
  let pre := s.filter fun e => p.edge e = d
  let pick := fun e => (G.ends e).filter fun v => p.vertex v = w
  have big : n < pre.card := (mem_filter.mp m).2
  have every (e) (me : e ∈ pre) : (pick e).Nonempty := by
    have inc := p.incidence e
    rw [(mem_filter.mp me).2] at inc
    obtain ⟨v,hv,eq⟩ := mem_image.mp (inc.symm ▸ x : w ∈ (G.ends e).image p.vertex)
    exact ⟨v,mem_filter.mpr ⟨hv,eq⟩⟩
  have different : (pre : Set E).PairwiseDisjoint pick := by
    intro e me t mt ne
    apply disjoint_left.mpr
    intro v a b
    exact ne (p.locally v e t (mem_filter.mp a).1 (mem_filter.mp b).1
      ((mem_filter.mp me).2.trans (mem_filter.mp mt).2.symm))
  have sub : pre.biUnion pick ⊆ (G.supp s).filter (fun v => p.vertex v = w) := by
    intro v mv
    obtain ⟨e,me,ve⟩ := mem_biUnion.mp mv
    exact mem_filter.mpr ⟨(G.mem_supp _ _).mpr ⟨e,(mem_filter.mp me).1,(mem_filter.mp ve).1⟩,
      (mem_filter.mp ve).2⟩
  have less : n < ((G.supp s).filter fun v => p.vertex v = w).card := by
    have lo : ∑ _e ∈ pre, 1 ≤ ∑ e ∈ pre, (pick e).card :=
      sum_le_sum (fun e me => card_pos.mpr (every e me))
    have up := card_le_card sub
    rw [card_biUnion different] at up
    simp only [sum_const,smul_eq_mul,mul_one] at lo
    exact big.trans_le (lo.trans up)
  obtain ⟨v,mv⟩ := card_pos.mp ((Nat.zero_le n).trans_lt less)
  exact mem_filter.mpr ⟨mem_image.mpr ⟨v,(mem_filter.mp mv).1,(mem_filter.mp mv).2⟩,less⟩

omit [DecidableEq E] in
include p in
theorem sparse {k : ℕ} (H : K.Sparse k) : G.Sparse k := by
  intro s small
  let N := s.card+(G.supp s).card
  have le : ∑ n ∈ range N, (level p.edge s n).card ≤
      ∑ n ∈ range N, (level p.vertex (G.supp s) n).card := by
    apply sum_le_sum
    intro n _
    have bound := card_le_card (p.supports s n)
    have top : (level p.vertex (G.supp s) n).card ≤ (G.supp s).card :=
      (card_filter_le _ _).trans card_image_le
    exact (H _ (bound.trans (top.trans small))).trans bound
  rwa [level_sum _ _ (show s.card ≤ N from Nat.le_add_right _ _),
    level_sum _ _ (show (G.supp s).card ≤ N from Nat.le_add_left _ _)] at le


end Immersion
end Surface.Graph
end

-- SurfaceNull.lean
section


namespace Surface.Graph
open Finset
variable {V E : Type} [DecidableEq V] [DecidableEq E] {G : Graph V E}

theorem HasTheta.sizes {a b c : ℕ} {s : Finset E} (theta : G.HasTheta a b c s) :
    s.card = a+b+c ∧ (G.supp s).card + 1 = s.card := by
  obtain ⟨l,r,cl,cr,ll,lr,eq,path,shared,overlap⟩ := theta
  subst s
  have edges := card_union_add_card_inter l r
  have vertices := card_union_add_card_inter (G.supp l) (G.supp r)
  rw [overlap,path.size,cl.card,cr.card] at vertices
  rw [G.supp_union]
  omega

theorem noCopies {a b c k : ℕ} (H : G.Sparse k) (small : a+b+c ≤ k+1) :
    G.copies a b c = 0 := by
  have empty : IsEmpty {s : Finset E // G.HasTheta a b c s} := by
    constructor
    intro s
    obtain ⟨x,y⟩ := s.property.sizes
    have := H s.val (by omega)
    omega
  unfold copies
  rw [Nat.card_eq_zero.mpr (Or.inl empty)]
  rfl


end Surface.Graph
end

-- SurfaceCut.lean
section

namespace Surface.Graph

open Finset
variable {k0 : ℕ}
set_option maxHeartbeats 1600000

variable {V E F : Type} [DecidableEq V] [DecidableEq E] [DecidableEq F]
  [Fintype V] [Fintype E] [Fintype F] (G : Graph V E)

def crossing (S : Finset V) := univ.filter (fun e => (G.ends e ∩ S).card = 1)

omit [DecidableEq E] [Fintype V] in
theorem cross_ends {e : E} {S : Finset V} (h : e ∈ G.crossing S) :
    ∃ x ∈ G.ends e, ∃ y ∈ G.ends e, x ∈ S ∧ y ∉ S := by
  have n : (G.ends e ∩ S).card = 1 := (mem_filter.mp h).2
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < (G.ends e ∩ S).card by omega)
  have ny : ¬ G.ends e ⊆ S := by
    intro h
    rw [inter_eq_left.mpr h,G.two] at n
    contradiction
  obtain ⟨y,hy⟩ := sdiff_nonempty.mpr ny
  exact ⟨x,(mem_inter.mp hx).1,y,(mem_sdiff.mp hy).1,(mem_inter.mp hx).2,(mem_sdiff.mp hy).2⟩

omit [Fintype V] [DecidableEq E] in
theorem crosses {e : E} {S : Finset V} {x y : V}
    (ex : x ∈ G.ends e) (ey : y ∈ G.ends e) (sx : x ∈ S) (sy : y ∉ S) : e ∈ G.crossing S := by
  have ne : x ≠ y := fun h => sy (h ▸ sx)
  have eq : G.ends e ∩ S = {x} := by
    rw [G.ends_pair ex ey ne]
    ext v
    simp only [mem_inter,mem_insert,mem_singleton]
    exact ⟨fun h => h.1.resolve_right (fun a => sy (a ▸ h.2)),fun h => ⟨Or.inl h,h.symm ▸ sx⟩⟩
  simp [crossing,eq]

variable {G} (P : G.Polygonal F)

namespace Polygonal

def atVertex (f : F) (v : V) := ∑ e, if v ∈ G.ends e then P.uses f e else 0

omit [Fintype V] in
/-- Parity of the number of face sides incident at one vertex follows
from the symmetric angle matrix and its zero diagonal. -/
theorem even_vertex (f : F) (v : V) : 2 ∣ P.atVertex f v := by
  let idx : E ≃ Fin (Fintype.card E) := Fintype.equivFin _
  let A := fun e t => if idx e < idx t then P.angle f v e t else 0
  have entry (e t) : P.angle f v e t = A e t + A t e := by
    rcases lt_trichotomy (idx e) (idx t) with lt|eq|gt
    · simp [A,lt,not_lt_of_ge lt.le]
    · have same := idx.injective eq
      subst t
      simp [A,P.reduced]
    · simp [A,gt,not_lt_of_ge gt.le,P.symmetry f v e t]
  have row (e) : (if v ∈ G.ends e then P.uses f e else 0) = ∑ t, P.angle f v e t := by
    split
    · exact (P.rows _ _ _ (by assumption)).symm
    · symm
      apply sum_eq_zero
      intro t _
      by_contra bad
      have := P.incident f v e t (by omega)
      contradiction
  refine ⟨∑ e, ∑ t, A e t,?_⟩
  calc
    _ = ∑ e, ∑ t, P.angle f v e t := sum_congr rfl (fun i _ => row i)
    _ = ∑ e, ∑ t, (A e t + A t e) := by
      apply sum_congr rfl
      intro e _
      exact sum_congr rfl fun t _ => entry e t
    _ = _ := by
      simp only [sum_add_distrib,two_mul]
      congr 1
      exact sum_comm

def cutWeight (f : F) (S : Finset V) := ∑ e ∈ G.crossing S, P.uses f e

omit [Fintype V] in
theorem even_cut (f : F) (S : Finset V) : 2 ∣ P.cutWeight f S := by
  let inside := ∑ e, if (G.ends e ∩ S).card = 2 then P.uses f e else 0
  have twice : ∑ v ∈ S, P.atVertex f v = 2*inside + P.cutWeight f S := by
    unfold atVertex cutWeight crossing
    rw [sum_comm,sum_filter]
    dsimp only [inside]
    rw [mul_sum,← sum_add_distrib]
    apply sum_congr rfl
    intro e _
    have c : ∑ v ∈ S, (if v ∈ G.ends e then P.uses f e else 0) =
        (G.ends e ∩ S).card * P.uses f e := by
      rw [← sum_filter,sum_const,smul_eq_mul]
      have h : S.filter (fun v => v ∈ G.ends e) = G.ends e ∩ S := by ext v; simp [and_comm]
      rw [h]
    rw [c]
    have h := card_le_card (show G.ends e ∩ S ⊆ G.ends e from inter_subset_left)
    rw [G.two] at h
    interval_cases z : (G.ends e ∩ S).card <;> simp
  have all : 2 ∣ ∑ v ∈ S, P.atVertex f v := Finset.dvd_sum fun v _ => P.even_vertex f v
  rw [twice] at all
  omega

omit [Fintype V] in
theorem touches_cut {f : F} {S : Finset V} {x y : V}
    (ix : x ∈ G.supp (P.edges f)) (iy : y ∈ G.supp (P.edges f))
    (sx : x ∈ S) (sy : y ∉ S) : 2 ≤ P.cutWeight f S := by
  have ex : ∃ e ∈ P.edges f, e ∈ G.crossing S := by
    by_contra no
    have iff (e) (he : e ∈ P.edges f) (v) (hv : v ∈ G.ends e) : v ∈ S ↔ G.ends e ⊆ S := by
      refine ⟨fun hin t ht => ?_,fun h => h hv⟩
      by_contra h
      exact no ⟨e,he,G.crosses hv ht hin h⟩
    let a := (P.edges f).filter (fun e => G.ends e ⊆ S)
    obtain ⟨e,he,xe⟩ := (G.mem_supp _ _).mp ix
    obtain ⟨d,hd,yd⟩ := (G.mem_supp _ _).mp iy
    have m : e ∈ a := mem_filter.mpr ⟨he,(iff e he x xe).mp sx⟩
    have n : d ∉ a := fun h => sy ((iff d hd y yd).mpr (mem_filter.mp h).2)
    have sub : a ⊂ P.edges f := ⟨filter_subset _ _,fun h => n (h hd)⟩
    obtain ⟨v,hv,wv⟩ := P.boundary f a sub ⟨e,m⟩
    obtain ⟨i,hi,vi⟩ := (G.mem_supp _ _).mp hv
    obtain ⟨j,hj,vj⟩ := (G.mem_supp _ _).mp wv
    have z := (mem_filter.mp hi).2 vi
    obtain ⟨h1,h2⟩ := mem_sdiff.mp hj
    exact h2 (mem_filter.mpr ⟨h1,(iff j h1 v vj).mp z⟩)
  obtain ⟨e,he,ec⟩ := ex
  have pos := P.mem_edges.mp he
  have le : P.uses f e ≤ P.cutWeight f S := single_le_sum (fun _ _ => Nat.zero_le _) ec
  have := P.even_cut f S
  omega

omit [Fintype V] in
theorem not_inside (H : G.Sparse k0) (floor : 16 ≤ k0) {C : Finset E} (hc : G.Circuit C)
    {r : ℕ} (small : C.card + 2*r + 1 ≤ k0) (short : C.card ≤ 8)
    {f : F} (long : 12 ≤ P.len f) :
    ∃ x ∈ G.supp (P.edges f), ¬ G.Near C r x := by
  induction r with
  | zero =>
    by_contra no
    have sub : P.edges f ⊆ C := by
      intro e he
      apply G.no_extra H hc.card.le (by rw [hc.card]; omega)
      intro v ve
      by_contra bad
      exact no ⟨v,(G.mem_supp _ _).mpr ⟨e,he,ve⟩,bad⟩
    have cap := card_le_card sub
    have cir := circuit_of_closed (H.weaken floor) (by omega : (P.edges f).card ≤ 16)
      (P.occupied f) (P.boundary f) (P.lower f)
    have := P.simple_length cir
    omega
  | succ r ih =>
    obtain ⟨v,hv,nv⟩ := ih (by omega)
    by_contra no
    have all (x) (hx : x ∈ G.supp (P.edges f)) : G.Near C (r+1) x :=
      Classical.byContradiction (fun h => no ⟨x,hx,h⟩)
    obtain ⟨e,he,d,hd,ne⟩ := one_lt_card.mp
      (show 1 < (G.edgeStar (P.edges f) v).card from P.lower f v hv)
    obtain ⟨fe,ve⟩ := mem_filter.mp he
    obtain ⟨fd,vd⟩ := mem_filter.mp hd
    obtain ⟨y,ye,ny⟩ := G.other_end ve
    obtain ⟨z,zd,nz⟩ := G.other_end vd
    have hy := all y ((G.mem_supp _ _).mpr ⟨e,fe,ye⟩)
    have hz := all z ((G.mem_supp _ _).mpr ⟨d,fd,zd⟩)
    exact ne (at_most_one H hc small nv ve vd ye zd ny nz hy hz)

end Polygonal

variable (G)

noncomputable def ball (C : Finset E) (r : ℕ) : Finset V := by
  classical
  exact univ.filter (G.Near C r)

omit [DecidableEq E] [Fintype E] in
@[simp] theorem mem_ball (C : Finset E) (r : ℕ) (v : V) :
    v ∈ G.ball C r ↔ G.Near C r v := by
  classical
  simp [ball]

omit [DecidableEq E] in
theorem crossing_levels (C : Finset E) {r t : ℕ} (ne : r ≠ t) :
    Disjoint (G.crossing (G.ball C r)) (G.crossing (G.ball C t)) := by
  have one (r t : ℕ) (lt : r < t) :
      Disjoint (G.crossing (G.ball C r)) (G.crossing (G.ball C t)) := by
    apply disjoint_left.mpr
    intro e hr ht
    obtain ⟨x,ex,_,_,xin,_⟩ := G.cross_ends hr
    obtain ⟨_,_,y,ey,_,yout⟩ := G.cross_ends ht
    have xr := (G.mem_ball _ _ _).mp xin
    exact yout ((G.mem_ball _ _ _).mpr ((xr.next ex ey).mono lt))
  rcases lt_or_gt_of_ne ne with h|h
  · exact one r t h
  exact (one t r h).symm

theorem crossing_different (H : G.Sparse k0) {C D : Finset E} {r t : ℕ}
    (hc : G.Circuit C) (hd : G.Circuit D) (ne : C ≠ D)
    (bound : C.card+D.card+r+t+1 ≤ k0+1) :
    Disjoint (G.crossing (G.ball C r)) (G.crossing (G.ball D t)) := by
  apply disjoint_left.mpr
  intro e hr ht
  obtain ⟨x,ex,_,_,xin,_⟩ := G.cross_ends hr
  obtain ⟨y,ey,_,_,yin,_⟩ := G.cross_ends ht
  have xr := (G.mem_ball _ _ _).mp xin
  have yt := (G.mem_ball _ _ _).mp yin
  exact separate H hc hd ne (by omega : C.card+D.card+(r+1)+t ≤ k0+1) (xr.next ex ey) yt




end Surface.Graph
end

-- SurfaceCoverage.lean
section

namespace Surface.Graph.Polygonal

open Finset

set_option maxHeartbeats 1900000

variable {V E F : Type} [DecidableEq V] [DecidableEq E] [DecidableEq F]
  [Fintype V] [Fintype E] [Fintype F] {G : Graph V E} (P : G.Polygonal F)

def freeEdges := univ.filter fun e => ∀ g, P.len g ≤ 10 → e ∉ P.edges g
def freeLength (f : F) := ∑ e ∈ P.freeEdges, P.uses f e
def hits (f : F) (a : ℕ) := (P.sizeClass a).filter fun g =>
    (P.edges f ∩ P.edges g).Nonempty
def sideTotal (f : F) (a : ℕ) := ∑ g ∈ P.sizeClass a, (P.edges f ∩ P.edges g).card
def lowTotal (f : F) (a : ℕ) := ∑ g ∈ P.sizeClass a, (P.commonLow f g).card
noncomputable def belt (g : F) :=
  (range (9-P.len g)).biUnion fun r => G.crossing (G.ball (P.edges g) r)
noncomputable def belts (f : F) (a : ℕ) := (P.hits f a).biUnion P.belt

omit [Fintype V] in
theorem size_cases (f : F) : P.len f = 6 ∨ P.len f = 8 ∨ P.len f = 10 ∨ 12 ≤ P.len f := by
  have n : 6 ≤ P.len f := (P.face_size f).1
  obtain ⟨k,h⟩ := (P.face_size f).2
  change P.len f = 2*k at h
  omega

theorem belt_free (H : G.Sparse 17) (g : F) : P.belt g ⊆ P.freeEdges := by
  intro e he
  obtain ⟨r,hr,cut⟩ := mem_biUnion.mp he
  have n := mem_range.mp hr
  have short := P.short_circuit (H.weaken (by decide)) (f := g) (by omega)
  have size := P.simple_length short
  obtain ⟨x,ex,y,ey,ix,oy⟩ := G.cross_ends cut
  refine mem_filter.mpr ⟨mem_univ _,?_⟩
  intro d hd ed
  by_cases eq : g = d
  · subst d
    have hy : G.Near (P.edges g) 0 y := (G.mem_supp _ _).mpr ⟨e,ed,ey⟩
    exact oy ((G.mem_ball _ _ _).mpr (hy.mono (by omega)))
  have other := P.short_circuit (H.weaken (by decide)) (f := d) (by omega)
  have size' := P.simple_length other
  have ne := P.distinct (H.weaken (by decide)) (by omega : P.len g ≤ 16)
      (by omega : P.len d ≤ 16) eq
  have near := (G.mem_ball _ _ _).mp ix
  have far : x ∈ G.supp (P.edges d) := (G.mem_supp _ _).mpr ⟨e,ed,ex⟩
  exact off_cycle H short other ne (by omega : (P.edges g).card+(P.edges d).card+r ≤ 18)
    x near far

theorem disjoint_belt (H : G.Sparse 16) {g k : F} (ne : g ≠ k) :
    Disjoint (P.belt g) (P.belt k) := by
  apply disjoint_left.mpr
  intro e he hk
  obtain ⟨r,hr,cr⟩ := mem_biUnion.mp he
  obtain ⟨t,ht,ct⟩ := mem_biUnion.mp hk
  have a := mem_range.mp hr
  have b := mem_range.mp ht
  have hc := P.short_circuit (H.weaken (by decide)) (f := g) (by omega)
  have hd := P.short_circuit (H.weaken (by decide)) (f := k) (by omega)
  have s := P.simple_length hc
  have l := P.simple_length hd
  have nd := P.distinct (H.weaken (by decide)) (by omega : P.len g ≤ 16)
      (by omega : P.len k ≤ 16) ne
  exact disjoint_left.mp (G.crossing_different H hc hd nd
    (by omega : (P.edges g).card+(P.edges k).card+r+t+1 ≤ 16+1)) cr ct

theorem belt_paid (H : G.Sparse 17) {f g : F} (long : 12 ≤ P.len f)
    (hit : (P.edges f ∩ P.edges g).Nonempty) :
    2*(9-P.len g) ≤ ∑ e ∈ P.belt g, P.uses f e := by
  have pd : ((range (9-P.len g)) : Set ℕ).PairwiseDisjoint
      (fun r => G.crossing (G.ball (P.edges g) r)) :=
    fun _ _ _ _ ne => G.crossing_levels _ ne
  obtain ⟨e,he⟩ := hit
  obtain ⟨ef,eg⟩ := mem_inter.mp he
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < (G.ends e).card by rw [G.two]; decide)
  have ix : x ∈ G.supp (P.edges f) := (G.mem_supp _ _).mpr ⟨e,ef,hx⟩
  have x0 : G.Near (P.edges g) 0 x := (G.mem_supp _ _).mpr ⟨e,eg,hx⟩
  unfold belt
  rw [sum_biUnion pd]
  calc
    _ = ∑ _r ∈ range (9-P.len g), 2 := by simp [Nat.mul_comm]
    _ ≤ _ := by
      apply sum_le_sum
      intro r hr
      have n := mem_range.mp hr
      have hc := P.short_circuit (H.weaken (by decide)) (f := g) (by omega)
      have size := P.simple_length hc
      have low := (P.face_size g).1
      change 6 ≤ P.len g at low
      obtain ⟨y,hy,ny⟩ := P.not_inside H (by decide) hc
        (by omega : (P.edges g).card+2*r+1 ≤ 17) (by omega) long
      exact P.touches_cut ix hy ((G.mem_ball _ _ _).mpr (x0.mono (Nat.zero_le r)))
        (fun h => ny ((G.mem_ball _ _ _).mp h))

theorem belts_paid (H : G.Sparse 17) {f : F} (long : 12 ≤ P.len f) (a : ℕ) :
    (P.hits f a).card*(2*(9-a)) ≤ ∑ e ∈ P.belts f a, P.uses f e := by
  have pd : ((P.hits f a) : Set F).PairwiseDisjoint P.belt :=
    fun _ _ _ _ ne => P.disjoint_belt (H.weaken (by decide)) ne
  unfold belts
  rw [sum_biUnion pd]
  calc
    _ = ∑ _g ∈ P.hits f a, 2*(9-a) := by simp
    _ ≤ _ := by
      apply sum_le_sum
      intro g hg
      obtain ⟨c,h⟩ := mem_filter.mp hg
      have e : P.len g = a := (mem_filter.mp c).2
      rw [← e]
      exact P.belt_paid H long h

theorem coverage (H : G.Sparse 17) {f : F} (long : 12 ≤ P.len f) :
    6*(P.hits f 6).card+2*(P.hits f 8).card ≤ P.freeLength f := by
  have sub (a) : P.belts f a ⊆ P.freeEdges := by
    intro e he
    obtain ⟨g,_,m⟩ := mem_biUnion.mp he
    exact P.belt_free H g m
  have dis : Disjoint (P.belts f 6) (P.belts f 8) := by
    apply disjoint_left.mpr
    intro e a b
    obtain ⟨g,hg,m⟩ := mem_biUnion.mp a
    obtain ⟨k,hk,n⟩ := mem_biUnion.mp b
    have six : P.len g = 6 := (mem_filter.mp (mem_filter.mp hg).1).2
    have eight : P.len k = 8 := (mem_filter.mp (mem_filter.mp hk).1).2
    have ne : g ≠ k := by intro eq; subst k; omega
    exact disjoint_left.mp (P.disjoint_belt (H.weaken (by decide)) ne) m n
  have h : ∑ e ∈ P.belts f 6 ∪ P.belts f 8, P.uses f e ≤ P.freeLength f :=
    sum_le_sum_of_subset (union_subset (sub 6) (sub 8))
  rw [sum_union dis] at h
  have s := P.belts_paid H long 6
  have o := P.belts_paid H long 8
  norm_num at s o
  omega


end Surface.Graph.Polygonal
end

-- SurfaceMass.lean
section

namespace Surface.Graph.Polygonal
open Finset

set_option maxHeartbeats 1600000

variable {V E F : Type} [DecidableEq V] [DecidableEq E] [DecidableEq F]
  [Fintype V] [Fintype E] [Fintype F] {G : Graph V E} (P : G.Polygonal F)

omit [Fintype V] in
theorem share_once {f g : F} (ne : f ≠ g) {e : E} (ef : e ∈ P.edges f) (eg : e ∈ P.edges g) :
    P.uses f e = 1 := by
  have le : ∑ k ∈ ({f,g} : Finset F), P.uses k e ≤ ∑ k, P.uses k e :=
    sum_le_sum_of_subset (subset_univ _)
  rw [sum_pair ne,P.twice] at le
  have := P.mem_edges.mp ef
  have := P.mem_edges.mp eg
  omega

omit [Fintype V] in
theorem common_weight {f g : F} (ne : f ≠ g) :
    ∑ e ∈ P.edges g, P.uses f e = (P.edges f ∩ P.edges g).card := by
  have filt : (P.edges g).filter (fun e => e ∈ P.edges f) = P.edges f ∩ P.edges g := by
    ext e
    simp [and_comm]
  calc
    _ = ∑ e ∈ P.edges g, (if e ∈ P.edges f then 1 else 0) := by
      apply sum_congr rfl
      intro e he
      split
      · exact P.share_once ne (by assumption) he
      · have z : e ∉ P.edges f := by assumption
        rw [P.mem_edges] at z
        omega
    _ = _ := by simp only [← sum_filter,filt,sum_const,smul_eq_mul,mul_one]

omit [Fintype V] in
theorem side_eq {f : F} (lf : 12 ≤ P.len f) (a : ℕ) (short : a ≤ 10) :
    P.opposite a f = (P.sideTotal f a : ℤ) := by
  unfold opposite sideTotal
  rw [Nat.cast_sum]
  apply sum_congr rfl
  intro g hg
  have len : P.len g = a := (mem_filter.mp hg).2
  have ne : f ≠ g := by intro eq; subst g; omega
  exact_mod_cast P.common_weight ne

def shortWeight (f g : F) := ∑ e ∈ P.edges g, P.uses f e

omit [Fintype V] in
theorem small_sum {f : F} (lf : 12 ≤ P.len f) :
    ∑ g ∈ univ.filter (fun g => P.len g ≤ 10), P.shortWeight f g =
      P.sideTotal f 6+P.sideTotal f 8+P.sideTotal f 10 := by
  unfold sideTotal
  simp only [sizeClass,sum_filter,← sum_add_distrib]
  apply sum_congr rfl
  intro g _
  by_cases short : P.len g ≤ 10
  · have ne : f ≠ g := by intro eq; subst g; omega
    have z := P.common_weight ne
    have c := P.size_cases g
    unfold shortWeight
    split_ifs <;> omega
  · split_ifs <;> omega

omit [Fintype V] in
theorem length_break {f : F} (lf : 12 ≤ P.len f) :
    P.len f = P.freeLength f+P.sideTotal f 6+P.sideTotal f 8+P.sideTotal f 10 := by
  let small := univ.filter (fun g => P.len g ≤ 10)
  have inv : ∑ g ∈ small, P.shortWeight f g =
      ∑ e, ∑ g ∈ small, if e ∈ P.edges g then P.uses f e else 0 := by
    rw [sum_comm (s := univ) (t := small)]
    apply sum_congr rfl
    intro g _
    have eq : univ.filter (fun e => e ∈ P.edges g) = P.edges g := by ext; simp
    simp only [shortWeight,← sum_filter,eq]
  have parts := P.small_sum lf
  change (∑ g ∈ small, P.shortWeight f g) = _ at parts
  rw [inv] at parts
  rw [add_assoc,add_assoc,← add_assoc (P.sideTotal f 6),← parts]
  unfold len perimeter freeLength freeEdges
  rw [sum_filter,← sum_add_distrib]
  apply sum_congr rfl
  intro e _
  by_cases used : e ∈ P.edges f
  · by_cases exists_short : ∃ g ∈ small, e ∈ P.edges g
    · obtain ⟨g,hg,eg⟩ := exists_short
      have lg : P.len g ≤ 10 := (mem_filter.mp hg).2
      have z : ¬ ∀ i, P.len i ≤ 10 → e ∉ P.edges i := fun h => h g lg eg
      rw [ite_eq_right z,zero_add]
      symm
      rw [sum_eq_single_of_mem g hg]
      · simp [eg]
      intro i hi ne
      split
      · rename_i ei
        have li : P.len i ≤ 10 := (mem_filter.mp hi).2
        have fi : f ≠ i := by intro eq; subst i; omega
        have fg : f ≠ g := by intro eq; subst g; omega
        exact False.elim (P.no_three fi fg ne used ei eg)
      · rfl
    · have clear : ∀ g, P.len g ≤ 10 → e ∉ P.edges g :=
        fun g lg he => exists_short ⟨g,mem_filter.mpr ⟨mem_univ _,lg⟩,he⟩
      have z : (∑ g ∈ small, if e ∈ P.edges g then P.uses f e else 0) = 0 :=
        sum_eq_zero (fun g hg => ite_eq_right (clear g (mem_filter.mp hg).2))
      rw [ite_eq_left clear,z,add_zero]
  · rw [P.mem_edges] at used
    have zero : P.uses f e = 0 := by omega
    simp [zero]

omit [Fintype V] in
theorem overlap17 (H : G.Sparse 17) {f g : F}
    (lf : P.len f ≤ 16) (lg : P.len g ≤ 10) (ne : f ≠ g)
    (shared : (P.edges f ∩ P.edges g).Nonempty) :
    (P.edges f ∩ P.edges g).card+19 ≤ P.len f+P.len g := by
  have hf := P.short_circuit (H.weaken (by decide)) lf
  have hg := P.short_circuit (H.weaken (by decide)) (f := g) (by omega)
  have neq := P.distinct (H.weaken (by decide)) lf (by omega : P.len g ≤ 16) ne
  have touch : (G.supp (P.edges f) ∩ G.supp (P.edges g)).Nonempty := by
    obtain ⟨v,m⟩ := G.basepoint shared
    exact ⟨v,mem_inter.mpr ⟨G.supp_mono inter_subset_left m,G.supp_mono inter_subset_right m⟩⟩
  have excess := pair_excess hf hg neq touch
  have count := card_union_add_card_inter (P.edges f) (P.edges g)
  rw [P.simple_length hf,P.simple_length hg]
  by_contra bad
  have := H (P.edges f ∪ P.edges g) (by omega)
  omega

omit [Fintype V] in
theorem internal_common (H : G.Sparse 16) {g : F} (short : P.len g ≤ 10)
    {f : F} (hit : (P.edges f ∩ P.edges g).Nonempty) :
    (P.commonLow f g).card < (P.edges f ∩ P.edges g).card := by
  have cg := P.short_circuit H (f := g) (by omega)
  by_cases all : P.edges f ∩ P.edges g = P.edges g
  · obtain ⟨v,hv,hi⟩ := P.high_on_circuit cg
    have sub : P.commonLow f g ⊂ G.supp (P.edges g) := by
      refine ⟨fun x m => (mem_inter.mp (mem_filter.mp m).1).2,?_⟩
      intro h
      have := (mem_filter.mp (h hv)).2
      omega
    rw [all,← cg.card]
    exact card_lt_card sub
  exact cg.internal_bound (Finset.ssubset_iff_subset_ne.mpr ⟨inter_subset_right,all⟩) hit
    (P.commonLow f g) P.commonLow_deg

omit [Fintype V] in
theorem short_profile (H : G.Sparse 17) {f : F} (lf : 12 ≤ P.len f)
    {a : ℕ} (sa : a ≤ 10) :
    let m := P.sideTotal f a
    let v := P.lowTotal f a
    let r := (P.hits f a).card
    v+r ≤ m ∧ m ≤ a*r ∧ (P.len f ≤ 16 → m+19*r ≤ (P.len f+a)*r) := by
  have size : (P.hits f a).card = ∑ g ∈ P.sizeClass a,
      if (P.edges f ∩ P.edges g).Nonempty then 1 else 0 := by simp [hits]
  dsimp only
  rw [size]
  unfold sideTotal lowTotal
  simp only [mul_sum,← sum_add_distrib]
  refine ⟨?_,?_,?_⟩
  · apply sum_le_sum
    intro g hg
    have lg : P.len g = a := (mem_filter.mp hg).2
    split
    · exact P.internal_common (H.weaken (by decide)) (by omega : P.len g ≤ 10) (by assumption)
    · have le := Graph.two_degree_bound (G := G) _ (P.commonLow f g) P.commonLow_deg
      omega
  · apply sum_le_sum
    intro g hg
    have lg : P.len g = a := (mem_filter.mp hg).2
    have cg := P.short_circuit (H.weaken (by decide)) (f := g) (by omega)
    have c := P.simple_length cg
    have le := card_le_card (show P.edges f ∩ P.edges g ⊆ P.edges g from inter_subset_right)
    split
    · omega
    · rename_i no
      have n := not_nonempty_iff_eq_empty.mp no
      simp [n]
  · intro small
    apply sum_le_sum
    intro g hg
    have lg : P.len g = a := (mem_filter.mp hg).2
    have ne : f ≠ g := by intro eq; subst g; omega
    split
    · rename_i hit
      have := P.overlap17 H small (by omega : P.len g ≤ 10) ne hit
      simp only [mul_one]
      omega
    · rename_i no
      have n := not_nonempty_iff_eq_empty.mp no
      simp [n]



end Surface.Graph.Polygonal
end

-- SurfaceSize17.lean
section

namespace Surface.Graph.Polygonal
open Finset
set_option maxHeartbeats 350000

/-- The only numerical step of the H17 argument. a,b,c count distinct
hexagonal, octagonal and decagonal neighbors. H,O,D count common
degree-two vertices. L counts long-facing sides with multiplicities. -/
theorem face17_arithmetic (d h o j L a b c H O D : ℕ)
    (length : d = L+h+o+j)
    (even : d = 12 ∨ d = 14 ∨ d = 16 ∨ d = 18 ∨ 20 ≤ d)
    (paid : 6*a+2*b ≤ L)
    (capH : H+a ≤ h ∧ h ≤ 6*a ∧ (d ≤ 16 → h+19*a ≤ (d+6)*a))
    (capO : O+b ≤ o ∧ o ≤ 8*b ∧ (d ≤ 16 → o+19*b ≤ (d+8)*b))
    (capD : D+c ≤ j ∧ j ≤ 10*c ∧ (d ≤ 16 → j+19*c ≤ (d+10)*c)) :
    6*L+12*(H+O+D)+32*h+12*o+480 ≤ 48*d := by
  rcases even with rfl|rfl|rfl|rfl|big
  · norm_num at capH capO capD
    omega
  · norm_num at capH capO capD
    by_cases ha : a = 0 <;> by_cases hb : b ≤ 2 <;> omega
  · norm_num at capH capO
    omega
  · by_cases na : a = 0 <;> by_cases nb : b = 0 <;> omega
  · have left : 32*h ≤ 12*h+120*a := by omega
    omega





end Surface.Graph.Polygonal
end

-- SurfaceH17.lean
section




namespace Surface.Graph.Polygonal
open Finset

set_option maxHeartbeats 2100000

variable {V E F : Type} [DecidableEq V] [DecidableEq E] [DecidableEq F]
  [Fintype V] [Fintype E] [Fintype F] {G : Graph V E} (P : G.Polygonal F)

def bill17 (f : F) : ℤ := (P.freeLength f : ℤ) +
  2*((P.lowTotal f 6 : ℤ)+P.lowTotal f 8+P.lowTotal f 10)

theorem face17 (H : G.Sparse 17) (f : F) (hf : f ∈ P.large) :
    6*P.bill17 f + 32*P.opposite 6 f + 12*P.opposite 8 f + 480 ≤ 48*(P.len f : ℤ) := by
  have long : 12 ≤ P.len f := (mem_filter.mp hf).2
  obtain ⟨k,hk⟩ := (P.face_size f).2
  change P.len f = 2*k at hk
  have eq := P.length_break long
  have hh := P.short_profile H long (by decide : 6 ≤ 10)
  have ho := P.short_profile H long (by decide : 8 ≤ 10)
  have hd := P.short_profile H long (by decide : 10 ≤ 10)
  have le := face17_arithmetic _ _ _ _ _ _ _ _ _ _ _ eq (by omega) (P.coverage H long) hh ho hd
  rw [P.side_eq long _ (by decide),P.side_eq long _ (by decide)]
  unfold bill17
  omega

theorem sum17 (H : G.Sparse 17) :
    6*(∑ f ∈ P.large, P.bill17 f) ≤ 48*(2*(Fintype.card E : ℤ)-10*Fintype.card F) := by
  have all : ∑ f ∈ P.large, (6*P.bill17 f + 32*P.opposite 6 f + 12*P.opposite 8 f + 480)
      ≤ ∑ f ∈ P.large, 48*(P.len f : ℤ) := sum_le_sum (P.face17 H)
  simp only [sum_add_distrib,← Finset.mul_sum,sum_const,nsmul_eq_mul] at all
  rw [P.opposite_count (H.weaken (by decide)) 6 (by decide),
      P.opposite_count (H.weaken (by decide)) 8 (by decide)] at all
  have := P.side_count
  have := P.face_card
  omega

omit [Fintype V] in
theorem free_total :
    (∑ f ∈ P.large, (P.freeLength f : ℤ)) = 2*(P.freeEdges.card : ℤ) := by
  have eq : ∑ f ∈ P.large, P.freeLength f = 2*P.freeEdges.card := by
    unfold freeLength
    rw [sum_comm]
    calc
      _ = ∑ _e ∈ P.freeEdges, 2 := by
        apply sum_congr rfl
        intro e he
        rw [← P.twice e]
        apply sum_subset (subset_univ _)
        intro g _ ng
        have small : P.len g ≤ 10 := by
          have := P.size_cases g
          simp [large] at ng
          omega
        have n := (mem_filter.mp he).2 g small
        rw [P.mem_edges] at n
        omega
      _ = _ := by simp [Nat.mul_comm]
  exact_mod_cast eq

def bare := univ.filter (fun v => G.deg univ v = 2 ∧ ∀ g, P.len g ≤ 10 → v ∉ G.supp (P.edges g))

theorem bare_le : P.bare.card ≤ P.freeEdges.card := by
  apply Graph.two_degree_bound (G := G)
  intro v hv
  obtain ⟨low,clear⟩ := (mem_filter.mp hv).2
  have sub : G.edgeStar univ v ⊆ G.edgeStar P.freeEdges v := by
    intro e m
    have ve := (mem_filter.mp m).2
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,?_⟩,ve⟩
    exact fun g h he => clear g h ((G.mem_supp _ _).mpr ⟨e,he,ve⟩)
  exact low.ge.trans (card_le_card sub)

omit [Fintype V] in
theorem long17 (H : G.Sparse 17) {v : V} (low : G.deg univ v = 2) :
    ∃ f ∈ P.large, v ∈ G.supp (P.edges f) := by
  by_contra no
  have none : P.noLong v := by
    refine ⟨low,?_⟩
    intro g m
    have q := P.size_cases g
    have n : ¬ 12 ≤ P.len g := fun h => no ⟨g,mem_filter.mpr ⟨mem_univ _,h⟩,m⟩
    omega
  obtain ⟨f,g,l,r,star,p⟩ := P.decagons (H.weaken (by decide)) none
  have ne : f ≠ g := by intro e; subst g; exact p.distinct rfl
  have c : (P.edges f ∩ P.edges g).card = 2 := p.overlap
  have h := P.overlap17 H (by omega : P.len f ≤ 16) r.le ne (card_pos.mp (by omega))
  omega

def lowByFace (f : F) (a : ℕ) := (P.sizeClass a).biUnion fun g => P.commonLow f g

def lowFaces (a : ℕ) := P.large.biUnion fun f => P.lowByFace f a

omit [Fintype V] in
theorem low_faces_bound (a : ℕ) :
    ((P.lowFaces a).card : ℤ) ≤ ∑ f ∈ P.large, (P.lowTotal f a : ℤ) := by
  have h : (P.lowFaces a).card ≤ ∑ f ∈ P.large, P.lowTotal f a :=
    le_trans (Finset.card_biUnion_le (t := fun f => P.lowByFace f a))
      (sum_le_sum fun f _ => Finset.card_biUnion_le)
  exact_mod_cast h

theorem low_bound17 (H : G.Sparse 17) :
    2*((univ.filter fun v => G.deg univ v = 2).card : ℤ) ≤ ∑ f ∈ P.large, P.bill17 f := by
  have s : (univ.filter fun v => G.deg univ v = 2) ⊆
      ((P.bare ∪ P.lowFaces 6) ∪ P.lowFaces 8) ∪ P.lowFaces 10 := by
    intro v m
    have low := (mem_filter.mp m).2
    by_cases b : ∀ g, P.len g ≤ 10 → v ∉ G.supp (P.edges g)
    · exact mem_union.mpr (Or.inl (mem_union.mpr (Or.inl (mem_union.mpr
        (Or.inl (mem_filter.mpr ⟨mem_univ _,low,b⟩))))))
    push Not at b
    obtain ⟨g,hg,vg⟩ := b
    obtain ⟨f,hf,vf⟩ := P.long17 H low
    have l : v ∈ P.lowFaces (P.len g) :=
      mem_biUnion.mpr ⟨f,hf,mem_biUnion.mpr ⟨g,mem_filter.mpr ⟨mem_univ _,rfl⟩,
        mem_filter.mpr ⟨mem_inter.mpr ⟨vf,vg⟩,low⟩⟩⟩
    rcases P.size_cases g with h|h|h|h
    · rw [h] at l
      simp [l]
    · rw [h] at l
      simp [l]
    · rw [h] at l
      simp [l]
    omega
  have m := card_le_card s
  have u := card_union_le P.bare (P.lowFaces 6)
  have v := card_union_le (P.bare ∪ P.lowFaces 6) (P.lowFaces 8)
  have w := card_union_le ((P.bare ∪ P.lowFaces 6) ∪ P.lowFaces 8) (P.lowFaces 10)
  have x := P.bare_le
  have y := P.low_faces_bound 6
  have z := P.low_faces_bound 8
  have a := P.low_faces_bound 10
  simp only [bill17,sum_add_distrib,← mul_sum,P.free_total]
  omega

include P in
theorem handshake_floor (occupied : G.supp univ = univ) :
    3*(Fintype.card V : ℤ)-2*Fintype.card E ≤
      ((univ.filter fun v => G.deg univ v = 2).card : ℤ) := by
  have p : ∑ _v : V, 3 ≤ ∑ v : V, (G.deg univ v + if G.deg univ v = 2 then 1 else 0) := by
    apply sum_le_sum
    intro v _
    have := P.minimum (v := v) (by rw [occupied]; exact mem_univ _)
    split <;> omega
  have st := G.handshake univ
  rw [occupied,card_univ] at st
  rw [sum_add_distrib,st] at p
  simp at p
  omega

include P in
/-- No charts, allocations, pair counts, orientability or simple face
walks are assumed. The only graph condition is local sparsity through
seventeen vertices. Euler characteristic is the cell count. -/
theorem count_free (H : G.Sparse 17) (occupied : G.supp univ = univ) :
    30*(Fintype.card E : ℤ)+40*((Fintype.card V : ℤ)-Fintype.card E+Fintype.card F)
      ≤ 37*(Fintype.card V : ℤ) := by
  have := P.handshake_floor occupied
  have := P.low_bound17 H
  have := P.sum17 H
  omega




end Surface.Graph.Polygonal
end

-- SurfaceBelt16.lean
section

namespace Surface.Graph.Polygonal
open Finset

set_option maxHeartbeats 1500000
variable {V E F : Type} [DecidableEq V] [DecidableEq E] [DecidableEq F]
  [Fintype V] [Fintype E] [Fintype F] {G : Graph V E} (P : G.Polygonal F)

def core := (univ.filter fun g => P.len g ≤ 8).biUnion (fun g => G.supp (P.edges g))
def border := G.crossing P.core
def borderD := P.border \ P.freeEdges
def dCost (f : F) := ∑ e ∈ P.borderD, P.uses f e
def fringe (f : F) := ∑ e ∈ P.border, P.uses f e
noncomputable def partialBelt (g : F) (k : ℕ) :=
  (range (min (9-P.len g) (k+1))).biUnion (fun r => G.crossing (G.ball (P.edges g) r))

noncomputable def zone (f : F) (a k : ℕ) :=
  (P.hits f a).biUnion fun g => P.partialBelt g k

noncomputable def layers (f : F) (k : ℕ) := P.zone f 6 k ∪ P.zone f 8 k

theorem partial_sub (g : F) (k : ℕ) : P.partialBelt g k ⊆ P.belt g := by
  intro e he
  obtain ⟨r,hr,h⟩ := mem_biUnion.mp he
  exact mem_biUnion.mpr ⟨r,mem_range.mpr ((mem_range.mp hr).trans_le (min_le_left _ _)),h⟩

theorem partial_pay (H : G.Sparse 16) {f g : F} (long : 12 ≤ P.len f)
    (hit : (P.edges f ∩ P.edges g).Nonempty) (k : ℕ) :
    2*min (9-P.len g) (k+1) ≤ ∑ e ∈ P.partialBelt g k, P.uses f e := by
  have pd : ((range (min (9-P.len g) (k+1))) : Set ℕ).PairwiseDisjoint
      (fun r => G.crossing (G.ball (P.edges g) r)) :=
    fun _ _ _ _ ne => G.crossing_levels _ ne
  obtain ⟨e,he⟩ := hit
  obtain ⟨ef,eg⟩ := mem_inter.mp he
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < (G.ends e).card by rw [G.two]; decide)
  have ix : x ∈ G.supp (P.edges f) := (G.mem_supp _ _).mpr ⟨e,ef,hx⟩
  have x0 : G.Near (P.edges g) 0 x := (G.mem_supp _ _).mpr ⟨e,eg,hx⟩
  unfold partialBelt
  rw [sum_biUnion pd]
  calc
    _ = ∑ _r ∈ range (min (9-P.len g) (k+1)), 2 := by simp [Nat.mul_comm]
    _ ≤ _ := by
      apply sum_le_sum
      intro r hr
      have n := (mem_range.mp hr).trans_le (min_le_left _ _)
      have hc := P.short_circuit H (f := g) (by omega)
      have size := P.simple_length hc
      have low : 6 ≤ P.len g := (P.face_size g).1
      obtain ⟨y,hy,ny⟩ := P.not_inside H (by decide) hc
        (by omega : (P.edges g).card+2*r+1 ≤ 16) (by omega) long
      exact P.touches_cut ix hy ((G.mem_ball _ _ _).mpr (x0.mono (Nat.zero_le r)))
        (fun h => ny ((G.mem_ball _ _ _).mp h))

theorem zone_pay (H : G.Sparse 16) {f : F} (long : 12 ≤ P.len f) (a k : ℕ) :
    (P.hits f a).card*(2*min (9-a) (k+1)) ≤ ∑ e ∈ P.zone f a k, P.uses f e := by
  have pd : ((P.hits f a) : Set F).PairwiseDisjoint (fun g => P.partialBelt g k) :=
    fun i _ j _ ne => (P.disjoint_belt H ne).mono (P.partial_sub i k) (P.partial_sub j k)
  unfold zone
  rw [sum_biUnion pd]
  calc
    _ = ∑ _g ∈ P.hits f a, 2*min (9-a) (k+1) := by simp
    _ ≤ _ := by
      apply sum_le_sum
      intro g hg
      obtain ⟨c,h⟩ := mem_filter.mp hg
      have e : P.len g = a := (mem_filter.mp c).2
      rw [← e]
      exact P.partial_pay H long h k

theorem layers_pay (H : G.Sparse 16) {f : F} (long : 12 ≤ P.len f) {k : ℕ} (hk : k ≤ 2) :
    (P.hits f 6).card*(2*(k+1))+2*(P.hits f 8).card ≤ ∑ e ∈ P.layers f k, P.uses f e := by
  have dis : Disjoint (P.zone f 6 k) (P.zone f 8 k) := by
    apply disjoint_left.mpr
    intro e a b
    obtain ⟨g,hg,m⟩ := mem_biUnion.mp a
    obtain ⟨j,hj,n⟩ := mem_biUnion.mp b
    have six : P.len g = 6 := (mem_filter.mp (mem_filter.mp hg).1).2
    have eight : P.len j = 8 := (mem_filter.mp (mem_filter.mp hj).1).2
    have ne : g ≠ j := by intro eq; subst j; omega
    exact disjoint_left.mp (P.disjoint_belt H ne) (P.partial_sub _ _ m) (P.partial_sub _ _ n)
  have s := P.zone_pay H long 6 k
  have o := P.zone_pay H long 8 k
  rw [min_eq_right (by omega : k+1 ≤ 9-6)] at s
  rw [min_eq_left (by omega : 9-8 ≤ k+1)] at o
  rw [layers,sum_union dis]
  omega

theorem layers_source {f : F} {k : ℕ} {e : E} (he : e ∈ P.layers f k) :
    ∃ g r, r ≤ k ∧ P.len g+r ≤ 8 ∧ e ∈ G.crossing (G.ball (P.edges g) r) := by
  have source (a) (h : e ∈ P.zone f a k) :
      ∃ g r, r ≤ k ∧ P.len g+r ≤ 8 ∧ e ∈ G.crossing (G.ball (P.edges g) r) := by
    obtain ⟨g,_,m⟩ := mem_biUnion.mp h
    obtain ⟨r,hr,c⟩ := mem_biUnion.mp m
    obtain ⟨h1,h2⟩ := lt_min_iff.mp (mem_range.mp hr)
    exact ⟨g,r,by omega,by omega,c⟩
  exact (mem_union.mp he).elim (source 6) (source 8)

theorem at_zero (H : G.Sparse 16) {g : F} (small : P.len g ≤ 8) {e : E}
    (h : e ∈ G.crossing (G.ball (P.edges g) 0)) : e ∈ P.border := by
  obtain ⟨x,ex,y,ey,ix,oy⟩ := G.cross_ends h
  have xr := (G.mem_ball _ _ _).mp ix
  refine G.crosses ex ey (mem_biUnion.mpr ⟨g,mem_filter.mpr ⟨mem_univ _,small⟩,xr⟩) ?_
  intro yin
  obtain ⟨d,hd,yd⟩ := mem_biUnion.mp yin
  by_cases eq : g = d
  · subst d
    exact oy ((G.mem_ball _ _ _).mpr yd)
  have sd : P.len d ≤ 8 := (mem_filter.mp hd).2
  have cg := P.short_circuit H (f := g) (by omega)
  have cd := P.short_circuit H (f := d) (by omega)
  have ne := P.distinct H (by omega : P.len g ≤ 16) (by omega : P.len d ≤ 16) eq
  have := P.simple_length cg
  have := P.simple_length cd
  exact off_cycle H cg cd ne (by omega : (P.edges g).card+(P.edges d).card+1 ≤ 16+1)
    y (xr.next ex ey) yd

theorem away (H : G.Sparse 16) {g : F} {r : ℕ} (small : P.len g+r ≤ 8)
    {e : E} (cut : e ∈ G.crossing (G.ball (P.edges g) r))
    {d : F} (sz : P.len d ≤ 10) (far : P.len g+r+P.len d ≤ 17) : e ∉ P.edges d := by
  obtain ⟨x,ex,y,ey,ix,oy⟩ := G.cross_ends cut
  intro ed
  by_cases eq : g = d
  · subst d
    have near : G.Near (P.edges g) 0 y := (G.mem_supp _ _).mpr ⟨e,ed,ey⟩
    exact oy ((G.mem_ball _ _ _).mpr (near.mono (Nat.zero_le _)))
  have cg := P.short_circuit H (f := g) (by omega)
  have cd := P.short_circuit H (f := d) (by omega)
  have ne := P.distinct H (by omega : P.len g ≤ 16) (by omega : P.len d ≤ 16) eq
  have := P.simple_length cg
  have := P.simple_length cd
  exact off_cycle H cg cd ne (by omega : (P.edges g).card+(P.edges d).card+r ≤ 16+1) x
    ((G.mem_ball _ _ _).mp ix) ((G.mem_supp _ _).mpr ⟨e,ed,ex⟩)

theorem inner_bound (H : G.Sparse 16) (f : F) :
    P.layers f 1 ⊆ P.freeEdges ∪ P.borderD := by
  intro e he
  obtain ⟨g,r,r1,small,cut⟩ := P.layers_source he
  by_cases free : e ∈ P.freeEdges
  · exact mem_union.mpr (Or.inl free)
  have z : r = 0 := by
    by_contra rpos
    have := P.size_cases g
    apply free
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    intro d sd
    exact P.away H small cut sd (by omega)
  subst r
  exact mem_union.mpr (Or.inr (mem_sdiff.mpr ⟨P.at_zero H (by omega) cut,free⟩))

theorem edge_bound (H : G.Sparse 16) (f : F) :
    P.layers f 2 ∩ P.edges f ⊆ P.freeEdges ∪ P.covered f := by
  intro e he
  obtain ⟨m,ef⟩ := mem_inter.mp he
  obtain ⟨g,r,_,small,cut⟩ := P.layers_source m
  by_cases clear : e ∈ P.freeEdges
  · exact mem_union.mpr (Or.inl clear)
  apply mem_union.mpr
  right
  by_contra out
  apply clear
  refine mem_filter.mpr ⟨mem_univ _,?_⟩
  intro d sd ed
  by_cases eq : P.len d = 10
  · exact out (mem_biUnion.mpr ⟨d,mem_filter.mpr ⟨mem_univ _,eq⟩,mem_inter.mpr ⟨ef,ed⟩⟩)
  exact P.away H small cut sd (by omega) ed

omit [Fintype V] in
theorem side_limit {f : F} (long : 12 ≤ P.len f) :
    ∑ e ∈ P.covered f, P.uses f e = P.sideTotal f 10 := by
  have eq : ∑ e ∈ P.covered f, P.uses f e = ∑ _e ∈ P.covered f, 1 := by
    apply sum_congr rfl
    intro e h
    obtain ⟨g,hg,m⟩ := mem_biUnion.mp h
    have gd : P.len g = 10 := (mem_filter.mp hg).2
    have ne : f ≠ g := by intro eq; subst g; omega
    exact P.share_once ne (mem_inter.mp m).1 (mem_inter.mp m).2
  rw [eq]
  simpa [sideTotal] using P.covered_count f long

theorem three_layers (H : G.Sparse 16) {f : F} (long : 12 ≤ P.len f) :
    2*(P.hits f 6).card+2*(P.hits f 8).card ≤ P.fringe f ∧
    4*(P.hits f 6).card+2*(P.hits f 8).card ≤ P.freeLength f+P.dCost f ∧
    6*(P.hits f 6).card+2*(P.hits f 8).card ≤ P.freeLength f+P.sideTotal f 10 := by
  have h0 := P.layers_pay H long (by decide : 0 ≤ 2)
  have h1 := P.layers_pay H long (by decide : 1 ≤ 2)
  have h2 := P.layers_pay H long (by decide : 2 ≤ 2)
  have b0 : P.layers f 0 ⊆ P.border := by
    intro e he
    obtain ⟨g,r,h,n,m⟩ := P.layers_source he
    have z : r = 0 := by omega
    subst r
    exact P.at_zero H (by omega) m
  have le0 : ∑ e ∈ P.layers f 0, P.uses f e ≤ P.fringe f := sum_le_sum_of_subset b0
  have le1 : ∑ e ∈ P.layers f 1, P.uses f e ≤ ∑ e ∈ P.freeEdges ∪ P.borderD, P.uses f e :=
    sum_le_sum_of_subset (P.inner_bound H f)
  have dis : Disjoint P.freeEdges P.borderD := disjoint_left.mpr fun _ h h' => (mem_sdiff.mp h').2 h
  rw [sum_union dis] at le1
  change (∑ e ∈ P.layers f 1, P.uses f e) ≤ P.freeLength f+P.dCost f at le1
  have le2 : ∑ e ∈ P.layers f 2 ∩ P.edges f, P.uses f e ≤
      ∑ e ∈ P.freeEdges ∪ P.covered f, P.uses f e :=
    sum_le_sum_of_subset (P.edge_bound H f)
  have de : Disjoint P.freeEdges (P.covered f) := by
    apply disjoint_left.mpr
    intro e he m
    obtain ⟨g,hg,z⟩ := mem_biUnion.mp m
    have ten : P.len g = 10 := (mem_filter.mp hg).2
    exact (mem_filter.mp he).2 g ten.le (mem_inter.mp z).2
  have eq : ∑ e ∈ P.layers f 2 ∩ P.edges f, P.uses f e =
        ∑ e ∈ P.layers f 2, P.uses f e := by
    apply sum_subset inter_subset_left
    intro e h ne
    have n : e ∉ P.edges f := fun he => ne (mem_inter.mpr ⟨h,he⟩)
    rw [P.mem_edges] at n
    omega
  rw [eq,sum_union de,P.side_limit long] at le2
  change (∑ e ∈ P.layers f 2, P.uses f e) ≤ P.freeLength f+P.sideTotal f 10 at le2
  norm_num at h0 h1 h2
  omega

theorem protected_hex (H : G.Sparse 16) {f : F} (lf : 12 ≤ P.len f) :
    4*(P.hits f 6).card ≤ P.freeLength f := by
  have sub : P.zone f 6 1 ⊆ P.freeEdges := by
    intro e he
    obtain ⟨g,hg,h⟩ := mem_biUnion.mp he
    have six : P.len g = 6 := (mem_filter.mp (mem_filter.mp hg).1).2
    obtain ⟨r,hr,cut⟩ := mem_biUnion.mp h
    have le := (mem_range.mp hr).trans_le (min_le_right _ _)
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    intro d sd
    exact P.away H (by omega : P.len g+r ≤ 8) cut sd (by omega)
  have cap : ∑ e ∈ P.zone f 6 1, P.uses f e ≤ P.freeLength f := sum_le_sum_of_subset sub
  have six := P.zone_pay H lf 6 1
  norm_num at six
  omega

omit [Fintype V] in
theorem side_cap (_H : G.Sparse 16) {e : E} (h : e ∈ P.borderD) :
    ∑ f ∈ P.large, P.uses f e ≤ 1 := by
  have out := (mem_sdiff.mp h).2
  have has : ∃ g, P.len g ≤ 10 ∧ e ∈ P.edges g := by
    by_contra no
    exact out (mem_filter.mpr ⟨mem_univ _,fun g small m => no ⟨g,small,m⟩⟩)
  obtain ⟨g,sg,eg⟩ := has
  have pos := P.mem_edges.mp eg
  have ng : g ∉ P.large := by simp [large]; omega
  have le : ∑ f ∈ insert g P.large, P.uses f e ≤ ∑ f, P.uses f e :=
    sum_le_sum_of_subset (subset_univ _)
  rw [sum_insert ng,P.twice] at le
  omega

omit [Fintype V] in
theorem border_cost (H : G.Sparse 16) :
    (∑ f ∈ P.large, (P.fringe f + P.dCost f)) ≤ 2*P.border.card := by
  unfold fringe dCost
  have cut (f : F) :
      ∑ e ∈ P.borderD, P.uses f e = ∑ e ∈ P.border, if e ∈ P.borderD then P.uses f e else 0 := by
    have u : P.border.filter (fun e => e ∈ P.borderD) = P.borderD := by
      ext e
      exact ⟨fun h => (mem_filter.mp h).2,
        fun h => mem_filter.mpr ⟨(mem_sdiff.mp h).1,h⟩⟩
    rw [← sum_filter,u]
  simp only [cut,← sum_add_distrib]
  rw [sum_comm]
  calc
    _ ≤ ∑ _e ∈ P.border, 2 := by
      apply sum_le_sum
      intro e _
      by_cases h : e ∈ P.borderD
      · simp only [ite_eq_left h,sum_add_distrib]
        have := P.side_cap H h
        omega
      simp only [ite_eq_right h,add_zero]
      rw [← P.twice e]
      exact sum_le_sum_of_subset (subset_univ _)
    _ = _ := by simp [Nat.mul_comm]



end Surface.Graph.Polygonal
end

-- SurfaceCredit.lean
section


namespace Surface.Graph.Polygonal
open Finset

set_option maxHeartbeats 1900000
variable {V E F : Type} [DecidableEq V] [DecidableEq E] [DecidableEq F]
  [Fintype V] [Fintype E] [Fintype F] {G : Graph V E} (P : G.Polygonal F)

def atBorder (v : V) := if v ∈ P.core then G.deg P.border v else 0

def shortLow := univ.filter (fun v => G.deg univ v = 2 ∧ ∃ g, P.len g ≤ 10 ∧ v ∈ G.supp (P.edges g))

theorem border_stars : ∑ v, P.atBorder v = P.border.card := by
  unfold atBorder
  rw [← sum_filter]
  have c : univ.filter (fun v => v ∈ P.core) = P.core := by ext; simp
  rw [c]
  calc
    _ = ∑ v ∈ P.core, ∑ e ∈ P.border, if v ∈ G.ends e then 1 else 0 := by
      simp [Graph.deg,Graph.edgeStar]
    _ = ∑ e ∈ P.border, ∑ v ∈ P.core, if v ∈ G.ends e then 1 else 0 := sum_comm
    _ = ∑ _e ∈ P.border, 1 := by
      apply sum_congr rfl
      intro e he
      have cnt : (G.ends e ∩ P.core).card = 1 := (mem_filter.mp he).2
      have eq : P.core.filter (fun v => v ∈ G.ends e) = G.ends e ∩ P.core := by
        ext
        simp [and_comm]
      simp only [← sum_filter,eq,cnt,sum_const,smul_eq_mul,mul_one]
    _ = _ := by simp

theorem free_stars : ∑ v, G.deg P.freeEdges v = 2*P.freeEdges.card := by
  have h : ∑ v ∈ G.supp P.freeEdges, G.deg P.freeEdges v = ∑ v, G.deg P.freeEdges v :=
    sum_subset (subset_univ _) (fun _ _ h => G.outside h)
  exact h.symm.trans (G.handshake _)

omit [Fintype V] in
theorem border_degree {v : V} (m : v ∈ P.core) : P.atBorder v+2 ≤ G.deg univ v := by
  obtain ⟨g,hg,vg⟩ := mem_biUnion.mp m
  have small : P.len g ≤ 8 := (mem_filter.mp hg).2
  have sub : G.edgeStar P.border v ∪ G.edgeStar (P.edges g) v ⊆ G.edgeStar univ v := by
    intro e h
    rcases mem_union.mp h with h|h <;> exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp h).2⟩
  have dis : Disjoint (G.edgeStar P.border v) (G.edgeStar (P.edges g) v) := by
    apply disjoint_left.mpr
    intro e x y
    obtain ⟨_,_,w,ew,_,out⟩ := G.cross_ends (mem_filter.mp x).1
    exact out (mem_biUnion.mpr ⟨g,hg,(G.mem_supp _ _).mpr ⟨e,(mem_filter.mp y).1,ew⟩⟩)
  have hs := card_le_card sub
  rw [card_union_eq_card_add_card.mpr dis] at hs
  have low := P.lower _ _ vg
  unfold atBorder
  rw [ite_eq_left (show v ∈ P.core from mem_biUnion.mpr ⟨g,hg,vg⟩)]
  unfold Graph.deg at *
  omega

omit [Fintype V] in
theorem border_cubic (H : G.Sparse 16) {v : V} (small : G.deg univ v ≤ 3) :
    P.atBorder v ≤ G.deg P.freeEdges v := by
  unfold atBorder
  split
  · rename_i m
    obtain ⟨g,hg,vg⟩ := mem_biUnion.mp m
    have sg : P.len g ≤ 8 := (mem_filter.mp hg).2
    apply card_le_card
    intro e he
    obtain ⟨out,ve⟩ := mem_filter.mp he
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,?_⟩,ve⟩
    intro d sd ed
    have nd : g ≠ d := by
      intro eq
      subst d
      obtain ⟨_,_,w,ew,_,ex⟩ := G.cross_ends out
      exact ex (mem_biUnion.mpr ⟨g,hg,(G.mem_supp _ _).mpr ⟨e,ed,ew⟩⟩)
    have vd : v ∈ G.supp (P.edges d) := (G.mem_supp _ _).mpr ⟨e,ed,ve⟩
    have dis : Disjoint (G.edgeStar (P.edges g) v) (G.edgeStar (P.edges d) v) := by
      apply disjoint_left.mpr
      intro i gi di
      have h := P.short_neighbors H sg nd ⟨i,mem_inter.mpr
        ⟨(mem_filter.mp gi).1,(mem_filter.mp di).1⟩⟩
      omega
    have sub : G.edgeStar (P.edges g) v ∪ G.edgeStar (P.edges d) v ⊆ G.edgeStar univ v := by
      intro i h
      rcases mem_union.mp h with h|h <;> exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp h).2⟩
    have hs := card_le_card sub
    rw [card_union_eq_card_add_card.mpr dis] at hs
    have := P.lower _ _ vg
    have := P.lower _ _ vd
    unfold Graph.deg at *
    omega
  exact Nat.zero_le _

/-- The same inequalities charge an endpoint of a long-facing edge
and an O–D contact even if the cyclic link is not supplied separately. -/
theorem local_credit (H : G.Sparse 16) {v : V} (occupied : v ∈ G.supp univ) :
    6+P.atBorder v ≤ 2*G.deg univ v + G.deg P.freeEdges v + (if v ∈ P.shortLow then 2 else 0) := by
  have low := P.minimum occupied
  by_cases big : 4 ≤ G.deg univ v
  · by_cases m : v ∈ P.core
    · have := P.border_degree m
      omega
    · have z : P.atBorder v = 0 := by simp [atBorder,m]
      omega
  have small := P.border_cubic H (by omega : G.deg univ v ≤ 3)
  by_cases degree : G.deg univ v = 2
  · by_cases on : v ∈ P.shortLow
    · rw [ite_eq_left on]
      omega
    have out : v ∉ P.core := by
      intro m
      obtain ⟨g,hg,vg⟩ := mem_biUnion.mp m
      have sg : P.len g ≤ 8 := (mem_filter.mp hg).2
      exact on (mem_filter.mpr ⟨mem_univ _,degree,g,by omega,vg⟩)
    have sub : G.edgeStar univ v ⊆ G.edgeStar P.freeEdges v := by
      intro e he
      have ve := (mem_filter.mp he).2
      refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,?_⟩,ve⟩
      intro g hg eg
      exact on (mem_filter.mpr ⟨mem_univ _,degree,g,hg,(G.mem_supp _ _).mpr ⟨e,eg,ve⟩⟩)
    have hh : G.deg univ v ≤ G.deg P.freeEdges v := card_le_card sub
    rw [show P.atBorder v = 0 by simp [atBorder,out]]
    omega
  omega

theorem vertex_credit (H : G.Sparse 16) (occupied : G.supp univ = univ) :
    6*Fintype.card V + P.border.card ≤ 4*Fintype.card E + 2*P.freeEdges.card+2*P.shortLow.card := by
  have h : ∑ v, (6+P.atBorder v) ≤
      ∑ v, (2*G.deg univ v + G.deg P.freeEdges v + (if v ∈ P.shortLow then 2 else 0)) :=
    sum_le_sum (fun v _ => P.local_credit H (by rw [occupied]; exact mem_univ _))
  have st := G.handshake univ
  rw [occupied,card_univ] at st
  simp only [sum_add_distrib,← mul_sum,P.free_stars,P.border_stars,st,
    ← sum_filter,sum_const,smul_eq_mul,card_univ] at h
  have eq : univ.filter (fun v => v ∈ P.shortLow) = P.shortLow := by ext; simp
  rw [eq] at h
  omega

theorem short_low_le (H : G.Sparse 16) :
    (P.shortLow.card : ℤ) ≤ G.copies 2 8 8 +
      ∑ f ∈ P.large, ((P.lowTotal f 6 : ℤ)+ P.lowTotal f 8 + P.lowTotal f 10) := by
  classical
  let stuck := univ.filter P.noLong
  have s : P.shortLow ⊆ ((stuck ∪ P.lowFaces 6) ∪ P.lowFaces 8) ∪ P.lowFaces 10 := by
    intro v m
    obtain ⟨low,g,hg,vg⟩ := (mem_filter.mp m).2
    by_cases z : P.noLong v
    · have mem : v ∈ stuck := mem_filter.mpr ⟨mem_univ _,z⟩
      simp [mem]
    have has : ∃ f ∈ P.large, v ∈ G.supp (P.edges f) := by
      by_contra no
      apply z
      refine ⟨low,?_⟩
      intro f h
      have n : ¬ 12 ≤ P.len f := fun t => no ⟨f,mem_filter.mpr ⟨mem_univ _,t⟩,h⟩
      have := P.size_cases f
      omega
    obtain ⟨f,hf,vf⟩ := has
    have l : v ∈ P.lowFaces (P.len g) :=
      mem_biUnion.mpr ⟨f,hf,mem_biUnion.mpr ⟨g,mem_filter.mpr ⟨mem_univ _,rfl⟩,
        mem_filter.mpr ⟨mem_inter.mpr ⟨vf,vg⟩,low⟩⟩⟩
    rcases P.size_cases g with h|h|h|h
    · rw [h] at l
      simp [l]
    · rw [h] at l
      simp [l]
    · rw [h] at l
      simp [l]
    omega
  have n : (stuck.card : ℤ) ≤ G.copies 2 8 8 := by
    have k := P.noLong_le_s H
    rw [Nat.card_eq_fintype_card,Fintype.card_subtype] at k
    exact k
  have m := card_le_card s
  have u := card_union_le stuck (P.lowFaces 6)
  have v := card_union_le (stuck ∪ P.lowFaces 6) (P.lowFaces 8)
  have w := card_union_le ((stuck ∪ P.lowFaces 6) ∪ P.lowFaces 8) (P.lowFaces 10)
  have y := P.low_faces_bound 6
  have z := P.low_faces_bound 8
  have a := P.low_faces_bound 10
  simp only [sum_add_distrib]
  omega

def cost16 (f : F) : ℤ := 2*P.bill17 f -
    (2*(P.hits f 6).card+2*(P.hits f 8).card+P.dCost f : ℤ)

theorem global_budget (H : G.Sparse 16) (occupied : G.supp univ = univ) :
    12*(Fintype.card V : ℤ)-8*Fintype.card E ≤ 4*G.copies 2 8 8 + ∑ f ∈ P.large, P.cost16 f := by
  have w := P.vertex_credit H occupied
  have l := P.short_low_le H
  have t := P.free_total
  have c : ∑ f ∈ P.large, (2*(P.hits f 6).card+2*(P.hits f 8).card+P.dCost f) ≤
            2*P.border.card := by
    apply le_trans _ (P.border_cost H)
    apply sum_le_sum
    intro f hf
    exact Nat.add_le_add_right (P.three_layers H (f := f) (mem_filter.mp hf).2).1 _
  have c' : ∑ f ∈ P.large, (2*(P.hits f 6).card+2*(P.hits f 8).card+P.dCost f : ℤ) ≤
            2*(P.border.card : ℤ) := by exact_mod_cast c
  simp only [cost16,bill17,sum_sub_distrib,sum_add_distrib,← mul_sum] at c' l ⊢
  omega



end Surface.Graph.Polygonal
end

-- SurfaceSize16.lean
section

namespace Surface.Graph.Polygonal
open Finset
set_option maxHeartbeats 800000
/-- At length 12, the price for doubled edges and the decagon
multiplicity bound pay for the entire excess. -/
theorem s16_d12 (o j L b c O D Z : ℕ) (T : ℤ)
    (len : 12 = L+o+j) (inside : 2*b ≤ L+Z) (outside : 2*b ≤ L+j)
    (hO : O+b ≤ o) (ho : o ≤ 2*b) (hD : D+c ≤ j) (hj : j ≤ 4*c)
    (db : (o:ℤ) ≤ b+T) :
    let cost : ℤ := 2*L + 4*(O+D) - (2*b+Z)
    let u : ℤ := 24 - 3*o
    0 ≤ u ∧ 6*cost ≤ 9*u+18*T ∧ 3*cost ≤ 9*u := by
  dsimp only
  have small : o ≤ 6 := by clear * - len outside ho; omega
  have h : 6*(2*(L:ℤ)+4*(O+D)-(2*b+Z)) ≤
      9*(24-3*(o:ℤ))+18*((o:ℤ)-b) := by
    clear * - len inside hO ho hD hj
    omega
  clear * - small h db ho
  omega

/-- The exposed-side bound is not a hypothesis here. When the simple
estimate loses 24 units at length 14, there is either a decagon or a
surplus of at least four unpaired sides. -/
theorem s16_d14 (h o a b : ℕ) (hh : h ≤ 2*a) (ho : o ≤ 4*b)
    (size : h+o+6*a+2*b ≤ 14) :
    72*h+27*o ≤ 96+84*a+48*b ∨
    (a=1 ∧ h=2 ∧ b=1 ∧ o=4) ∨ (a=0 ∧ h=0 ∧ b=2 ∧ o=8) := by
  by_cases ha : a=0
  · have hz : h=0 := by omega
    by_cases hb : b ≤ 1
    · left; omega
    by_cases hb' : b=2
    · by_cases ho' : o=8
      · exact Or.inr (Or.inr ⟨ha,hz,hb',ho'⟩)
      left; omega
    left; omega
  by_cases ha' : a=1
  · by_cases hb : b=1
    · by_cases ho' : o=4
      · by_cases hh' : h=2
        · exact Or.inr (Or.inl ⟨ha',hh',hb,ho'⟩)
        left; omega
      left; omega
    by_cases hb' : b=0 <;> left <;> omega
  left; omega

theorem s16_d16 (h o a b : ℕ) (hh : h ≤ 4*a) (ho : o ≤ 6*b)
    (size : h+o+6*a+2*b ≤ 16) :
    72*h+27*o ≤ 264+84*a+48*b := by
  by_cases ha : a=0
  · by_cases hb : b ≤ 1 <;> omega
  by_cases ha' : a=1
  · by_cases hb : b=0 <;> omega
  omega

theorem s16_later (d h o a b : ℕ) (hh : h ≤ 6*a) (ha : a ≤ h)
    (ho : o ≤ 8*b) (size : h+o+6*a+2*b ≤ d) (hd : d=18 ∨ 20 ≤ d) :
    1080+72*h+27*o ≤ 84*d+84*a+48*b := by
  have red : 72*h+27*o+54*b ≤ 27*d+108*a := by omega
  rcases hd with rfl|hd
  · by_cases hb : b=0
    · by_cases ha' : a ≤ 1 <;> omega
    have h2 : a ≤ 2 := by omega
    omega
  by_cases he : d ≤ 20
  · have h2 : a ≤ 2 := by omega
    omega
  have h3 : 7*a ≤ d := by omega
  clear * - h3 red hd he
  omega

theorem s16_cost (d h o j L a b c H O D Z : ℕ)
    (length : d = L+h+o+j)
    (hH : H+a ≤ h) (hO : O+b ≤ o) (hD : D+c ≤ j)
    (inner : 4*a+2*b ≤ L+Z)
    (small : 1080+72*h+27*o ≤ 84*d+60*a+48*b+6*L+24*c) :
    6*(2*(L:ℤ)+4*(H+O+D)-(2*a+2*b+Z)) ≤ 9*(12*(d:ℤ)-120-8*h-3*o) := by
  omega

theorem s16_bound (d h o j L a b c : ℕ)
    (hd : d=14 ∨ d=16 ∨ d=18 ∨ 20 ≤ d)
    (len : d = L+h+o+j) (size : h+o+6*a+2*b ≤ d) (ha : a ≤ h)
    (hh : h ≤ 6*a) (ho : o ≤ 8*b) (hj : j ≤ 10*c)
    (h1 : d ≤ 16 → h+18*a ≤ (d+6)*a)
    (h2 : d ≤ 16 → o+18*b ≤ (d+8)*b)
    (ph : 4*a ≤ L) :
    0 ≤ 12*(d:ℤ)-120-8*h-3*o ∧
    1080+72*h+27*o ≤ 84*d+60*a+48*b+6*L+24*c := by
  rcases hd with rfl|hd
  · have h14 : h ≤ 2*a := by have he := h1 (by decide);clear * - he;omega
    have o14 : o ≤ 4*b := by have he := h2 (by decide);clear * - he;omega
    clear * - h14 o14 len ph size hj
    constructor
    · omega
    rcases s16_d14 h o a b h14 o14 size with sm|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩
    · omega
    · by_cases hc : c=0 <;> omega
    · by_cases hc : c=0 <;> omega
  have hd16 : 16 ≤ d := by clear * - hd;omega
  constructor
  · clear * - size hh hd16;omega
  rcases hd with rfl|hd
  · have h16 : h ≤ 4*a := by have he := h1 (by decide);clear * - he;omega
    have o16 : o ≤ 6*b := by have he := h2 (by decide);clear * - he;omega
    have sm := s16_d16 _ _ _ _ h16 o16 size
    clear * - sm ph;omega
  have sm := s16_later _ _ _ _ _ hh ha ho size hd
  clear * - sm ph;omega
theorem face16_arithmetic (d h o j L a b c H O D Z : ℕ) (T : ℤ)
    (length : d = L+h+o+j)
    (parity : 2 ∣ d) (long : 12 ≤ d)
    (protected_h : 4*a ≤ L) (inner : 4*a+2*b ≤ L+Z)
    (outer : 6*a+2*b ≤ L+j)
    (capH : H+a ≤ h ∧ h ≤ 6*a ∧ (d ≤ 16 → h+18*a ≤ (d+6)*a))
    (capO : O+b ≤ o ∧ o ≤ 8*b ∧ (d ≤ 16 → o+18*b ≤ (d+8)*b))
    (capD : D+c ≤ j ∧ j ≤ 10*c ∧ (d ≤ 16 → j+18*c ≤ (d+10)*c))
    (pos : 0 ≤ T) (doubles : d = 12 → (o:ℤ) ≤ b+T) :
    let cost : ℤ := 2*L + 4*(H+O+D) - (2*a+2*b+Z)
    let u : ℤ := 12*d - 120 - 8*h - 3*o
    0 ≤ u ∧ 6*cost ≤ 9*u+18*T ∧ 3*cost ≤ 9*u := by
  dsimp only
  obtain ⟨ha,hh,h1⟩ := capH
  obtain ⟨hb,ho,h2⟩ := capO
  obtain ⟨hc,hj,h3⟩ := capD
  have hd : d=12 ∨ d=14 ∨ d=16 ∨ d=18 ∨ 20 ≤ d := by clear * - long parity;omega
  rcases hd with rfl|hd
  · have hz : h=0 ∧ H=0 ∧ a=0 := by
      have he := h1 (by decide)
      clear * - he ha;omega
    obtain ⟨rfl,rfl,rfl⟩ := hz
    have oo : o ≤ 2*b := by have he := h2 (by decide);clear * - he;omega
    have jj : j ≤ 4*c := by have he := h3 (by decide);clear * - he;omega
    have step12 := s16_d12 o j L b c O D Z T (by clear * - length;omega)
      (by clear * - inner;omega) (by clear * - outer;omega) hb oo hc jj (doubles rfl)
    clear * - step12;omega
  have size : h+o+6*a+2*b ≤ d := by clear * - outer length;omega
  have ok := s16_bound _ _ _ _ _ _ _ _ hd length size (by clear * - ha;omega)
    hh ho hj h1 h2 protected_h
  have step16 := s16_cost _ _ _ _ _ _ _ _ _ _ _ _ length ha hb hc inner ok.2
  have hpos := ok.1
  clear * - hpos pos step16
  omega

end Surface.Graph.Polygonal
end

-- SurfaceH16.lean
section


namespace Surface.Graph.Polygonal
open Finset

set_option maxHeartbeats 2500000
variable {V E F : Type} [DecidableEq V] [DecidableEq E] [DecidableEq F]
  [Fintype V] [Fintype E] [Fintype F] {G : Graph V E} (P : G.Polygonal F)

omit [Fintype V] in
theorem short_profile16 (H : G.Sparse 16) {f : F} (lf : 12 ≤ P.len f)
    {a : ℕ} (sa : a ≤ 10) :
    let m := P.sideTotal f a
    let v := P.lowTotal f a
    let r := (P.hits f a).card
    v+r ≤ m ∧ m ≤ a*r ∧ (P.len f ≤ 16 → m+18*r ≤ (P.len f+a)*r) := by
  have size : (P.hits f a).card = ∑ g ∈ P.sizeClass a,
      if (P.edges f ∩ P.edges g).Nonempty then 1 else 0 := by simp [hits]
  dsimp only
  rw [size]
  unfold sideTotal lowTotal
  simp only [mul_sum,← sum_add_distrib]
  refine ⟨?_,?_,?_⟩
  · apply sum_le_sum
    intro g hg
    have lg : P.len g = a := (mem_filter.mp hg).2
    split
    · exact P.internal_common (H) (by omega : P.len g ≤ 10) (by assumption)
    · have le := Graph.two_degree_bound (G := G) _ (P.commonLow f g) P.commonLow_deg
      omega
  · apply sum_le_sum
    intro g hg
    have lg : P.len g = a := (mem_filter.mp hg).2
    have cg := P.short_circuit (H) (f := g) (by omega)
    have c := P.simple_length cg
    have le := card_le_card (show P.edges f ∩ P.edges g ⊆ P.edges g from inter_subset_right)
    split
    · omega
    · rename_i no
      have n := not_nonempty_iff_eq_empty.mp no
      simp [n]
  · intro small
    apply sum_le_sum
    intro g hg
    have lg : P.len g = a := (mem_filter.mp hg).2
    have ne : f ≠ g := by intro eq; subst g; omega
    split
    · rename_i hit
      have := P.overlap H small (by omega : P.len g ≤ 16) ne hit
      simp only [mul_one]
      omega
    · rename_i no
      have n := not_nonempty_iff_eq_empty.mp no
      simp [n]

def doubleSet (f : F) := (P.sizeClass 8).filter (fun g => (P.edges f ∩ P.edges g).card = 2)

def doubles16 (f : F) : ℤ := if P.len f = 12 then ((P.doubleSet f).card : ℤ) else 0

def doublePairs : Finset (Σ _ : F, F) := (P.sizeClass 12).sigma P.doubleSet

omit [Fintype V] in
theorem double_shape (x : ↥P.doublePairs) :
    P.len x.val.1 = 12 ∧ P.len x.val.2 = 8 ∧
    (P.edges x.val.1 ∩ P.edges x.val.2).card = 2 := by
  obtain ⟨hf,hg⟩ := Finset.mem_sigma.mp x.property
  obtain ⟨a,b⟩ := mem_filter.mp hg
  exact ⟨(mem_filter.mp hf).2,(mem_filter.mp a).2,b⟩

omit [Fintype V] in
theorem double_contact (H : G.Sparse 16) (x : ↥P.doublePairs) :
    G.ContactPair 2 6 10 (P.edges x.val.2) (P.edges x.val.1) := by
  obtain ⟨a,b,c⟩ := P.double_shape x
  have f := P.short_circuit H (f := x.val.1) (by omega)
  have g := P.short_circuit H (f := x.val.2) (by omega)
  have ne : x.val.2 ≠ x.val.1 := by
    intro h
    rw [h] at b
    omega
  have nd := P.distinct H (by omega : P.len x.val.2 ≤ 16) (by omega : P.len x.val.1 ≤ 16) ne
  rw [inter_comm] at c
  have h1 := P.simple_length f
  have h2 := P.simple_length g
  have pa := Graph.overlap_path H g f nd (card_pos.mp (by omega)) (by omega)
  exact ⟨g,f,nd,by omega,by omega,pa,c⟩

omit [Fintype V] in
theorem double_unique (x y : ↥P.doublePairs) (H : G.Sparse 16)
    (same : P.edges x.val.2 ∪ P.edges x.val.1 = P.edges y.val.2 ∪ P.edges y.val.1) : x = y := by
  have ⟨x1,x2,_⟩ := P.double_shape x
  have ⟨y1,y2,_⟩ := P.double_shape y
  rcases contact_injection H (P.double_contact H x) (P.double_contact H y) (by decide)
      (by decide) (by decide) (by decide) same with ⟨g,f⟩|⟨g,_⟩
  · have af : x.val.1 = y.val.1 :=
      Classical.byContradiction fun h => P.distinct H (by omega) (by omega) h f
    have ag : x.val.2 = y.val.2 :=
      Classical.byContradiction fun h => P.distinct H (by omega) (by omega) h g
    exact Subtype.ext (Sigma.ext af (heq_of_eq ag))
  have e : x.val.2 = y.val.1 :=
    Classical.byContradiction fun h => P.distinct H (by omega) (by omega) h g
  rw [e] at x2
  omega

omit [Fintype V] in
theorem double_bound (H : G.Sparse 16) :
    ∑ f ∈ P.large, P.doubles16 f ≤ G.copies 2 6 10 := by
  let phi : ↥P.doublePairs → {s : Finset E // G.HasTheta 2 6 10 s} := fun x =>
    let p := P.double_contact H x
    ⟨P.edges x.val.2 ∪ P.edges x.val.1,
      theta_of_contact H p.left p.right p.distinct p.common (Finset.Subset.refl _)
        p.overlap p.length1 p.length2 (by decide)⟩
  have inj : Function.Injective phi := by
    intro x y e
    exact P.double_unique x y H (congrArg Subtype.val e)
  have h := Nat.card_le_card_of_injective phi inj
  rw [Nat.card_eq_fintype_card,Fintype.card_coe,doublePairs,Finset.card_sigma] at h
  have e : ∑ f ∈ P.large, P.doubles16 f = ∑ f ∈ P.sizeClass 12, ((P.doubleSet f).card : ℤ) := by
    simp only [sizeClass,large,doubles16,sum_filter]
    apply sum_congr rfl
    intro f _
    split_ifs <;> omega
  rw [e]
  unfold Graph.copies
  exact_mod_cast h

omit [Fintype V] in
theorem double_count (H : G.Sparse 16) {f : F} (twelve : P.len f = 12) :
    P.sideTotal f 8 ≤ (P.hits f 8).card+(P.doubleSet f).card := by
  have a : (P.hits f 8).card = ∑ g ∈ P.sizeClass 8,
      if (P.edges f ∩ P.edges g).Nonempty then 1 else 0 := by simp [hits]
  have b : (P.doubleSet f).card = ∑ g ∈ P.sizeClass 8,
      if (P.edges f ∩ P.edges g).card = 2 then 1 else 0 := by simp [doubleSet]
  rw [a,b,← sum_add_distrib]
  apply sum_le_sum
  intro g hg
  have n : P.len g = 8 := (mem_filter.mp hg).2
  have ne : f ≠ g := by intro e; subst g; omega
  by_cases hit : (P.edges f ∩ P.edges g).Nonempty
  · have := P.overlap H (by omega : P.len f ≤ 16) (by omega : P.len g ≤ 16) ne hit
    rw [ite_eq_left hit]
    split <;> omega
  simp [not_nonempty_iff_eq_empty.mp hit]

def units16 (f : F) : ℤ := 12*(P.len f : ℤ)-120-8*P.opposite 6 f-3*P.opposite 8 f

theorem face16 (H : G.Sparse 16) (f : F) (hf : f ∈ P.large) :
    0 ≤ P.units16 f ∧ 6*P.cost16 f ≤ 9*P.units16 f + 18*P.doubles16 f ∧
    3*P.cost16 f ≤ 9*P.units16 f := by
  have long : 12 ≤ P.len f := (mem_filter.mp hf).2
  have hh := P.short_profile16 H long (by decide : 6 ≤ 10)
  have ho := P.short_profile16 H long (by decide : 8 ≤ 10)
  have hd := P.short_profile16 H long (by decide : 10 ≤ 10)
  obtain ⟨_,inner,outer⟩ := P.three_layers H long
  have pos : 0 ≤ P.doubles16 f := by unfold doubles16; split <;> omega
  have dbl : P.len f = 12 → (P.sideTotal f 8 : ℤ) ≤ (P.hits f 8).card + P.doubles16 f := by
    intro h
    unfold doubles16
    rw [ite_eq_left h]
    exact_mod_cast P.double_count H h
  have h := face16_arithmetic _ _ _ _ _ _ _ _ _ _ _ _ _ (P.length_break long)
    (P.face_size f).2 long (P.protected_hex H long) inner outer hh ho hd pos dbl
  unfold units16 cost16 bill17
  rw [P.side_eq long _ (by decide),P.side_eq long _ (by decide)]
  dsimp only at h
  omega

omit [Fintype V] in
theorem units_sum (H : G.Sparse 16) :
    ∑ f ∈ P.large, P.units16 f = 12*(2*(Fintype.card E : ℤ)-10*Fintype.card F) := by
  simp only [units16,sum_sub_distrib,← mul_sum,sum_const,nsmul_eq_mul]
  rw [P.opposite_count H 6 (by decide),P.opposite_count H 8 (by decide)]
  have := P.side_count
  have := P.face_card
  omega

include P in
theorem endpoints16 (H : G.Sparse 16) (occupied : G.supp univ = univ) :
    let n : ℤ := Fintype.card V
    let m : ℤ := Fintype.card E
    let χ : ℤ := n-m+Fintype.card F
    0 ≤ 10*n-8*m-10*χ ∧
    136*m+180*χ ≤ 168*n+4*G.copies 2 8 8+3*G.copies 2 6 10 ∧
    70*m+90*χ ≤ 87*n+G.copies 2 8 8 := by
  have far : 0 ≤ ∑ f ∈ P.large, P.units16 f := sum_nonneg fun f h => (P.face16 H f h).1
  have mid : ∑ f ∈ P.large, 6*P.cost16 f ≤ ∑ f ∈ P.large, (9*P.units16 f+18*P.doubles16 f) :=
    sum_le_sum fun f h => (P.face16 H f h).2.1
  have top : ∑ f ∈ P.large, 3*P.cost16 f ≤ ∑ f ∈ P.large, 9*P.units16 f :=
    sum_le_sum fun f h => (P.face16 H f h).2.2
  simp only [sum_add_distrib,← mul_sum,P.units_sum H] at far mid top
  have := P.double_bound H
  have := P.global_budget H occupied
  dsimp only
  omega




end Surface.Graph.Polygonal
end

-- SurfaceExposure.lean
section

namespace Surface.Graph.Polygonal
open Finset
set_option maxHeartbeats 1900000

variable {V E F : Type} [DecidableEq V] [DecidableEq E] [DecidableEq F]
  [Fintype V] [Fintype E] [Fintype F] {G : Graph V E} (P : G.Polygonal F)

theorem exposed (H : G.Sparse 16) {f d : F} {e : E}
    (he : e ∈ P.layers f 2) (ed : e ∈ P.edges d) (sd : P.len d = 10) :
    ∃ x ∈ G.ends e, G.deg univ x ≠ 2 := by
  obtain ⟨g,r,_,small,cut⟩ := P.layers_source he
  obtain ⟨x,ex,y,ey,ix,oy⟩ := G.cross_ends cut
  refine ⟨x,ex,?_⟩
  intro low
  have nx := (G.mem_ball _ _ _).mp ix
  have xd : x ∈ G.supp (P.edges d) := (G.mem_supp _ _).mpr ⟨e,ed,ex⟩
  have ne : g ≠ d := by intro eq; subst d; omega
  have cg := P.short_circuit H (f := g) (by omega)
  have cd := P.short_circuit H (f := d) (by omega)
  have nd := P.distinct H (by omega : P.len g ≤ 16) (by omega : P.len d ≤ 16) ne
  have := P.simple_length cg
  have := P.simple_length cd
  cases r with
  | zero =>
    have eg : e ∈ P.edges g := P.low_star low (f := g) nx (mem_filter.mpr ⟨mem_univ _,ex⟩)
    exact oy ((G.mem_ball _ _ _).mpr (show G.Near (P.edges g) 0 y from
      (G.mem_supp _ _).mpr ⟨e,eg,ey⟩))
  | succ r =>
    have absent := off_cycle H cg cd nd
      (by omega : (P.edges g).card+(P.edges d).card+r ≤ 16+1)
    rcases nx with h|⟨t,z,tz,tx,nz⟩
    · exact absent x h xd
    have td := P.low_star low xd (mem_filter.mpr ⟨mem_univ t,tx⟩)
    exact absent z nz ((G.mem_supp _ _).mpr ⟨t,td,tz⟩)

theorem layer_decagon (H : G.Sparse 16) (f g : F) (sg : P.len g = 10) :
    2*(P.commonLow f g).card+((P.edges f ∩ P.edges g) ∩ P.layers f 2).card ≤
      2*(P.edges f ∩ P.edges g).card := by
  let C := P.commonLow f g
  let S := P.edges f ∩ P.edges g
  have a : 2*C.card ≤ ∑ e ∈ S, (C ∩ G.ends e).card := by
    calc
      _ = ∑ _v ∈ C, 2 := by simp [Nat.mul_comm]
      _ ≤ ∑ v ∈ C, G.deg S v := sum_le_sum P.commonLow_deg
      _ = ∑ v ∈ C, ∑ e ∈ S, if v ∈ G.ends e then 1 else 0 := by
        simp [Graph.deg,Graph.edgeStar]
      _ = _ := by
        rw [sum_comm]
        apply sum_congr rfl
        intro e _
        simp
  have b : (S ∩ P.layers f 2).card =
      ∑ e ∈ S, if e ∈ P.layers f 2 then 1 else 0 := by
    simp
  change 2*C.card+(S ∩ P.layers f 2).card ≤ 2*S.card
  rw [b]
  apply le_trans (Nat.add_le_add_right a _)
  rw [← sum_add_distrib]
  calc
    _ ≤ ∑ _e ∈ S, 2 := by
      apply sum_le_sum
      intro e he
      have le : (C ∩ G.ends e).card ≤ (G.ends e).card := card_le_card inter_subset_right
      split
      · rename_i inside
        obtain ⟨x,hx,high⟩ := P.exposed H inside (mem_inter.mp he).2 sg
        have lt : C ∩ G.ends e ⊂ G.ends e := by
          refine ⟨inter_subset_right,?_⟩
          intro sub
          exact high (mem_filter.mp (mem_inter.mp (sub hx)).1).2
        have := card_lt_card lt
        rw [G.two] at this
        omega
      rw [G.two] at le
      omega
    _ = _ := by simp [Nat.mul_comm]

theorem layers_dec (H : G.Sparse 16) {f : F} (lf : 12 ≤ P.len f) :
    2*P.lowTotal f 10+6*(P.hits f 6).card+2*(P.hits f 8).card ≤
      2*P.sideTotal f 10+P.freeLength f := by
  let extra := fun g => (P.edges f ∩ P.edges g) ∩ P.layers f 2
  have all : 2*P.lowTotal f 10+(∑ g ∈ P.sizeClass 10, (extra g).card) ≤ 2*P.sideTotal f 10 := by
    unfold lowTotal sideTotal
    rw [mul_sum,mul_sum,← sum_add_distrib]
    exact sum_le_sum (fun g hg => P.layer_decagon H f g (mem_filter.mp hg).2)
  let B := P.layers f 2
  have eq : ∑ e ∈ B ∩ P.edges f, P.uses f e = ∑ e ∈ B, P.uses f e := by
    apply sum_subset inter_subset_left
    intro e m n
    have h : e ∉ P.edges f := fun p => n (mem_inter.mpr ⟨m,p⟩)
    rw [P.mem_edges] at h
    omega
  have sub : B ∩ P.edges f ⊆ P.freeEdges ∪ (P.sizeClass 10).biUnion extra := by
    intro e he
    rcases mem_union.mp (P.edge_bound H f he) with free|d
    · exact mem_union.mpr (Or.inl free)
    obtain ⟨g,hg,eg⟩ := mem_biUnion.mp d
    exact mem_union.mpr (Or.inr (mem_biUnion.mpr ⟨g,hg,mem_inter.mpr ⟨eg,(mem_inter.mp he).1⟩⟩))
  have dis : Disjoint P.freeEdges ((P.sizeClass 10).biUnion extra) := by
    apply disjoint_left.mpr
    intro e he m
    obtain ⟨g,hg,z⟩ := mem_biUnion.mp m
    have sg : P.len g = 10 := (mem_filter.mp hg).2
    exact (mem_filter.mp he).2 g sg.le (mem_inter.mp (mem_inter.mp z).1).2
  have simp_one : ∑ e ∈ (P.sizeClass 10).biUnion extra, P.uses f e =
      ((P.sizeClass 10).biUnion extra).card := by
    calc
      _ = ∑ _e ∈ (P.sizeClass 10).biUnion extra, 1 := by
        apply sum_congr rfl
        intro e he
        obtain ⟨g,hg,z⟩ := mem_biUnion.mp he
        have sg : P.len g = 10 := (mem_filter.mp hg).2
        have ne : f ≠ g := by intro h; subst g; omega
        obtain ⟨ef,eg⟩ := mem_inter.mp (mem_inter.mp z).1
        exact P.share_once ne ef eg
      _ = _ := by simp
  have le : ∑ e ∈ B ∩ P.edges f, P.uses f e ≤
      ∑ e ∈ P.freeEdges ∪ (P.sizeClass 10).biUnion extra, P.uses f e := sum_le_sum_of_subset sub
  rw [eq,sum_union dis,simp_one] at le
  have b : ((P.sizeClass 10).biUnion extra).card ≤ ∑ g ∈ P.sizeClass 10, (extra g).card :=
    card_biUnion_le
  have n := P.layers_pay H lf (by decide : 2 ≤ 2)
  norm_num at n
  change (∑ e ∈ P.layers f 2, P.uses f e) ≤ P.freeLength f+_ at le
  omega



end Surface.Graph.Polygonal
end

-- SurfaceQ.lean
section

namespace Surface.Graph.Polygonal
open Finset
set_option maxHeartbeats 2200000

variable {V E F : Type} [DecidableEq V] [DecidableEq E] [DecidableEq F]
  [Fintype V] [Fintype E] [Fintype F] {G : Graph V E} (P : G.Polygonal F)

def hard14 (f : F) := P.len f = 14 ∧ 4 < P.sideTotal f 6 + P.sideTotal f 8
instance (f : F) : Decidable (P.hard14 f) := by unfold hard14; infer_instance

def rareQ (f : F) :=
  (P.sizeClass 8).filter fun g => P.hard14 f ∧ (P.edges f ∩ P.edges g).card = 4

def rarePairs : Finset (Σ _ : F, F) := P.large.sigma P.rareQ

omit [Fintype V] in
theorem rare_shape (x : ↥P.rarePairs) :
    P.len x.val.1 = 14 ∧ 4 < P.sideTotal x.val.1 6 + P.sideTotal x.val.1 8 ∧
    P.len x.val.2 = 8 ∧ (P.edges x.val.1 ∩ P.edges x.val.2).card = 4 := by
  obtain ⟨_,r⟩ := Finset.mem_sigma.mp x.property
  obtain ⟨g,⟨h,w⟩,n⟩ := mem_filter.mp r
  exact ⟨h,w,(mem_filter.mp g).2,n⟩

omit [Fintype V] in
theorem rare_contact (H : G.Sparse 16) (x : ↥P.rarePairs) :
    G.ContactPair 4 4 10 (P.edges x.val.2) (P.edges x.val.1) := by
  obtain ⟨a,_,b,c⟩ := P.rare_shape x
  have f := P.short_circuit H (f := x.val.1) (by omega)
  have g := P.short_circuit H (f := x.val.2) (by omega)
  have ne : x.val.2 ≠ x.val.1 := by
    intro h
    rw [h] at b
    omega
  have nd := P.distinct H (by omega : P.len x.val.2 ≤ 16) (by omega : P.len x.val.1 ≤ 16) ne
  rw [inter_comm] at c
  have h1 := P.simple_length f
  have h2 := P.simple_length g
  have pa := Graph.overlap_path H g f nd (card_pos.mp (by omega)) (by omega)
  exact ⟨g,f,nd,by omega,by omega,pa,c⟩

omit [Fintype V] in
/-- A four-edge chord of an octagon can be charged at most once
when the complementary ten-edge path sees another small face. -/
theorem rare_unique (x y : ↥P.rarePairs) (H : G.Sparse 16)
    (same : P.edges x.val.2 ∪ P.edges x.val.1 = P.edges y.val.2 ∪ P.edges y.val.1) : x = y := by
  obtain ⟨xf,xwide,xg,xm⟩ := P.rare_shape x
  obtain ⟨yf,_,yg,_⟩ := P.rare_shape y
  have px := P.rare_contact H x
  have py := P.rare_contact H y
  have xsz := P.simple_length px.left
  have xfl := P.simple_length px.right
  have ysz := P.simple_length py.left
  have c := card_union_add_card_inter (P.edges x.val.2) (P.edges x.val.1)
  rw [inter_comm] at xm
  have sub : P.edges y.val.2 ⊆ P.edges x.val.2 ∪ P.edges x.val.1 := by
    rw [same]
    exact subset_union_left
  have sameO : y.val.2 = x.val.2 := by
    rcases Graph.short_unique H px.left px.right py.left (by omega) sub
      (by omega) (by omega) with good|bad
    · exact Classical.byContradiction fun h => P.distinct H (by omega) (by omega) h good
    rw [bad] at ysz
    omega
  by_cases eq : x.val.1 = y.val.1
  · exact Subtype.ext (Sigma.ext eq (heq_of_eq sameO.symm))
  rw [sameO] at same
  have none (d : F) (sz : P.len d ≤ 8) (diff : d ≠ x.val.2) :
      P.edges x.val.1 ∩ P.edges d = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro e m
    obtain ⟨ex,ed⟩ := mem_inter.mp m
    have mem : e ∈ P.edges x.val.2 ∪ P.edges y.val.1 := by
      rw [← same]
      exact mem_union.mpr (Or.inr ex)
    have xd : x.val.1 ≠ d := by intro h; subst d; omega
    rcases mem_union.mp mem with a|a
    · have xne : x.val.1 ≠ x.val.2 := by intro h; rw [h] at xf; omega
      exact P.no_three xd xne diff ex ed a
    have yd : d ≠ y.val.1 := by intro h; subst d; omega
    exact P.no_three xd eq yd ex ed a
  have hex : P.sideTotal x.val.1 6 = 0 := by
    apply sum_eq_zero
    intro d hd
    have six : P.len d = 6 := (mem_filter.mp hd).2
    have ne : d ≠ x.val.2 := by intro h; subst d; omega
    simp [none d (by omega) ne]
  have oct : P.sideTotal x.val.1 8 = 4 := by
    unfold sideTotal
    rw [sum_eq_single_of_mem x.val.2 (show x.val.2 ∈ P.sizeClass 8 from mem_filter.mpr ⟨mem_univ _,xg⟩)]
    · rw [inter_comm]
      exact xm
    intro d hd ne
    have eight : P.len d = 8 := (mem_filter.mp hd).2
    simp [none d eight.le ne]
  omega

omit [Fintype V] in
theorem rare_bound (H : G.Sparse 16) :
    ∑ f ∈ P.large, ((P.rareQ f).card : ℤ) ≤ G.copies 4 4 10 := by
  let phi : ↥P.rarePairs → {s : Finset E // G.HasTheta 4 4 10 s} := fun x =>
    let p := P.rare_contact H x
    ⟨P.edges x.val.2 ∪ P.edges x.val.1,
      theta_of_contact H p.left p.right p.distinct p.common (Finset.Subset.refl _)
        p.overlap p.length1 p.length2 (by decide)⟩
  have inj : Function.Injective phi := by
    intro x y e
    exact P.rare_unique x y H (congrArg Subtype.val e)
  have h := Nat.card_le_card_of_injective phi inj
  rw [Nat.card_eq_fintype_card,Fintype.card_coe,rarePairs,Finset.card_sigma] at h
  unfold Graph.copies
  exact_mod_cast h

omit [Fintype V] in
theorem rare_count (H : G.Sparse 16) {f : F} (hard : P.hard14 f) :
    P.sideTotal f 8 ≤ 3*(P.hits f 8).card+(P.rareQ f).card := by
  have a : (P.hits f 8).card = ∑ g ∈ P.sizeClass 8,
      if (P.edges f ∩ P.edges g).Nonempty then 1 else 0 := by simp [hits]
  have b : (P.rareQ f).card = ∑ g ∈ P.sizeClass 8,
      if (P.edges f ∩ P.edges g).card = 4 then 1 else 0 := by simp [rareQ,hard]
  rw [a,b,mul_sum,← sum_add_distrib]
  apply sum_le_sum
  intro g hg
  have n : P.len g = 8 := (mem_filter.mp hg).2
  have l := hard.1
  have ne : f ≠ g := by intro e; subst g; omega
  by_cases hit : (P.edges f ∩ P.edges g).Nonempty
  · have := P.overlap H (by omega : P.len f ≤ 16) (by omega : P.len g ≤ 16) ne hit
    rw [ite_eq_left hit]
    split <;> omega
  simp [not_nonempty_iff_eq_empty.mp hit]

omit [Fintype V] in
theorem full_count (H : G.Sparse 16) {f : F} (twelve : P.len f = 12) :
    P.sideTotal f 10 ≤ 3*(P.hits f 10).card+(P.full f).card := by
  have a : (P.hits f 10).card = ∑ g ∈ P.sizeClass 10,
      if (P.edges f ∩ P.edges g).Nonempty then 1 else 0 := by simp [hits]
  have b : (P.full f).card = ∑ g ∈ P.sizeClass 10,
      if (P.edges f ∩ P.edges g).card = 4 then 1 else 0 := by simp [full]
  rw [a,b,mul_sum,← sum_add_distrib]
  apply sum_le_sum
  intro g hg
  have n : P.len g = 10 := (mem_filter.mp hg).2
  have ne : f ≠ g := by intro e; subst g; omega
  by_cases hit : (P.edges f ∩ P.edges g).Nonempty
  · have := P.overlap H (by omega : P.len f ≤ 16) (by omega : P.len g ≤ 16) ne hit
    rw [ite_eq_left hit]
    split <;> omega
  simp [not_nonempty_iff_eq_empty.mp hit]

omit [Fintype V] in
theorem bonus_bound (H : G.Sparse 16) :
    ∑ f ∈ P.large, P.bonus f ≤ G.copies 4 6 8 := by
  have e : ∑ f ∈ P.large, P.bonus f = ∑ f ∈ P.sizeClass 12, ((P.full f).card : ℤ) := by
    simp only [sizeClass,large,bonus,sum_filter]
    apply sum_congr rfl
    intro f _
    split_ifs <;> omega
  exact e.le.trans (P.mark_bound H)



end Surface.Graph.Polygonal
end

-- SurfaceArithmetic.lean
section

namespace Surface.Graph.Polygonal
open Finset
set_option maxHeartbeats 1100000
/-- First eliminate the decagon count with the exposed-side inequality.
The remaining two-variable cost permits only two exceptional profiles. -/
theorem tariff14 (h o a b : ℕ) (hh : h ≤ 2*a) (ho : o ≤ 4*b)
    (size : h+o+6*a+2*b ≤ 14) :
    32*h+12*o ≤ 24+54*a+30*b ∨
    (a=1 ∧ h=2 ∧ b=1 ∧ o=4) ∨ (a=0 ∧ h=0 ∧ b=2 ∧ o=8) := by
  by_cases ha : a=0
  · have hz : h=0 := by omega
    by_cases hb : b ≤ 1
    · left; omega
    by_cases hb' : b=2
    · by_cases ho' : o=8
      · exact Or.inr (Or.inr ⟨ha,hz,hb',ho'⟩)
      left; omega
    left; omega
  by_cases ha' : a=1
  · by_cases hb : b=1
    · by_cases ho' : o=4
      · by_cases hh' : h=2
        · exact Or.inr (Or.inl ⟨ha',hh',hb,ho'⟩)
        left; omega
      left; omega
    by_cases hb' : b=0 <;> left <;> omega
  left; omega

theorem tariff16 (h o a b : ℕ) (hh : h ≤ 4*a) (ho : o ≤ 6*b)
    (size : h+o+6*a+2*b ≤ 16) :
    32*h+12*o ≤ 96+54*a+30*b := by
  by_cases ha : a=0
  · by_cases hb : b ≤ 1 <;> omega
  by_cases ha' : a=1
  · by_cases hb : b=0 <;> omega
  omega

theorem tariff18 (h o a b : ℕ) (hh : h ≤ 6*a) (ho : o ≤ 8*b)
    (size : h+o+6*a+2*b ≤ 18) :
    32*h+12*o ≤ 168+54*a+30*b := by
  by_cases ha : a=0
  · by_cases hb : b ≤ 1 <;> omega
  by_cases ha' : a=1
  · by_cases hb : b=0 <;> omega
  omega

theorem tariff_later (d h o a b : ℕ) (hh : h ≤ 6*a) (hd : 20 ≤ d)
    (size : h+o+6*a+2*b ≤ d) :
    480+32*h+12*o ≤ 36*d+54*a+30*b := by
  omega

theorem tariff_reduced (d h o j L a b H O D Z : ℕ)
    (length : d = L+h+o+j)
    (loH : H+a ≤ h) (loO : O+b ≤ o)
    (exp : 2*D+6*a+2*b ≤ 2*j+L)
    (small : 480+32*h+12*o ≤ 36*d+54*a+30*b) :
    3*(2*(L:ℤ)+4*(H+O+D)-(2*a+2*b+Z)) ≤ 4*(12*(d:ℤ)-120-8*h-3*o) := by
  omega

theorem tariff12 (h o j L a b c H O D Z : ℕ) (T R : ℤ)
    (length : 12 = L+h+o+j)
    (hH : H+a ≤ h) (h0 : h+18*a ≤ 18*a)
    (hO : O+b ≤ o) (ho : o+18*b ≤ 20*b)
    (hD : D+c ≤ j)
    (inner : 4*a+2*b ≤ L+Z)
    (db : (o:ℤ) ≤ b+T) (fr : (j:ℤ) ≤ 3*c+R) :
    3*(2*(L:ℤ)+4*(H+O+D)-(2*a+2*b+Z)) ≤
      4*(12*(12:ℤ)-120-8*h-3*o)+10*T+4*R := by
  have hd : 12*(D:ℤ) ≤ 8*j+4*R := by clear * - hD fr; omega
  have hh : H=0 ∧ h=0 ∧ a=0 := by clear * - hH h0; omega
  clear hH h0 hD fr
  omega

theorem tariffA_offset (L j c D Z : ℕ)
    (length : L+j=6) (lo : D+c ≤ j) (hi : j ≤ 10*c)
    (ex : 2*D+4 ≤ 2*j+L) (inside : 4 ≤ L+Z) :
    2*D+6 ≤ 2*j+L+Z ∨ 2*D+5 ≤ 2*j+L := by
  by_cases hj : j=0 <;> omega

theorem alpha4_arithmetic (d h o j L a b c H O D Z : ℕ) (T R Q : ℤ)
    (length : d = L+h+o+j)
    (parity : 2 ∣ d) (long : 12 ≤ d)
    (inner : 4*a+2*b ≤ L+Z)
    (outer : 6*a+2*b ≤ L+j)
    (exposed : 2*D+6*a+2*b ≤ 2*j+L)
    (capH : H+a ≤ h ∧ h ≤ 6*a ∧ (d ≤ 16 → h+18*a ≤ (d+6)*a))
    (capO : O+b ≤ o ∧ o ≤ 8*b ∧ (d ≤ 16 → o+18*b ≤ (d+8)*b))
    (capD : D+c ≤ j ∧ j ≤ 10*c ∧ (d ≤ 16 → j+18*c ≤ (d+10)*c))
    (pos : 0 ≤ T ∧ 0 ≤ R ∧ 0 ≤ Q)
    (doubles : d = 12 → (o:ℤ) ≤ b+T)
    (fours : d = 12 → (j:ℤ) ≤ 3*c+R)
    (marked : d = 14 → 4 < h+o → (o:ℤ) ≤ 3*b+Q) :
    let cost : ℤ := 2*L + 4*(H+O+D) - (2*a+2*b+Z)
    let u : ℤ := 12*d - 120 - 8*h - 3*o
    3*cost ≤ 4*u+10*T+4*R+4*Q := by
  dsimp only
  obtain ⟨ht,hr,hq⟩ := pos
  obtain ⟨ha,hh,hc⟩ := capH
  obtain ⟨hb,ho,oc⟩ := capO
  obtain ⟨hd,hj,_⟩ := capD
  have size : h+o+6*a+2*b ≤ d := by clear * - outer length; omega
  have red (sm : 480+32*h+12*o ≤ 36*d+54*a+30*b) :
      3*(2*(L:ℤ)+4*(H+O+D)-(2*a+2*b+Z)) ≤
        4*(12*(d:ℤ)-120-8*h-3*o)+10*T+4*R+4*Q := by
    have hu := tariff_reduced _ _ _ _ _ _ _ _ _ _ Z length ha hb exposed sm
    clear * - hu ht hr hq
    omega
  have cases' : d = 12 ∨ d = 14 ∨ d = 16 ∨ d = 18 ∨ 20 ≤ d := by
    clear * - parity long
    omega
  rcases cases' with rfl|rfl|rfl|rfl|big
  · have ht12 := tariff12 _ _ _ _ _ _ _ _ _ _ _ _ _ length ha (hc (by decide))
      hb (oc (by decide)) hd inner (doubles rfl) (fours rfl)
    clear * - ht12 hq
    omega
  · have h14 := hc (by decide)
    have o14 := oc (by decide)
    have hs := tariff14 h o a b (by clear * - h14; omega) (by clear * - o14; omega) size
    rcases hs with sm|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩
    · exact red (by clear * - sm; omega)
    · have q14 := marked rfl (by decide)
      clear * - q14 length ha hb exposed ht hr
      omega
    · have q14 := marked rfl (by decide)
      have z14 := tariffA_offset L j c D Z (by clear * - length; omega) hd hj
        (by clear * - exposed; omega) (by clear * - inner; omega)
      clear * - q14 length ha hb ht hr z14 exposed
      omega
  · have h16 := hc (by decide)
    have o16 := oc (by decide)
    have sm := tariff16 h o a b (by clear * - h16; omega) (by clear * - o16; omega) size
    exact red (by clear * - sm; omega)
  · have sm := tariff18 _ _ _ _ hh ho size
    exact red (by clear * - sm; omega)
  · exact red (tariff_later _ _ _ _ _ hh big size)


/-- All quantities at a 14-face are read from the actual edge-side
incidences. The four triples record H, O, D, and the long sides. -/
structure Pattern14 where
  hex : ℕ × ℕ × ℕ
  oct : ℕ × ℕ × ℕ
  dec : ℕ × ℕ × ℕ
  long : ℕ × ℕ × ℕ × ℕ
  deriving DecidableEq

def profileM : Pattern14 := ⟨(1,2,1),(1,4,3),(0,0,0),(8,4,0,0)⟩
def profileA : Pattern14 := ⟨(0,0,0),(2,8,6),(1,4,3),(2,4,2,0)⟩

theorem profile14_arithmetic (h o j L a b c H O D Y Z X : ℕ)
    (length : 14 = L+h+o+j)
    (core : 2*a+2*b ≤ Y)
    (protected_h : 4*a ≤ L)
    (inner : 4*a+2*b ≤ L+Z)
    (outer : 6*a+2*b ≤ L+j)
    (exposed : 2*D+6*a+2*b ≤ 2*j+L)
    (capH : H+a ≤ h ∧ h ≤ 2*a)
    (capO : O+b ≤ o ∧ o ≤ 4*b)
    (capD : D+c ≤ j ∧ j ≤ 6*c)
    (ends : c = 1 → 2 ≤ Z+X)
    (integral : 2 ∣ Y ∧ 2 ∣ (X+Z)) :
    let cost : ℤ := 2*L + 4*(H+O+D) - (Y+Z+X)
    let u : ℤ := 48 - 8*h - 3*o
    let p : Pattern14 := ⟨(a,h,H),(b,o,O),(c,j,D),(L,Y,Z,X)⟩
    3*cost ≤ 4*u ∨ (p = profileM ∧ 3*cost-4*u = 4) ∨
      (p = profileA ∧ 3*cost-4*u = 6) := by
  dsimp only
  obtain ⟨hl,hh⟩ := capH
  obtain ⟨ol,ho⟩ := capO
  obtain ⟨dl,hj⟩ := capD
  have size : h+o+6*a+2*b ≤ 14 := by clear * - outer length; omega
  have hcore : 2*a+2*b ≤ Y+Z+X := by clear * - core; omega
  rcases tariff14 h o a b hh ho size with sm|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩
  · left
    clear * - sm hl ol length exposed hcore
    omega
  · by_cases he : 3*(2*(L:ℤ)+4*(H+O+D)-(Y+Z+X)) ≤ 4*(48-8*(2:ℤ)-3*4)
    · exact Or.inl he
    right; left
    have hcost : Y+Z+X=4 ∧ H=1 ∧ O=3 ∧ 2*D+8=2*j+L := by
      clear * - hl ol length exposed core integral he
      omega
    obtain ⟨hcost,rfl,rfl,ht⟩ := hcost
    have hx : Y=4 ∧ Z=0 ∧ X=0 := by clear * - core hcost;omega
    obtain ⟨rfl,rfl,rfl⟩ := hx
    have hc : c ≠ 1 := by intro h1; have ht' := ends h1; clear * - ht';omega
    have hd : c=0 ∧ j=0 ∧ L=8 ∧ D=0 := by
      clear * - length inner ht hc dl hj;omega
    obtain ⟨rfl,rfl,rfl,rfl⟩ := hd
    exact ⟨rfl,by decide⟩
  · by_cases he : 3*(2*(L:ℤ)+4*(H+O+D)-(Y+Z+X)) ≤ 4*(48-8*(0:ℤ)-3*8)
    · exact Or.inl he
    right; right
    have hcost : H=0 ∧ O=6 ∧ Y+Z+X+2*(L+2*j) ≤ 14+4*D := by
      clear * - hl ol length exposed core integral he
      omega
    obtain ⟨rfl,rfl,hcost⟩ := hcost
    have hc : 1 ≤ c := by clear * - length core hcost dl hj; omega
    have hd : c=1 ∧ j=4 ∧ L=2 ∧ D=3 ∧ Y=4 ∧ Z=2 ∧ X=0 := by
      clear * - length inner exposed core hcost hc dl
      omega
    obtain ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ := hd
    exact ⟨rfl,by decide⟩

end Surface.Graph.Polygonal
end

-- SurfaceEnd.lean
section


namespace Surface.Graph.Polygonal
open Finset
set_option maxHeartbeats 2800000

variable {V E F : Type} [DecidableEq V] [DecidableEq E] [DecidableEq F]
  [Fintype V] [Fintype E] [Fintype F] {G : Graph V E} (P : G.Polygonal F)

theorem face_alpha4 (H : G.Sparse 16) (f : F) (hf : f ∈ P.large) :
    3*P.cost16 f ≤ 4*P.units16 f + 10*P.doubles16 f + 4*P.bonus f + 4*(P.rareQ f).card := by
  have long : 12 ≤ P.len f := (mem_filter.mp hf).2
  have hh := P.short_profile16 H long (by decide : 6 ≤ 10)
  have ho := P.short_profile16 H long (by decide : 8 ≤ 10)
  have hd := P.short_profile16 H long (by decide : 10 ≤ 10)
  obtain ⟨_,inner,outer⟩ := P.three_layers H long
  have bonus : 0 ≤ P.bonus f := by unfold Polygonal.bonus; split <;> omega
  have pos : 0 ≤ P.doubles16 f := by unfold doubles16; split <;> omega
  have dbl : P.len f = 12 → (P.sideTotal f 8 : ℤ) ≤ (P.hits f 8).card + P.doubles16 f := by
    intro h
    unfold doubles16
    rw [ite_eq_left h]
    exact_mod_cast P.double_count H h
  have quad : P.len f = 12 → (P.sideTotal f 10 : ℤ) ≤ 3*(P.hits f 10).card + P.bonus f := by
    intro h
    unfold Polygonal.bonus
    rw [ite_eq_left h]
    exact_mod_cast P.full_count H h
  have rare : P.len f = 14 → 4 < P.sideTotal f 6+P.sideTotal f 8 →
      (P.sideTotal f 8 : ℤ) ≤ 3*(P.hits f 8).card + (P.rareQ f).card := by
    intro h e
    exact_mod_cast P.rare_count H (f := f) ⟨h,e⟩
  have h := alpha4_arithmetic _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (P.length_break long)
    (P.face_size f).2 long inner outer (P.layers_dec H long) hh ho hd
    ⟨pos,bonus,Int.natCast_nonneg _⟩ dbl quad rare
  unfold units16 cost16 bill17
  rw [P.side_eq long _ (by decide),P.side_eq long _ (by decide)]
  dsimp only at h
  omega

include P in
/-- Original inequality including the q/3 term. A q-free application
needs only the absence of the specific q incidences counted by rareQ. -/
theorem original_alpha4 (H : G.Sparse 16) (occupied : G.supp univ = univ) :
    let n : ℤ := Fintype.card V
    let m : ℤ := Fintype.card E
    let χ : ℤ := n-m+Fintype.card F
    180*m+240*χ ≤ 222*n+6*G.copies 2 8 8+5*G.copies 2 6 10+2*G.copies 4 6 8+
      2*G.copies 4 4 10 := by
  have h : ∑ f ∈ P.large, 3*P.cost16 f ≤
      ∑ f ∈ P.large, (4*P.units16 f + 10*P.doubles16 f + 4*P.bonus f + 4*(P.rareQ f).card) :=
    sum_le_sum (P.face_alpha4 H)
  simp only [sum_add_distrib,← mul_sum,P.units_sum H] at h
  have := P.double_bound H
  have := P.bonus_bound H
  have := P.rare_bound H
  have := P.global_budget H occupied
  dsimp only
  omega

theorem no_rare (H : G.Sparse 16) (occupied : G.supp univ = univ)
    (clear : ∀ f ∈ P.large, P.rareQ f = ∅) :
    Surface.Endpoints (Fintype.card V : ℤ) (Fintype.card E : ℤ)
      ((Fintype.card V : ℤ)-Fintype.card E+Fintype.card F)
      (G.copies 2 8 8) (G.copies 2 6 10) (G.copies 4 6 8) := by
  have h : ∑ f ∈ P.large, 3*P.cost16 f ≤
      ∑ f ∈ P.large, (4*P.units16 f + 10*P.doubles16 f + 4*P.bonus f) := by
    apply sum_le_sum
    intro f hf
    simpa [clear f hf] using P.face_alpha4 H f hf
  simp only [sum_add_distrib,← mul_sum,P.units_sum H] at h
  have := P.double_bound H
  have := P.bonus_bound H
  have := P.global_budget H occupied
  have e := P.endpoints16 H occupied
  dsimp only at e
  unfold Surface.Endpoints
  omega

include P in
theorem without_theta4410 (H : G.Sparse 16) (occupied : G.supp univ = univ)
    (clear : G.copies 4 4 10 = 0) :
    Surface.Endpoints (Fintype.card V : ℤ) (Fintype.card E : ℤ)
      ((Fintype.card V : ℤ)-Fintype.card E+Fintype.card F)
      (G.copies 2 8 8) (G.copies 2 6 10) (G.copies 4 6 8) := by
  have q := P.original_alpha4 H occupied
  have e := P.endpoints16 H occupied
  dsimp only at q e
  unfold Surface.Endpoints
  omega




end Surface.Graph.Polygonal
end

-- SurfaceReserve.lean
section

namespace Surface.Graph.Polygonal
open Finset
set_option maxHeartbeats 2400000

variable {V E F : Type} [DecidableEq V] [DecidableEq E] [DecidableEq F]
  [Fintype V] [Fintype E] [Fintype F] {G : Graph V E} (P : G.Polygonal F)

/-- The spare endpoints of free edges outside the short core. -/
def spareVertices := univ.filter fun v => v ∉ P.core ∧ 3 ≤ G.deg univ v

def extra (f : F) :=
  ∑ e ∈ P.freeEdges, P.uses f e * (G.ends e ∩ P.spareVertices).card

def refined (f : F) : ℤ := 2*P.bill17 f -
  ((P.fringe f : ℤ)+P.dCost f+P.extra f)

omit [DecidableEq E] [Fintype V] [Fintype E] in
theorem endpoint_sum (s : Finset E) (A : Finset V) :
    ∑ v ∈ A, G.deg s v = ∑ e ∈ s, (G.ends e ∩ A).card := by
  calc
    _ = ∑ v ∈ A, ∑ e ∈ s, if v ∈ G.ends e then 1 else 0 := by
      simp [Graph.deg,Graph.edgeStar]
    _ = ∑ e ∈ s, ∑ v ∈ A, if v ∈ G.ends e then 1 else 0 := sum_comm
    _ = _ := by
      apply sum_congr rfl
      intro e _
      have eq : A.filter (fun v => v ∈ G.ends e) = G.ends e ∩ A := by
        ext
        simp [and_comm]
      rw [← sum_filter,eq,sum_const,nsmul_eq_mul,Nat.cast_id,mul_one]

theorem extra_total :
    ∑ f ∈ P.large, P.extra f ≤ 2*∑ v ∈ P.spareVertices, G.deg P.freeEdges v := by
  unfold extra
  rw [sum_comm,endpoint_sum,mul_sum]
  apply sum_le_sum
  intro e _
  rw [← sum_mul]
  apply Nat.mul_le_mul_right
  rw [← P.twice e]
  exact sum_le_sum_of_subset (subset_univ _)

theorem extra_credit (H : G.Sparse 16) {v : V} (occupied : v ∈ G.supp univ) :
    6+P.atBorder v+(if v ∈ P.spareVertices then G.deg P.freeEdges v else 0)
      ≤ 2*G.deg univ v + G.deg P.freeEdges v + (if v ∈ P.shortLow then 2 else 0) := by
  by_cases spare : v ∈ P.spareVertices
  · obtain ⟨no,high⟩ := (mem_filter.mp spare).2
    rw [show P.atBorder v = 0 by simp [atBorder,no], ite_eq_left spare]
    omega
  rw [ite_eq_right spare,add_zero]
  exact P.local_credit H occupied

theorem reserve_total (H : G.Sparse 16) (occupied : G.supp univ = univ) :
    6*Fintype.card V + P.border.card + (∑ v ∈ P.spareVertices, G.deg P.freeEdges v)
      ≤ 4*Fintype.card E + 2*P.freeEdges.card+2*P.shortLow.card := by
  have h : ∑ v, (6+P.atBorder v+(if v ∈ P.spareVertices then G.deg P.freeEdges v else 0)) ≤
      ∑ v, (2*G.deg univ v + G.deg P.freeEdges v + (if v ∈ P.shortLow then 2 else 0)) :=
    sum_le_sum (fun v _ => P.extra_credit H (by rw [occupied]; exact mem_univ _))
  have st := G.handshake univ
  rw [occupied,card_univ] at st
  simp only [sum_add_distrib,← mul_sum,P.free_stars,P.border_stars,st,
    ← sum_filter,sum_const,smul_eq_mul,card_univ] at h
  have eq : univ.filter (fun v => v ∈ P.shortLow) = P.shortLow := by ext; simp
  have eq' : univ.filter (fun v => v ∈ P.spareVertices) = P.spareVertices := by ext; simp
  rw [eq,eq'] at h
  omega

theorem refined_budget (H : G.Sparse 16) (occupied : G.supp univ = univ) :
    12*(Fintype.card V : ℤ)-8*Fintype.card E ≤ 4*G.copies 2 8 8 + ∑ f ∈ P.large, P.refined f := by
  have w := P.reserve_total H occupied
  have l := P.short_low_le H
  have t := P.free_total
  have c : ∑ f ∈ P.large, ((P.fringe f : ℤ)+P.dCost f) ≤ 2*(P.border.card : ℤ) := by
    exact_mod_cast P.border_cost H
  have e : ∑ f ∈ P.large, (P.extra f : ℤ) ≤
      2*((∑ v ∈ P.spareVertices, G.deg P.freeEdges v : ℕ) : ℤ) := by exact_mod_cast P.extra_total
  simp only [refined,bill17,sum_sub_distrib,sum_add_distrib,← mul_sum] at c l ⊢
  omega

theorem extra_lower (f : F) (W : Finset V) (sub : W ⊆ P.spareVertices) :
    ∑ v ∈ W, G.deg (P.freeEdges ∩ P.edges f) v ≤ P.extra f := by
  rw [endpoint_sum]
  calc
    _ ≤ ∑ e ∈ P.freeEdges ∩ P.edges f, P.uses f e * (G.ends e ∩ P.spareVertices).card := by
      apply sum_le_sum
      intro e he
      have m := P.mem_edges.mp (mem_inter.mp he).2
      have le := card_le_card (show G.ends e ∩ W ⊆ G.ends e ∩ P.spareVertices from
        fun _ h => mem_inter.mpr ⟨(mem_inter.mp h).1,sub (mem_inter.mp h).2⟩)
      exact le.trans (Nat.le_mul_of_pos_left _ m)
    _ ≤ _ := sum_le_sum_of_subset inter_subset_left

theorem no_small_across (H : G.Sparse 16) {e : E} {d : F}
    (sd : P.len d = 10) (ed : e ∈ P.edges d)
    {x : V} (ex : x ∈ G.ends e) (ix : x ∈ P.core) : e ∈ P.borderD := by
  obtain ⟨g,hg,vx⟩ := mem_biUnion.mp ix
  have sg : P.len g ≤ 8 := (mem_filter.mp hg).2
  have ne : g ≠ d := by intro h; subst d; omega
  have cg := P.short_circuit H (f := g) (by omega)
  have n : e ∉ P.edges g := by
    intro m
    have := P.short_neighbors H sg ne ⟨e,mem_inter.mpr ⟨m,ed⟩⟩
    omega
  obtain ⟨y,ey,ny⟩ := G.other_end ex
  have oy : y ∉ G.supp (P.edges g) := by
    intro h
    have size := P.simple_length cg
    have sub : G.ends e ⊆ G.supp (P.edges g) := by
      rw [G.ends_pair ey ex ny]
      intro v m
      simp at m
      rcases m with rfl|rfl <;> assumption
    exact n (G.no_extra H cg.card.le (by rw [cg.card]; omega) sub)
  have cut : e ∈ G.crossing (G.ball (P.edges g) 0) :=
    G.crosses ex ey ((G.mem_ball _ _ _).mpr vx) (fun h => oy ((G.mem_ball _ _ _).mp h))
  exact mem_sdiff.mpr ⟨P.at_zero H sg cut,fun h => (mem_filter.mp h).2 d sd.le ed⟩

theorem on_border_limit (H : G.Sparse 16) {f g : F} (sg : P.len g = 10) :
    (∑ v ∈ P.core, G.deg (P.edges f ∩ P.edges g) v) ≤ P.dCost f := by
  rw [endpoint_sum]
  have eq : ∑ e ∈ P.edges f ∩ P.edges g, (G.ends e ∩ P.core).card =
      ∑ e ∈ (P.edges f ∩ P.edges g).filter (fun e => e ∈ P.borderD), 1 := by
    rw [sum_filter]
    apply sum_congr rfl
    intro e he
    split
    · rename_i hem
      exact (mem_filter.mp (mem_sdiff.mp hem).1).2
    · rename_i hem
      by_contra bad
      obtain ⟨x,hx⟩ := card_pos.mp (show 0 < (G.ends e ∩ P.core).card by omega)
      exact hem (P.no_small_across H sg (mem_inter.mp he).2 (mem_inter.mp hx).1 (mem_inter.mp hx).2)
  rw [eq]
  calc
    _ ≤ ∑ e ∈ (P.edges f ∩ P.edges g).filter (fun e => e ∈ P.borderD), P.uses f e := by
      apply sum_le_sum
      intro e h
      exact P.mem_edges.mp (mem_inter.mp (mem_filter.mp h).1).1
    _ ≤ _ := sum_le_sum_of_subset (fun _ h => (mem_filter.mp h).2)

omit [Fintype V] in
theorem front_many {f : F} (cf : G.Circuit (P.edges f)) {u : Finset E}
    (sub : u ⊂ P.edges f) (nz : u.Nonempty) :
    2 ≤ ((G.supp u).filter fun v => G.deg u v = 1).card := by
  have le (v) (hv : v ∈ G.supp u) : 2 ≤ G.deg u v + if G.deg u v = 1 then 1 else 0 := by
    have := (G.positive_iff u v).mpr hv
    split <;> omega
  have h : ∑ _v ∈ G.supp u, 2 ≤ ∑ v ∈ G.supp u, (G.deg u v + if G.deg u v = 1 then 1 else 0) :=
    sum_le_sum le
  rw [sum_add_distrib,G.handshake] at h
  simp at h
  have := cf.forest sub nz
  omega

omit [Fintype V] in
theorem unique_decagon {f g : F} (one : P.hits f 10 = {g}) {v : V} (out : v ∉ P.core)
    {e : E} (ve : v ∈ G.ends e) (ef : e ∈ P.edges f) (ne : e ∉ P.edges g) :
    e ∈ P.freeEdges := by
  refine mem_filter.mpr ⟨mem_univ _,?_⟩
  intro d small ed
  by_cases sd : P.len d = 10
  · have m : d ∈ P.hits f 10 := mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,sd⟩,
      ⟨e,mem_inter.mpr ⟨ef,ed⟩⟩⟩
    rw [one,mem_singleton] at m
    subst d
    contradiction
  have := P.size_cases d
  exact out (mem_biUnion.mpr ⟨d,mem_filter.mpr ⟨mem_univ _,by omega⟩,
    (G.mem_supp _ _).mpr ⟨e,ed,ve⟩⟩)

theorem crossing_ends16 (H : G.Sparse 16) {f : F} (lf : P.len f = 14)
    (one : (P.hits f 10).card = 1) : 2 ≤ P.dCost f + P.extra f := by
  obtain ⟨g,hg⟩ := card_eq_one.mp one
  have m : g ∈ P.hits f 10 := by simp [hg]
  obtain ⟨d,nz⟩ := mem_filter.mp m
  have sg : P.len g = 10 := (mem_filter.mp d).2
  have cf := P.short_circuit H (f := f) (by omega)
  have cg := P.short_circuit H (f := g) (by omega)
  let u := P.edges f ∩ P.edges g
  have sub : u ⊂ P.edges f := by
    refine ⟨inter_subset_left,?_⟩
    intro h
    have le := card_le_card (show P.edges f ⊆ P.edges g from h.trans inter_subset_right)
    have := P.simple_length cf
    have := P.simple_length cg
    omega
  let front := (G.supp u).filter fun v => G.deg u v = 1
  have two : 2 ≤ front.card := P.front_many cf sub nz
  have inside : (front ∩ P.core).card ≤ P.dCost f := by
    have eq : (front ∩ P.core).card = ∑ v ∈ front ∩ P.core, G.deg u v := by
      have z : ∑ v ∈ front ∩ P.core, G.deg u v = ∑ _v ∈ front ∩ P.core, 1 :=
        sum_congr rfl (fun _ h => (mem_filter.mp (mem_inter.mp h).1).2)
      rw [z]
      simp
    rw [eq]
    exact le_trans (Finset.sum_le_sum_of_subset inter_subset_right) (P.on_border_limit H sg)
  have endpoints (v : V) (h : v ∈ front \ P.core) :
      v ∈ P.spareVertices ∧ 1 ≤ G.deg (P.freeEdges ∩ P.edges f) v := by
    obtain ⟨front',out⟩ := mem_sdiff.mp h
    obtain ⟨hv,deg⟩ := mem_filter.mp front'
    have vf : v ∈ G.supp (P.edges f) := G.supp_mono inter_subset_left hv
    have vg : v ∈ G.supp (P.edges g) := G.supp_mono inter_subset_right hv
    have low := P.lower f v vf
    have big := low.trans (G.deg_mono (subset_univ _) v)
    have high : 3 ≤ G.deg univ v := by
      by_contra no
      have cm : v ∈ P.commonLow f g := mem_filter.mpr ⟨mem_inter.mpr ⟨vf,vg⟩,by omega⟩
      exact (Nat.not_le.mpr (show G.deg u v < 2 by omega)) (P.commonLow_deg v cm)
    have old : ¬ G.edgeStar (P.edges f) v ⊆ G.edgeStar u v := by
      intro z
      have size : G.deg (P.edges f) v ≤ G.deg u v := card_le_card z
      omega
    obtain ⟨e,he⟩ := sdiff_nonempty.mpr old
    obtain ⟨m,n⟩ := mem_sdiff.mp he
    obtain ⟨ef,ve⟩ := mem_filter.mp m
    have ne : e ∉ P.edges g := fun eg => n (mem_filter.mpr ⟨mem_inter.mpr ⟨ef,eg⟩,ve⟩)
    have free := P.unique_decagon hg out ve ef ne
    exact ⟨mem_filter.mpr ⟨mem_univ _,out,high⟩,
      (G.positive_iff _ _).mpr ((G.mem_supp _ _).mpr ⟨e,mem_inter.mpr ⟨free,ef⟩,ve⟩)⟩
  have outside : (front \ P.core).card ≤ P.extra f := by
    have le : ∑ _v ∈ front \ P.core, 1 ≤ ∑ v ∈ front \ P.core, G.deg (P.freeEdges ∩ P.edges f) v :=
      sum_le_sum (fun v h => (endpoints v h).2)
    have b := P.extra_lower f (front \ P.core) (fun v h => (endpoints v h).1)
    simpa using le.trans b
  have cnt : (front \ P.core).card + (front ∩ P.core).card = front.card := by
    have eq : front \ (front ∩ P.core) = front \ P.core := by ext; simp
    rw [← eq]
    exact card_sdiff_add_card_eq_card inter_subset_left
  omega



end Surface.Graph.Polygonal
end

-- SurfaceSmooth.lean
section

namespace Surface.Graph.Polygonal
open Finset
set_option maxHeartbeats 1800000

variable {V E F : Type} [DecidableEq V] [DecidableEq E] [DecidableEq F]
  [Fintype V] [Fintype E] [Fintype F] {G : Graph V E} (P : G.Polygonal F)

def smooth := univ.filter fun v => v ∉ P.core ∧ G.deg univ v ≤ 2

theorem free_crossing (H : G.Sparse 16) {e : E} (he : e ∈ P.freeEdges)
    {v : V} (ev : v ∈ G.ends e) (vc : v ∈ P.core) : e ∈ P.border := by
  obtain ⟨g,hg,vg⟩ := mem_biUnion.mp vc
  have sg : P.len g ≤ 8 := (mem_filter.mp hg).2
  have cg := P.short_circuit H (f := g) (by omega)
  obtain ⟨y,ey,ny⟩ := G.other_end ev
  have oy : y ∉ G.supp (P.edges g) := by
    intro h
    have size := P.simple_length cg
    have sub : G.ends e ⊆ G.supp (P.edges g) := by
      rw [G.ends_pair ey ev ny]
      intro x m
      simp at m
      rcases m with rfl|rfl <;> assumption
    have eg := G.no_extra H cg.card.le (by rw [cg.card]; omega) sub
    exact (mem_filter.mp he).2 g (by omega) eg
  have cut : e ∈ G.crossing (G.ball (P.edges g) 0) :=
    G.crosses ev ey ((G.mem_ball _ _ _).mpr vg) (fun h => oy ((G.mem_ball _ _ _).mp h))
  exact P.at_zero H sg cut

theorem smooth_even (f : F) :
    2 ∣ ∑ e ∈ P.freeEdges, P.uses f e * (G.ends e ∩ P.smooth).card := by
  have rewrite : ∑ e ∈ P.freeEdges, P.uses f e * (G.ends e ∩ P.smooth).card =
      ∑ v ∈ P.smooth, ∑ e ∈ P.freeEdges, if v ∈ G.ends e then P.uses f e else 0 := by
    symm
    rw [sum_comm]
    apply sum_congr rfl
    intro e _
    have eq : P.smooth.filter (fun v => v ∈ G.ends e) = G.ends e ∩ P.smooth := by
      ext
      simp [and_comm]
    rw [← sum_filter,eq,sum_const,nsmul_eq_mul,Nat.cast_id,Nat.mul_comm]
  rw [rewrite]
  apply Finset.dvd_sum
  intro v hv
  have low := (mem_filter.mp hv).2.2
  by_cases existsFree : ∃ e ∈ P.freeEdges, v ∈ G.ends e
  · obtain ⟨e,he,ve⟩ := existsFree
    have all (t : E) (vt : v ∈ G.ends t) : t ∈ P.freeEdges := by
      refine mem_filter.mpr ⟨mem_univ _,?_⟩
      intro g sg tg
      have vg := (G.mem_supp _ _).mpr ⟨t,tg,vt⟩
      have bound := (P.lower g v vg).trans (G.deg_mono (subset_univ _) v)
      have eg := P.low_star (le_antisymm low bound) vg (mem_filter.mpr ⟨mem_univ e,ve⟩)
      exact (mem_filter.mp he).2 g sg eg
    have eq : (∑ t ∈ P.freeEdges, if v ∈ G.ends t then P.uses f t else 0) = P.atVertex f v := by
      apply sum_subset (subset_univ _)
      intro t _ nt
      exact ite_eq_right (fun h => nt (all t h))
    rw [eq]
    exact P.even_vertex f v
  have zero : (∑ t ∈ P.freeEdges, if v ∈ G.ends t then P.uses f t else 0) = 0 :=
    sum_eq_zero fun t ht => ite_eq_right (fun h => existsFree ⟨t,ht,h⟩)
  rw [zero]
  exact dvd_zero _

theorem border_endpoints (H : G.Sparse 16) (f : F) :
    P.fringe f = P.dCost f + (∑ e ∈ P.freeEdges, P.uses f e * (G.ends e ∩ P.core).card) := by
  have part : P.border = P.borderD ∪ (P.border ∩ P.freeEdges) := by
    ext e
    simp only [borderD,mem_union,mem_sdiff,mem_inter]
    tauto
  have dis : Disjoint P.borderD (P.border ∩ P.freeEdges) :=
    disjoint_left.mpr fun _ h h' => (mem_sdiff.mp h).2 (mem_inter.mp h').2
  have eq : (∑ e ∈ P.border ∩ P.freeEdges, P.uses f e) =
      ∑ e ∈ P.freeEdges, P.uses f e * (G.ends e ∩ P.core).card := by
    have inter : P.border ∩ P.freeEdges = P.freeEdges.filter (fun e => e ∈ P.border) := by
      ext
      simp [and_comm]
    rw [inter,sum_filter]
    apply sum_congr rfl
    intro e he
    by_cases cut : e ∈ P.border
    · have z : (G.ends e ∩ P.core).card = 1 := (mem_filter.mp cut).2
      simp [cut,z]
    have z : (G.ends e ∩ P.core).card = 0 := by
      by_contra bad
      obtain ⟨v,m⟩ := card_pos.mp (show 0 < (G.ends e ∩ P.core).card by omega)
      exact cut (P.free_crossing H he (mem_inter.mp m).1 (mem_inter.mp m).2)
    simp [cut,z]
  unfold fringe
  rw [part,sum_union dis,eq]
  rfl

theorem parity_extra (H : G.Sparse 16) (f : F) :
    2 ∣ P.fringe f ∧ 2 ∣ (P.extra f + P.dCost f) := by
  have even : 2 ∣ P.fringe f := P.even_cut f P.core
  have x : 2*P.freeLength f =
      P.extra f + (∑ e ∈ P.freeEdges, P.uses f e * (G.ends e ∩ P.core).card) +
        (∑ e ∈ P.freeEdges, P.uses f e * (G.ends e ∩ P.smooth).card) := by
    unfold extra freeLength
    rw [mul_sum,← sum_add_distrib,← sum_add_distrib]
    apply sum_congr rfl
    intro e _
    have z : (G.ends e ∩ P.spareVertices).card + (G.ends e ∩ P.core).card +
          (G.ends e ∩ P.smooth).card = 2 := by
      have d1 : Disjoint (G.ends e ∩ P.spareVertices) (G.ends e ∩ P.core) := by
        apply disjoint_left.mpr
        intro v a b
        exact (mem_filter.mp (mem_inter.mp a).2).2.1 (mem_inter.mp b).2
      have d2 : Disjoint ((G.ends e ∩ P.spareVertices) ∪ (G.ends e ∩ P.core))
          (G.ends e ∩ P.smooth) := by
        apply disjoint_left.mpr
        intro v a b
        obtain ⟨out,low⟩ := (mem_filter.mp (mem_inter.mp b).2).2
        rcases mem_union.mp a with m|m
        · have := (mem_filter.mp (mem_inter.mp m).2).2.2
          omega
        exact out (mem_inter.mp m).2
      have full : ((G.ends e ∩ P.spareVertices) ∪ (G.ends e ∩ P.core)) ∪
          (G.ends e ∩ P.smooth) = G.ends e := by
        ext v
        simp only [spareVertices,smooth,mem_union,mem_inter,mem_filter,mem_univ,true_and]
        by_cases m : v ∈ P.core <;> by_cases n : v ∈ G.ends e <;> simp [m,n]
        omega
      rw [← card_union_eq_card_add_card.mpr d1,← card_union_eq_card_add_card.mpr d2,full,G.two]
    rw [← Nat.mul_add,← Nat.mul_add,z,Nat.mul_comm]
  have := P.smooth_even f
  have := P.border_endpoints H f
  omega


end Surface.Graph.Polygonal
end

-- SurfaceDeficit.lean
section


namespace Surface.Graph.Polygonal
open Finset
set_option maxHeartbeats 2700000

variable {V E F : Type} [DecidableEq V] [DecidableEq E] [DecidableEq F]
  [Fintype V] [Fintype E] [Fintype F] {G : Graph V E} (P : G.Polygonal F)

def pattern (f : F) : Pattern14 :=
  ⟨((P.hits f 6).card,P.sideTotal f 6,P.lowTotal f 6),
   ((P.hits f 8).card,P.sideTotal f 8,P.lowTotal f 8),
   ((P.hits f 10).card,P.sideTotal f 10,P.lowTotal f 10),
   (P.freeLength f,P.fringe f,P.dCost f,P.extra f)⟩

def deficit (f : F) : ℤ := 3*P.refined f - (4*P.units16 f+10*P.doubles16 f+4*P.bonus f)

theorem only_two (H : G.Sparse 16) (f : F) (hf : f ∈ P.large) :
    P.deficit f ≤ 0 ∨ (P.len f = 14 ∧
      ((P.pattern f = profileM ∧ P.deficit f = 4) ∨
       (P.pattern f = profileA ∧ P.deficit f = 6))) := by
  have long : 12 ≤ P.len f := (mem_filter.mp hf).2
  obtain ⟨core,inner,outer⟩ := P.three_layers H long
  by_cases fld : P.len f = 14
  · have hh := P.short_profile16 H long (by decide : 6 ≤ 10)
    have ho := P.short_profile16 H long (by decide : 8 ≤ 10)
    have hd := P.short_profile16 H long (by decide : 10 ≤ 10)
    have len := P.length_break long
    rw [fld] at len
    dsimp only at hh ho hd
    rw [fld] at hh ho hd
    norm_num at hh ho hd
    have e := profile14_arithmetic _ _ _ _ _ _ _ _ _ _ _ _ _ len core (P.protected_hex H long)
      inner outer (P.layers_dec H long) ⟨hh.1,by omega⟩ ⟨ho.1,by omega⟩ ⟨hd.1,by omega⟩
      (P.crossing_ends16 H fld) (P.parity_extra H f)
    have val : P.deficit f =
        3*(2*(P.freeLength f : ℤ)+4*(P.lowTotal f 6+P.lowTotal f 8+P.lowTotal f 10)-
          (P.fringe f+P.dCost f+P.extra f)) -
        4*(48-8*(P.sideTotal f 6 : ℤ)-3*P.sideTotal f 8) := by
      unfold deficit refined units16 bill17
      rw [P.side_eq long _ (by decide),P.side_eq long _ (by decide)]
      norm_num [doubles16,bonus,fld]
      ring
    rw [val]
    dsimp only at e
    rcases e with le|yes
    · left
      omega
    exact Or.inr ⟨fld,yes⟩
  · left
    have eq : P.rareQ f = ∅ := by simp [rareQ,hard14,fld]
    have le := P.face_alpha4 H f hf
    rw [eq,card_empty] at le
    unfold deficit refined cost16 at *
    omega

/-- A transfer certificate need now address only the two exceptional
profiles. The excess terms and all vertex and face counts have already
been derived from the actual map. -/
theorem if_covered (H : G.Sparse 16) (occupied : G.supp univ = univ)
    (cover : ∑ f ∈ P.large, P.deficit f ≤ 0) :
    Surface.Endpoints (Fintype.card V : ℤ) (Fintype.card E : ℤ)
      ((Fintype.card V : ℤ)-Fintype.card E+Fintype.card F)
      (G.copies 2 8 8) (G.copies 2 6 10) (G.copies 4 6 8) := by
  simp only [deficit,sum_sub_distrib,sum_add_distrib,← mul_sum,P.units_sum H] at cover
  have := P.double_bound H
  have := P.bonus_bound H
  have := P.refined_budget H occupied
  have e := P.endpoints16 H occupied
  dsimp only at e
  unfold Surface.Endpoints
  omega

theorem no_deficit (H : G.Sparse 16) (occupied : G.supp univ = univ)
    (clear : ∀ f, P.len f = 14 → P.pattern f ≠ profileM ∧ P.pattern f ≠ profileA) :
    Surface.Endpoints (Fintype.card V : ℤ) (Fintype.card E : ℤ)
      ((Fintype.card V : ℤ)-Fintype.card E+Fintype.card F)
      (G.copies 2 8 8) (G.copies 2 6 10) (G.copies 4 6 8) := by
  apply P.if_covered H occupied
  apply sum_nonpos
  intro f hf
  rcases P.only_two H f hf with ok|⟨len,⟨m,_⟩|⟨a,_⟩⟩
  · exact ok
  · exact False.elim ((clear f len).1 m)
  · exact False.elim ((clear f len).2 a)



end Surface.Graph.Polygonal
end

-- SurfaceVertex.lean
section

namespace Surface.Graph.Polygonal
open Finset

set_option maxHeartbeats 2400000

variable {V E F : Type} [DecidableEq V] [DecidableEq E] [DecidableEq F]
  [Fintype V] [Fintype E] [Fintype F] {G : Graph V E} (P : G.Polygonal F)

def asking (v : V) (f : F) := ∑ e ∈ G.edgeStar P.borderD v, P.uses f e

def contacts (v : V) := ∑ f ∈ P.large, P.asking v f

def burden (v : V) :=
  if v ∈ P.core then G.deg P.freeEdges v + P.contacts v
  else if v ∈ P.spareVertices then G.deg P.freeEdges v else 0

def reserve (v : V) : ℤ :=
  2*(G.deg univ v : ℤ)+G.deg P.freeEdges v +
  (if v ∈ P.shortLow then 2 else 0) - 6 - P.burden v

omit [Fintype V] in
theorem contact_cap (H : G.Sparse 16) (v : V) : P.contacts v ≤ G.deg P.borderD v := by
  unfold contacts asking
  rw [sum_comm]
  calc
    _ ≤ ∑ _e ∈ G.edgeStar P.borderD v, 1 :=
      sum_le_sum (fun _ h => P.side_cap H (mem_filter.mp h).1)
    _ = _ := by simp [Graph.deg]

theorem ask_even (H : G.Sparse 16) {v : V} (hv : v ∈ P.core)
    {f : F} (hf : f ∉ P.large) : 2 ∣ P.asking v f := by
  by_cases d : P.len f = 10
  · have eq : P.asking v f = P.atVertex f v := by
      unfold asking atVertex
      rw [← sum_filter]
      apply sum_subset
      · intro e h
        exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp h).2⟩
      intro e he no
      have ve := (mem_filter.mp he).2
      by_contra bad
      have em := P.mem_edges.mpr (show 0 < P.uses f e by omega)
      exact no (mem_filter.mpr ⟨P.no_small_across H d em ve hv,ve⟩)
    rw [eq]
    exact P.even_vertex f v
  have sz : P.len f ≤ 8 := by
    have := P.size_cases f
    have n : ¬ 12 ≤ P.len f := fun h => hf (mem_filter.mpr ⟨mem_univ _,h⟩)
    omega
  have eq : P.asking v f = 0 := by
    apply sum_eq_zero
    intro e he
    by_contra bad
    have em := P.mem_edges.mpr (show 0 < P.uses f e by omega)
    obtain ⟨_,_,w,ew,_,no⟩ := G.cross_ends (mem_sdiff.mp (mem_filter.mp he).1).1
    exact no (mem_biUnion.mpr ⟨f,mem_filter.mpr ⟨mem_univ _,sz⟩,(G.mem_supp _ _).mpr ⟨e,em,ew⟩⟩)
  rw [eq]
  exact dvd_zero _

theorem contacts_even (H : G.Sparse 16) {v : V} (hv : v ∈ P.core) : 2 ∣ P.contacts v := by
  have eq : ∑ f, P.asking v f = 2*G.deg P.borderD v := by
    unfold asking
    rw [sum_comm]
    simp [P.twice,Graph.deg,Nat.mul_comm]
  have rem : 2 ∣ ∑ f ∈ univ \ P.large, P.asking v f :=
    Finset.dvd_sum fun _ hf => P.ask_even H hv (mem_sdiff.mp hf).2
  have join := Finset.sum_sdiff (f := P.asking v) (subset_univ P.large)
  rw [eq] at join
  unfold contacts
  omega

theorem contact_bound (H : G.Sparse 16) {v : V} (hv : v ∈ P.core) :
    P.contacts v + G.deg P.freeEdges v + 2 ≤ G.deg univ v := by
  have sub : G.edgeStar P.borderD v ∪ G.edgeStar P.freeEdges v ⊆ G.edgeStar P.border v := by
    intro e m
    rcases mem_union.mp m with h|h
    · exact mem_filter.mpr ⟨(mem_sdiff.mp (mem_filter.mp h).1).1,(mem_filter.mp h).2⟩
    obtain ⟨he,ve⟩ := mem_filter.mp h
    exact mem_filter.mpr ⟨P.free_crossing H he ve hv,ve⟩
  have dis : Disjoint (G.edgeStar P.borderD v) (G.edgeStar P.freeEdges v) :=
    disjoint_left.mpr fun _ a b => (mem_sdiff.mp (mem_filter.mp a).1).2 (mem_filter.mp b).1
  have c := card_le_card sub
  rw [card_union_eq_card_add_card.mpr dis] at c
  have b := P.border_degree hv
  rw [atBorder,ite_eq_left hv] at b
  have := P.contact_cap H v
  unfold Graph.deg at *
  omega

theorem reserve_nonneg (H : G.Sparse 16) {v : V} (occupied : v ∈ G.supp univ) :
    0 ≤ P.reserve v := by
  have h := P.extra_credit H occupied
  unfold reserve burden
  by_cases c : v ∈ P.core
  · have cap : P.contacts v + G.deg P.freeEdges v ≤ P.atBorder v := by
      have sub : G.edgeStar P.borderD v ∪ G.edgeStar P.freeEdges v ⊆ G.edgeStar P.border v := by
        intro e m
        rcases mem_union.mp m with a|a
        · exact mem_filter.mpr ⟨(mem_sdiff.mp (mem_filter.mp a).1).1,(mem_filter.mp a).2⟩
        obtain ⟨he,ve⟩ := mem_filter.mp a
        exact mem_filter.mpr ⟨P.free_crossing H he ve c,ve⟩
      have dis : Disjoint (G.edgeStar P.borderD v) (G.edgeStar P.freeEdges v) :=
        disjoint_left.mpr fun _ a b => (mem_sdiff.mp (mem_filter.mp a).1).2 (mem_filter.mp b).1
      have k := card_le_card sub
      rw [card_union_eq_card_add_card.mpr dis] at k
      rw [atBorder,ite_eq_left c]
      exact (Nat.add_le_add_right (P.contact_cap H v) _).trans k
    rw [ite_eq_left c]
    split_ifs at h ⊢ <;> omega
  rw [ite_eq_right c]
  split_ifs at h ⊢ <;> omega

/-- One reserve unit is six twelfths. Every high endpoint of the
long-facing side of A or M can cover two direct claims. The same
holds at an O–D endpoint of degree at least five. -/
theorem direct_reserve (H : G.Sparse 16) {v : V} (hv : v ∈ P.core)
    (high : 5 ≤ G.deg univ v ∨ (4 ≤ G.deg univ v ∧ 0 < G.deg P.freeEdges v)) :
    2 ≤ P.reserve v := by
  have := P.contact_bound H hv
  have := P.contacts_even H hv
  unfold reserve burden
  rw [ite_eq_left hv]
  split <;> omega

theorem outside_reserve {v : V} (hv : v ∉ P.core) (_high : 4 ≤ G.deg univ v) :
    2*((G.deg univ v : ℤ)-3) ≤ P.reserve v := by
  unfold reserve burden
  rw [ite_eq_right hv]
  split_ifs <;> omega

omit [Fintype V] in
theorem contacts_face (f : F) : ∑ v ∈ P.core, P.asking v f = P.dCost f := by
  unfold asking Graph.edgeStar dCost
  simp only [sum_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro e h
  have one : (G.ends e ∩ P.core).card = 1 := (mem_filter.mp (mem_sdiff.mp h).1).2
  have eq : P.core.filter (fun v => v ∈ G.ends e) = G.ends e ∩ P.core := by
    ext
    simp [and_comm]
  rw [← sum_filter,eq,sum_const,one,one_smul]

theorem burden_bound (H : G.Sparse 16) :
    ∑ f ∈ P.large, (P.fringe f + P.dCost f + P.extra f) ≤ 2*(∑ v, P.burden v) := by
  have burden_eq : ∑ v, P.burden v =
      (∑ v ∈ P.core, G.deg P.freeEdges v) + (∑ v ∈ P.core, P.contacts v) +
       (∑ v ∈ P.spareVertices, G.deg P.freeEdges v) := by
    have filt (s : Finset V) : univ.filter (fun v => v ∈ s) = s := by ext; simp
    have eq (s : Finset V) (p : V → ℕ) :
        ∑ v ∈ s, p v = ∑ v, if v ∈ s then p v else 0 := by rw [← sum_filter,filt]
    rw [eq P.core,eq P.core,eq P.spareVertices,← sum_add_distrib,← sum_add_distrib]
    apply sum_congr rfl
    intro v _
    by_cases vc : v ∈ P.core
    · have no : v ∉ P.spareVertices := fun m => (mem_filter.mp m).2.1 vc
      simp [burden,vc,no]
    simp [burden,vc]
  have contact_eq : ∑ v ∈ P.core, P.contacts v = ∑ f ∈ P.large, P.dCost f := by
    unfold contacts
    rw [sum_comm]
    exact sum_congr rfl fun f _ => P.contacts_face f
  have core_bound : ∑ f ∈ P.large, ∑ e ∈ P.freeEdges, P.uses f e * (G.ends e ∩ P.core).card ≤
      2*(∑ v ∈ P.core, G.deg P.freeEdges v) := by
    rw [sum_comm,endpoint_sum,mul_sum]
    apply sum_le_sum
    intro e _
    rw [← sum_mul]
    apply Nat.mul_le_mul_right
    rw [← P.twice e]
    exact sum_le_sum_of_subset (subset_univ _)
  have := P.extra_total
  rw [burden_eq,contact_eq]
  simp only [P.border_endpoints H,sum_add_distrib]
  omega

theorem total_reserve (H : G.Sparse 16) (occupied : G.supp univ = univ) :
    12*(Fintype.card V : ℤ)-8*Fintype.card E+2*(∑ v, P.reserve v)
      ≤ 4*G.copies 2 8 8 + ∑ f ∈ P.large, P.refined f := by
  have l := P.short_low_le H
  have t := P.free_total
  have c : ∑ f ∈ P.large, ((P.fringe f : ℤ)+P.dCost f+P.extra f) ≤
      2*(∑ v, (P.burden v : ℤ)) := by exact_mod_cast P.burden_bound H
  have d : ∑ v, (G.deg univ v : ℤ) = 2*(Fintype.card E : ℤ) := by
    have h := G.handshake univ
    rw [occupied,card_univ] at h
    exact_mod_cast h
  have e : ∑ v, (G.deg P.freeEdges v : ℤ) = 2*(P.freeEdges.card : ℤ) := by
    exact_mod_cast P.free_stars
  have r : ∑ v, P.reserve v =
      4*(Fintype.card E : ℤ)+2*P.freeEdges.card+2*P.shortLow.card -
      6*Fintype.card V - (∑ v, (P.burden v : ℤ)) := by
    have eq : univ.filter (fun v => v ∈ P.shortLow) = P.shortLow := by ext; simp
    simp only [reserve,sum_add_distrib,sum_sub_distrib,← mul_sum,d,e,← sum_filter,eq,
      sum_const,card_univ,nsmul_eq_mul]
    omega
  simp only [refined,bill17,sum_sub_distrib,sum_add_distrib,← mul_sum] at c l ⊢
  omega

theorem funded (H : G.Sparse 16) (occupied : G.supp univ = univ)
    (cover : ∑ f ∈ P.large, P.deficit f ≤ 6*(∑ v, P.reserve v)) :
    Surface.Endpoints (Fintype.card V : ℤ) (Fintype.card E : ℤ)
      ((Fintype.card V : ℤ)-Fintype.card E+Fintype.card F)
      (G.copies 2 8 8) (G.copies 2 6 10) (G.copies 4 6 8) := by
  simp only [deficit,sum_sub_distrib,sum_add_distrib,← mul_sum,P.units_sum H] at cover
  have := P.double_bound H
  have := P.bonus_bound H
  have := P.total_reserve H occupied
  have e := P.endpoints16 H occupied
  dsimp only at e
  unfold Surface.Endpoints
  omega




end Surface.Graph.Polygonal
end

-- SurfaceDirect.lean
section

namespace Surface.Graph.Polygonal
open Finset

set_option maxHeartbeats 2200000
variable {V E F : Type} [DecidableEq V] [DecidableEq E] [DecidableEq F]
  [Fintype V] [Fintype E] [Fintype F] {G : Graph V E} (P : G.Polygonal F)

def direct (v : V) (f : F) :=
  (5 ≤ G.deg univ v ∨ (4 ≤ G.deg univ v ∧ 0 < G.deg P.freeEdges v)) ∧
    ∃ g, P.len g ≤ 8 ∧ ∃ e ∈ P.edges f ∩ P.edges g, v ∈ G.ends e

instance (v : V) (f : F) : Decidable (P.direct v f) := by unfold direct; infer_instance

def clients (v : V) := P.large.filter (P.direct v)

def active (f : F) := f ∈ P.large ∧ 0 < P.deficit f ∧ ∀ v, ¬ P.direct v f

instance (f : F) : Decidable (P.active f) := by unfold active; infer_instance

omit [Fintype V] in
theorem direct_core {v : V} {f : F} (m : P.direct v f) : v ∈ P.core := by
  obtain ⟨g,sm,e,he,ve⟩ := m.2
  exact mem_biUnion.mpr ⟨g,mem_filter.mpr ⟨mem_univ _,sm⟩,
    (G.mem_supp _ _).mpr ⟨e,(mem_inter.mp he).2,ve⟩⟩

omit [Fintype V] in
theorem unique_core (H : G.Sparse 16) {f g : F} {v : V}
    (sf : P.len f ≤ 8) (sg : P.len g ≤ 8)
    (vf : v ∈ G.supp (P.edges f)) (vg : v ∈ G.supp (P.edges g)) : f = g := by
  by_contra ne
  have cf := P.short_circuit H (f := f) (by omega)
  have cg := P.short_circuit H (f := g) (by omega)
  have n := P.distinct H (by omega : P.len f ≤ 16) (by omega : P.len g ≤ 16) ne
  have h := (pair_span H cf cg n ⟨v,mem_inter.mpr ⟨vf,vg⟩⟩).2.1
  have := P.simple_length cf
  have := P.simple_length cg
  have := card_union_le (P.edges f) (P.edges g)
  omega

theorem clients_cap (H : G.Sparse 16) {v : V} (occupied : v ∈ G.supp univ) :
    ((P.clients v).card : ℤ) ≤ P.reserve v := by
  by_cases nz : (P.clients v).Nonempty
  · obtain ⟨p,hp⟩ := nz
    have req := (mem_filter.mp hp).2
    have strong := P.direct_reserve H (P.direct_core req) req.1
    obtain ⟨g,sg,e,eg,ve⟩ := req.2
    have vg : v ∈ G.supp (P.edges g) := (G.mem_supp _ _).mpr ⟨e,(mem_inter.mp eg).2,ve⟩
    have star : (G.edgeStar (P.edges g) v).card = 2 :=
      (P.short_circuit H (f := g) (by omega)).regular v vg
    let common := fun f => G.edgeStar (P.edges g) v ∩ P.edges f
    have has (f) (hf : f ∈ P.clients v) : (common f).Nonempty := by
      obtain ⟨d,sd,a,ha,va⟩ := (mem_filter.mp hf).2.2
      have vd := (G.mem_supp _ _).mpr ⟨a,(mem_inter.mp ha).2,va⟩
      have same := P.unique_core H sd sg vd vg
      subst d
      exact ⟨a,mem_inter.mpr ⟨mem_filter.mpr ⟨(mem_inter.mp ha).2,va⟩,(mem_inter.mp ha).1⟩⟩
    have dis : ((P.clients v) : Set F).PairwiseDisjoint common := by
      intro f hf t ht ne
      have lf : 12 ≤ P.len f := (mem_filter.mp (mem_filter.mp hf).1).2
      have lt : 12 ≤ P.len t := (mem_filter.mp (mem_filter.mp ht).1).2
      have fg : f ≠ g := by intro h; subst f; omega
      have tg : t ≠ g := by intro h; subst t; omega
      apply disjoint_left.mpr
      intro x a b
      exact P.no_three ne fg tg (mem_inter.mp a).2 (mem_inter.mp b).2
        (mem_filter.mp (mem_inter.mp a).1).1
    have sub : (P.clients v).biUnion common ⊆ G.edgeStar (P.edges g) v := by
      intro x hx
      obtain ⟨_,_,m⟩ := mem_biUnion.mp hx
      exact (mem_inter.mp m).1
    have cap := card_le_card sub
    rw [card_biUnion dis,star] at cap
    have many : ∑ _f ∈ P.clients v, 1 ≤ ∑ f ∈ P.clients v, (common f).card :=
      sum_le_sum fun f hf => card_pos.mpr (has f hf)
    simp at many
    omega
  rw [not_nonempty_iff_eq_empty.mp nz,card_empty,Int.natCast_zero]
  exact P.reserve_nonneg H occupied

theorem direct_fee (H : G.Sparse 16) (f : F) (hf : f ∈ P.large) (no : ¬ P.active f) :
    P.deficit f ≤ 6*(∑ v, if P.direct v f then (1:ℤ) else 0) := by
  have n : 0 ≤ ∑ v, if P.direct v f then (1:ℤ) else 0 :=
    sum_nonneg fun _ _ => by split <;> omega
  by_cases pos : 0 < P.deficit f
  · have exist : ∃ v, P.direct v f := by
      by_contra bad
      exact no ⟨hf,pos,fun v h => bad ⟨v,h⟩⟩
    obtain ⟨v,hv⟩ := exist
    have w : (if P.direct v f then (1:ℤ) else 0) ≤ ∑ z, if P.direct z f then (1:ℤ) else 0 :=
      single_le_sum (f := fun z => if P.direct z f then (1:ℤ) else 0) (fun _ _ => by split <;> omega) (mem_univ v)
    rw [ite_eq_left hv] at w
    have := P.only_two H f hf
    omega
  omega

theorem direct_sum (H : G.Sparse 16) (occupied : G.supp univ = univ) :
    (∑ f ∈ P.large, ∑ v, if P.direct v f then (1:ℤ) else 0) ≤ ∑ v, P.reserve v := by
  rw [sum_comm]
  apply sum_le_sum
  intro v _
  have cap := P.clients_cap H (v := v) (by rw [occupied]; exact mem_univ _)
  simpa [clients] using cap

theorem no_active (H : G.Sparse 16) (occupied : G.supp univ = univ)
    (clear : ∀ f, ¬ P.active f) :
    Surface.Endpoints (Fintype.card V : ℤ) (Fintype.card E : ℤ)
      ((Fintype.card V : ℤ)-Fintype.card E+Fintype.card F)
      (G.copies 2 8 8) (G.copies 2 6 10) (G.copies 4 6 8) := by
  apply P.funded H occupied
  have le : ∑ f ∈ P.large, P.deficit f ≤
      ∑ f ∈ P.large, 6*(∑ v, if P.direct v f then (1:ℤ) else 0) :=
    sum_le_sum fun f hf => P.direct_fee H f hf (clear f)
  rw [← mul_sum] at le
  have := P.direct_sum H occupied
  omega

theorem active_low {v : V} {f g : F} {e : E}
    (active : P.active f) (sg : P.len g ≤ 8)
    (he : e ∈ P.edges f ∩ P.edges g) (ve : v ∈ G.ends e) :
    G.deg univ v ≤ 4 ∧ (0 < G.deg P.freeEdges v → G.deg univ v ≤ 3) := by
  have no := active.2.2 v
  have b : ¬ (5 ≤ G.deg univ v ∨ (4 ≤ G.deg univ v ∧ 0 < G.deg P.freeEdges v)) :=
    fun h => no ⟨h,g,sg,e,he,ve⟩
  omega



end Surface.Graph.Polygonal
end

-- SurfaceEven.lean
section


namespace Surface.Graph

open Finset
set_option maxHeartbeats 1800000

variable {V E : Type} [DecidableEq V] [DecidableEq E]
variable (G : Graph V E)

def closedSet (s : Finset E) := ∀ v, G.deg s v % 2 = 0

variable {G} {C D A B X : Finset E}

theorem Circuit.closed (h : G.Circuit C) : G.closedSet C := by
  intro v
  by_cases m : v ∈ G.supp C
  · rw [h.regular _ m]
  rw [G.outside m]

theorem closedSet.xor (h : G.closedSet A) (k : G.closedSet B) : G.closedSet (xorEdges A B) := by
  intro v
  have := G.xor_degrees A B v
  have := h v
  have := k v
  omega

/-- A closed edge set cannot use a nontrivial part of a circuit if
its remaining edges are too short to make a detour. -/
theorem closedSet.cannot_cut (H : G.Sparse 16) (hc : G.Circuit C)
    (hx : G.closedSet X) (size : C.card+(X \ C).card ≤ 17) :
    X ∩ C = ∅ ∨ X ∩ C = C := by
  apply even_inside hc inter_subset_right
  intro v
  by_contra bad
  have vc : v ∈ G.supp C := by
    by_contra no
    have eq := G.outside (show v ∉ G.supp (X ∩ C) from
      fun h => no (G.supp_mono inter_subset_right h))
    rw [eq] at bad
    contradiction
  have touch : v ∈ G.supp (X \ C) := by
    by_contra no
    have eq : G.edgeStar (X ∩ C) v = G.edgeStar X v := by
      ext e
      simp only [edgeStar,mem_filter,mem_inter]
      refine ⟨fun h => ⟨h.1.1,h.2⟩,?_⟩
      intro h
      exact ⟨⟨h.1,Classical.byContradiction (fun n => no ((G.mem_supp _ _).mpr
        ⟨e,mem_sdiff.mpr ⟨h.1,n⟩,h.2⟩))⟩,h.2⟩
    apply bad
    unfold deg
    rw [eq]
    exact hx v
  have ex : G.Excursion C (X \ C) (X \ C).card := by
    refine ⟨disjoint_left.mpr (fun _ a b => (mem_sdiff.mp b).2 a),
      ⟨v,mem_inter.mpr ⟨touch,vc⟩⟩,?_,le_rfl⟩
    intro w hw
    obtain ⟨p,n⟩ := mem_sdiff.mp hw
    have := (G.positive_iff _ _).mpr p
    rw [G.avoid n] at *
    have := hx w
    omega
  have := return_bound H ex hc.card
  omega

theorem xor_shortened (h : D ⊆ xorEdges A B) :
    xorEdges (xorEdges A B) D = (xorEdges A B) \ D := by
  unfold xorEdges at *
  rw [union_eq_left.mpr h,inter_eq_right.mpr h]

theorem xor_small (A B : Finset E) :
    (xorEdges A B).card + 2*(A ∩ B).card = A.card+B.card := by
  have eq := xor_card A B
  have := card_union_add_card_inter A B
  omega

/-- Simultaneous form of both forbidden opposite-face configurations.
A and B are the 14-cycles. D is one octagon for M, two for A. After
removing D, part of the hexagon or decagon C remains, and the rest of
the closed edge set is too short. -/
theorem short_closing (H : G.Sparse 16) (hc : G.Circuit C)
    (ha : G.Circuit A) (hb : G.Circuit B) (hd : G.closedSet D)
    (sub : D ⊆ xorEdges A B)
    (nonempty : 0 < ((xorEdges A B \ D) ∩ C).card)
    (proper : ((xorEdges A B \ D) ∩ C).card < C.card)
    (size : C.card + A.card + B.card ≤
      17 + 2*(A ∩ B).card + D.card + ((xorEdges A B \ D) ∩ C).card) : False := by
  have closed := (ha.closed.xor hb.closed).xor hd
  rw [xor_shortened sub] at closed
  have xx := xor_small A B
  have sd := card_sdiff_add_card_eq_card sub
  have rem : ((xorEdges A B \ D) \ C).card + ((xorEdges A B \ D) ∩ C).card =
      (xorEdges A B \ D).card := by
    have eq : (xorEdges A B \ D) \ ((xorEdges A B \ D) ∩ C) = (xorEdges A B \ D) \ C := by
      ext e
      simp only [mem_sdiff,mem_inter]
      tauto
    rw [← eq]
    exact card_sdiff_add_card_eq_card inter_subset_left
  rcases closed.cannot_cut H hc (by omega) with n|n
  · rw [n,card_empty] at nonempty
    omega
  rw [n] at proper
  omega

theorem xor_shared_card {X : Finset E} (dis : Disjoint (A ∩ X) (B ∩ X)) :
    (xorEdges A B ∩ X).card = (A ∩ X).card+(B ∩ X).card := by
  have eq : xorEdges A B ∩ X = (A ∩ X) ∪ (B ∩ X) := by
    ext e
    have no : ¬ (e ∈ A ∩ X ∧ e ∈ B ∩ X) := fun m => disjoint_left.mp dis m.1 m.2
    simp only [xorEdges,mem_inter,mem_union,mem_sdiff] at no ⊢
    tauto
  rw [eq,card_union_eq_card_add_card.mpr dis]

theorem remains {X : Finset E} (dis : Disjoint C D) :
    (X \ D) ∩ C = X ∩ C := by
  ext e
  simp only [mem_inter,mem_sdiff]
  exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,fun m => disjoint_left.mp dis h.2 m⟩,h.2⟩⟩


end Surface.Graph
end

-- SurfaceHits.lean
section

namespace Surface.Graph.Polygonal

open Finset
set_option maxHeartbeats 2100000
variable {V E F : Type} [DecidableEq V] [DecidableEq E] [DecidableEq F]
  [Fintype V] [Fintype E] [Fintype F] {G : Graph V E} (P : G.Polygonal F)

def touches (f g : F) := P.len g ≤ 8 ∧ (P.edges f ∩ P.edges g).Nonempty

def tight (f : F) :=
  P.len f = 14 ∧ P.fringe f = 2*(P.hits f 6).card+2*(P.hits f 8).card ∧
  P.extra f = 0 ∧ P.freeLength f ≤ 8 ∧
  P.sideTotal f 6 = 2*(P.hits f 6).card ∧ P.sideTotal f 8 = 4*(P.hits f 8).card

theorem active_pattern (H : G.Sparse 16) {f : F} (ha : P.active f) :
    P.len f = 14 ∧ (P.pattern f = profileM ∨ P.pattern f = profileA) := by
  rcases P.only_two H f ha.1 with le|⟨h,m⟩
  · exact False.elim ((not_lt.mpr le) ha.2.1)
  exact ⟨h,m.imp And.left And.left⟩

theorem active_tight (H : G.Sparse 16) {f : F} (ha : P.active f) : P.tight f := by
  obtain ⟨l,m⟩ := P.active_pattern H ha
  refine ⟨l,?_⟩
  rcases m with h|h <;>
    simp only [pattern,profileM,profileA,Pattern14.mk.injEq,Prod.mk.injEq] at h <;> omega

omit [Fintype V] in
theorem saturated_contact (H : G.Sparse 16) {f g : F}
    (lf : P.len f = 14) (hit : (P.edges f ∩ P.edges g).Nonempty) (sg : P.len g ≤ 10)
    (sat : P.sideTotal f (P.len g) = (P.len g-4)*(P.hits f (P.len g)).card) :
    (P.edges f ∩ P.edges g).card+4 = P.len g := by
  let a := P.len g
  have m : g ∈ P.hits f a := mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,rfl⟩,hit⟩
  have vals (i) (hi : i ∈ P.hits f a) : (P.edges f ∩ P.edges i).card + 4 ≤ a := by
    obtain ⟨h,n⟩ := mem_filter.mp hi
    have s : P.len i = a := (mem_filter.mp h).2
    have le : a ≤ 10 := sg
    have ne : f ≠ i := by intro e; subst i; omega
    have := P.overlap H (by omega : P.len f ≤ 16) (by omega : P.len i ≤ 16) ne n
    omega
  have eq : ∑ i ∈ P.hits f a, (P.edges f ∩ P.edges i).card = P.sideTotal f a := by
    apply sum_subset (filter_subset _ _)
    intro i hi no
    exact card_eq_zero.mpr (not_nonempty_iff_eq_empty.mp
      (fun h => no (mem_filter.mpr ⟨hi,h⟩)))
  have lim := vals g m
  change (P.edges f ∩ P.edges g).card+4 = a
  by_contra bad
  have lt : ∑ i ∈ P.hits f a, (P.edges f ∩ P.edges i).card <
      ∑ _i ∈ P.hits f a, (a-4) := by
    apply sum_lt_sum
    · intro i hi
      have := vals i hi
      omega
    exact ⟨g,m,by omega⟩
  rw [eq,sum_const,nsmul_eq_mul,Nat.mul_comm] at lt
  exact (Nat.ne_of_lt lt) sat

theorem tight_size (H : G.Sparse 16) {f g : F} (hf : P.tight f) (hit : P.touches f g) :
    (P.edges f ∩ P.edges g).card+4 = P.len g := by
  obtain ⟨lf,_,_,_,h6,h8⟩ := hf
  obtain ⟨sg,m⟩ := hit
  apply P.saturated_contact H lf m (by omega)
  have q := P.size_cases g
  have sizes : P.len g = 6 ∨ P.len g = 8 := by omega
  rcases sizes with h|h
  · rw [h]
    exact h6
  rw [h]
  exact h8

theorem tight_adj (H : G.Sparse 16) {f g : F} {v : V} (hf : P.tight f)
    (hit : P.touches f g) (vf : v ∈ G.supp (P.edges f)) (vg : v ∈ G.supp (P.edges g)) :
    ∃ e ∈ P.edges f ∩ P.edges g, v ∈ G.ends e := by
  have sz := P.tight_size H hf hit
  have fl := hf.1
  have sg := hit.1
  have cf := P.short_circuit H (f := f) (by omega)
  have cg := P.short_circuit H (f := g) (by omega)
  have nf : f ≠ g := by intro h; subst g; omega
  have ne := P.distinct H (by omega : P.len f ≤ 16) (by omega : P.len g ≤ 16) nf
  have := P.simple_length cf
  have := P.simple_length cg
  have path := Graph.overlap_path H cf cg ne hit.2 (by omega)
  have touch := (saturates H cf cg ne path (Subset.rfl) (by omega)).2.1
  have vboth := mem_inter.mpr (show v ∈ G.supp (P.edges f) ∧ v ∈ G.supp (P.edges g) from ⟨vf,vg⟩)
  rw [touch] at vboth
  exact (G.mem_supp _ _).mp vboth

theorem fringe_touches (H : G.Sparse 16) {f : F} (lf : 12 ≤ P.len f)
    (eq : P.fringe f = 2*(P.hits f 6).card+2*(P.hits f 8).card)
    {e : E} (ef : e ∈ P.edges f) (border : e ∈ P.border) :
    ∃ g, P.touches f g ∧ e ∈ G.crossing (G.ball (P.edges g) 0) := by
  have sub : P.layers f 0 ⊆ P.border := by
    intro i hi
    obtain ⟨g,r,hr,n,c⟩ := P.layers_source hi
    have rz : r = 0 := by omega
    subst r
    exact P.at_zero H (by omega) c
  have m : e ∈ P.layers f 0 := by
    by_contra no
    have lt : ∑ t ∈ P.layers f 0, P.uses f t < P.fringe f := by
      have b : insert e (P.layers f 0) ⊆ P.border := insert_subset border sub
      have w : ∑ t ∈ insert e (P.layers f 0), P.uses f t ≤ P.fringe f :=
        sum_le_sum_of_subset b
      rw [sum_insert no] at w
      have := P.mem_edges.mp ef
      omega
    have le := P.layers_pay H (by omega : 12 ≤ P.len f) (by decide : 0 ≤ 2)
    norm_num at le
    omega
  have found (a) (h : e ∈ P.zone f a 0) :
      ∃ g, P.touches f g ∧ e ∈ G.crossing (G.ball (P.edges g) 0) := by
    obtain ⟨g,hg,cut⟩ := mem_biUnion.mp h
    obtain ⟨r,hr,c⟩ := mem_biUnion.mp cut
    obtain ⟨l,r0⟩ := lt_min_iff.mp (mem_range.mp hr)
    have rz : r = 0 := by omega
    subst r
    exact ⟨g,⟨by omega,(mem_filter.mp hg).2⟩,c⟩
  exact (mem_union.mp m).elim (found 6) (found 8)

theorem short_touch (H : G.Sparse 16) {f : F} (hf : P.tight f)
    {e : E} (ef : e ∈ P.edges f) (border : e ∈ P.border) :
    ∃ g, P.touches f g ∧ e ∈ G.crossing (G.ball (P.edges g) 0) :=
  P.fringe_touches H (by have := hf.1; omega) hf.2.1 ef border

theorem core_contact (H : G.Sparse 16) {f : F} (hf : P.tight f)
    {e : E} (ef : e ∈ P.edges f) (free : e ∈ P.freeEdges)
    {v : V} (ve : v ∈ G.ends e) (vc : v ∈ P.core) :
    ∃ g, P.touches f g ∧ v ∈ G.supp (P.edges g) := by
  have border := P.free_crossing H free ve vc
  obtain ⟨g,hg,hcut⟩ := P.short_touch H hf ef border
  obtain ⟨x,ex,_,_,ix,_⟩ := G.cross_ends hcut
  have vx : x ∈ G.supp (P.edges g) := (G.mem_ball _ _ _).mp ix
  have cx : x ∈ P.core := mem_biUnion.mpr ⟨g,mem_filter.mpr ⟨mem_univ _,hg.1⟩,vx⟩
  have one : (G.ends e ∩ P.core).card = 1 := (mem_filter.mp border).2
  have eq : v = x := by
    by_contra ne
    have lt : 1 < (G.ends e ∩ P.core).card := one_lt_card.mpr
      ⟨v,mem_inter.mpr ⟨ve,vc⟩,x,mem_inter.mpr ⟨ex,cx⟩,ne⟩
    omega
  exact ⟨g,hg,eq.symm ▸ vx⟩


end Surface.Graph.Polygonal
end

-- SurfaceRelay.lean
section

namespace Surface.Graph.Polygonal
open Finset
set_option maxHeartbeats 2200000

variable {V E F : Type} [DecidableEq V] [DecidableEq E] [DecidableEq F]
  [Fintype V] [Fintype E] [Fintype F] {G : Graph V E} (P : G.Polygonal F)

def relay (f g : F) := P.freeEdges ∩ (P.edges f ∩ P.edges g)

omit [Fintype V] in
theorem long_side {f : F} {e : E} (he : e ∈ P.edges f) (free : e ∈ P.freeEdges) :
    12 ≤ P.len f := by
  have no : ¬ P.len f ≤ 10 := fun h => (mem_filter.mp free).2 f h he
  have := P.size_cases f
  omega

omit [Fintype V] in
theorem relay_bound {f g : F} : (P.relay f g).card ≤ P.freeLength f := by
  calc
    _ = ∑ _e ∈ P.relay f g, 1 := by simp
    _ ≤ ∑ e ∈ P.relay f g, P.uses f e :=
      sum_le_sum fun _ h => P.mem_edges.mp (mem_inter.mp (mem_inter.mp h).2).1
    _ ≤ _ := sum_le_sum_of_subset inter_subset_left

theorem far_low (_H : G.Sparse 16) {f : F} (hf : P.tight f) {e : E}
    (ef : e ∈ P.edges f) (free : e ∈ P.freeEdges) {v : V} (ve : v ∈ G.ends e)
    (out : v ∉ P.core) : G.deg univ v = 2 := by
  have min := P.minimum (v := v) ((G.mem_supp _ _).mpr ⟨e,mem_univ _,ve⟩)
  by_contra bad
  have sp : v ∈ P.spareVertices := mem_filter.mpr ⟨mem_univ _,out,by omega⟩
  have lower := P.extra_lower f {v} (singleton_subset_iff.mpr sp)
  rw [sum_singleton] at lower
  have pos := (G.positive_iff _ _).mpr
    (show v ∈ G.supp (P.freeEdges ∩ P.edges f) from
      (G.mem_supp _ _).mpr ⟨e,mem_inter.mpr ⟨free,ef⟩,ve⟩)
  have zero := hf.2.2.1
  omega

omit [Fintype V] in
theorem low_pair_free {v : V} (low : G.deg univ v = 2)
    {e : E} (free : e ∈ P.freeEdges) (ve : v ∈ G.ends e) :
    G.edgeStar univ v ⊆ P.freeEdges := by
  intro t ht
  refine mem_filter.mpr ⟨mem_univ _,?_⟩
  intro d sd ed
  have dv := (G.mem_supp _ _).mpr ⟨t,ed,(mem_filter.mp ht).2⟩
  have eg := P.low_star low dv (mem_filter.mpr ⟨mem_univ e,ve⟩)
  exact (mem_filter.mp free).2 d sd eg

theorem relay_low (H : G.Sparse 16) {f g : F} (hf : P.tight f)
    {v : V} (m : v ∈ G.supp (P.relay f g)) (out : v ∉ P.core) :
    2 ≤ G.deg (P.relay f g) v := by
  obtain ⟨e,he,ve⟩ := (G.mem_supp _ _).mp m
  obtain ⟨free,both⟩ := mem_inter.mp he
  obtain ⟨ef,eg⟩ := mem_inter.mp both
  have low := P.far_low H hf ef free ve out
  have vf := (G.mem_supp _ _).mpr ⟨e,ef,ve⟩
  have vg := (G.mem_supp _ _).mpr ⟨e,eg,ve⟩
  have sub : G.edgeStar univ v ⊆ G.edgeStar (P.relay f g) v := by
    intro t h
    exact mem_filter.mpr ⟨mem_inter.mpr ⟨P.low_pair_free low free ve h,
      mem_inter.mpr ⟨P.low_star low vf h,P.low_star low vg h⟩⟩,(mem_filter.mp h).2⟩
  exact low.ge.trans (card_le_card sub)

theorem cubic_contact (H : G.Sparse 16) {f g d : F} (ha : P.active f)
    (fg : f ≠ g) {v : V} {e : E} (he : e ∈ P.relay f g) (ve : v ∈ G.ends e)
    (hd : P.touches f d) (vd : v ∈ G.supp (P.edges d)) :
    P.touches g d := by
  obtain ⟨free,both⟩ := mem_inter.mp he
  obtain ⟨ef,eg⟩ := mem_inter.mp both
  have vf := (G.mem_supp _ _).mpr ⟨e,ef,ve⟩
  have tight := P.active_tight H ha
  have lf := tight.1
  have cf := P.short_circuit H (f := f) (by omega)
  have sd := hd.1
  have cd := P.short_circuit H (f := d) (by omega)
  obtain ⟨t,ht,vt⟩ := P.tight_adj H tight hd vf vd
  have ne : e ∉ P.edges d := (mem_filter.mp free).2 d (by omega)
  have et : e ≠ t := fun a => ne (a.symm ▸ (mem_inter.mp ht).2)
  have low := (P.active_low ha sd ht vt).2
    ((G.positive_iff _ _).mpr ((G.mem_supp _ _).mpr ⟨e,free,ve⟩))
  have tm : t ∈ G.edgeStar (P.edges d) v := mem_filter.mpr ⟨(mem_inter.mp ht).2,vt⟩
  have cs : (G.edgeStar (P.edges d) v).card = 2 := cd.regular v vd
  have c1 := card_erase_add_one tm
  obtain ⟨u,hu⟩ := card_pos.mp (show 0 < ((G.edgeStar (P.edges d) v).erase t).card by omega)
  obtain ⟨nt,mem⟩ := mem_erase.mp hu
  obtain ⟨ud,vu⟩ := mem_filter.mp mem
  have eu : e ≠ u := fun a => ne (a.symm ▸ ud)
  have high : 3 ≤ G.deg univ v := by
    have sub : insert e (G.edgeStar (P.edges d) v) ⊆ G.edgeStar univ v := by
      intro i hi
      rcases mem_insert.mp hi with m|m
      · subst i
        exact mem_filter.mpr ⟨mem_univ _,ve⟩
      exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp m).2⟩
    have n : e ∉ G.edgeStar (P.edges d) v := fun h => ne (mem_filter.mp h).1
    have c := card_le_card sub
    rw [card_insert_of_notMem n,cs] at c
    exact c
  have star : G.edgeStar (P.edges f) v = {e,t} := by
    symm
    apply eq_of_subset_of_card_le
    · intro i hi
      simp at hi
      rcases hi with rfl|rfl
      · exact mem_filter.mpr ⟨ef,ve⟩
      exact mem_filter.mpr ⟨(mem_inter.mp ht).1,vt⟩
    have c : (G.edgeStar (P.edges f) v).card = 2 := cf.regular v vf
    simp [c,et]
  have ang : 0 < P.angle f v e t := by rw [P.angle_of_pair star]; exact P.mem_edges.mp ef
  have h := P.cubic_transfer (le_antisymm low high) ve vu eu nt ang eg fg (P.simple_uses cf e ef)
  have ug := (mem_filter.mp (P.adjacent h).1).1
  exact ⟨sd,⟨u,mem_inter.mpr ⟨ug,ud⟩⟩⟩

theorem relay_needs_two (H : G.Sparse 16) {f g : F} (ha : P.active f)
    (fg : f ≠ g) (nz : (P.relay f g).Nonempty) :
    ∃ d k, d ≠ k ∧ P.touches f d ∧ P.touches f k ∧ P.touches g d ∧ P.touches g k ∧
      18 ≤ P.len d + P.len k + (P.relay f g).card := by
  have tf := P.active_tight H ha
  have lf := tf.1
  have cf := P.short_circuit H (f := f) (by omega)
  have max := (P.relay_bound (f := f) (g := g)).trans tf.2.2.2.1
  let X := P.relay f g
  have contact (v : V) (m : v ∈ G.supp X) (vc : v ∈ P.core) :
      ∃ d, P.touches f d ∧ P.touches g d ∧ v ∈ G.supp (P.edges d) := by
    obtain ⟨e,he,ve⟩ := (G.mem_supp _ _).mp m
    have ef := (mem_inter.mp (mem_inter.mp he).2).1
    obtain ⟨d,hd,vd⟩ := P.core_contact H tf ef (mem_inter.mp he).1 ve vc
    exact ⟨d,hd,P.cubic_contact H ha fg he ve hd vd,vd⟩
  have first : ∃ v ∈ G.supp X, v ∈ P.core := by
    by_contra no
    have sub : X ⊂ P.edges f := by
      refine ⟨fun _ h => (mem_inter.mp (mem_inter.mp h).2).1,?_⟩
      intro h
      have c : (P.edges f).card ≤ (P.relay f g).card := card_le_card h
      have := P.simple_length cf
      omega
    have small := cf.forest sub nz
    have big := Graph.two_degree_bound (G := G) X (G.supp X)
      (fun v h => P.relay_low H tf h (fun p => no ⟨v,h,p⟩))
    exact (Nat.not_le.mpr small) big
  obtain ⟨v,hv,vc⟩ := first
  obtain ⟨d,fd,gd,vd⟩ := contact v hv vc
  have sd := fd.1
  have cd := P.short_circuit H (f := d) (by omega)
  have sz := P.simple_length cd
  have dis (t : F) (st : P.len t ≤ 8) : Disjoint (P.edges t) X := by
    apply disjoint_left.mpr
    intro e em he
    exact (mem_filter.mp (mem_inter.mp he).1).2 t (by omega) em
  have second : ∃ w ∈ G.supp X, w ∈ P.core ∧ w ∉ G.supp (P.edges d) := by
    by_contra no
    have ex : G.Excursion (P.edges d) X X.card := by
      refine ⟨dis d sd,⟨v,mem_inter.mpr ⟨hv,vd⟩⟩,?_,le_rfl⟩
      intro w h
      obtain ⟨wm,wn⟩ := mem_sdiff.mp h
      exact P.relay_low H tf wm (fun c => no ⟨w,wm,c,wn⟩)
    have := return_bound H ex cd.card
    change X.card ≤ 8 at max
    omega
  obtain ⟨w,hw,wc,out⟩ := second
  obtain ⟨k,fk,gk,wk⟩ := contact w hw wc
  have dk : d ≠ k := by intro e; subst k; contradiction
  have sk := fk.1
  have ck := P.short_circuit H (f := k) (by omega)
  have sz' := P.simple_length ck
  have ex : G.Excursion (P.edges d ∪ P.edges k) X X.card := by
    refine ⟨disjoint_union_left.mpr ⟨dis _ sd,dis _ sk⟩,?_,?_,le_rfl⟩
    · exact ⟨v,mem_inter.mpr ⟨hv,G.supp_mono subset_union_left vd⟩⟩
    intro u m
    obtain ⟨um,un⟩ := mem_sdiff.mp m
    apply P.relay_low H tf um
    intro uc
    obtain ⟨t,ft,_,ut⟩ := contact u um uc
    have st := ft.1
    have dt : t ≠ d := fun e => un (G.supp_mono subset_union_left (e ▸ ut))
    have kt : t ≠ k := fun e => un (G.supp_mono subset_union_right (e ▸ ut))
    have distinct : ({d,k,t} : Finset F) ⊆ P.hits f 6 ∪ P.hits f 8 := by
      have inside (i) (h : P.touches f i) : i ∈ P.hits f 6 ∪ P.hits f 8 := by
        have sm := h.1
        have := P.size_cases i
        have alt : P.len i = 6 ∨ P.len i = 8 := by omega
        rcases alt with a|a
        · exact mem_union.mpr (Or.inl (mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,a⟩,h.2⟩))
        exact mem_union.mpr (Or.inr (mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,a⟩,h.2⟩))
      intro i hi
      simp at hi
      rcases hi with rfl|rfl|rfl
      · exact inside _ fd
      · exact inside _ fk
      exact inside _ ft
    have lim := (card_le_card distinct).trans (card_union_le _ _)
    simp [dk,Ne.symm dt,Ne.symm kt] at lim
    have pat := (P.active_pattern H ha).2
    rcases pat with pat|pat <;>
      simp only [pattern,profileM,profileA,Pattern14.mk.injEq,Prod.mk.injEq] at pat <;> omega
  have bound := gap_bound H cd ck ex
  change 18 ≤ (P.edges d).card+(P.edges k).card+(P.relay f g).card at bound
  exact ⟨d,k,dk,fd,fk,gd,gk,by omega⟩



end Surface.Graph.Polygonal
end

-- SurfaceMixedBound.lean
section

namespace Surface.Graph.Polygonal
open Finset
set_option maxHeartbeats 350000

/-- A shared estimate for simultaneous M and A payments. Each long
side can pay half a unit. The octagon allowance is five per contact. -/
theorem protected_sum (d h o a b : ℕ) (po : 1 ≤ b)
    (size : h+o+6*a+2*b ≤ d)
    (length : (d = 14 ∧ h ≤ 2*a ∧ o ≤ 4*b) ∨
      (d = 16 ∧ h ≤ 4*a ∧ o ≤ 6*b) ∨ (18 ≤ d ∧ h ≤ 6*a))
    (noM : ¬ (d = 14 ∧ a = 1 ∧ b = 1 ∧ h = 2 ∧ o = 4))
    (noA : ¬ (d = 14 ∧ a = 0 ∧ b = 2 ∧ 7 ≤ o)) :
    950+63*h+23*o ≤ 71*d+108*a+50*b := by
  rcases length with ⟨rfl,hh,ho⟩|⟨rfl,hh,ho⟩|⟨big,hh⟩
  · by_cases na : a = 0
    · by_cases one : b = 1
      · omega
      by_cases two : b = 2 <;> omega
    by_cases pair : b = 1
    · by_cases x : h = 2 <;> omega
    omega
  · by_cases na : a = 0
    · by_cases one : b = 1 <;> omega
    omega
  omega

theorem short_caps {d h o a b : ℕ} (parity : 2 ∣ d) (long : 14 ≤ d)
    (hh : h ≤ 6*a ∧ (d ≤ 16 → h+18*a ≤ (d+6)*a))
    (ho : d ≤ 16 → o+18*b ≤ (d+8)*b) :
    (d = 14 ∧ h ≤ 2*a ∧ o ≤ 4*b) ∨
      (d = 16 ∧ h ≤ 4*a ∧ o ≤ 6*b) ∨ (18 ≤ d ∧ h ≤ 6*a) := by
  by_cases hi : 18 ≤ d
  · exact Or.inr (Or.inr ⟨hi,hh.1⟩)
  rcases (by omega : d = 14 ∨ d = 16) with rfl|rfl <;> norm_num at hh ho <;> omega

theorem mixed_pay_arithmetic (d h o j L a b c H O D Z : ℕ)
    (length : d = L+h+o+j)
    (parity : 2 ∣ d) (long : 12 ≤ d)
    (_inner : 4*a+2*b ≤ L+Z)
    (outer : 6*a+2*b ≤ L+j)
    (exp : 2*D+6*a+2*b ≤ 2*j+L)
    (capH : H+a ≤ h ∧ h ≤ 6*a ∧ (d ≤ 16 → h+18*a ≤ (d+6)*a))
    (capO : O+b ≤ o ∧ o ≤ 8*b ∧ (d ≤ 16 → o+18*b ≤ (d+8)*b))
    (_capD : D+c ≤ j ∧ j ≤ 10*c)
    (ph : 0 < a) (po : 0 < b)
    (clear : ¬ (d = 14 ∧ a = 1 ∧ b = 1 ∧ h = 2 ∧ o = 4)) :
    let cost : ℤ := 2*L + 4*(H+O+D) - (2*a+2*b+Z)
    let u : ℤ := 12*d - 120 - 8*h - 3*o
    6*cost+L ≤ 8*u := by
  dsimp only
  have big : 14 ≤ d := by
    clear * - parity long ph capH
    by_contra small
    have d12 : d = 12 := by omega
    subst d
    norm_num at capH
    omega
  have bound := protected_sum d h o a b po (by clear * - length outer; omega)
    (short_caps parity big capH.2 capO.2.2) clear (by clear * - ph; omega)
  have m := capH.1
  have n := capO.1
  clear * - bound length exp m n po
  omega


end Surface.Graph.Polygonal
end

-- SurfaceM.lean
section


namespace Surface.Graph.Polygonal
open Finset
set_option maxHeartbeats 2400000

variable {V E F : Type} [DecidableEq V] [DecidableEq E] [DecidableEq F]
  [Fintype V] [Fintype E] [Fintype F] {G : Graph V E} (P : G.Polygonal F)

def mixed14 (f : F) := P.len f = 14 ∧ (P.hits f 6).card = 1 ∧ (P.hits f 8).card = 1 ∧
  P.sideTotal f 6 = 2 ∧ P.sideTotal f 8 = 4

def activeM := P.large.filter (fun f => P.active f ∧ P.pattern f = profileM)
def activeA := P.large.filter (fun f => P.active f ∧ P.pattern f = profileA)

theorem activeM_facts {f : F} (H : G.Sparse 16) (ha : f ∈ P.activeM) :
    P.active f ∧ P.mixed14 f ∧ P.freeLength f = 8 ∧ P.deficit f = 4 := by
  obtain ⟨lf,a,p⟩ := mem_filter.mp ha
  obtain ⟨len,_⟩ := P.active_pattern H a
  have n := a.2.1
  have eq : P.deficit f = 4 := by
    have z := P.only_two H f lf
    have no : P.pattern f ≠ profileA := by rw [p]; decide
    rcases z with z | ⟨_,t | t⟩
    · exact (not_lt_of_ge z n).elim
    · exact t.2
    · exact (no t.1).elim
  refine ⟨a,⟨len,?_⟩,?_,eq⟩ <;>
    simp only [pattern,profileM,Pattern14.mk.injEq,Prod.mk.injEq] at p <;> omega

omit [Fintype V] in
theorem same_length_pair {f g d : F} (hd : P.touches f d) (hg : P.touches f g)
    (ne : d ≠ g) (eq : P.len d = P.len g) : 2 ≤ (P.hits f (P.len d)).card := by
  exact one_lt_card.mpr ⟨d,mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,rfl⟩,hd.2⟩,
      g,mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,eq.symm⟩,hg.2⟩,ne⟩

theorem mixed_moves (H : G.Sparse 16) {f g : F} (ha : f ∈ P.activeM)
    (fg : f ≠ g) (nz : (P.relay f g).Nonempty) :
    ∃ h o, P.len h = 6 ∧ P.len o = 8 ∧
      P.touches f h ∧ P.touches f o ∧ P.touches g h ∧ P.touches g o ∧
      4 ≤ (P.relay f g).card := by
  obtain ⟨a,mix,_,_⟩ := P.activeM_facts H ha
  obtain ⟨d,k,dk,fd,fk,gd,gk,b⟩ := P.relay_needs_two H a fg nz
  have sd := fd.1
  have sk := fk.1
  have := P.size_cases d
  have := P.size_cases k
  have ne : P.len d ≠ P.len k := by
    intro eq
    have h := P.same_length_pair fd fk dk eq
    have alt : P.len d = 6 ∨ P.len d = 8 := by omega
    obtain ⟨_,mh,mo,_,_⟩ := mix
    rcases alt with h'|h' <;> rw [h'] at h <;> omega
  have alt : (P.len d = 6 ∧ P.len k = 8) ∨ (P.len k = 6 ∧ P.len d = 8) := by omega
  rcases alt with ⟨l,r⟩|⟨l,r⟩
  · exact ⟨d,k,l,r,fd,fk,gd,gk,by omega⟩
  exact ⟨k,d,l,r,fk,fd,gk,gd,by omega⟩

omit [Fintype V] in
theorem overlap_xor {f g d : F} (lf : P.len f = 14) (lg : P.len g = 14)
    (fg : f ≠ g) (sd : P.len d ≤ 10) :
    (Graph.xorEdges (P.edges f) (P.edges g) ∩ P.edges d).card =
      (P.edges f ∩ P.edges d).card + (P.edges g ∩ P.edges d).card := by
  apply Graph.xor_shared_card
  apply disjoint_left.mpr
  intro e a b
  have fd : f ≠ d := by intro eq; subst d; omega
  have gd : g ≠ d := by intro eq; subst d; omega
  exact P.no_three fg fd gd (mem_inter.mp a).1 (mem_inter.mp b).1 (mem_inter.mp a).2

omit [Fintype V] in
theorem octagon_xor (H : G.Sparse 16) {f g o : F} (lf : P.len f = 14)
    (lg : P.len g = 14) (fg : f ≠ g) (eight : P.len o = 8)
    (m1 : (P.edges f ∩ P.edges o).card = 4) (m2 : (P.edges g ∩ P.edges o).card = 4) :
    P.edges o ⊆ Graph.xorEdges (P.edges f) (P.edges g) := by
  have x := P.overlap_xor lf lg fg (by omega : P.len o ≤ 10)
  have n := P.simple_length (P.short_circuit H (f := o) (by omega))
  have eq : Graph.xorEdges (P.edges f) (P.edges g) ∩ P.edges o = P.edges o :=
    eq_of_subset_of_card_le inter_subset_right (by omega)
  exact inter_eq_right.mp eq

omit [Fintype V] in
theorem short_disjoint (H : G.Sparse 16) {a b : F}
    (la : P.len a ≤ 8) (lb : P.len b ≤ 10) (ne : a ≠ b) :
    Disjoint (P.edges a) (P.edges b) := by
  apply disjoint_left.mpr
  intro e x y
  have := P.short_neighbors H la ne ⟨e,mem_inter.mpr ⟨x,y⟩⟩
  omega

omit [Fintype V] in
theorem mixed_saturation (H : G.Sparse 16) {f d : F} (h : P.mixed14 f)
    (hit : P.touches f d) :
    (P.edges f ∩ P.edges d).card+4 = P.len d := by
  obtain ⟨l,a,b,h,o⟩ := h
  have s := hit.1
  apply P.saturated_contact H l hit.2 (by omega)
  have := P.size_cases d
  have alt : P.len d = 6 ∨ P.len d = 8 := by omega
  rcases alt with n|n
  · rw [n,a,h]
  rw [n,b,o]

theorem no_mixed_receiver (H : G.Sparse 16) {f g : F} (ha : f ∈ P.activeM)
    (fg : f ≠ g) (nz : (P.relay f g).Nonempty) : ¬ P.mixed14 g := by
  intro mg
  obtain ⟨_,mf,_,_⟩ := P.activeM_facts H ha
  obtain ⟨h,o,sh,so,fh,fo,gh,go,four⟩ := P.mixed_moves H ha fg nz
  have lf := mf.1
  have lg := mg.1
  have cf := P.short_circuit H (f := f) (by omega)
  have cg := P.short_circuit H (f := g) (by omega)
  have ch := P.short_circuit H (f := h) (by omega)
  have co := P.short_circuit H (f := o) (by omega)
  have := P.simple_length cf
  have := P.simple_length cg
  have := P.simple_length ch
  have := P.simple_length co
  have := P.mixed_saturation H mf fh
  have := P.mixed_saturation H mf fo
  have := P.mixed_saturation H mg gh
  have := P.mixed_saturation H mg go
  have oin := P.octagon_xor H lf lg fg so (by omega) (by omega)
  have ne : h ≠ o := by intro t; subst o; omega
  have dis := P.short_disjoint H (by omega : P.len h ≤ 8) (by omega : P.len o ≤ 10) ne
  have z : ((Graph.xorEdges (P.edges f) (P.edges g) \ P.edges o) ∩ P.edges h).card = 4 := by
    rw [Graph.remains dis,P.overlap_xor lf lg fg (by omega : P.len h ≤ 10)]
    omega
  have le : (P.relay f g).card ≤ (P.edges f ∩ P.edges g).card := card_le_card inter_subset_right
  exact Graph.short_closing H ch cf cg co.closed oin (by omega) (by omega) (by omega)

theorem mixed_pay (H : G.Sparse 16) {f g : F} (ha : f ∈ P.activeM)
    (fg : f ≠ g) (nz : (P.relay f g).Nonempty) :
    2*P.deficit g + P.freeLength g ≤ 0 := by
  obtain ⟨h,o,sh,so,_,_,gh,go,_⟩ := P.mixed_moves H ha fg nz
  obtain ⟨e,em⟩ := nz
  have long := P.long_side (mem_inter.mp (mem_inter.mp em).2).2 (mem_inter.mp em).1
  have manyH : 0 < (P.hits g 6).card := card_pos.mpr
    ⟨h,mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,sh⟩,gh.2⟩⟩
  have manyO : 0 < (P.hits g 8).card := card_pos.mpr
    ⟨o,mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,so⟩,go.2⟩⟩
  obtain ⟨y,inner,outer⟩ := P.three_layers H long
  have hh := P.short_profile16 H long (by decide : 6 ≤ 10)
  have ho := P.short_profile16 H long (by decide : 8 ≤ 10)
  have hd := P.short_profile16 H long (by decide : 10 ≤ 10)
  have arithmetic := mixed_pay_arithmetic _ _ _ _ _ _ _ _ _ _ _ _ (P.length_break long)
    (P.face_size g).2 long inner outer (P.layers_dec H long) hh ho ⟨hd.1,hd.2.1⟩ manyH manyO
    (P.no_mixed_receiver H ha fg ⟨e,em⟩)
  have nt : 0 ≤ P.doubles16 g := by unfold doubles16; split <;> omega
  have nr : 0 ≤ P.bonus g := by unfold bonus; split <;> omega
  unfold deficit refined bill17 units16
  rw [P.side_eq long _ (by decide),P.side_eq long _ (by decide)]
  dsimp only at arithmetic
  omega



end Surface.Graph.Polygonal
end

-- SurfaceSettleM.lean
section

namespace Surface.Graph.Polygonal
open Finset
set_option maxHeartbeats 2300000

variable {V E F : Type} [DecidableEq V] [DecidableEq E] [DecidableEq F]
  [Fintype V] [Fintype E] [Fintype F] {G : Graph V E} (P : G.Polygonal F)

def perM (f g : F) : ℕ := if f = g then 0 else (P.relay f g).card
def paidToM (g : F) := ∑ f ∈ P.activeM, P.perM f g
def receivedM (f : F) := if f ∈ P.activeM then (8:ℤ) else 0

omit [Fintype V] in
theorem relay_weight {f g : F} (ne : f ≠ g) :
    (P.relay f g).card = ∑ e ∈ P.freeEdges ∩ P.edges f, P.uses g e := by
  have eq : P.relay f g = (P.freeEdges ∩ P.edges f).filter (fun e => e ∈ P.edges g) := by
    ext
    simp [relay,and_assoc]
  calc
    _ = ∑ _e ∈ P.relay f g, 1 := by simp
    _ = _ := by
      rw [eq,sum_filter]
      apply sum_congr rfl
      intro e he
      by_cases eg : e ∈ P.edges g
      · rw [ite_eq_left eg]
        exact (P.share_once (Ne.symm ne) eg (mem_inter.mp he).2).symm
      rw [ite_eq_right eg]
      rw [P.mem_edges] at eg
      omega

omit [Fintype V] in
theorem free_support {f : F} (cf : G.Circuit (P.edges f)) :
    (P.freeEdges ∩ P.edges f).card = P.freeLength f := by
  have eq : ∑ e ∈ P.freeEdges ∩ P.edges f, P.uses f e = P.freeLength f := by
    apply sum_subset inter_subset_left
    intro e he m
    have no : e ∉ P.edges f := fun p => m (mem_inter.mpr ⟨he,p⟩)
    rw [P.mem_edges] at no
    omega
  rw [← eq]
  have same : ∑ e ∈ P.freeEdges ∩ P.edges f, P.uses f e =
      ∑ _e ∈ P.freeEdges ∩ P.edges f, 1 := sum_congr rfl fun e m => P.simple_uses cf e (mem_inter.mp m).2
  rw [same]
  simp

theorem perM_sum (H : G.Sparse 16) {f : F} (m : f ∈ P.activeM) :
    ∑ g ∈ P.large, P.perM f g = 8 := by
  obtain ⟨_,mix,L,_⟩ := P.activeM_facts H m
  have lf := mix.1
  have cf := P.short_circuit H (f := f) (by omega)
  have eq : ∑ g ∈ P.large, P.perM f g = ∑ g ∈ P.large,
        ∑ e ∈ P.freeEdges ∩ P.edges f, if f = g then 0 else P.uses g e := by
    apply sum_congr rfl
    intro g _
    by_cases ne : f = g
    · simp [perM,ne]
    simpa only [perM,ite_eq_right ne] using P.relay_weight ne
  rw [eq,sum_comm]
  calc
    _ = ∑ _e ∈ P.freeEdges ∩ P.edges f, 1 := by
      apply sum_congr rfl
      intro e he
      obtain ⟨free,ef⟩ := mem_inter.mp he
      have all : ∑ g ∈ P.large, P.uses g e = 2 := by
        rw [← P.twice e]
        apply sum_subset (subset_univ _)
        intro g _ out
        by_contra bad
        have sg := P.long_side (P.mem_edges.mpr (show 0 < P.uses g e by omega)) free
        exact out (mem_filter.mpr ⟨mem_univ _,sg⟩)
      have only : ∑ g ∈ P.large, (if f = g then P.uses g e else 0) = 1 := by
        rw [sum_eq_single_of_mem f (show f ∈ P.large from (mem_filter.mp m).1)]
        · simp [P.simple_uses cf e ef]
        intro i _ ne
        simp [Ne.symm ne]
      have total : (∑ g ∈ P.large, if f = g then 0 else P.uses g e) +
          (∑ g ∈ P.large, if f = g then P.uses g e else 0) = 2 := by
        rw [← sum_add_distrib,← all]
        apply sum_congr rfl
        intro g _
        split <;> omega
      omega
    _ = _ := by simp [P.free_support cf,L]

theorem paid_bound (g : F) : P.paidToM g ≤ P.freeLength g := by
  let xs := P.activeM.erase g
  have eq : P.paidToM g = ∑ f ∈ xs, (P.relay f g).card := by
    have move : ∑ f ∈ xs, P.perM f g = P.paidToM g := by
      apply sum_subset (erase_subset _ _)
      intro f hf no
      have ne : f = g := Classical.byContradiction fun h => no (mem_erase.mpr ⟨h,hf⟩)
      simp [perM,ne]
    rw [← move]
    exact sum_congr rfl fun f m => ite_eq_right (mem_erase.mp m).1
  have dis : (xs : Set F).PairwiseDisjoint (fun f => P.relay f g) := by
    intro a ha b hb ne
    apply disjoint_left.mpr
    intro e ea eb
    obtain ⟨em,gm⟩ := mem_inter.mp (mem_inter.mp ea).2
    exact P.no_three ne (mem_erase.mp ha).1 (mem_erase.mp hb).1 em
      (mem_inter.mp (mem_inter.mp eb).2).1 gm
  have common : xs.biUnion (fun f => P.relay f g) ⊆ P.freeEdges ∩ P.edges g := by
    intro e h
    obtain ⟨_,_,he⟩ := mem_biUnion.mp h
    exact mem_inter.mpr ⟨(mem_inter.mp he).1,(mem_inter.mp (mem_inter.mp he).2).2⟩
  rw [eq,← card_biUnion dis]
  apply le_trans (card_le_card common)
  calc
    _ = ∑ _e ∈ P.freeEdges ∩ P.edges g, 1 := by simp
    _ ≤ ∑ e ∈ P.freeEdges ∩ P.edges g, P.uses g e :=
      sum_le_sum fun _ h => P.mem_edges.mp (mem_inter.mp h).2
    _ ≤ _ := sum_le_sum_of_subset inter_subset_left

theorem pay_if (H : G.Sparse 16) {g : F} (pos : 0 < P.paidToM g) :
    2*P.deficit g + P.paidToM g ≤ 0 := by
  have ex : ∃ f ∈ P.activeM, f ≠ g ∧ (P.relay f g).Nonempty := by
    by_contra no
    have eq : P.paidToM g = 0 := by
      apply sum_eq_zero
      intro f hf
      unfold perM
      split
      · rfl
      · rename_i n
        exact card_eq_zero.mpr (not_nonempty_iff_eq_empty.mp (fun h => no ⟨f,hf,n,h⟩))
    omega
  obtain ⟨f,hf,ne,nz⟩ := ex
  have := P.mixed_pay H hf ne nz
  have := P.paid_bound g
  omega

theorem transfer_M (H : G.Sparse 16) :
    ∑ f ∈ P.large, P.receivedM f = ∑ g ∈ P.large, (P.paidToM g : ℤ) := by
  have eq : ∑ f ∈ P.large, P.receivedM f = ∑ _f ∈ P.activeM, (8:ℤ) := by
    have cut : P.large.filter (fun f => f ∈ P.activeM) = P.activeM := by
      ext f
      exact ⟨fun h => (mem_filter.mp h).2,fun h => mem_filter.mpr ⟨(mem_filter.mp h).1,h⟩⟩
    unfold receivedM
    rw [← sum_filter,cut]
  rw [eq]
  unfold paidToM
  simp only [Nat.cast_sum]
  rw [sum_comm (s := P.large) (t := P.activeM)]
  apply sum_congr rfl
  intro f hf
  rw [← Nat.cast_sum,P.perM_sum H hf]
  norm_num

theorem ma_local (H : G.Sparse 16) (f : F) (hf : f ∈ P.large) (clear : f ∉ P.activeA) :
    2*P.deficit f+P.paidToM f ≤
      12*(∑ v, if P.direct v f then (1:ℤ) else 0) + P.receivedM f := by
  have nonneg : 0 ≤ ∑ v, if P.direct v f then (1:ℤ) else 0 :=
    sum_nonneg fun _ _ => by split <;> omega
  have pos : 0 ≤ P.receivedM f := by unfold receivedM; split <;> omega
  by_cases nz : 0 < P.paidToM f
  · have := P.pay_if H nz
    omega
  by_cases active : P.active f
  · rcases (P.active_pattern H active).2 with m|a
    · have me : f ∈ P.activeM := mem_filter.mpr ⟨hf,active,m⟩
      have d := (P.activeM_facts H me).2.2.2
      have r : P.receivedM f = 8 := ite_eq_left me
      omega
    exact False.elim (clear (mem_filter.mpr ⟨hf,active,a⟩))
  have := P.direct_fee H f hf active
  omega

theorem without_activeA (H : G.Sparse 16) (occupied : G.supp univ = univ)
    (clear : P.activeA = ∅) :
    Surface.Endpoints (Fintype.card V : ℤ) (Fintype.card E : ℤ)
      ((Fintype.card V : ℤ)-Fintype.card E+Fintype.card F)
      (G.copies 2 8 8) (G.copies 2 6 10) (G.copies 4 6 8) := by
  apply P.funded H occupied
  have all : ∑ f ∈ P.large, (2*P.deficit f+P.paidToM f) ≤
        ∑ f ∈ P.large, (12*(∑ v, if P.direct v f then (1:ℤ) else 0) + P.receivedM f) :=
    sum_le_sum fun f h => P.ma_local H f h (by simp [clear])
  rw [sum_add_distrib,sum_add_distrib,← mul_sum,← mul_sum,P.transfer_M H] at all
  have := P.direct_sum H occupied
  omega



end Surface.Graph.Polygonal
end

-- SurfaceA.lean
section

namespace Surface.Graph.Polygonal

open Finset
set_option maxHeartbeats 2200000
variable {V E F : Type} [DecidableEq V] [DecidableEq E] [DecidableEq F]
  [Fintype V] [Fintype E] [Fintype F] {G : Graph V E} (P : G.Polygonal F)

omit [Fintype V] in
theorem other_face {f : F} {e : E} (cf : G.Circuit (P.edges f)) (ef : e ∈ P.edges f) :
    ∃ g, f ≠ g ∧ e ∈ P.edges g := by
  by_contra bad
  have total := P.twice e
  rw [sum_eq_single_of_mem f (mem_univ _),P.simple_uses cf e ef] at total
  · contradiction
  intro g _ ne
  by_contra nz
  exact bad ⟨g,Ne.symm ne,P.mem_edges.mpr (by omega)⟩

omit [Fintype V] in
theorem sum_hits (f : F) (a : ℕ) :
    ∑ g ∈ P.hits f a, (P.edges f ∩ P.edges g).card = P.sideTotal f a := by
  apply sum_subset (filter_subset _ _)
  intro i hi no
  exact card_eq_zero.mpr (not_nonempty_iff_eq_empty.mp
    (fun h => no (mem_filter.mpr ⟨hi,h⟩)))

omit [Fintype V] in
theorem low_hits (f : F) (a : ℕ) :
    ∑ g ∈ P.hits f a, (P.commonLow f g).card = P.lowTotal f a := by
  apply sum_subset (filter_subset _ _)
  intro i hi no
  by_contra bad
  obtain ⟨v,hv⟩ := card_pos.mp (show 0 < (P.commonLow f i).card by omega)
  have n := P.commonLow_deg _ hv
  have high := (G.positive_iff _ _).mp (show 0 < G.deg (P.edges f ∩ P.edges i) v by omega)
  obtain ⟨e,he,_⟩ := (G.mem_supp _ _).mp high
  exact no (mem_filter.mpr ⟨hi,e,he⟩)

theorem activeA_facts {f : F} (H : G.Sparse 16) (ha : f ∈ P.activeA) :
    P.active f ∧ P.len f = 14 ∧ P.freeLength f = 2 ∧ P.deficit f = 6 ∧
      (P.hits f 6).card = 0 ∧ (P.hits f 8).card = 2 ∧
      (P.hits f 10).card = 1 ∧ P.sideTotal f 10 = 4 ∧ P.lowTotal f 10 = 3 := by
  obtain ⟨lf,a,p⟩ := mem_filter.mp ha
  obtain ⟨len,_⟩ := P.active_pattern H a
  have n := a.2.1
  have eq : P.deficit f = 6 := by
    have z := P.only_two H f lf
    have no : P.pattern f ≠ profileM := by rw [p]; decide
    rcases z with z | ⟨_,t | t⟩
    · exact (not_lt_of_ge z n).elim
    · exact (no t.1).elim
    · exact t.2
  refine ⟨a,len,?_,eq,?_⟩ <;>
    simp only [pattern,profileA,Pattern14.mk.injEq,Prod.mk.injEq] at p <;> omega

theorem activeA_decagon {f : F} (H : G.Sparse 16) (ha : f ∈ P.activeA) :
    ∃ d, P.hits f 10 = {d} ∧ P.len d = 10 ∧ (P.edges f ∩ P.edges d).card = 4 ∧
      (P.commonLow f d).card = 3 := by
  obtain ⟨_,_,_,_,_,_,one,j,D⟩ := P.activeA_facts H ha
  obtain ⟨d,hd⟩ := card_eq_one.mp one
  have dm : d ∈ P.hits f 10 := by simp [hd]
  rw [← P.sum_hits,hd,sum_singleton] at j
  rw [← P.low_hits,hd,sum_singleton] at D
  exact ⟨d,hd,(mem_filter.mp (mem_filter.mp dm).1).2,j,D⟩

theorem activeA_octagon (H : G.Sparse 16) {f o : F} (ha : f ∈ P.activeA)
    (h : P.touches f o) : P.len o = 8 ∧ (P.edges f ∩ P.edges o).card = 4 := by
  obtain ⟨a,_,_,_,zero,_⟩ := P.activeA_facts H ha
  have no : P.len o ≠ 6 := by
    intro eq
    have pos : 0 < (P.hits f 6).card := card_pos.mpr
      ⟨o,mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,eq⟩,h.2⟩⟩
    omega
  have := P.size_cases o
  have := h.1
  have := P.tight_size H (P.active_tight H a) h
  omega

/-- The two free sides of an active A belong to the same second long face.
This face sees both octagons, even if its own walk is not simple. -/
theorem activeA_partner (H : G.Sparse 16) {f : F} (ha : f ∈ P.activeA) :
    ∃ g, 12 ≤ P.len g ∧ f ≠ g ∧ 2 ≤ (P.edges f ∩ P.edges g).card ∧
      ∃ o p, o ≠ p ∧ P.hits f 8 = {o,p} ∧ P.touches f o ∧ P.touches f p ∧
        P.touches g o ∧ P.touches g p := by
  obtain ⟨a,len,L,_,_,count,_⟩ := P.activeA_facts H ha
  have cf := P.short_circuit H (f := f) (by omega)
  obtain ⟨e,m⟩ := card_pos.mp (show 0 < (P.freeEdges ∩ P.edges f).card by
    rw [P.free_support cf,L]; decide)
  obtain ⟨free,ef⟩ := mem_inter.mp m
  obtain ⟨g,fg,eg⟩ := P.other_face cf ef
  have lg := P.long_side eg free
  have nz : (P.relay f g).Nonempty := ⟨e,mem_inter.mpr ⟨free,mem_inter.mpr ⟨ef,eg⟩⟩⟩
  obtain ⟨o,p,op,fo,fp,go,gp,x⟩ := P.relay_needs_two H a fg nz
  have so := (P.activeA_octagon H ha fo).1
  have sp := (P.activeA_octagon H ha fp).1
  have le : (P.relay f g).card ≤ (P.edges f ∩ P.edges g).card := card_le_card inter_subset_right
  refine ⟨g,lg,fg,by omega,o,p,op,?_,fo,fp,go,gp⟩
  symm
  apply eq_of_subset_of_card_le
  · intro i hi
    rcases mem_insert.mp hi with h|h
    · subst i
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,so⟩,fo.2⟩
    rw [mem_singleton] at h
    subst i
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,sp⟩,fp.2⟩
  simp [count,op]

theorem activeA_full (H : G.Sparse 16) {f g o : F} (ha : f ∈ P.activeA)
    (fg : f ≠ g) (long : 12 ≤ P.len g) (fo : P.touches f o)
    (four : (P.edges g ∩ P.edges o).card = 4) :
    2 ≤ (P.edges f ∩ P.edges g).card ∧
      ∃ p q, p ≠ q ∧ P.touches f p ∧ P.touches f q ∧ P.touches g p ∧ P.touches g q := by
  obtain ⟨k,lk,fk,size,p,q,ne,hits,fp,fq,kp,kq⟩ := P.activeA_partner H ha
  obtain ⟨lo,sz⟩ := P.activeA_octagon H ha fo
  have om : o ∈ P.hits f 8 := mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,lo⟩,fo.2⟩
  have ko : P.touches k o := by
    rw [hits,mem_insert,mem_singleton] at om
    rcases om with rfl|rfl <;> assumption
  have lf := (P.activeA_facts H ha).2.1
  have nf : o ≠ f := by intro h; subst o; omega
  have ng : o ≠ g := by intro h; subst o; omega
  have nk : o ≠ k := by intro h; subst o; omega
  have dis := P.different_contacts nf ng fg (Subset.rfl) (Subset.rfl)
  have co := P.simple_length (P.short_circuit H (f := o) (by omega))
  have eq : (P.edges o ∩ P.edges f) ∪ (P.edges o ∩ P.edges g) = P.edges o := by
    apply eq_of_subset_of_card_le (union_subset inter_subset_left inter_subset_left)
    rw [card_union_eq_card_add_card.mpr dis,inter_comm (P.edges o) (P.edges f),
      inter_comm (P.edges o) (P.edges g)]
    omega
  have kg : k = g := by
    by_contra n
    obtain ⟨e,m⟩ := ko.2
    obtain ⟨ek,eo⟩ := mem_inter.mp m
    have h := eo
    rw [← eq] at h
    rcases mem_union.mp h with a|a
    · exact P.no_three nf nk fk eo (mem_inter.mp a).2 ek
    exact P.no_three nk ng n eo ek (mem_inter.mp a).2
  subst k
  exact ⟨size,p,q,ne,fp,fq,kp,kq⟩

theorem activeA_exclusion (H : G.Sparse 16) {f g o : F} (ha : f ∈ P.activeA)
    (fg : f ≠ g) (long : 12 ≤ P.len g) (fo : P.touches f o)
    (four : (P.edges g ∩ P.edges o).card = 4) :
    2 ≤ (P.hits g 8).card ∧
      ¬ (P.len g = 14 ∧ P.sideTotal g 8 = 4*(P.hits g 8).card) := by
  obtain ⟨size,p,q,pq,fp,fq,gp,gq⟩ := P.activeA_full H ha fg long fo four
  obtain ⟨sp,fp4⟩ := P.activeA_octagon H ha fp
  obtain ⟨sq,fq4⟩ := P.activeA_octagon H ha fq
  constructor
  · have v := P.same_length_pair gp gq pq (sp.trans sq.symm)
    rwa [sp] at v
  rintro ⟨lg,full⟩
  have lf := (P.activeA_facts H ha).2.1
  have gp4 := P.saturated_contact H lg gp.2 (by omega : P.len p ≤ 10) (by rw [sp]; exact full)
  have gq4 := P.saturated_contact H lg gq.2 (by omega : P.len q ≤ 10) (by rw [sq]; exact full)
  have pi := P.octagon_xor H lf lg fg sp fp4 (by omega)
  have qi := P.octagon_xor H lf lg fg sq fq4 (by omega)
  have dis := P.short_disjoint H (by omega : P.len p ≤ 8) (by omega : P.len q ≤ 10) pq
  have cp := P.short_circuit H (f := p) (by omega)
  have cq := P.short_circuit H (f := q) (by omega)
  have cf := P.short_circuit H (f := f) (by omega)
  have cg := P.short_circuit H (f := g) (by omega)
  obtain ⟨d,_,sd,j,_⟩ := P.activeA_decagon H ha
  have cd := P.short_circuit H (f := d) (by omega)
  have closed := cp.closed.xor cq.closed
  rw [Graph.xorEdges,disjoint_iff_inter_eq_empty.mp dis,sdiff_empty] at closed
  have total : (P.edges p ∪ P.edges q).card = 16 := by
    have := P.simple_length cp
    have := P.simple_length cq
    rw [card_union_eq_card_add_card.mpr dis]
    omega
  have dp : p ≠ d := by intro h; subst p; omega
  have dq : q ≠ d := by intro h; subst q; omega
  have dd : Disjoint (P.edges d) (P.edges p ∪ P.edges q) := by
    exact disjoint_union_right.mpr
      ⟨(P.short_disjoint H (by omega) (by omega) dp).symm,
        (P.short_disjoint H (by omega) (by omega) dq).symm⟩
  have sub := union_subset pi qi
  have := P.simple_length cf
  have := P.simple_length cg
  have := P.simple_length cd
  have := Graph.xor_small (P.edges f) (P.edges g)
  have left := card_sdiff_add_card_eq_card sub
  let R := Graph.xorEdges (P.edges f) (P.edges g) \ (P.edges p ∪ P.edges q)
  have small : (R ∩ P.edges d).card ≤ R.card := card_le_card inter_subset_left
  have lower : 4 ≤ (R ∩ P.edges d).card := by
    unfold R
    rw [Graph.remains dd,P.overlap_xor lf lg fg (by omega : P.len d ≤ 10)]
    omega
  unfold R at small lower
  exact Graph.short_closing H cd cf cg closed sub (by omega) (by omega) (by omega)

theorem octagon_uniqueness (H : G.Sparse 16) {f g o : F}
    (ha : f ∈ P.activeA) (hb : g ∈ P.activeA)
    (fo : P.touches f o) (go : P.touches g o) : f = g := by
  by_contra ne
  have a := (P.activeA_facts H hb).1
  have lg := (P.activeA_facts H hb).2.1
  have full := (P.active_tight H a).2.2.2.2.2
  exact (P.activeA_exclusion H ha ne (by omega) fo (P.activeA_octagon H hb go).2).2 ⟨lg,full⟩



end Surface.Graph.Polygonal
end

-- SurfaceHinge.lean
section

namespace Surface.Graph.Polygonal
open Finset
set_option maxHeartbeats 2500000
variable {V E F : Type} [DecidableEq V] [DecidableEq E] [DecidableEq F]
  [Fintype V] [Fintype E] [Fintype F] {G : Graph V E} (P : G.Polygonal F)

def front (f d : F) := (G.supp (P.edges f ∩ P.edges d)).filter
    (fun v => G.deg (P.edges f ∩ P.edges d) v = 1)

omit [Fintype V] in
theorem front_data {f d : F} {v : V} (m : v ∈ P.front f d) :
    3 ≤ G.deg univ v ∧ ∃ e ∈ P.edges f, e ∉ P.edges d ∧ v ∈ G.ends e := by
  obtain ⟨hv,one⟩ := mem_filter.mp m
  have vf : v ∈ G.supp (P.edges f) := G.supp_mono inter_subset_left hv
  have vd : v ∈ G.supp (P.edges d) := G.supp_mono inter_subset_right hv
  have low := P.lower f v vf
  have big := low.trans (G.deg_mono (subset_univ _) v)
  constructor
  · by_contra no
    have cm : v ∈ P.commonLow f d := mem_filter.mpr ⟨mem_inter.mpr ⟨vf,vd⟩,by omega⟩
    have := P.commonLow_deg _ cm
    omega
  have old : ¬ G.edgeStar (P.edges f) v ⊆ G.edgeStar (P.edges f ∩ P.edges d) v := by
    intro z
    have size : G.deg (P.edges f) v ≤ G.deg (P.edges f ∩ P.edges d) v := card_le_card z
    omega
  obtain ⟨e,he⟩ := sdiff_nonempty.mpr old
  obtain ⟨m,n⟩ := mem_sdiff.mp he
  obtain ⟨ef,ve⟩ := mem_filter.mp m
  exact ⟨e,ef,fun eg => n (mem_filter.mpr ⟨mem_inter.mpr ⟨ef,eg⟩,ve⟩),ve⟩

omit [Fintype V] in
theorem front_two (H : G.Sparse 16) {f d : F}
    (ld : P.len d = 10) (nz : 0 < (P.edges f ∩ P.edges d).card)
    (lim : (P.edges f ∩ P.edges d).card < 10) : 2 ≤ (P.front f d).card := by
  have cd := P.short_circuit H (f := d) (by omega)
  have sz := P.simple_length cd
  apply P.front_many cd _ (card_pos.mp nz)
  refine ⟨inter_subset_right,?_⟩
  intro sub
  have := card_le_card sub
  omega

theorem front_core {f d : F} {v : V} (hd : P.hits f 10 = {d})
    (zero : P.extra f = 0) (m : v ∈ P.front f d) : v ∈ P.core := by
  by_contra out
  obtain ⟨high,e,ef,ne,ve⟩ := P.front_data m
  have free := P.unique_decagon hd out ve ef ne
  have sp : v ∈ P.spareVertices := mem_filter.mpr ⟨mem_univ _,out,high⟩
  have b := P.extra_lower f {v} (singleton_subset_iff.mpr sp)
  rw [sum_singleton] at b
  have n := (G.positive_iff _ _).mpr (show v ∈ G.supp (P.freeEdges ∩ P.edges f) from
    (G.mem_supp _ _).mpr ⟨e,mem_inter.mpr ⟨free,ef⟩,ve⟩)
  omega

omit [Fintype V] in
theorem decagon_core_unique (H : G.Sparse 16) {o d : F} {v w : V}
    (lo : P.len o ≤ 8) (ld : P.len d = 10)
    (vo : v ∈ G.supp (P.edges o)) (vd : v ∈ G.supp (P.edges d))
    (wo : w ∈ G.supp (P.edges o)) (wd : w ∈ G.supp (P.edges d)) : v = w := by
  by_contra ne
  have co := P.short_circuit H (f := o) (by omega)
  have cd := P.short_circuit H (f := d) (by omega)
  have od : o ≠ d := by intro eq; subst o; omega
  have n := P.distinct H (by omega : P.len o ≤ 16) (by omega : P.len d ≤ 16) od
  have span := (Graph.pair_span H co cd n ⟨v,mem_inter.mpr ⟨vo,vd⟩⟩).2.2.1
  have := P.simple_length co
  have := P.simple_length cd
  have two : 1 < (G.supp (P.edges o) ∩ G.supp (P.edges d)).card :=
    one_lt_card.mpr ⟨v,mem_inter.mpr ⟨vo,vd⟩,w,mem_inter.mpr ⟨wo,wd⟩,ne⟩
  omega

structure Hinge (f g o d : F) (v : V) : Prop where
  active : f ∈ P.activeA
  sole : P.hits f 10 = {d}
  small : P.len d = 10
  long : 12 ≤ P.len g
  distinct : f ≠ g
  first : P.touches f o
  next : P.touches g o
  turn : v ∈ P.front f d
  oct : v ∈ G.supp (P.edges o)
  other : v ∈ G.supp (P.edges g ∩ P.edges d)

theorem hinge_exists (H : G.Sparse 16) {f d : F} {v : V} (ha : f ∈ P.activeA)
    (hd : P.hits f 10 = {d}) (ld : P.len d = 10) (m : v ∈ P.front f d) :
    ∃ g o, P.Hinge f g o d v := by
  obtain ⟨a,lf,_,_⟩ := P.activeA_facts H ha
  have tight := P.active_tight H a
  have vc := P.front_core hd tight.2.2.1 m
  obtain ⟨e,em,ve⟩ := (G.mem_supp _ _).mp (mem_filter.mp m).1
  obtain ⟨ef,ed⟩ := mem_inter.mp em
  have vd := (G.mem_supp _ _).mpr ⟨e,ed,ve⟩
  have vf := (G.mem_supp _ _).mpr ⟨e,ef,ve⟩
  have border := P.no_small_across H ld ed ve vc
  obtain ⟨o,fo,cross⟩ := P.short_touch H tight ef (mem_sdiff.mp border).1
  obtain ⟨x,ex,_,_,ix,_⟩ := G.cross_ends cross
  have vx : x ∈ G.supp (P.edges o) := (G.mem_ball _ _ _).mp ix
  have cx : x ∈ P.core := mem_biUnion.mpr ⟨o,mem_filter.mpr ⟨mem_univ _,fo.1⟩,vx⟩
  have one : (G.ends e ∩ P.core).card = 1 := (mem_filter.mp (mem_sdiff.mp border).1).2
  have same : v = x := by
    by_contra ne
    have lt : 1 < (G.ends e ∩ P.core).card := one_lt_card.mpr
      ⟨v,mem_inter.mpr ⟨ve,vc⟩,x,mem_inter.mpr ⟨ex,cx⟩,ne⟩
    omega
  subst x
  have lo := fo.1
  obtain ⟨t,ht,vt⟩ := P.tight_adj H tight fo vf vx
  obtain ⟨tf,ot⟩ := mem_inter.mp ht
  have high := (P.active_low a lo ht vt).1
  have od : o ≠ d := by intro eq; subst o; omega
  have dis := P.short_disjoint H lo ld.le od
  have cf := P.short_circuit H (f := f) (by omega)
  have co := P.short_circuit H (f := o) (by omega)
  have cd := P.short_circuit H (f := d) (by omega)
  have et : e ≠ t := by intro eq; subst t; exact disjoint_left.mp dis ot ed
  have star : G.edgeStar (P.edges f) v = {e,t} := by
    symm
    apply eq_of_subset_of_card_le
    · intro i hi
      simp at hi
      rcases hi with rfl|rfl
      · exact mem_filter.mpr ⟨ef,ve⟩
      exact mem_filter.mpr ⟨tf,vt⟩
    have c : (G.edgeStar (P.edges f) v).card = 2 := cf.regular v vf
    simp [c,et]
  have more : ¬ G.edgeStar (P.edges o) v ⊆ {t} := by
    intro sub
    have n : G.deg (P.edges o) v ≤ ({t} : Finset E).card := card_le_card sub
    rw [card_singleton,co.regular _ vx] at n
    omega
  obtain ⟨u,um⟩ := sdiff_nonempty.mpr more
  obtain ⟨mem,neq⟩ := mem_sdiff.mp um
  obtain ⟨uo,vu⟩ := mem_filter.mp mem
  have un : u ≠ t := fun h => neq (mem_singleton.mpr h)
  have eu : e ≠ u := by intro h; subst u; exact disjoint_left.mp dis uo ed
  have out : u ∉ P.edges f := by
    intro m'
    have h : u ∈ G.edgeStar (P.edges f) v := mem_filter.mpr ⟨m',vu⟩
    simp [star,un,Ne.symm eu] at h
  obtain ⟨g,og,ug⟩ := P.other_face co uo
  have fg : f ≠ g := by intro h; subst g; exact out ug
  have lg := P.short_neighbors H lo og ⟨u,mem_inter.mpr ⟨uo,ug⟩⟩
  refine ⟨g,o,ha,hd,ld,lg,fg,fo,⟨lo,u,mem_inter.mpr ⟨ug,uo⟩⟩,m,vx,?_⟩
  have dom : G.edgeStar univ v = G.edgeStar (P.edges o) v ∪ G.edgeStar (P.edges d) v := by
    symm
    apply eq_of_subset_of_card_le
    · intro i hi
      rcases mem_union.mp hi with h|h <;> exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp h).2⟩
    have sep : Disjoint (G.edgeStar (P.edges o) v) (G.edgeStar (P.edges d) v) :=
      disjoint_left.mpr fun _ h k => disjoint_left.mp dis (mem_filter.mp h).1 (mem_filter.mp k).1
    rw [card_union_eq_card_add_card.mpr sep]
    change G.deg univ v ≤ G.deg (P.edges o) v + G.deg (P.edges d) v
    rw [co.regular v vx,cd.regular v vd]
    exact high
  have vg := (G.mem_supp _ _).mpr ⟨u,ug,vu⟩
  have full : G.edgeStar (P.edges o) v = {u,t} := by
    symm
    apply eq_of_subset_of_card_le
    · intro i hi
      simp at hi
      rcases hi with rfl|rfl
      · exact mem
      exact mem_filter.mpr ⟨ot,vt⟩
    have c : (G.edgeStar (P.edges o) v).card = 2 := co.regular v vx
    simp [c,un]
  have m2 : ¬ G.edgeStar (P.edges g) v ⊆ {u} := by
    intro sub
    have n : G.deg (P.edges g) v ≤ ({u} : Finset E).card := card_le_card sub
    rw [card_singleton] at n
    have := P.lower g v vg
    omega
  obtain ⟨w,wm⟩ := sdiff_nonempty.mpr m2
  obtain ⟨mm,wn⟩ := mem_sdiff.mp wm
  obtain ⟨wg,vw⟩ := mem_filter.mp mm
  have ws : w ∈ G.edgeStar univ v := mem_filter.mpr ⟨mem_univ _,vw⟩
  rw [dom] at ws
  rcases mem_union.mp ws with wo|wd
  · rw [full,mem_insert] at wo
    rcases wo with wu|wt
    · exact False.elim (wn (mem_singleton.mpr wu))
    rw [mem_singleton] at wt
    subst w
    have of' : o ≠ f := by intro h; subst o; omega
    exact False.elim (P.no_three of' og fg ot tf wg)
  exact (G.mem_supp _ _).mpr ⟨w,mem_inter.mpr ⟨wg,(mem_filter.mp wd).1⟩,vw⟩

theorem two_hinges (H : G.Sparse 16) {f : F} (ha : f ∈ P.activeA) :
    ∃ d g o v k p w, P.Hinge f g o d v ∧ P.Hinge f k p d w ∧ v ≠ w := by
  obtain ⟨d,hd,ld,j,_⟩ := P.activeA_decagon H ha
  obtain ⟨v,hv,w,hw,ne⟩ := one_lt_card.mp (P.front_two H ld (by omega :
    0 < (P.edges f ∩ P.edges d).card) (by omega))
  obtain ⟨g,o,m⟩ := P.hinge_exists H ha hd ld hv
  obtain ⟨k,p,n⟩ := P.hinge_exists H ha hd ld hw
  exact ⟨d,g,o,v,k,p,w,m,n,ne⟩



end Surface.Graph.Polygonal
end

-- SurfaceSectors.lean
section

namespace Surface.Graph.Polygonal
open Finset
set_option maxHeartbeats 2100000

variable {V E F : Type} [DecidableEq V] [DecidableEq E] [DecidableEq F]
  [Fintype V] [Fintype E] [Fintype F] {G : Graph V E} (P : G.Polygonal F)

omit [Fintype V] in
theorem front_of_extra (H : G.Sparse 16) {d f : F} (ld : P.len d = 10)
    {v : V} (m : v ∈ G.supp (P.edges f ∩ P.edges d))
    {e : E} (ed : e ∈ P.edges d) (nf : e ∉ P.edges f) (ve : v ∈ G.ends e) :
    v ∈ P.front f d := by
  have cd := P.short_circuit H (f := d) (by omega)
  have vd := (G.mem_supp _ _).mpr ⟨e,ed,ve⟩
  have extra : v ∈ G.supp (P.edges d \ (P.edges f ∩ P.edges d)) := (G.mem_supp _ _).mpr
    ⟨e,mem_sdiff.mpr ⟨ed,fun a => nf (mem_inter.mp a).1⟩,ve⟩
  have h := G.deg_strict inter_subset_right extra
  have := cd.regular _ vd
  have := (G.positive_iff _ _).mpr m
  exact mem_filter.mpr ⟨m,by omega⟩

omit [Fintype V] in
theorem separate_d {d f g : F} (ld : P.len d = 10)
    (lf : 12 ≤ P.len f) (lg : 12 ≤ P.len g) (ne : f ≠ g) :
    Disjoint (P.edges f ∩ P.edges d) (P.edges g ∩ P.edges d) := by
  apply disjoint_left.mpr
  intro e a b
  have fd : f ≠ d := by intro eq; subst d; omega
  have gd : g ≠ d := by intro eq; subst d; omega
  exact P.no_three ne fd gd (mem_inter.mp a).1 (mem_inter.mp b).1 (mem_inter.mp a).2

omit [Fintype V] in
theorem front_shared (H : G.Sparse 16) {d f g : F} (ld : P.len d = 10)
    (lf : 12 ≤ P.len f) (lg : 12 ≤ P.len g) (ne : f ≠ g)
    {v : V} (m : v ∈ G.supp (P.edges f ∩ P.edges d))
    (n : v ∈ G.supp (P.edges g ∩ P.edges d)) : v ∈ P.front f d := by
  obtain ⟨e,h,ve⟩ := (G.mem_supp _ _).mp n
  have ed := (mem_inter.mp h).2
  exact P.front_of_extra H ld m ed (fun ef =>
    disjoint_left.mp (P.separate_d ld lf lg ne) (mem_inter.mpr ⟨ef,ed⟩) h) ve

theorem active_interval (H : G.Sparse 16) {f d : F} (ha : f ∈ P.activeA)
    (hd : P.hits f 10 = {d}) :
    (P.edges f ∩ P.edges d).card = 4 ∧ (P.commonLow f d).card = 3 := by
  obtain ⟨_,_,_,_,_,_,_,j,D⟩ := P.activeA_facts H ha
  rw [← P.sum_hits,hd,sum_singleton] at j
  rw [← P.low_hits,hd,sum_singleton] at D
  exact ⟨j,D⟩

omit [Fintype V] in
theorem support_price (f d : F) :
    (G.supp (P.edges f ∩ P.edges d)).card + (P.commonLow f d).card ≤
      2*(P.edges f ∩ P.edges d).card := by
  let A := P.edges f ∩ P.edges d
  let W := P.commonLow f d
  have low (v) (hv : v ∈ G.supp A) :
      1 + (if v ∈ W then 1 else 0) ≤ G.deg A v := by
    split
    · exact P.commonLow_deg _ (by assumption)
    · exact (G.positive_iff _ _).mpr hv
  have h := sum_le_sum low
  rw [G.handshake,sum_add_distrib] at h
  have ws : W ⊆ G.supp A := fun v m => (G.positive_iff A v).mp
    ((show 0 < 2 by decide).trans_le (P.commonLow_deg _ m))
  have filt : (G.supp A).filter (fun v => v ∈ W) = W := by
    ext v
    exact ⟨fun he => (mem_filter.mp he).2,fun he => mem_filter.mpr ⟨ws he,he⟩⟩
  simpa only [← sum_filter,filt,sum_const,smul_eq_mul,Nat.cast_id,mul_one] using h

theorem active_interval_size (H : G.Sparse 16) {f d : F} (ha : f ∈ P.activeA)
    (hd : P.hits f 10 = {d}) (ld : P.len d = 10) :
    (G.supp (P.edges f ∩ P.edges d)).card = 5 := by
  obtain ⟨n,l⟩ := P.active_interval H ha hd
  have cd := P.short_circuit H (f := d) (by omega)
  have sz := P.simple_length cd
  have sub : P.edges f ∩ P.edges d ⊂ P.edges d :=
    ⟨inter_subset_right,fun h => by have := card_le_card h; omega⟩
  have := cd.forest sub (card_pos.mp (by omega))
  have := P.support_price f d
  omega

/-- Two active four-edge intervals cannot lie on a single decagon.
They have five vertices each. A shared vertex would identify their
octagons. Otherwise a leftover side joins two core vertices. -/
theorem decagon_uniqueness (H : G.Sparse 16) {d f g : F}
    (ha : f ∈ P.activeA) (hb : g ∈ P.activeA) (ld : P.len d = 10)
    (hd : P.hits f 10 = {d}) (he : P.hits g 10 = {d}) : f = g := by
  by_contra ne
  obtain ⟨a,lf,_⟩ := P.activeA_facts H ha
  obtain ⟨b,lg,_⟩ := P.activeA_facts H hb
  have fl : 12 ≤ P.len f := by omega
  have gl : 12 ≤ P.len g := by omega
  let R := P.edges f ∩ P.edges d
  let S := P.edges g ∩ P.edges d
  have cd := P.short_circuit H (f := d) (by omega)
  have sz := P.simple_length cd
  have common : Disjoint (G.supp R) (G.supp S) := by
    apply disjoint_left.mpr
    intro v x y
    have f1 := P.front_shared H ld fl gl ne x y
    have g1 := P.front_shared H ld gl fl (Ne.symm ne) y x
    obtain ⟨k,o,t⟩ := P.hinge_exists H ha hd ld f1
    obtain ⟨r,p,u⟩ := P.hinge_exists H hb he ld g1
    have op := P.unique_core H t.first.1 u.first.1 t.oct u.oct
    subst p
    exact ne (P.octagon_uniqueness H ha hb t.first u.first)
  have r : (G.supp R).card = 5 := P.active_interval_size H ha hd ld
  have s : (G.supp S).card = 5 := P.active_interval_size H hb he ld
  have cover : G.supp R ∪ G.supp S = G.supp (P.edges d) := by
    apply eq_of_subset_of_card_le
      (union_subset (G.supp_mono inter_subset_right) (G.supp_mono inter_subset_right))
    rw [card_union_eq_card_add_card.mpr common,r,s,cd.card]
    omega
  have leftover : ¬ P.edges d ⊆ R ∪ S := by
    intro sub
    have le := (card_le_card sub).trans (card_union_le _ _)
    have n : R.card = 4 := (P.active_interval H ha hd).1
    have m : S.card = 4 := (P.active_interval H hb he).1
    omega
  obtain ⟨e,x⟩ := sdiff_nonempty.mpr leftover
  obtain ⟨ed,no⟩ := mem_sdiff.mp x
  have core (v) (ve : v ∈ G.ends e) : v ∈ P.core := by
    have vd := (G.mem_supp _ _).mpr ⟨e,ed,ve⟩
    rw [← cover] at vd
    rcases mem_union.mp vd with h|h
    · have nf : e ∉ P.edges f := fun m => no (mem_union.mpr (Or.inl (mem_inter.mpr ⟨m,ed⟩)))
      exact P.front_core hd (P.active_tight H a).2.2.1 (P.front_of_extra H ld h ed nf ve)
    have ng : e ∉ P.edges g := fun m => no (mem_union.mpr (Or.inr (mem_inter.mpr ⟨m,ed⟩)))
    exact P.front_core he (P.active_tight H b).2.2.1 (P.front_of_extra H ld h ed ng ve)
  obtain ⟨v,ve⟩ := card_pos.mp (show 0 < (G.ends e).card by rw [G.two]; decide)
  have m := P.no_small_across H ld ed ve (core _ ve)
  obtain ⟨_,_,w,we,_,out⟩ := G.cross_ends (mem_sdiff.mp m).1
  exact out (core _ we)

theorem one_front (H : G.Sparse 16) {f g d : F}
    (ha : f ∈ P.activeA) (hd : P.hits f 10 = {d}) (ld : P.len d = 10)
    (lg : 12 ≤ P.len g) (fg : f ≠ g) (small : (P.edges g ∩ P.edges d).card ≤ 5)
    (solid : (P.commonLow g d).card+1 = (P.edges g ∩ P.edges d).card)
    {v w : V} (vf : v ∈ G.supp (P.edges f ∩ P.edges d)) (vg : v ∈ G.supp (P.edges g ∩ P.edges d))
    (wf : w ∈ G.supp (P.edges f ∩ P.edges d)) (wg : w ∈ G.supp (P.edges g ∩ P.edges d)) :
    v = w := by
  by_contra ne
  have lf := (P.activeA_facts H ha).2.1
  have dis := P.separate_d ld (by omega : 12 ≤ P.len f) lg fg
  have cd := P.short_circuit H (f := d) (by omega)
  have sz := P.simple_length cd
  have n := (P.active_interval H ha hd).1
  have m := P.active_interval_size H ha hd ld
  have p := P.support_price g d
  have sub : (P.edges f ∩ P.edges d) ∪ (P.edges g ∩ P.edges d) ⊂ P.edges d := by
    refine ⟨union_subset inter_subset_right inter_subset_right,?_⟩
    intro h
    have := (card_le_card h).trans (card_union_le _ _)
    omega
  have nz : (P.edges f ∩ P.edges d).Nonempty := card_pos.mp (by omega)
  have low := cd.forest sub (nz.mono subset_union_left)
  rw [G.supp_union,card_union_eq_card_add_card.mpr dis] at low
  have c := card_union_add_card_inter (G.supp (P.edges f ∩ P.edges d)) (G.supp (P.edges g ∩ P.edges d))
  have high : 1 < (G.supp (P.edges f ∩ P.edges d) ∩ G.supp (P.edges g ∩ P.edges d)).card :=
    one_lt_card.mpr ⟨v,mem_inter.mpr ⟨vf,vg⟩,w,mem_inter.mpr ⟨wf,wg⟩,ne⟩
  omega



end Surface.Graph.Polygonal
end

-- SurfaceHingeBound.lean
section

namespace Surface.Graph.Polygonal
open Finset
set_option maxHeartbeats 900000

/-- The only two numerical profiles for which a long face may need to
discount its payment to an adjacent A by two extra units. -/
def lastTwo (b c j L Y Z X R : ℕ) : Prop :=
  X = 0 ∧ Z = 2 ∧ Y = 2*b ∧
    ((b = 1 ∧ c = 3 ∧ j = 10 ∧ L = 0 ∧ R = 1) ∨
     (b = 2 ∧ c = 2 ∧ j = 6 ∧ L = 2 ∧ R = 0))

instance (b c j L Y Z X R : ℕ) : Decidable (lastTwo b c j L Y Z X R) := by
  unfold lastTwo
  infer_instance

theorem loose12 (b c j L R k e q W : ℕ)
    (size : 12+k = 2*b+j+L) (cap : W ≤ 5*b) (core : 2*b ≤ L+q)
    (small : 2 ≤ j) (total : j+e = 3*c+R) (r : R ≤ c)
    (even : 2 ∣ q) :
    W+4*b ≤ 6*k+2*L+4*e+12+3*q := by
  by_contra bad
  have limit : 4*b+5*k+j+4*e < W := by clear * - bad core size; omega
  have fine : 9*k+3*j+8*e ≤ 10 := by clear * - limit size cap; omega
  have a : k=0 ∧ e=0 ∧ j=3 := by clear * - fine total r small; omega
  clear * - a size cap core even bad
  omega

theorem tight12 (b c j L Y Z X R k e W : ℕ)
    (size : 12+k = 2*b+j+L) (core : 2*b ≤ L+Z) (b0 : 1 ≤ b)
    (y : 2*b ≤ Y) (evenY : 2 ∣ Y) (z : 1 ≤ Z) (even : 2 ∣ (X+Z))
    (total : j+e = 3*c+R) (r : R ≤ c)
    (cap : W ≤ 5*c) (upper : W ≤ 3*b+2*e)
    (fine : W+2*j ≤ b+8*c) (fine' : W+2*j ≤ 9*c)
    (last : lastTwo b c j L Y Z X R → W ≤ b) :
    W+10*b ≤ 6*k+2*L+4*e+3*(Y+X+Z) := by
  by_contra bad
  have q : 2 ≤ X+Z := by clear * - even z; omega
  have lower : 6*k+4*e+X+Z < W := by clear * - core y bad; omega
  have gain : 4*b+5*k+j+4*e < W+12 := by clear * - core y bad size; omega
  have zero : k=0 := by
    have num : b+5*k+3*c+R+e ≤ 11 := by clear * - gain upper total; omega
    have lim : 6*k+4*e+3 ≤ 5*c := by clear * - lower cap q; omega
    clear * - num lim b0
    omega
  subst k
  have bound : b ≤ 2 := by
    have lim : 4*b+3*R+e ≤ 11 := by clear * - fine' gain total; omega
    omega
  have useful : 2*e+X+Z < 3*b := by clear * - lower upper; omega
  have low : W ≤ b := by
    apply last
    by_cases one : b=1
    · have simple : X+Z = 2 ∧ e=0 := by clear * - useful q one; omega
      have zero : L=0 ∧ Y=2 := by clear * - bad y simple upper one; omega
      have counts : c=3 ∧ j=10 ∧ R=1 := by clear * - simple one size total zero r; omega
      refine ⟨?_,?_,?_,Or.inl ?_⟩ <;> omega
    have two : b=2 := by omega
    have ce : X+Z=2 ∧ e=0 ∧ L=2 ∧ Y=4 := by
      have pos : L+X+Z ≥ 4 := by clear * - core two; omega
      have fast : X+Z=2 ∨ X+Z=4 := by clear * - even useful two q; omega
      clear * - bad y two evenY upper total fine size r pos fast
      rcases fast with a|a
      · have span : L = 2 ∨ L = 3 := by omega
        rcases span with l|l <;> omega
      omega
    have counts : c=2 ∧ j=6 ∧ R=0 := by clear * - ce two size total r; omega
    refine ⟨?_,?_,?_,Or.inr ?_⟩ <;> omega
  clear * - bound lower q low
  omega

/-- The 12-gon calculation is independent of positions of the marked
sides. The term 3c+R-j is the sum of the shortfalls below three. -/
theorem hinge12 (b c o j L O D Y Z X R W : ℕ)
    (length : 12 = o+j+L) (inner : 2*b ≤ L+Z)
    (core : 2*b ≤ Y) (z : 1 ≤ Z) (b0 : 1 ≤ b) (c0 : 1 ≤ c)
    (parity : 2 ∣ (X+Z)) (evenY : 2 ∣ Y) (capO : O+b ≤ o ∧ o ≤ 2*b)
    (capD : D+c ≤ j ∧ j ≤ 3*c+R ∧ 3*R+c ≤ j)
    (cap : W ≤ 5*b)
    (better : D+c = j → W ≤ 5*c ∧ W+2*j ≤ 3*b+6*c+2*R ∧
      W+2*j ≤ b+8*c ∧ W+2*j ≤ 9*c+2*R ∧ W+2*j ≤ 9*c)
    (last : D+c = j → lastTwo b c j L Y Z X R → W ≤ b) :
    3*(2*L+4*(O+D))+W+12*o+10*b ≤ 3*(Y+Z+X)+96+10*o+4*R := by
  let k := 2*b-o
  let e := 3*c+R-j
  have length' : 12+k = 2*b+j+L := by unfold k; clear * - length capO; omega
  have total : j+e = 3*c+R := by unfold e; clear * - capD; omega
  have arcs : R ≤ c := by clear * - capD; omega
  by_cases tight : D+c = j
  · obtain ⟨price,rare,cheap,_,cheap'⟩ := better tight
    have h := tight12 b c j L Y Z X R k e W length' inner b0 core evenY z parity total arcs
      price (by clear * - total rare; omega) cheap cheap' (last tight)
    clear * - h tight length length' total capO
    omega
  have item : 2 ≤ j :=
    lt_of_le_of_lt (c0.trans (Nat.le_add_left c D)) (lt_of_le_of_ne capD.1 tight)
  have h := loose12 b c j L R k e (X+Z) W length' cap (by omega) item total arcs parity
  clear * - h tight capO capD length length' total core
  omega

/-- At all larger sizes the crude per-contact maximum suffices except
when every contact lies on one common decagon of length five. -/
theorem hinge14 (d h o j L a b c H O D Y Z X W M : ℕ)
    (length : d = L+h+o+j) (parity : 2 ∣ d) (long : 14 ≤ d)
    (core : 2*a+2*b ≤ Y) (z : 1 ≤ Z) (b0 : 1 ≤ b) (c0 : 1 ≤ c)
    (inner : 4*a+2*b ≤ L+Z)
    (outer : 6*a+2*b ≤ L+j)
    (exposed : 2*D+6*a+2*b ≤ 2*j+L)
    (capH : H+a ≤ h ∧ h ≤ 6*a ∧ (d ≤ 16 → h+18*a ≤ (d+6)*a))
    (capO : O+b ≤ o ∧ o ≤ 8*b ∧ (d ≤ 16 → o+18*b ≤ (d+8)*b))
    (capD : D+c ≤ j ∧ j ≤ 10*c ∧ (d ≤ 16 → j+18*c ≤ (d+10)*c))
    (even : 2 ∣ (X+Z))
    (n1 : ¬ (b = 1 ∧ o = 4)) (n2 : ¬ (d = 14 ∧ b = 2 ∧ o = 8))
    (cap : W ≤ 5*b) (five : c = 1 → j = 5 → W ≤ 3*b)
    (m : M ≤ L) (hm : a = 0 → M = 0) :
    960+6*(2*L+4*(H+O+D))+2*W+M+64*h+24*o ≤ 6*(Y+Z+X)+96*d := by
  have lo := capH.1
  have oo := capO.1
  have pair : 2 ≤ X+Z := by clear * - z even; omega
  by_cases special : d = 14 ∧ a = 0 ∧ b = 2 ∧ 7 ≤ o
  · obtain ⟨rfl,rfl,rfl,x⟩ := special
    have q : o = 7 := by clear * - x n2 capO; norm_num at capO; omega
    have e : h = 0 := by clear * - capH; omega
    have n := capD.1
    have zero := hm rfl
    clear * - q e n zero length core pair inner cap c0 five lo oo even exposed
    by_cases short : L ≤ 1
    · have zz : 4 ≤ X+Z := by
        have := even
        omega
      omega
    by_cases full : c = 1
    · by_cases k : L = 2
      · have := five full (by omega)
        omega
      omega
    omega
  have noM : ¬ (d = 14 ∧ a = 1 ∧ b = 1 ∧ h = 2 ∧ o = 4) := by
    rintro ⟨_,_,u,_,v⟩
    exact n1 ⟨u,v⟩
  have bound := protected_sum d h o a b b0 (by clear * - length outer; omega)
    (short_caps parity long capH.2 capO.2.2) noM special
  clear * - length core exposed lo oo pair bound cap m
  omega



end Surface.Graph.Polygonal
end

-- SurfaceTariffs.lean
section


namespace Surface.Graph.Polygonal
open Finset
set_option maxHeartbeats 2400000

variable {V E F : Type} [DecidableEq V] [DecidableEq E] [DecidableEq F]
  [Fintype V] [Fintype E] [Fintype F] {G : Graph V E} (P : G.Polygonal F)

def solid (g : F) := P.len g = 12 ∧ P.lowTotal g 10 + (P.hits g 10).card = P.sideTotal g 10

def reset (g : F) := lastTwo (P.hits g 8).card (P.hits g 10).card (P.sideTotal g 10)
  (P.freeLength g) (P.fringe g) (P.dCost g) (P.extra g) (P.full g).card

instance (g : F) : Decidable (P.solid g) := by unfold solid; infer_instance
instance (g : F) : Decidable (P.reset g) := by unfold reset; infer_instance

def overlapD (g d : F) := (P.edges g ∩ P.edges d).card

def toll (g d : F) : ℕ := if P.overlapD g d ≤ 2 then 5 else
  if P.solid g ∧ (P.overlapD g d = 4 ∨ (P.overlapD g d = 3 ∧ P.reset g)) then 1 else 3

theorem toll_range (g d : F) : 1 ≤ P.toll g d ∧ P.toll g d ≤ 5 := by
  unfold toll
  split_ifs <;> omega

omit [Fintype V] in
theorem solid_at (H : G.Sparse 16) {g d : F} (solid : P.solid g)
    (m : d ∈ P.hits g 10) : (P.commonLow g d).card + 1 = P.overlapD g d := by
  have less (k) (hk : k ∈ P.hits g 10) := P.internal_common H
    (show P.len k ≤ 10 from (show P.len k = 10 from (mem_filter.mp (mem_filter.mp hk).1).2).le)
    (mem_filter.mp hk).2
  have lhs := solid.2
  by_contra no
  have lt : ∑ k ∈ P.hits g 10, ((P.commonLow g k).card + 1) <
      ∑ k ∈ P.hits g 10, (P.edges g ∩ P.edges k).card := by
    apply sum_lt_sum
    · exact less
    have := less d m
    unfold overlapD at no
    exact ⟨d,m,by omega⟩
  rw [sum_add_distrib,P.low_hits,P.sum_hits] at lt
  simp only [sum_const,smul_eq_mul,mul_one] at lt
  omega

omit [Fintype V] in
theorem d_small (H : G.Sparse 16) {g d : F} (lg : P.len g = 12) (m : d ∈ P.hits g 10) :
    1 ≤ P.overlapD g d ∧ P.overlapD g d ≤ 4 := by
  have ld : P.len d = 10 := (mem_filter.mp (mem_filter.mp m).1).2
  have n := (mem_filter.mp m).2
  have ne : g ≠ d := by intro e; subst d; omega
  have := P.overlap H (by omega : P.len g ≤ 16) (by omega : P.len d ≤ 16) ne n
  unfold overlapD
  exact ⟨card_pos.mpr n,by omega⟩




end Surface.Graph.Polygonal
end

-- SurfaceBank.lean
section

namespace Surface.Graph.Polygonal
open Finset
set_option maxHeartbeats 1700000

variable {V E F : Type} [DecidableEq V] [DecidableEq E] [DecidableEq F]
  [Fintype V] [Fintype E] [Fintype F] {G : Graph V E} (P : G.Polygonal F)

omit [Fintype V] in
theorem d_full_count (g : F) :
    ∑ d ∈ P.hits g 10, (if P.overlapD g d = 4 then 1 else 0) = (P.full g).card := by
  have eq : (P.hits g 10).filter (fun d => P.overlapD g d = 4) = P.full g := by
    ext d
    constructor
    · intro m
      obtain ⟨h,n⟩ := mem_filter.mp m
      exact mem_filter.mpr ⟨(mem_filter.mp h).1,n⟩
    intro m
    obtain ⟨h,n⟩ := mem_filter.mp m
    have pos : 0 < (P.edges g ∩ P.edges d).card := by rw [n]; decide
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨h,card_pos.mp pos⟩,n⟩
  simp only [← sum_filter,eq,sum_const,smul_eq_mul,mul_one]

omit [Fintype V] in
theorem d_count (g : F) : ∑ d ∈ P.hits g 10, P.overlapD g d = P.sideTotal g 10 := P.sum_hits _ _

omit [Fintype V] in
theorem d_min (H : G.Sparse 16) {g : F} (lg : P.len g = 12) :
    3*(P.full g).card + (P.hits g 10).card ≤ P.sideTotal g 10 := by
  have b : ∑ d ∈ P.hits g 10, (3*(if P.overlapD g d = 4 then 1 else 0)+1) ≤
      ∑ d ∈ P.hits g 10, P.overlapD g d := by
    apply sum_le_sum
    intro d hd
    have := P.d_small H lg hd
    split <;> omega
  simpa only [sum_add_distrib,← mul_sum,P.d_full_count,P.d_count,sum_const,smul_eq_mul,mul_one] using b

theorem reset_long (H : G.Sparse 16) {g d : F} (lg : P.len g = 12)
    (m : d ∈ P.hits g 10) (r : P.reset g) : 3 ≤ P.overlapD g d := by
  have sat : P.sideTotal g 10 = 3*(P.hits g 10).card+(P.full g).card := by
    unfold reset lastTwo at r
    omega
  by_contra small
  have lt : ∑ k ∈ P.hits g 10, P.overlapD g k <
      ∑ k ∈ P.hits g 10, (3+(if P.overlapD g k = 4 then 1 else 0)) := by
    apply sum_lt_sum
    · intro k hk
      have := P.d_small H lg hk
      split <;> omega
    exact ⟨d,m,by split <;> omega⟩
  simp only [sum_add_distrib,P.d_full_count,P.d_count,sum_const,smul_eq_mul] at lt
  omega

theorem record_costs (H : G.Sparse 16) {g : F} (s : P.solid g)
    (A : Finset F) (sub : A ⊆ P.hits g 10) :
    let W := ∑ d ∈ A, P.toll g d
    W + 2*P.sideTotal g 10 ≤ 3*A.card+6*(P.hits g 10).card+2*(P.full g).card ∧
    W + 2*P.sideTotal g 10 ≤ A.card+8*(P.hits g 10).card ∧
    (P.reset g → W ≤ A.card) := by
  have m : (P.hits g 10).filter (fun d => d ∈ A) = A := by
    ext d
    exact ⟨fun h => (mem_filter.mp h).2,fun h => mem_filter.mpr ⟨sub h,h⟩⟩
  have n : ∑ d ∈ P.hits g 10, (if d ∈ A then 1 else 0) = A.card := by
    simp only [← sum_filter,m,sum_const,smul_eq_mul,mul_one]
  have p : ∑ d ∈ P.hits g 10, (if d ∈ A then P.toll g d else 0) = ∑ d ∈ A, P.toll g d := by
    rw [← sum_filter,m]
  dsimp only
  constructor
  · have b : ∑ d ∈ P.hits g 10, ((if d ∈ A then P.toll g d else 0)+2*P.overlapD g d) ≤
        ∑ d ∈ P.hits g 10, (3*(if d ∈ A then 1 else 0)+6+2*(if P.overlapD g d = 4 then 1 else 0)) := by
      apply sum_le_sum
      intro d hd
      have := P.d_small H s.1 hd
      unfold toll
      simp only [s,true_and]
      split_ifs <;> omega
    simp only [sum_add_distrib,← mul_sum,P.d_count,P.d_full_count,n,p,sum_const,smul_eq_mul] at b
    omega
  constructor
  · have b : ∑ d ∈ P.hits g 10, ((if d ∈ A then P.toll g d else 0)+2*P.overlapD g d) ≤
        ∑ d ∈ P.hits g 10, ((if d ∈ A then 1 else 0)+8) := by
      apply sum_le_sum
      intro d hd
      have := P.d_small H s.1 hd
      unfold toll
      simp only [s,true_and]
      split_ifs <;> omega
    simp only [sum_add_distrib,← mul_sum,P.d_count,n,p,sum_const,smul_eq_mul] at b
    omega
  intro r
  calc
    _ ≤ ∑ _d ∈ A, 1 := by
      apply sum_le_sum
      intro d hd
      have := P.d_small H s.1 (sub hd)
      have := P.reset_long H s.1 (sub hd) r
      unfold toll
      simp only [s,r,true_and,and_true]
      split_ifs <;> omega
    _ = _ := by simp


end Surface.Graph.Polygonal
end

-- SurfaceSchedule.lean
section

namespace Surface.Graph.Polygonal
open Finset
set_option maxHeartbeats 1700000

variable {V E F : Type} [DecidableEq V] [DecidableEq E] [DecidableEq F]
  [Fintype V] [Fintype E] [Fintype F] {G : Graph V E} (P : G.Polygonal F)

abbrev Ticket := ↥P.activeA × Bool

structure Route where
  d : ↥P.activeA → F
  g : P.Ticket → F
  o : P.Ticket → F
  v : P.Ticket → V
  hinge : ∀ x, P.Hinge x.1.val (g x) (o x) (d x.1) (v x)
  diff : ∀ a, v (a,false) ≠ v (a,true)

theorem routing (H : G.Sparse 16) : Nonempty P.Route := by
  choose d g o v k p w h using (fun a : ↥P.activeA => P.two_hinges H a.property)
  refine ⟨⟨d,fun x => if x.2 then k x.1 else g x.1,
    fun x => if x.2 then p x.1 else o x.1,fun x => if x.2 then w x.1 else v x.1,?_,?_⟩⟩
  · rintro ⟨a,b⟩
    cases b
    · exact (h a).1
    exact (h a).2.1
  exact fun a => (h a).2.2

variable {P}

namespace Route

variable (B : P.Route)

def book (g : F) := univ.filter (fun x => B.g x = g)

def payment (x : P.Ticket) := P.toll (B.g x) (B.d x.1)
def outlay (g : F) := ∑ x ∈ B.book g, B.payment x

theorem distinct_v {x y : P.Ticket} (a : x.1 = y.1) (b : B.v x = B.v y) : x = y := by
  obtain ⟨f,r⟩ := x
  obtain ⟨g,s⟩ := y
  change f = g at a
  subst g
  have n := B.diff f
  cases r <;> cases s <;> first | rfl | exact False.elim (n b) | exact False.elim (n b.symm)

theorem oct_inj (H : G.Sparse 16) : Function.Injective B.o := by
  intro x y eq
  have t := B.hinge x
  have u := B.hinge y
  have mo : P.touches y.1.val (B.o x) := by rw [eq]; exact u.first
  have a : x.1 = y.1 := Subtype.ext (P.octagon_uniqueness H t.active u.active t.first mo)
  apply B.distinct_v a
  have ym : B.v y ∈ G.supp (P.edges (B.o x)) := by rw [eq]; exact u.oct
  have dm : B.v y ∈ G.supp (P.edges (B.d x.1)) := by
    rw [a]
    exact G.supp_mono inter_subset_right u.other
  exact P.decagon_core_unique H t.first.1 t.small t.oct (G.supp_mono inter_subset_right t.other) ym dm

theorem dec_inj (H : G.Sparse 16) : Function.Injective B.d := by
  intro a b eq
  have t := B.hinge (a,false)
  have u := B.hinge (b,false)
  apply Subtype.ext
  exact P.decagon_uniqueness H a.property b.property t.small t.sole (by
    change P.hits b.val 10 = {B.d a}
    rw [eq]
    exact u.sole)

theorem cost_data (H : G.Sparse 16) {g : F} {x : P.Ticket} (h : x ∈ B.book g) :
    B.o x ∈ P.hits g 8 ∧ B.d x.1 ∈ P.hits g 10 ∧ 1 ≤ P.dCost g ∧
    1 ≤ B.payment x ∧ B.payment x ≤ 5 := by
  have e : B.g x = g := (mem_filter.mp h).2
  subst g
  have t := B.hinge x
  have lo := (P.activeA_octagon H t.active t.first).1
  obtain ⟨i,m,vi⟩ := (G.mem_supp _ _).mp t.other
  have core : B.v x ∈ P.core := mem_biUnion.mpr
    ⟨B.o x,mem_filter.mpr ⟨mem_univ _,lo.le⟩,t.oct⟩
  have cut := P.no_small_across H t.small (mem_inter.mp m).2 vi core
  have le : P.uses (B.g x) i ≤ P.dCost (B.g x) :=
    single_le_sum (f := P.uses (B.g x)) (fun _ _ => Nat.zero_le _) cut
  exact ⟨mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,lo⟩,t.next.2⟩,
    mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,t.small⟩,i,m⟩,
    Nat.le_trans (P.mem_edges.mp (mem_inter.mp m).1) le,P.toll_range _ _⟩

theorem book_size (H : G.Sparse 16) (g : F) :
    (B.book g).card ≤ (P.hits g 8).card := by
  rw [← card_image_of_injective _ (B.oct_inj H)]
  apply card_le_card
  intro o ho
  obtain ⟨x,h,rfl⟩ := mem_image.mp ho
  exact (B.cost_data H h).1

theorem book_cap (H : G.Sparse 16) (g : F) : B.outlay g ≤ 5*(P.hits g 8).card := by
  calc
    _ ≤ ∑ _x ∈ B.book g, 5 := sum_le_sum fun _ h => (B.cost_data H h).2.2.2.2
    _ = 5*(B.book g).card := by simp [Nat.mul_comm]
    _ ≤ _ := Nat.mul_le_mul_left _ (B.book_size H _)

theorem single_price (H : G.Sparse 16) {g : F} (c : (P.hits g 10).card = 1)
    (j : P.sideTotal g 10 = 5) : B.outlay g ≤ 3*(P.hits g 8).card := by
  obtain ⟨d,only⟩ := card_eq_one.mp c
  rw [← P.d_count,only,sum_singleton] at j
  calc
    _ ≤ ∑ _x ∈ B.book g, 3 := by
      apply sum_le_sum
      intro x hx
      have inD := (B.cost_data H hx).2.1
      rw [only,mem_singleton] at inD
      have eq : B.g x = g := (mem_filter.mp hx).2
      simp [payment,eq,inD,toll,j]
    _ = 3*(B.book g).card := by simp [Nat.mul_comm]
    _ ≤ _ := Nat.mul_le_mul_left _ (B.book_size H _)

theorem solid_inj (H : G.Sparse 16) {g : F} (s : P.solid g) :
    Set.InjOn (fun x : P.Ticket => B.d x.1) (B.book g : Set P.Ticket) := by
  intro x hx y hy same
  change B.d x.1 = B.d y.1 at same
  have eq := B.dec_inj H same
  apply B.distinct_v eq
  have gx : B.g x = g := (mem_filter.mp hx).2
  have gy : B.g y = g := (mem_filter.mp hy).2
  have t := B.hinge x
  have u := B.hinge y
  have ld := t.small
  have n : x.1.val ≠ g := by rw [← gx]; exact t.distinct
  have m := (B.cost_data H hx).2.1
  have lg := s.1
  have sz := (P.d_small H lg m).2
  unfold overlapD at sz
  apply P.one_front H t.active t.sole ld (by omega : 12 ≤ P.len g) n (by omega)
    (P.solid_at H s m) (mem_filter.mp t.turn).1
  · rw [← gx]
    exact t.other
  · rw [eq]
    exact (mem_filter.mp u.turn).1
  rw [← gy,eq]
  exact u.other

theorem capped_costs (H : G.Sparse 16) {g : F} (s : P.solid g) :
    let W := B.outlay g
    let j := P.sideTotal g 10
    let c := (P.hits g 10).card
    let b := (P.hits g 8).card
    let R := (P.full g).card
    W ≤ 5*c ∧ W+2*j ≤ 3*b+6*c+2*R ∧ W+2*j ≤ b+8*c ∧
    W+2*j ≤ 9*c+2*R ∧ W+2*j ≤ 9*c ∧ (P.reset g → W ≤ b) := by
  let A := (B.book g).image (fun x => B.d x.1)
  have sub : A ⊆ P.hits g 10 := by
    intro d hd
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hd
    exact (B.cost_data H hx).2.1
  have nb : A.card ≤ (P.hits g 8).card := by
    unfold A
    exact Finset.card_image_le.trans (B.book_size H g)
  have nc := card_le_card sub
  have eq : ∑ d ∈ A, P.toll g d = B.outlay g := by
    unfold A outlay
    rw [sum_image (B.solid_inj H s)]
    apply sum_congr rfl
    intro x hx
    have e : B.g x = g := (mem_filter.mp hx).2
    simp only [payment,e]
  have five : ∑ d ∈ A, P.toll g d ≤ ∑ _d ∈ A, 5 :=
    sum_le_sum fun _ _ => (P.toll_range _ _).2
  have c := P.record_costs H s A sub
  dsimp only at c ⊢
  rw [eq] at c five
  simp only [sum_const,smul_eq_mul] at five
  refine ⟨by omega,by omega,by omega,by omega,by omega,?_⟩
  intro reset
  exact (c.2.2 reset).trans nb




end Route
end Surface.Graph.Polygonal
end

-- SurfaceLocal.lean
section

namespace Surface.Graph.Polygonal
open Finset
set_option maxHeartbeats 1700000
variable {V E F : Type} [DecidableEq V] [DecidableEq E] [DecidableEq F]
  [Fintype V] [Fintype E] [Fintype F] {G : Graph V E} (P : G.Polygonal F)

theorem noM_when_clear (H : G.Sparse 16) {g : F} (no : (P.hits g 6).card = 0) :
    P.paidToM g = 0 := by
  apply sum_eq_zero
  intro f hf
  unfold perM
  split
  · rfl
  rename_i fg
  by_contra nz
  obtain ⟨h,_,six,_,_,_,gh,_⟩ := P.mixed_moves H hf fg (card_pos.mp (by omega))
  have many : 0 < (P.hits g 6).card := card_pos.mpr
    ⟨h,mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,six⟩,gh.2⟩⟩
  omega

variable {P}
namespace Route
variable (B : P.Route)

/-- A recipient cannot exhaust the complementary four sides of a
marked octagon in either of the two numerically dangerous cases. -/
theorem outlay_cases (H : G.Sparse 16) {g : F} (p : 0 < B.outlay g) :
    0 < (P.hits g 8).card ∧ 0 < (P.hits g 10).card ∧ 0 < P.dCost g ∧
    ¬ ((P.hits g 8).card = 1 ∧ P.sideTotal g 8 = 4) ∧
    ¬ (P.len g = 14 ∧ (P.hits g 8).card = 2 ∧ P.sideTotal g 8 = 8) := by
  have non : (B.book g).Nonempty := by
    by_contra no
    have zero : B.outlay g = 0 := by simp [outlay,not_nonempty_iff_eq_empty.mp no]
    omega
  obtain ⟨x,m⟩ := non
  obtain ⟨oh,dh,z,_⟩ := B.cost_data H m
  have eq : B.g x = g := (mem_filter.mp m).2
  subst g
  have t := B.hinge x
  refine ⟨card_pos.mpr ⟨_,oh⟩,card_pos.mpr ⟨_,dh⟩,z,?_,?_⟩
  · rintro ⟨one,four⟩
    obtain ⟨d,only⟩ := card_eq_one.mp one
    rw [← P.sum_hits,only,sum_singleton] at four
    rw [only,mem_singleton] at oh
    subst d
    have b := (P.activeA_exclusion H t.active t.distinct t.long t.first four).1
    omega
  rintro ⟨lg,two,eight⟩
  have sz := (P.activeA_octagon H t.active t.first).1
  have fg := P.saturated_contact H lg t.next.2 (by omega : P.len (B.o x) ≤ 10)
    (by rw [sz]; omega)
  have fail := (P.activeA_exclusion H t.active t.distinct t.long t.first (by omega)).2
  exact fail ⟨lg,by omega⟩

theorem twelve_outlay (H : G.Sparse 16) {g : F} (p : 0 < B.outlay g) (lg : P.len g = 12) :
    2*P.deficit g + P.paidToM g + 2*B.outlay g ≤ 0 := by
  have long : 12 ≤ P.len g := lg.ge
  obtain ⟨ob,dc,z,_⟩ := B.outlay_cases H p
  obtain ⟨core,inner,_⟩ := P.three_layers H long
  have hh := P.short_profile16 H long (by decide : 6 ≤ 10)
  have ho := P.short_profile16 H long (by decide : 8 ≤ 10)
  have hd := P.short_profile16 H long (by decide : 10 ≤ 10)
  dsimp only at hh ho hd
  rw [lg] at hh ho hd
  norm_num at hh ho hd
  have x := P.length_break long
  have none : (P.hits g 6).card = 0 := by omega
  have no := P.noM_when_clear H none
  have paid := B.book_cap H g
  have score := hinge12 (P.hits g 8).card (P.hits g 10).card (P.sideTotal g 8)
    (P.sideTotal g 10) (P.freeLength g) (P.lowTotal g 8) (P.lowTotal g 10) (P.fringe g)
    (P.dCost g) (P.extra g) (P.full g).card (B.outlay g)
    (by omega) (by omega) (by omega) z ob dc (P.parity_extra H _).2 (P.parity_extra H _).1
    ⟨ho.1,by omega⟩ ⟨hd.1,P.full_count H lg,P.d_min H lg⟩ paid
    (fun s => by have := B.capped_costs H ⟨lg,s⟩; dsimp only at this; omega)
    (fun s => (B.capped_costs H ⟨lg,s⟩).2.2.2.2.2)
  have dbl := P.double_count H lg
  unfold deficit refined bill17 units16 bonus doubles16
  rw [P.side_eq long _ (by decide),P.side_eq long _ (by decide),ite_eq_left lg,ite_eq_left lg]
  omega

theorem larger_outlay (H : G.Sparse 16) {g : F} (p : 0 < B.outlay g) (lg : 14 ≤ P.len g) :
    2*P.deficit g + P.paidToM g + 2*B.outlay g ≤ 0 := by
  have long : 12 ≤ P.len g := by omega
  obtain ⟨ob,dc,z,n1,n2⟩ := B.outlay_cases H p
  obtain ⟨core,inner,outer⟩ := P.three_layers H long
  have hh := P.short_profile16 H long (by decide : 6 ≤ 10)
  have ho := P.short_profile16 H long (by decide : 8 ≤ 10)
  have hd := P.short_profile16 H long (by decide : 10 ≤ 10)
  have score := hinge14 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (P.length_break long)
    (P.face_size _).2 lg core z ob dc inner outer (P.layers_dec H long) hh ho hd
    (P.parity_extra H _).2 n1 n2 (B.book_cap H g) (B.single_price H)
    (P.paid_bound g) (P.noM_when_clear H)
  have db : 0 ≤ P.doubles16 g := by unfold doubles16; split <;> omega
  have nr : 0 ≤ P.bonus g := by unfold bonus; split <;> omega
  unfold deficit refined bill17 units16
  rw [P.side_eq long _ (by decide),P.side_eq long _ (by decide)]
  omega

theorem positive_outlay (H : G.Sparse 16) {g : F} (hg : g ∈ P.large) (p : 0 < B.outlay g) :
    2*P.deficit g + P.paidToM g + 2*B.outlay g ≤ 0 := by
  have long : 12 ≤ P.len g := (mem_filter.mp hg).2
  by_cases len : P.len g = 12
  · exact B.twelve_outlay H p len
  have := (P.face_size g).2
  apply B.larger_outlay H p
  change 2 ∣ P.len g at this
  omega

theorem local_bound (H : G.Sparse 16) (g : F) (hg : g ∈ P.large) :
    2*P.deficit g + P.paidToM g + 2*B.outlay g ≤
      12*(∑ v, if P.direct v g then (1:ℤ) else 0) + P.receivedM g +
      (if g ∈ P.activeA then 12 else 0) := by
  have nonneg : 0 ≤ ∑ v, if P.direct v g then (1:ℤ) else 0 :=
    sum_nonneg fun _ _ => by split <;> omega
  have pos : 0 ≤ P.receivedM g := by unfold receivedM; split <;> omega
  by_cases nz : 0 < B.outlay g
  · have := B.positive_outlay H hg nz
    split <;> omega
  by_cases active : g ∈ P.activeA
  · have d := (P.activeA_facts H active).2.2.2.1
    have zero := P.noM_when_clear H (P.activeA_facts H active).2.2.2.2.1
    rw [ite_eq_left active]
    omega
  rw [ite_eq_right active]
  have := P.ma_local H g hg active
  omega




end Route
end Surface.Graph.Polygonal
end

-- SurfaceOutside.lean
section

namespace Surface.Graph.Polygonal
open Finset
set_option maxHeartbeats 1300000
variable {V E F : Type} [DecidableEq V] [DecidableEq E] [DecidableEq F]
  [Fintype V] [Fintype E] [Fintype F] {G : Graph V E} (P : G.Polygonal F)

theorem one_octagon_core (H : G.Sparse 16) {g o d : F} (lg : P.len g = 12)
    (ld : P.len d = 10) (one : (P.hits g 8).card = 1) (go : o ∈ P.hits g 8)
    (two : P.fringe g = 2) {v : V} (vg : v ∈ G.supp (P.edges g ∩ P.edges d))
    (vc : v ∈ P.core) : v ∈ G.supp (P.edges o) := by
  obtain ⟨e,he,ve⟩ := (G.mem_supp _ _).mp vg
  have cut := P.no_small_across H ld (mem_inter.mp he).2 ve vc
  have long : 12 ≤ P.len g := lg.ge
  have q := P.three_layers H long
  obtain ⟨p,hp,b⟩ := P.fringe_touches H long (by omega) (mem_inter.mp he).1 (mem_sdiff.mp cut).1
  have len := hp.1
  have so := P.size_cases p
  have eq : P.len p = 8 := by
    by_contra bad
    have h : 0 < (P.hits g 6).card := card_pos.mpr
      ⟨p,mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,by omega⟩,hp.2⟩⟩
    omega
  have op : o = p := by
    by_contra ne
    have m : p ∈ P.hits g 8 := mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,eq⟩,hp.2⟩
    have big := one_lt_card.mpr ⟨o,go,p,m,ne⟩
    omega
  subst p
  obtain ⟨x,ex,_,_,ix,_⟩ := G.cross_ends b
  have vx : x ∈ G.supp (P.edges o) := (G.mem_ball _ _ _).mp ix
  have cx : x ∈ P.core := mem_biUnion.mpr ⟨o,mem_filter.mpr ⟨mem_univ _,eq.le⟩,vx⟩
  have size : (G.ends e ∩ P.core).card = 1 := (mem_filter.mp (mem_sdiff.mp cut).1).2
  have same : v = x := by
    by_contra ne
    have lt : 1 < (G.ends e ∩ P.core).card := one_lt_card.mpr
      ⟨v,mem_inter.mpr ⟨ve,vc⟩,x,mem_inter.mpr ⟨ex,cx⟩,ne⟩
    omega
  exact same.symm ▸ vx

theorem exposed_no_free {g : F} (zero : P.extra g = 0) {v : V}
    (out : v ∉ P.core) (high : 3 ≤ G.deg univ v)
    {e : E} (eg : e ∈ P.edges g) (ve : v ∈ G.ends e) : e ∉ P.freeEdges := by
  intro free
  have sp : v ∈ P.spareVertices := mem_filter.mpr ⟨mem_univ _,out,high⟩
  have b := P.extra_lower g {v} (singleton_subset_iff.mpr sp)
  rw [sum_singleton] at b
  have n := (G.positive_iff _ _).mpr (show v ∈ G.supp (P.freeEdges ∩ P.edges g) from
    (G.mem_supp _ _).mpr ⟨e,mem_inter.mpr ⟨free,eg⟩,ve⟩)
  omega

theorem two_cut_sides (H : G.Sparse 16) {g d t : F} (lg : 12 ≤ P.len g)
    (ld : P.len d = 10) (lt : P.len t = 10) (dt : d ≠ t)
    (cap : P.dCost g = 2)
    {v w : V} (ne : v ≠ w)
    (vm : v ∈ G.supp (P.edges g ∩ P.edges d)) (vc : v ∈ P.core)
    (wm : w ∈ G.supp (P.edges g ∩ P.edges d)) (wc : w ∈ P.core)
    {u : V} (um : u ∈ G.supp (P.edges g ∩ P.edges t)) : u ∉ P.core := by
  intro uc
  obtain ⟨e,em,ve⟩ := (G.mem_supp _ _).mp vm
  obtain ⟨k,km,wk⟩ := (G.mem_supp _ _).mp wm
  obtain ⟨i,im,ui⟩ := (G.mem_supp _ _).mp um
  obtain ⟨eg,ed⟩ := mem_inter.mp em
  obtain ⟨kg,kd⟩ := mem_inter.mp km
  obtain ⟨ig,it⟩ := mem_inter.mp im
  have ec := P.no_small_across H ld ed ve vc
  have kc := P.no_small_across H ld kd wk wc
  have ic := P.no_small_across H lt it ui uc
  have gd : g ≠ d := by intro h; subst d; omega
  have gt : g ≠ t := by intro h; subst t; omega
  have ei : e ≠ i := by intro h; subst i; exact P.no_three gd gt dt eg ed it
  have ki : k ≠ i := by intro h; subst i; exact P.no_three gd gt dt kg kd it
  have ek : e ≠ k := by
    intro eq
    subst k
    have size : (G.ends e ∩ P.core).card = 1 := (mem_filter.mp (mem_sdiff.mp ec).1).2
    have m : 1 < (G.ends e ∩ P.core).card := one_lt_card.mpr
      ⟨v,mem_inter.mpr ⟨ve,vc⟩,w,mem_inter.mpr ⟨wk,wc⟩,ne⟩
    omega
  have sub : ({e,k,i} : Finset E) ⊆ P.borderD := by
    intro y ym
    simp at ym
    rcases ym with rfl|rfl|rfl <;> assumption
  have bound : ∑ y ∈ ({e,k,i} : Finset E), P.uses g y ≤ P.dCost g :=
    sum_le_sum_of_subset sub
  rw [sum_insert (by simp [ei,ek]),sum_pair ki] at bound
  rw [P.mem_edges] at eg kg ig
  omega

omit [Fintype V] in
theorem high_unique {g d : F} {v w : V}
    (tight : (P.commonLow g d).card+1 = (P.edges g ∩ P.edges d).card)
    (ne : v ≠ w) (vm : v ∈ P.front g d) (wm : w ∈ P.front g d)
    {u : V} (m : u ∈ G.supp (P.edges g ∩ P.edges d))
    (high : 3 ≤ G.deg univ u) : u = v ∨ u = w := by
  by_contra no
  have vn : u ≠ v := fun e => no (Or.inl e)
  have wn : u ≠ w := fun e => no (Or.inr e)
  have a := (P.front_data vm).1
  have b := (P.front_data wm).1
  have high' (z : V) (hz : z ∈ ({u,v,w} : Finset V)) : 3 ≤ G.deg univ z := by
    simp at hz
    rcases hz with rfl|rfl|rfl <;> assumption
  have dis : Disjoint ({u,v,w} : Finset V) (P.commonLow g d) := by
    apply disjoint_left.mpr
    intro z m1 m2
    have := high' z m1
    have := (mem_filter.mp m2).2
    omega
  have sub : ({u,v,w} : Finset V) ∪ P.commonLow g d ⊆ G.supp (P.edges g ∩ P.edges d) := by
    apply union_subset
    · intro z h
      simp at h
      rcases h with rfl|rfl|rfl
      · exact m
      · exact (mem_filter.mp vm).1
      exact (mem_filter.mp wm).1
    intro z h
    have := P.commonLow_deg z h
    exact (G.positive_iff _ _).mp (by omega)
  have bound := card_le_card sub
  rw [card_union_eq_card_add_card.mpr dis] at bound
  have size : ({u,v,w} : Finset V).card = 3 := by simp [vn,wn,ne]
  have := P.support_price g d
  omega

theorem outside_at_reset (H : G.Sparse 16) {g o d : F} (s : P.solid g)
    (r : P.reset g) (go : o ∈ P.hits g 8) (ld : P.len d = 10)
    (gd : d ∈ P.hits g 10) {v w : V} (ne : v ≠ w) (vm : v ∈ P.front g d)
    (vc : v ∈ P.core) (wm : w ∈ P.front g d) : w ∉ P.core := by
  intro wc
  obtain ⟨zero,cap,Y,cases'⟩ := r
  have lg := s.1
  have st := P.solid_at H s gd
  have lo : P.len o = 8 := (mem_filter.mp (mem_filter.mp go).1).2
  have vm' := (mem_filter.mp vm).1
  have wm' := (mem_filter.mp wm).1
  rcases cases' with ⟨one,_⟩|⟨_,two,_⟩
  · have vo := P.one_octagon_core H lg ld one go (by omega) vm' vc
    have wo := P.one_octagon_core H lg ld one go (by omega) wm' wc
    exact ne (P.decagon_core_unique H lo.le ld vo (G.supp_mono inter_subset_right vm')
      wo (G.supp_mono inter_subset_right wm'))
  have left := card_erase_add_one gd
  obtain ⟨t,ht⟩ := card_pos.mp (show 0 < ((P.hits g 10).erase d).card by omega)
  obtain ⟨td,mt⟩ := mem_erase.mp ht
  have lt : P.len t = 10 := (mem_filter.mp (mem_filter.mp mt).1).2
  obtain ⟨low,up⟩ := P.d_small H lg mt
  unfold overlapD at low up
  obtain ⟨u,hu⟩ := card_pos.mp (show 0 < (P.front g t).card from
    lt_of_lt_of_le (by decide : 0 < 2) (P.front_two H lt low (by omega)))
  have out := P.two_cut_sides H lg.ge ld lt (Ne.symm td) cap ne vm' vc wm' wc (mem_filter.mp hu).1
  obtain ⟨high,e,eg,nt,ve⟩ := P.front_data hu
  have nf := P.exposed_no_free zero out high eg ve
  have found : ∃ i, P.len i ≤ 10 ∧ e ∈ P.edges i := by
    by_contra no
    exact nf (mem_filter.mpr ⟨mem_univ _,fun i il m => no ⟨i,il,m⟩⟩)
  obtain ⟨i,il,ei⟩ := found
  have len : P.len i = 10 := by
    have := P.size_cases i
    by_contra bad
    exact out (mem_biUnion.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,by omega⟩,
      (G.mem_supp _ _).mpr ⟨e,ei,ve⟩⟩)
  have id : i = d := by
    by_contra diff
    have it : i ≠ t := by intro h; subst i; contradiction
    have mi : i ∈ P.hits g 10 := mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,len⟩,
      e,mem_inter.mpr ⟨eg,ei⟩⟩
    have x : 1 < ((P.hits g 10).erase d).card :=
      one_lt_card.mpr ⟨i,mem_erase.mpr ⟨diff,mi⟩,t,ht,it⟩
    omega
  subst i
  have m : u ∈ G.supp (P.edges g ∩ P.edges d) := (G.mem_supp _ _).mpr
    ⟨e,mem_inter.mpr ⟨eg,ei⟩,ve⟩
  rcases P.high_unique st ne vm wm m high with h|h
  · exact out (h.symm ▸ vc)
  exact out (h.symm ▸ wc)


end Surface.Graph.Polygonal
end

-- SurfaceSwitch.lean
section

namespace Surface.Graph.Polygonal
open Finset
set_option maxHeartbeats 1500000

variable {V E F : Type} [DecidableEq V] [DecidableEq E] [DecidableEq F]
  [Fintype V] [Fintype E] [Fintype F] {G : Graph V E} (P : G.Polygonal F)

theorem occupied_three (H : G.Sparse 16) {f g u d : F} (ha : f ∈ P.activeA)
    (hd : P.hits f 10 = {d}) (ld : P.len d = 10) (lg : 12 ≤ P.len g) (lu : 12 ≤ P.len u)
    (fg : f ≠ g) (fu : f ≠ u) (gu : g ≠ u) :
    let T := ((P.edges f ∩ P.edges d) ∪ (P.edges g ∩ P.edges d)) ∪ (P.edges u ∩ P.edges d)
    P.overlapD g d + P.overlapD u d ≤ 6 ∧
    (P.overlapD g d + P.overlapD u d = 6 → T = P.edges d) := by
  have lf : 12 ≤ P.len f := (mem_filter.mp (mem_filter.mp ha).1).2
  have cd := P.short_circuit H (f := d) (by omega)
  have sz := P.simple_length cd
  have n := (P.active_interval H ha hd).1
  let T := ((P.edges f ∩ P.edges d) ∪ (P.edges g ∩ P.edges d)) ∪ (P.edges u ∩ P.edges d)
  have sub : T ⊆ P.edges d :=
    union_subset (union_subset inter_subset_right inter_subset_right) inter_subset_right
  have value : T.card = 4+P.overlapD g d+P.overlapD u d := by
    unfold T overlapD
    have dis := disjoint_union_left.mpr ⟨P.separate_d ld lf lu fu,P.separate_d ld lg lu gu⟩
    rw [card_union_eq_card_add_card.mpr dis,
      card_union_eq_card_add_card.mpr (P.separate_d ld lf lg fg),n]
  have m := card_le_card sub
  refine ⟨by omega,?_⟩
  intro h
  apply eq_of_subset_of_card_le sub
  rw [value,← sz,ld]
  omega

theorem cubic_forces_free (H : G.Sparse 16) {g u d : F} (ld : P.len d = 10)
    (lg : 12 ≤ P.len g) (lu : 12 ≤ P.len u) (gu : g ≠ u)
    {w : V} (gm : w ∈ P.front g d) (um : w ∈ P.front u d)
    (out : w ∉ P.core) (zero : P.extra g = 0) : 4 ≤ G.deg univ w := by
  obtain ⟨high,e,eg,en,we⟩ := P.front_data gm
  obtain ⟨_,k,ku,kn,wk⟩ := P.front_data um
  have nf := P.exposed_no_free zero out high eg we
  have ek : e ≠ k := by
    intro eq
    subst k
    apply nf
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    intro p lp ep
    have gp : g ≠ p := by intro h; subst p; omega
    have up : u ≠ p := by intro h; subst p; omega
    exact P.no_three gu gp up eg ku ep
  have sub : insert e (insert k (G.edgeStar (P.edges d) w)) ⊆ G.edgeStar univ w := by
    intro i hi
    rcases mem_insert.mp hi with rfl|h
    · exact mem_filter.mpr ⟨mem_univ _,we⟩
    rcases mem_insert.mp h with rfl|s
    · exact mem_filter.mpr ⟨mem_univ _,wk⟩
    exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp s).2⟩
  have low := card_le_card sub
  have ne : e ∉ insert k (G.edgeStar (P.edges d) w) := fun h =>
    (mem_insert.mp h).elim ek (fun t => en (mem_filter.mp t).1)
  have nk : k ∉ G.edgeStar (P.edges d) w := fun t => kn (mem_filter.mp t).1
  rw [card_insert_of_notMem ne,card_insert_of_notMem nk] at low
  have wd := G.supp_mono inter_subset_right (mem_filter.mp gm).1
  have size := (P.short_circuit H (f := d) (by omega)).regular w wd
  unfold Graph.deg at *
  omega

theorem switch_end (H : G.Sparse 16) {f g u o p d : F} {v x : V}
    (a : P.Hinge f g o d v) (b : P.Hinge f u p d x)
    (gu : g ≠ u) (s : P.solid g) (r : P.reset g)
    (three : P.overlapD g d = 3) (other : P.overlapD u d = 3) :
    ∃ w, w ∉ P.core ∧ 4 ≤ G.deg univ w ∧ ∃ e ∈ P.edges g ∩ P.edges d, w ∈ G.ends e := by
  have ld := a.small
  have lg := a.long
  have lu := b.long
  have lf : 12 ≤ P.len f := (mem_filter.mp (mem_filter.mp a.active).1).2
  have om : o ∈ P.hits g 8 := mem_filter.mpr
    ⟨mem_filter.mpr ⟨mem_univ _,(P.activeA_octagon H a.active a.first).1⟩,a.next.2⟩
  have dg : d ∈ P.hits g 10 := mem_filter.mpr
    ⟨mem_filter.mpr ⟨mem_univ _,ld⟩,card_pos.mp (show 0 < P.overlapD g d by omega)⟩
  have v1 := (mem_filter.mp a.turn).1
  have vc : v ∈ P.core := mem_biUnion.mpr ⟨o,mem_filter.mpr ⟨mem_univ _,a.first.1⟩,a.oct⟩
  have vg := P.front_shared H ld lg lf (Ne.symm a.distinct) a.other v1
  have many := P.front_two H ld (card_pos.mpr (mem_filter.mp dg).2)
    (by change P.overlapD g d < 10; omega)
  have count := card_erase_add_one vg
  obtain ⟨w,hw⟩ := card_pos.mp (show 0 < ((P.front g d).erase v).card by omega)
  obtain ⟨wv,wg⟩ := mem_erase.mp hw
  have out := P.outside_at_reset H s r om ld dg (Ne.symm wv) vg vc wg
  have wd : w ∈ G.supp (P.edges d) := G.supp_mono inter_subset_right (mem_filter.mp wg).1
  have wddeg := (P.short_circuit H (f := d) (by omega)).regular w wd
  have fresh : ¬ G.edgeStar (P.edges d) w ⊆ G.edgeStar (P.edges g ∩ P.edges d) w := by
    intro sub
    have le : G.deg (P.edges d) w ≤ G.deg (P.edges g ∩ P.edges d) w := card_le_card sub
    have := (mem_filter.mp wg).2
    omega
  obtain ⟨i,hi⟩ := sdiff_nonempty.mpr fresh
  obtain ⟨hi',n⟩ := mem_sdiff.mp hi
  obtain ⟨id,wi⟩ := mem_filter.mp hi'
  have no : i ∉ P.edges g ∩ P.edges d := fun h => n (mem_filter.mpr ⟨h,wi⟩)
  have eq := (P.occupied_three H a.active a.sole ld lg lu a.distinct b.distinct gu).2
    (by omega)
  have m := id
  rw [← eq] at m
  have hit : w ∈ G.supp (P.edges u ∩ P.edges d) := by
    rcases mem_union.mp m with ab|yes
    · rcases mem_union.mp ab with af|ag
      · have wf := (G.mem_supp _ _).mpr ⟨i,af,wi⟩
        have z := P.front_shared H ld lf lg a.distinct wf (mem_filter.mp wg).1
        exact False.elim (out (P.front_core a.sole
          (P.active_tight H (P.activeA_facts H a.active).1).2.2.1 z))
      exact False.elim (no ag)
    exact (G.mem_supp _ _).mpr ⟨i,yes,wi⟩
  have wu := P.front_shared H ld lu lg (Ne.symm gu) hit (mem_filter.mp wg).1
  have high := P.cubic_forces_free H ld lg lu gu wg wu out r.1
  exact ⟨w,out,high,(G.mem_supp _ _).mp (mem_filter.mp wg).1⟩


end Surface.Graph.Polygonal
end

-- SurfaceClaim.lean
section

namespace Surface.Graph.Polygonal.Route
open Finset
set_option maxHeartbeats 1200000

variable {V E F : Type} [DecidableEq V] [DecidableEq E] [DecidableEq F]
  [Fintype V] [Fintype E] [Fintype F] {G : Graph V E} {P : G.Polygonal F}
  (B : P.Route)

def wants (x : P.Ticket) :=
  P.solid (B.g x) ∧ P.reset (B.g x) ∧ P.overlapD (B.g x) (B.d x.1) = 3 ∧
  P.overlapD (B.g (x.1,!x.2)) (B.d x.1) = 3 ∧ B.g x ≠ B.g (x.1,!x.2)

instance (x : P.Ticket) : Decidable (B.wants x) := by unfold wants; infer_instance

def extra (x : P.Ticket) : ℕ := if B.wants x then 2 else 0

def requests (v : V) := univ.filter (fun x : P.Ticket =>
  B.wants x ∧ v ∉ P.core ∧ 4 ≤ G.deg univ v ∧
    v ∈ G.supp (P.edges (B.g x) ∩ P.edges (B.d x.1)))

theorem paid_pair (H : G.Sparse 16) (a : ↥P.activeA) :
    6 ≤ B.payment (a,false) + B.payment (a,true) + B.extra (a,false) + B.extra (a,true) := by
  have t := B.hinge (a,false)
  have u := B.hinge (a,true)
  have ca := B.cost_data H (g := B.g (a,false)) (x := (a,false)) (mem_filter.mpr ⟨mem_univ _,rfl⟩)
  have cb := B.cost_data H (g := B.g (a,true)) (x := (a,true)) (mem_filter.mpr ⟨mem_univ _,rfl⟩)
  have ba := ca.2.2.2
  have bb := cb.2.2.2
  by_cases same : B.g (a,false) = B.g (a,true)
  · have impossible : ¬ P.solid (B.g (a,false)) := by
      intro s
      have sub := B.solid_inj H s
      have false_eq : (a,false) = (a,true) := sub
        (show (a,false) ∈ B.book (B.g (a,false)) from mem_filter.mpr ⟨mem_univ _,rfl⟩)
        (show (a,true) ∈ B.book (B.g (a,false)) from mem_filter.mpr ⟨mem_univ _,same.symm⟩) rfl
      cases false_eq
    have paid : 3 ≤ B.payment (a,false) := by
      change 3 ≤ P.toll (B.g (a,false)) (B.d a)
      simp only [toll,impossible,false_and,ite_false]
      split <;> decide
    have payeq : B.payment (a,false) = B.payment (a,true) := by simp [payment,same]
    omega
  have limit := (P.occupied_three H t.active t.sole t.small t.long u.long t.distinct u.distinct same).1
  change P.overlapD (B.g (a,false)) (B.d a) + P.overlapD (B.g (a,true)) (B.d a) ≤ 6 at limit
  by_cases small : P.overlapD (B.g (a,false)) (B.d a) ≤ 2
  · have eq : B.payment (a,false) = 5 := ite_eq_left small
    omega
  by_cases other : P.overlapD (B.g (a,true)) (B.d a) ≤ 2
  · have eq : B.payment (a,true) = 5 := ite_eq_left other
    omega
  have left : P.overlapD (B.g (a,false)) (B.d a) = 3 := by omega
  have right : P.overlapD (B.g (a,true)) (B.d a) = 3 := by omega
  have l : 3 ≤ B.payment (a,false) + B.extra (a,false) := by
    by_cases request : B.wants (a,false)
    · have eq : B.extra (a,false) = 2 := ite_eq_left request
      omega
    have no : ¬ (P.solid (B.g (a,false)) ∧ P.reset (B.g (a,false))) :=
      fun h => request ⟨h.1,h.2,left,right,same⟩
    simp [payment,toll,left,no]
  have r : 3 ≤ B.payment (a,true) + B.extra (a,true) := by
    by_cases request : B.wants (a,true)
    · have eq : B.extra (a,true) = 2 := ite_eq_left request
      omega
    have no : ¬ (P.solid (B.g (a,true)) ∧ P.reset (B.g (a,true))) :=
      fun h => request ⟨h.1,h.2,right,left,Ne.symm same⟩
    simp [payment,toll,right,no]
  omega

theorem request_exists (H : G.Sparse 16) {x : P.Ticket} (m : B.wants x) :
    ∃ w, x ∈ B.requests w := by
  obtain ⟨s,r,n,k,diff⟩ := m
  obtain ⟨w,out,high,e,he,we⟩ := P.switch_end H (B.hinge x) (B.hinge (x.1,!x.2)) diff s r n k
  exact ⟨w,mem_filter.mpr ⟨mem_univ _,⟨s,r,n,k,diff⟩,out,high,(G.mem_supp _ _).mpr ⟨e,he,we⟩⟩⟩

theorem distinct_edges (H : G.Sparse 16) {v : V} {x y : P.Ticket}
    (hx : x ∈ B.requests v) (_hy : y ∈ B.requests v)
    (ne : x ≠ y) : Disjoint (P.edges (B.g x) ∩ P.edges (B.d x.1))
                          (P.edges (B.g y) ∩ P.edges (B.d y.1)) := by
  apply disjoint_left.mpr
  intro e m n
  have t := B.hinge x
  have u := B.hinge y
  have lg := t.long
  have lu := u.long
  have ld := t.small
  have lk := u.small
  have gx : B.g x ≠ B.d x.1 := by intro a; rw [a] at lg; omega
  have gy : B.g y ≠ B.d x.1 := by intro a; rw [a] at lu; omega
  have gk : B.g x ≠ B.d y.1 := by intro a; rw [a] at lg; omega
  have eq : B.g x = B.g y := Classical.byContradiction fun diff =>
    P.no_three diff gx gy (mem_inter.mp m).1 (mem_inter.mp n).1 (mem_inter.mp m).2
  have same : B.d x.1 = B.d y.1 := Classical.byContradiction fun diff =>
    P.no_three gx gk diff (mem_inter.mp m).1 (mem_inter.mp m).2 (mem_inter.mp n).2
  have s := (mem_filter.mp hx).2.1.1
  apply ne
  exact B.solid_inj H s
    (show x ∈ B.book (B.g x) from mem_filter.mpr ⟨mem_univ _,rfl⟩)
    (show y ∈ B.book (B.g x) from mem_filter.mpr ⟨mem_univ _,eq.symm⟩) same

theorem request_limit (H : G.Sparse 16) (v : V) :
    (B.requests v).card ≤ G.deg univ v := by
  let star := fun x : P.Ticket => G.edgeStar (P.edges (B.g x) ∩ P.edges (B.d x.1)) v
  have dis : ((B.requests v) : Set P.Ticket).PairwiseDisjoint star := by
    intro x hx y hy ne
    apply disjoint_left.mpr
    intro e m n
    exact disjoint_left.mp (B.distinct_edges H hx hy ne) (mem_filter.mp m).1 (mem_filter.mp n).1
  have sub : (B.requests v).biUnion star ⊆ G.edgeStar univ v := by
    intro e m
    obtain ⟨_,_,he⟩ := mem_biUnion.mp m
    exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp he).2⟩
  have le := card_le_card sub
  rw [card_biUnion dis] at le
  apply le_trans _ le
  calc
    _ = ∑ _x ∈ B.requests v, 1 := by simp
    _ ≤ _ := by
      apply sum_le_sum
      intro x hx
      exact (G.positive_iff _ _).mpr (mem_filter.mp hx).2.2.2.2

theorem joint_limit (H : G.Sparse 16) {v : V} (occupied : v ∈ G.supp univ) :
    12*((P.clients v).card : ℤ) + 4*(B.requests v).card ≤ 12*P.reserve v := by
  by_cases h : (B.requests v).Nonempty
  · obtain ⟨x,hx⟩ := h
    obtain ⟨_,out,high,_⟩ := (mem_filter.mp hx).2
    have zero : P.clients v = ∅ := eq_empty_iff_forall_notMem.mpr
      (fun _ m => out (P.direct_core (mem_filter.mp m).2))
    have := P.outside_reserve out high
    have := B.request_limit H v
    rw [zero,card_empty]
    omega
  have := P.clients_cap H occupied
  rw [not_nonempty_iff_eq_empty.mp h,card_empty]
  omega




end Surface.Graph.Polygonal.Route
end

-- SurfaceFinal.lean
section

namespace Surface.Graph.Polygonal
open Finset
set_option maxHeartbeats 1400000
variable {V E F : Type} [DecidableEq V] [DecidableEq E] [DecidableEq F]
  [Fintype V] [Fintype E] [Fintype F] {G : Graph V E} {P : G.Polygonal F}

namespace Route
variable (B : P.Route)

theorem all_tolls : ∑ g ∈ P.large, B.outlay g = ∑ x, B.payment x := by
  unfold outlay book
  simp only [sum_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro x _
  have m : B.g x ∈ P.large := mem_filter.mpr ⟨mem_univ _,(B.hinge x).long⟩
  rw [sum_eq_single_of_mem (B.g x) m]
  · simp
  intro g _ ne
  exact ite_eq_right (Ne.symm ne)

theorem all_extras (H : G.Sparse 16) :
    ∑ x, B.extra x ≤ 2*∑ v, (B.requests v).card := by
  have sum (v : V) : (B.requests v).card = ∑ x, if x ∈ B.requests v then 1 else 0 := by simp
  simp only [sum,mul_sum]
  rw [sum_comm]
  apply sum_le_sum
  intro x _
  by_cases request : B.wants x
  · obtain ⟨v,m⟩ := B.request_exists H request
    have l := single_le_sum (s := univ) (f := fun w => 2*(if x ∈ B.requests w then (1:ℕ) else 0))
      (fun _ _ => Nat.zero_le _) (mem_univ v)
    simpa only [extra,ite_eq_left request,ite_eq_left m,mul_one] using l
  unfold extra
  rw [ite_eq_right request]
  exact Nat.zero_le _

theorem collected (H : G.Sparse 16) :
    6*P.activeA.card ≤ ∑ g ∈ P.large, B.outlay g + 2*∑ v, (B.requests v).card := by
  have low : ∑ _a : ↥P.activeA, 6 ≤ ∑ x : P.Ticket, (B.payment x+B.extra x) := by
    rw [Fintype.sum_prod_type]
    apply sum_le_sum
    intro a _
    rw [Fintype.sum_bool]
    have := B.paid_pair H a
    omega
  rw [sum_add_distrib] at low
  simp only [sum_const,card_univ,Fintype.card_coe,smul_eq_mul] at low
  rw [B.all_tolls]
  have := B.all_extras H
  omega

theorem joint_total (H : G.Sparse 16) (occupied : G.supp univ = univ) :
    12*(∑ g ∈ P.large, ∑ v, if P.direct v g then (1:ℤ) else 0) +
    4*(∑ v, ((B.requests v).card : ℤ)) ≤ 12*∑ v, P.reserve v := by
  have le : ∑ v, (12*((P.clients v).card : ℤ) + 4*(B.requests v).card) ≤
      ∑ v, 12*P.reserve v :=
    sum_le_sum fun v _ => B.joint_limit H (by rw [occupied]; exact mem_univ _)
  rw [sum_add_distrib,← mul_sum,← mul_sum,← mul_sum] at le
  rw [sum_comm]
  simpa [clients] using le

include B in
theorem balance (H : G.Sparse 16) (occupied : G.supp univ = univ) :
    ∑ g ∈ P.large, P.deficit g ≤ 6*∑ v, P.reserve v := by
  have localSum : ∑ g ∈ P.large, (2*P.deficit g+P.paidToM g+2*B.outlay g) ≤
      ∑ g ∈ P.large, (12*(∑ v, if P.direct v g then (1:ℤ) else 0)+
        P.receivedM g+(if g ∈ P.activeA then 12 else 0)) :=
    sum_le_sum fun g hg => B.local_bound H g hg
  have awards : ∑ g ∈ P.large, (if g ∈ P.activeA then (12:ℤ) else 0) =
      12*(P.activeA.card : ℤ) := by
    have eq : P.large.filter (fun g => g ∈ P.activeA) = P.activeA := by
      ext g
      exact ⟨fun h => (mem_filter.mp h).2,fun h => mem_filter.mpr ⟨(mem_filter.mp h).1,h⟩⟩
    rw [← sum_filter,eq,sum_const,nsmul_eq_mul,mul_comm]
  simp only [sum_add_distrib,← mul_sum,awards,P.transfer_M H] at localSum
  have all : 6*(P.activeA.card : ℤ) ≤
      ∑ g ∈ P.large, (B.outlay g : ℤ) + 2*(∑ v, ((B.requests v).card : ℤ)) := by
    exact_mod_cast B.collected H
  have := B.joint_total H occupied
  omega

end Route
variable (P)

include P in
/-- The endpoint inequalities for any combinatorial cellular map with
the stated local hypotheses. The proof chooses its payment routes
internally and uses actual theta edge sets for all penalties. -/
theorem endpoints (H : G.Sparse 16) (occupied : G.supp univ = univ) :
    Surface.Endpoints (Fintype.card V : ℤ) (Fintype.card E : ℤ)
      ((Fintype.card V : ℤ)-Fintype.card E+Fintype.card F)
      (G.copies 2 8 8) (G.copies 2 6 10) (G.copies 4 6 8) := by
  obtain ⟨B⟩ := P.routing H
  exact P.funded H occupied (B.balance H occupied)

include P in
/-- The q-free inequality in integer normalization. -/
theorem q_free (H : G.Sparse 16) (occupied : G.supp univ = univ) :
    180*(Fintype.card E : ℤ)+240*((Fintype.card V : ℤ)-Fintype.card E+Fintype.card F)
      ≤ 222*(Fintype.card V : ℤ)+6*G.copies 2 8 8+5*G.copies 2 6 10+2*G.copies 4 6 8 :=
  (P.endpoints H occupied).2.1




end Surface.Graph.Polygonal
end

-- SurfaceStrips.lean
section


/-!
Two-terminal strips. This file uses a compressed representation. Each
row has k plain six-edge lanes and k lanes with two arms and a split.
All path interiors are private. The proof of local sparsity uses weighted
subgraph counts, without listing cycles. The tight cases are classified
by the actual selected branches of the strip.
-/

namespace Surface.Strips
open Finset

set_option maxHeartbeats 1200000

/-- Interior vertices met by selected edges of a path of length n.
Internal vertex i is between consecutive edges i and i+1. -/
def touched (n : ℕ) (s : Finset ℕ) :=
  (range (n-1)).filter (fun i => i ∈ s ∨ i+1 ∈ s)

/-- In a partially used path, associate each selected edge to its end
towards a missing edge. This injection pays for every chosen edge. -/
theorem partial_path {n : ℕ} {s : Finset ℕ} (sub : s ⊆ range n) (miss : s ≠ range n) :
    s.card ≤ (touched n s).card := by
  obtain ⟨p,hp,notp⟩ := (Finset.ssubset_iff_of_subset sub).mp
    (Finset.ssubset_iff_subset_ne.mpr ⟨sub,miss⟩)
  have lp := mem_range.mp hp
  let f : ℕ → ℕ := fun i => if i < p then i else i-1
  have ne (i : ℕ) (hi : i ∈ s) : i ≠ p := by
    intro h
    subst i
    contradiction
  apply Finset.card_le_card_of_injOn f
  · intro i hi
    have li := mem_range.mp (sub hi)
    have ni := ne i hi
    apply mem_filter.mpr
    unfold f
    split
    · exact ⟨mem_range.mpr (by omega),Or.inl hi⟩
    · refine ⟨mem_range.mpr (by omega),Or.inr ?_⟩
      rwa [show i-1+1=i by omega]
  · intro i hi j hj same
    have ni := ne i hi
    have nj := ne j hj
    unfold f at same
    split_ifs at same <;> omega

theorem whole_path (n : ℕ) : touched n (range n) = range (n-1) := by
  ext i
  simp [touched]
  omega

inductive Kind where
  | q | t | r
  deriving Repr, DecidableEq

def a : Kind → ℤ
  | .t => 2
  | _ => 4

def b : Kind → ℤ
  | .q => 4
  | _ => 6

def arm : Kind → ℤ
  | .r => 1
  | _ => 2

def bit (p : Bool) : ℤ := if p then 1 else 0

structure Cell where
  l : Bool
  first : Bool
  second : Bool
  r : Bool
  deriving Repr, DecidableEq, Fintype

def emptyCell : Cell := ⟨false,false,false,false⟩
def through : Cell := ⟨true,true,false,true⟩
def whole : Cell := ⟨true,true,true,true⟩

namespace Cell

/-- The two ports count only if an adjacent branch was selected. -/
def ports (s : Cell) :=
  bit (s.l || s.first || s.second) + bit (s.r || s.first || s.second)

def cost (family : Kind) (s : Cell) : ℤ :=
  s.ports + (bit s.l+bit s.r)*(arm family-1) +
  bit s.first*(a family-1) + bit s.second*(b family-1)

def edges (family : Kind) (s : Cell) : ℤ :=
  (bit s.l+bit s.r)*arm family + bit s.first*a family + bit s.second*b family

def gain (s : Cell) : ℤ := bit s.l+bit s.first+bit s.second+bit s.r-s.ports

theorem count (family : Kind) (s : Cell) : edges family s = cost family s + s.gain := by
  unfold edges cost gain
  ring

/-- All 16 local selections, proved by reduction in the kernel. -/
theorem estimates (family : Kind) (s : Cell) :
    0 ≤ cost family s ∧ 5*s.gain ≤ cost family s ∧
    ((s.l = false ∨ s.r = false) → 9*s.gain ≤ cost family s) ∧
    (s.l = false → s.r = false → s.gain ≤ 0) ∧
    (5*s.gain = cost family s ↔
      s = emptyCell ∨ s = whole ∨ (s = through ∧ family ≠ .q)) := by
  obtain ⟨l,u,v,r⟩ := s
  cases family <;> cases l <;> cases u <;> cases v <;> cases r <;> decide +kernel

end Cell

structure Selection (k : ℕ) where
  plain : Finset (Fin k)
  split : Fin k → Cell
  deriving DecidableEq

namespace Selection

variable {k : ℕ}

def valid (s : Selection k) (x y : Bool) : Prop :=
  (s.plain.Nonempty → x = true ∧ y = true) ∧
  ∀ i, ((s.split i).l = true → x = true) ∧ ((s.split i).r = true → y = true)

def cost (family : Kind) (s : Selection k) : ℤ :=
  5*(s.plain.card : ℤ) + ∑ i, Cell.cost family (s.split i)

def gain (s : Selection k) : ℤ :=
  (s.plain.card : ℤ) + ∑ i, (s.split i).gain

def edges (family : Kind) (s : Selection k) : ℤ :=
  6*(s.plain.card : ℤ) + ∑ i, Cell.edges family (s.split i)

def vertices (family : Kind) (s : Selection k) (x y : Bool) : ℤ := bit x + bit y + cost family s

def tight (family : Kind) (s : Selection k) : Prop :=
  ∀ i, s.split i = emptyCell ∨ s.split i = whole ∨ (s.split i = through ∧ family ≠ .q)

theorem accounting (family : Kind) (s : Selection k) : edges family s = cost family s + s.gain := by
  unfold edges cost gain
  simp only [Cell.count,Finset.sum_add_distrib]
  omega

theorem five (family : Kind) (s : Selection k) : 5*s.gain ≤ cost family s := by
  have h : ∑ i, 5*(s.split i).gain ≤ ∑ i, Cell.cost family (s.split i) :=
    sum_le_sum (fun i _ => (Cell.estimates family (s.split i)).2.1)
  rw [← Finset.mul_sum] at h
  unfold gain cost
  omega

theorem zero_plain {s : Selection k} {x y : Bool} (hv : s.valid x y)
    (one : x = false ∨ y = false) : s.plain.card = 0 := by
  by_contra bad
  have h := hv.1 (card_pos.mp (by omega))
  rcases one with h1|h1 <;> simp [h1] at h

theorem nine (family : Kind) (s : Selection k) (x y : Bool) (hv : s.valid x y)
    (one : x = false ∨ y = false) : 9*s.gain ≤ cost family s := by
  have h : ∑ i, 9*(s.split i).gain ≤ ∑ i, Cell.cost family (s.split i) := by
    apply sum_le_sum
    intro i _
    have ⟨hl,hr⟩ := hv.2 i
    apply (Cell.estimates family (s.split i)).2.2.1
    rcases one with hx|hy
    · left
      cases h : (s.split i).l <;> simp [hx,h] at hl ⊢
    · right
      cases h : (s.split i).r <;> simp [hy,h] at hr ⊢
  rw [← Finset.mul_sum] at h
  unfold gain cost
  rw [zero_plain hv one]
  omega

theorem none (family : Kind) (s : Selection k) (hv : s.valid false false) : s.gain ≤ 0 := by
  have h : ∑ i, (s.split i).gain ≤ 0 := by
    apply sum_nonpos
    intro i _
    obtain ⟨l,r⟩ := hv.2 i
    apply (Cell.estimates family (s.split i)).2.2.2.1
    · cases h : (s.split i).l <;> simp [h] at l ⊢
    · cases h : (s.split i).r <;> simp [h] at r ⊢
  unfold gain
  rw [zero_plain hv (Or.inl rfl)]
  omega

theorem equality (family : Kind) (s : Selection k) (he : 5*s.gain = cost family s) : tight family s := by
  have h : ∑ i, (Cell.cost family (s.split i) - 5*(s.split i).gain) = 0 := by
    rw [sum_sub_distrib,← Finset.mul_sum]
    unfold gain cost at he
    omega
  have hp : ∀ i ∈ (univ : Finset (Fin k)), 0 ≤ Cell.cost family (s.split i) - 5*(s.split i).gain :=
    fun i _ => sub_nonneg.mpr (Cell.estimates family (s.split i)).2.1
  intro i
  have hz := (sum_eq_zero_iff_of_nonneg hp).mp h i (mem_univ _)
  exact (Cell.estimates family (s.split i)).2.2.2.2.mp (by omega)

/-- Every selected collection with more edges than vertices and at most
17 vertices has exactly 17 vertices and 18 edges. Both terminals must be
present and every chosen lane is tight, for every size k. -/
theorem classify (family : Kind) (s : Selection k) (x y : Bool) (hv : s.valid x y)
    (small : vertices family s x y ≤ 17) (excess : vertices family s x y < edges family s) :
    x = true ∧ y = true ∧ vertices family s x y = 17 ∧ edges family s = 18 ∧
    s.gain = 3 ∧ tight family s := by
  have hs := accounting family s
  have f := five family s
  cases x <;> cases y
  · have := none family s hv
    simp [vertices,bit] at small excess
    omega
  · have := nine family s _ _ hv (Or.inl rfl)
    simp [vertices,bit] at small excess
    omega
  · have := nine family s _ _ hv (Or.inr rfl)
    simp [vertices,bit] at small excess
    omega
  · simp [vertices,bit] at small excess ⊢
    exact ⟨by omega,by omega,by omega,equality family s (by omega)⟩

theorem sparse16 (family : Kind) (s : Selection k) (x y : Bool) (hv : s.valid x y)
    (small : vertices family s x y ≤ 16) : edges family s ≤ vertices family s x y := by
  by_contra bad
  have h := classify family s x y hv (by omega) (by omega)
  omega

/-- Extra path fragments and isolated vertices cannot create a cheaper
counterexample. Each omitted proper path contributes at least as many
private internal vertices as edges by partial_path. -/
theorem expanded16 (family : Kind) (s : Selection k) (x y : Bool) (hv : s.valid x y)
    (parts : List (ℕ × Finset ℕ))
    (proper : ∀ p ∈ parts, p.2 ⊂ range p.1)
    (extra : ℤ) (nonnegative : 0 ≤ extra)
    (small : vertices family s x y + ((parts.map (fun p => (touched p.1 p.2).card)).sum : ℕ) +
      extra ≤ 16) :
    edges family s + ((parts.map (fun p => p.2.card)).sum : ℕ) ≤
      vertices family s x y + ((parts.map (fun p => (touched p.1 p.2).card)).sum : ℕ) + extra := by
  have h : (parts.map (fun p => p.2.card)).sum ≤
      (parts.map (fun p => (touched p.1 p.2).card)).sum := by
    clear small
    induction parts with
    | nil => simp
    | cons p ps ih =>
      have hs := Finset.ssubset_iff_subset_ne.mp (proper p (by simp))
      have h1 := partial_path hs.1 hs.2
      have h2 := ih (fun q hq => proper q (by simp [hq]))
      simp only [List.map_cons,List.sum_cons]
      omega
  have := sparse16 family s x y hv (by omega)
  omega

def wholes (s : Selection k) : Finset (Fin k) := univ.filter fun i => s.split i = whole
def shorts (s : Selection k) : Finset (Fin k) := univ.filter fun i => s.split i = through

theorem only_tight (family : Kind) (s : Selection k) (h : tight family s) :
    s.gain = (s.plain.card : ℤ)+2*(s.wholes.card : ℤ)+s.shorts.card := by
  have he : ∑ i, (s.split i).gain =
      ∑ i, ((if s.split i = whole then (2:ℤ) else 0) +
            (if s.split i = through then (1:ℤ) else 0)) := by
    apply sum_congr rfl
    intro i _
    rcases h i with hs|hs|⟨hs,_⟩ <;> rw [hs] <;> decide +kernel
  have two : ∑ i, (if s.split i = whole then (2:ℤ) else 0) = 2*(s.wholes.card : ℤ) := by
    rw [← sum_filter]
    simp [wholes,mul_comm]
  have one : ∑ i, (if s.split i = through then (1:ℤ) else 0) = (s.shorts.card : ℤ) := by
    rw [← sum_filter]
    simp [shorts]
  unfold gain
  rw [he,sum_add_distrib,two,one]
  omega

theorem shape (family : Kind) (s : Selection k) (x y : Bool) (hv : s.valid x y)
    (n : vertices family s x y = 17) (m : edges family s = 18) :
    tight family s ∧
    ((s.wholes.card = 0 ∧ s.plain.card+s.shorts.card = 3) ∨
     (s.wholes.card = 1 ∧ s.plain.card+s.shorts.card = 1)) := by
  have ⟨_,_,_,_,g,h⟩ := classify family s x y hv (by omega) (by omega)
  have eq := only_tight family s h
  exact ⟨h,by omega⟩

end Selection



end Surface.Strips
end

-- SurfaceStripNet.lean
section


/-! # Finite cells of the three strip families

A cell has a simple six-edge lane and a split lane. The two hubs
are shared across cells. Edges 0 through 5, and private vertices
0 through 4, belong to the simple lane. Vertices 5 and 6 are ports.
-/
namespace Surface.Strips.Net
open Finset
set_option maxHeartbeats 2500000
abbrev Hub := Bool
abbrev Spot := Hub ⊕ Fin 15
abbrev Link := Fin 18
abbrev V (k : ℕ) := Hub ⊕ Fin k × Fin 15
abbrev E (k : ℕ) := Fin k × Link

def X : Spot := .inl false
def Y : Spot := .inl true

def src : Kind → Link → Spot
  | .q => ![X, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, X, .inr 7, Y, .inr 8, .inr 5, .inr 9, .inr 10, .inr 11, .inr 5, .inr 12, .inr 13, .inr 14]
  | .t => ![X, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, X, .inr 7, Y, .inr 8, .inr 5, .inr 9, .inr 5, .inr 10, .inr 11, .inr 12, .inr 13, .inr 14]
  | .r => ![X, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, X, Y, .inr 5, .inr 7, .inr 8, .inr 9, .inr 5, .inr 10, .inr 11, .inr 12, .inr 13, .inr 14]

def dst : Kind → Link → Spot
  | .q => ![.inr 0, .inr 1, .inr 2, .inr 3, .inr 4, Y, .inr 7, .inr 5, .inr 8, .inr 6, .inr 9, .inr 10, .inr 11, .inr 6, .inr 12, .inr 13, .inr 14, .inr 6]
  | .t => ![.inr 0, .inr 1, .inr 2, .inr 3, .inr 4, Y, .inr 7, .inr 5, .inr 8, .inr 6, .inr 9, .inr 6, .inr 10, .inr 11, .inr 12, .inr 13, .inr 14, .inr 6]
  | .r => ![.inr 0, .inr 1, .inr 2, .inr 3, .inr 4, Y, .inr 5, .inr 6, .inr 7, .inr 8, .inr 9, .inr 6, .inr 10, .inr 11, .inr 12, .inr 13, .inr 14, .inr 6]

def plain : Finset Link := {0,1,2,3,4,5}

def left : Kind → Finset Link
  | .q => {6, 7}
  | .t => {6, 7}
  | .r => {6}

def right : Kind → Finset Link
  | .q => {8, 9}
  | .t => {8, 9}
  | .r => {7}

def arcA : Kind → Finset Link
  | .q => {10, 11, 12, 13}
  | .t => {10, 11}
  | .r => {8, 9, 10, 11}

def arcB : Kind → Finset Link
  | .q => {14, 15, 16, 17}
  | .t => {12, 13, 14, 15, 16, 17}
  | .r => {12, 13, 14, 15, 16, 17}


def inner (kind : Kind) := arcA kind ∪ arcB kind
def flankA (kind : Kind) := plain ∪ left kind ∪ right kind ∪ arcA kind
def flankB (kind : Kind) := plain ∪ left kind ∪ right kind ∪ arcB kind

def ends (kind : Kind) (e : Link) : Finset Spot := {src kind e, dst kind e}

theorem valid (kind : Kind) :
    (∀ e, (ends kind e).card = 2) ∧
    (∀ e f, ends kind e = ends kind f → e = f) ∧
    (∀ e, ∃ v : Fin 15, Sum.inr v ∈ ends kind e) ∧
    (∀ e (v : Fin 15), Sum.inr v ∈ ends kind e → (v.val < 5 ↔ e.val < 6)) := by
  cases kind <;> decide +kernel

def localGraph (kind : Kind) : Graph Spot Link :=
  ⟨ends kind,(valid kind).1,fun e f => (valid kind).2.1 e f⟩

variable {k : ℕ}

def place (i : Fin k) : Spot → V k
  | .inl b => .inl b
  | .inr v => .inr (i,v)

def extend (i j : Fin k) : Spot → V k
  | .inl b => .inl b
  | .inr v => .inr (if v.val < 5 then j else i, v)

def link (i j : Fin k) (e : Link) : E k :=
  (if e.val < 6 then j else i, e)

theorem place_inj (i : Fin k) : Function.Injective (place i) := by
  rintro (x|x) (y|y) <;> simp [place]

theorem extend_inj (i j : Fin k) : Function.Injective (extend i j) := by
  rintro (x|x) (y|y) <;> simp [extend]

theorem link_inj (i j : Fin k) : Function.Injective (link i j) := by
  intro e f h
  exact congrArg Prod.snd h

def tips (kind : Kind) (x : E k) := (ends kind x.2).image (place x.1)

theorem tips_card (kind : Kind) (x : E k) : (tips kind x).card = 2 := by
  rw [tips,card_image_of_injective _ (place_inj _)]
  exact (valid kind).1 _

theorem internal (kind : Kind) (i j : Fin k) (e : Link) (v : Fin 15) :
    Sum.inr (j,v) ∈ tips kind (i,e) ↔ i = j ∧ Sum.inr v ∈ ends kind e := by
  rw [tips,mem_image]
  constructor
  · rintro ⟨b|a,h,r⟩
    · simp [place] at r
    · simp only [place,Sum.inr.injEq,Prod.mk.injEq] at r
      exact ⟨r.1,r.2 ▸ h⟩
  · rintro ⟨rfl,h⟩
    exact ⟨.inr v,h,rfl⟩

theorem terminal (kind : Kind) (i : Fin k) (e : Link) (b : Hub) :
    Sum.inl b ∈ tips kind (i,e) ↔ Sum.inl b ∈ ends kind e := by
  rw [tips,mem_image]
  constructor
  · rintro ⟨x|x,h,r⟩
    · simp [place] at r
      exact r ▸ h
    · simp [place] at r
  · exact fun h => ⟨.inl b,h,rfl⟩

theorem tips_inj (kind : Kind) : Function.Injective (tips (k:=k) kind) := by
  rintro ⟨i,e⟩ ⟨j,f⟩ h
  obtain ⟨v,hv⟩ := (valid kind).2.2.1 e
  have hi := (internal kind i i e v).mpr ⟨rfl,hv⟩
  rw [h,internal] at hi
  have hji := hi.1
  subst j
  have hh : ends kind e = ends kind f := by
    ext a
    cases a with
    | inl b => rw [← terminal kind i e,← terminal kind i f,h]
    | inr x =>
      have he := internal kind i i e x
      have hf := internal kind i i f x
      rw [h] at he
      simp only [true_and,eq_self] at he hf
      exact he.symm.trans hf
  rw [(valid kind).2.1 e f hh]

def graph (k : ℕ) (kind : Kind) : Graph (V k) (E k) :=
  ⟨tips kind,tips_card kind,tips_inj kind⟩

theorem link_ends (kind : Kind) (i j : Fin k) (e : Link) :
    (graph k kind).ends (link i j e) = (ends kind e).image (extend i j) := by
  change (ends kind e).image (place (if e.val < 6 then j else i)) = _
  apply image_congr
  rintro (b|v) h
  · rfl
  · simp only [extend,place,(valid kind).2.2.2 e v h]

def embed (i j : Fin k) (s : Finset Link) := s.image (link i j)

theorem embed_card (i j : Fin k) (s : Finset Link) :
    (embed i j s).card = s.card := card_image_of_injective _ (link_inj i j)

theorem embed_supp (kind : Kind) (i j : Fin k) (s : Finset Link) :
    (graph k kind).supp (embed i j s) = ((localGraph kind).supp s).image (extend i j) := by
  ext v
  simp only [Graph.mem_supp,embed,mem_image]
  constructor
  · rintro ⟨_,⟨e,he,rfl⟩,hv⟩
    rw [link_ends] at hv
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hv
    exact ⟨x,⟨e,he,hx⟩,rfl⟩
  · rintro ⟨x,⟨e,he,hx⟩,rfl⟩
    exact ⟨_,⟨e,he,rfl⟩,by rw [link_ends];exact mem_image_of_mem _ hx⟩

theorem embed_star (kind : Kind) (i j : Fin k) (s : Finset Link) (v : Spot) :
    (graph k kind).edgeStar (embed i j s) (extend i j v) =
      embed i j ((localGraph kind).edgeStar s v) := by
  ext x
  simp only [Graph.edgeStar,mem_filter,embed,mem_image]
  constructor
  · rintro ⟨⟨e,he,rfl⟩,hv⟩
    rw [link_ends] at hv
    obtain ⟨w,hw,heq⟩ := mem_image.mp hv
    have := extend_inj i j heq
    subst w
    exact ⟨e,⟨he,hw⟩,rfl⟩
  · rintro ⟨e,⟨he,hv⟩,rfl⟩
    exact ⟨⟨_,he,rfl⟩,by rw [link_ends];exact mem_image_of_mem _ hv⟩

theorem embed_deg (kind : Kind) (i j : Fin k) (s : Finset Link) (v : Spot) :
    (graph k kind).deg (embed i j s) (extend i j v) = (localGraph kind).deg s v := by
  rw [Graph.deg,embed_star,embed_card]
  rfl

end Surface.Strips.Net
end

-- SurfaceStripCore.lean
section

/-! Connectivity, occupancy and the three face circuits. -/
namespace Surface.Strips.Net
open Finset
set_option maxHeartbeats 2600000
variable {k : ℕ} {kind : Kind}

def innerList : Kind → List Link
  | .q => [10,11,12,13,17,16,15,14]
  | .t => [10,11,17,16,15,14,13,12]
  | .r => [8,9,10,11,17,16,15,14,13,12]

def flankAList : Kind → List Link
  | .q => [6,7,10,11,12,13,9,8,5,4,3,2,1,0]
  | .t => [6,7,10,11,9,8,5,4,3,2,1,0]
  | .r => [6,8,9,10,11,7,5,4,3,2,1,0]

def flankBList : Kind → List Link
  | .q => [6,7,14,15,16,17,9,8,5,4,3,2,1,0]
  | .t => [6,7,12,13,14,15,16,17,9,8,5,4,3,2,1,0]
  | .r => [6,12,13,14,15,16,17,7,5,4,3,2,1,0]

def arcList : Kind → List Link
  | .q => [10,11,12,13]
  | .t => [10,11]
  | .r => [8,9,10,11]

def allList : Kind → List Link
  | .q => [10,11,12,13,17,16,15,14,7,6,0,1,2,3,4,5,8,9]
  | .t => [10,11,17,16,15,14,13,12,7,6,0,1,2,3,4,5,8,9]
  | .r => [8,9,10,11,17,16,15,14,13,12,6,0,1,2,3,4,5,7]


def Row (kind : Kind) (s : Finset Link) (l : List Link) : Prop :=
  l ≠ [] ∧ l.toFinset = s ∧ l.IsChain (fun e f => (ends kind e ∩ ends kind f).Nonempty)

instance (kind : Kind) (s : Finset Link) (l : List Link) : Decidable (Row kind s l) := by
  unfold Row
  infer_instance

def Circle (kind : Kind) (s : Finset Link) (l : List Link) : Prop :=
  Row kind s l ∧ ∀ v ∈ (localGraph kind).supp s, (localGraph kind).deg s v = 2

instance (kind : Kind) (s : Finset Link) (l : List Link) : Decidable (Circle kind s l) := by
  unfold Circle
  infer_instance

theorem faces (kind : Kind) :
    Circle kind (inner kind) (innerList kind) ∧ Circle kind (flankA kind) (flankAList kind) ∧
    Circle kind (flankB kind) (flankBList kind) := by
  cases kind <;> decide +kernel

theorem whole_row (kind : Kind) :
    Row kind univ (allList kind) ∧
    (localGraph kind).supp univ = univ ∧ X ∈ ends kind 0 := by
  cases kind <;> decide +kernel

theorem common_row (kind : Kind) : Row kind (arcA kind) (arcList kind) ∧
    (∀ v ∈ (localGraph kind).supp (arcA kind), (localGraph kind).deg (arcA kind) v ≤ 2) ∧
    ((localGraph kind).supp (arcA kind)).card = (arcA kind).card+1 := by
  cases kind <;> decide +kernel

theorem constant_row (i j : Fin k) {s : Finset Link} {l : List Link} (h : Row kind s l)
    (a : Finset (E k)) (w : Finset (E k)) (sub : embed i j s ⊆ w)
    (bad : ¬ ∃ v ∈ (graph k kind).supp a, v ∈ (graph k kind).supp (w \ a))
    {e f : Link} (he : e ∈ s) (hf : f ∈ s) :
    link i j e ∈ a ↔ link i j f ∈ a := by
  let P := fun x => link i j x ∈ a
  have step (u v : Link) (hu : u ∈ s) (hv : v ∈ s) (ht : (ends kind u ∩ ends kind v).Nonempty) :
      P u → P v := by
    intro hyp
    by_contra no
    obtain ⟨z,hz⟩ := ht
    obtain ⟨zl,zr⟩ := mem_inter.mp hz
    refine bad ⟨extend i j z,((graph k kind).mem_supp _ _).mpr ⟨_,hyp,?_⟩,
      ((graph k kind).mem_supp _ _).mpr
        ⟨link i j v,mem_sdiff.mpr ⟨sub (mem_image_of_mem _ hv),no⟩,?_⟩⟩
    · rw [link_ends]
      exact mem_image_of_mem _ zl
    · rw [link_ends]
      exact mem_image_of_mem _ zr
  have chain : ∀ q : List Link, q.toFinset ⊆ s →
      q.IsChain (fun x y => (ends kind x ∩ ends kind y).Nonempty) →
      q.IsChain (fun x y => P x ↔ P y) := by
    intro q
    induction q using List.twoStepInduction with
    | nil => simp
    | singleton => simp
    | cons_cons x y q _ ih =>
      intro hs hm
      rw [List.isChain_cons_cons] at hm ⊢
      have hx := hs (show x ∈ (x::y::q).toFinset by simp)
      have hy := hs (show y ∈ (x::y::q).toFinset by simp)
      refine ⟨⟨step x y hx hy hm.1,step y x hy hx (by rw [inter_comm];exact hm.1)⟩,ih y ?_ hm.2⟩
      intro z hz
      exact hs (by rw [List.toFinset_cons]; exact mem_insert_of_mem hz)
  have hc := chain l (le_of_eq h.2.1) h.2.2
  have hall : ∀ d ∈ l, P (l.head h.1) ↔ P d :=
    hc.induction (fun d => P (l.head h.1) ↔ P d) _
      (fun {_ _} eq p => p.trans eq) (fun _ => Iff.rfl)
  rw [← h.2.1] at he hf
  exact (hall _ (List.mem_toFinset.mp he)).symm.trans (hall _ (List.mem_toFinset.mp hf))

theorem joined_row (i j : Fin k) {s : Finset Link} {l : List Link} (h : Row kind s l) :
    (embed i j s).Nonempty ∧ (graph k kind).Joined (embed i j s) := by
  constructor
  · have hne : l ≠ [] := h.1
    have hh := List.head_mem hne
    have he : l.head hne ∈ s := h.2.1 ▸ (List.mem_toFinset.mpr hh)
    exact ⟨_,mem_image_of_mem (link i j) he⟩
  intro a sub ha
  by_contra bad
  obtain ⟨x,hx⟩ := ha
  obtain ⟨e,he,rfl⟩ := mem_image.mp (sub.1 hx)
  apply sub.2
  intro y hy
  obtain ⟨f,hf,rfl⟩ := mem_image.mp hy
  exact (constant_row i j h a _ (Subset.refl _) bad he hf).mp hx

theorem circle_lift (i j : Fin k) {s : Finset Link} {l : List Link} (h : Circle kind s l) :
    (graph k kind).Circuit (embed i j s) := by
  obtain ⟨ne,hc⟩ := joined_row i j h.1
  refine ⟨ne,hc,?_⟩
  intro v hv
  rw [embed_supp] at hv
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hv
  rw [embed_deg]
  exact h.2 x hx

theorem circuit_inner (kind : Kind) (i j : Fin k) : (graph k kind).Circuit (embed i j (inner kind)) :=
  circle_lift i j (faces kind).1

theorem circuit_A (kind : Kind) (i j : Fin k) : (graph k kind).Circuit (embed i j (flankA kind)) :=
  circle_lift i j (faces kind).2.1

theorem circuit_B (kind : Kind) (i j : Fin k) : (graph k kind).Circuit (embed i j (flankB kind)) :=
  circle_lift i j (faces kind).2.2

theorem path_A (kind : Kind) (i j : Fin k) : (graph k kind).Path (embed i j (arcA kind)) := by
  obtain ⟨hrow,hdeg,hsize⟩ := common_row kind
  obtain ⟨ne,hc⟩ := joined_row i j hrow
  refine ⟨ne,hc,?_,?_⟩
  · intro v hv
    rw [embed_supp] at hv
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hv
    rw [embed_deg]
    exact hdeg x hx
  · rw [embed_card,embed_supp,card_image_of_injective _ (extend_inj _ _)]
    exact hsize

theorem occupied [NeZero k] (kind : Kind) : (graph k kind).supp univ = univ := by
  have all (i : Fin k) (z : Spot) : extend i i z ∈ (graph k kind).supp univ := by
    apply (graph k kind).supp_mono (subset_univ (embed i i univ))
    rw [embed_supp,(whole_row kind).2.1]
    exact mem_image_of_mem _ (mem_univ z)
  apply eq_univ_of_forall
  rintro (b|⟨i,v⟩)
  · exact all 0 (.inl b)
  · simpa [extend] using all i (.inr v)

theorem hub_touch (kind : Kind) (i : Fin k) :
    Sum.inl false ∈ (graph k kind).ends (i,0) :=
  (terminal kind i _ false).mpr (whole_row kind).2.2

theorem connected [NeZero k] (kind : Kind) : (graph k kind).Joined univ := by
  intro a ha na
  by_contra bad
  have same (i : Fin k) (e : Link) : (i,e) ∈ a ↔ (i,(0:Link)) ∈ a := by
    simpa [link] using constant_row i i (whole_row kind).1 a univ (subset_univ _) bad
      (mem_univ e) (mem_univ 0)
  obtain ⟨⟨i,e⟩,he⟩ := na
  have hi := (same i e).mp he
  apply ha.2
  rintro ⟨j,f⟩ _
  apply (same j f).mpr
  by_contra h
  exact bad ⟨.inl false,((graph k kind).mem_supp _ _).mpr ⟨_,hi,hub_touch kind i⟩,
    ((graph k kind).mem_supp _ _).mpr ⟨_,mem_sdiff.mpr ⟨mem_univ _,h⟩,hub_touch kind j⟩⟩

theorem noncycle [NeZero k] (kind : Kind) : ¬ (graph k kind).Circuit univ := by
  intro c
  have h := c.card
  rw [occupied] at h
  simp [V,E,Hub,Link] at h
  omega

end Surface.Strips.Net
end

-- SurfaceStripLinks.lean
section



/-!
The two hubs have unbounded degree. Each split branch meets the plain
branch of the same index in its A face. Its B face meets the plain branch
of the next index. The full cycle of the rotation gives one link.
-/
namespace Surface.Strips.Net.Links
open Finset
set_option maxHeartbeats 3000000
set_option maxRecDepth 12000
variable {k : ℕ}

def base (kind : Kind) (a : Fin 3) : Finset Link :=
  if a = 0 then inner kind else if a = 1 then flankA kind else flankB kind

def other (i : Fin k) (a : Fin 3) := if a = 2 then finRotate k i else i

def rim (kind : Kind) (f : Fin k × Fin 3) :=
  embed f.1 (other f.1 f.2) (base kind f.2)

def locate (i : Fin k) (e : Link) (a : Fin 3) :=
  if a = 2 ∧ e.val < 6 then (finRotate k).symm i else i

theorem mem_embed {i j n : Fin k} {e : Link} {s : Finset Link} :
    (n,e) ∈ embed i j s ↔ e ∈ s ∧ (if e.val < 6 then j else i) = n := by
  rw [embed,mem_image]
  constructor
  · rintro ⟨x,m,h⟩
    have b : x = e := congrArg Prod.snd h
    subst x
    exact ⟨m,congrArg Prod.fst h⟩
  rintro ⟨m,h⟩
  exact ⟨e,m,Prod.ext h rfl⟩

theorem hit {kind : Kind} {i j : Fin k} {e : Link} {a : Fin 3} :
    (i,e) ∈ rim kind (j,a) ↔ e ∈ base kind a ∧ j = locate i e a := by
  change (i,e) ∈ embed j (other j a) (base kind a) ↔ _
  rw [mem_embed]
  apply and_congr_right
  intro _
  unfold locate other
  by_cases h : e.val < 6
  · rw [ite_eq_left h]
    by_cases g : a = 2
    · rw [ite_eq_left g,ite_eq_left ⟨g,h⟩,Equiv.eq_symm_apply]
    rw [ite_eq_right g,ite_eq_right (fun k : a = 2 ∧ e.val < 6 => g k.1)]
  rw [ite_eq_right h,ite_eq_right (fun k : a = 2 ∧ e.val < 6 => h k.2)]

theorem local_count (kind : Kind) :
    (∀ e, (univ.filter (fun a : Fin 3 => e ∈ base kind a)).card = 2) ∧
    (∀ a : Fin 3, 6 ≤ (base kind a).card ∧ 2 ∣ (base kind a).card) := by
  cases kind <;> decide +kernel

theorem cover (kind : Kind) (e : E k) :
    (univ.filter fun f => e ∈ rim kind f).card = 2 := by
  rcases e with ⟨i,e⟩
  let send := fun a : Fin 3 => (locate i e a,a)
  have inj : Function.Injective send := fun _ _ h => congrArg Prod.snd h
  have eq : (univ.filter fun f => (i,e) ∈ rim kind f) =
      (univ.filter fun a : Fin 3 => e ∈ base kind a).image send := by
    ext ⟨j,a⟩
    rw [mem_filter,mem_image,hit]
    constructor
    · rintro ⟨_,ea,rfl⟩
      exact ⟨a,mem_filter.mpr ⟨mem_univ _,ea⟩,rfl⟩
    rintro ⟨b,mb,eq⟩
    have tag : b = a := congrArg Prod.snd eq
    subst b
    have index : locate i e a = j := congrArg Prod.fst eq
    exact ⟨mem_univ _,(mem_filter.mp mb).2,index.symm⟩
  rw [eq,card_image_of_injective _ inj]
  exact (local_count kind).1 e

theorem circle (kind : Kind) (f : Fin k × Fin 3) :
    (graph k kind).Circuit (rim kind f) := by
  rcases f with ⟨i,a⟩
  fin_cases a
  · exact circuit_inner kind i i
  · exact circuit_A kind i i
  · exact circuit_B kind i (finRotate k i)

theorem length (kind : Kind) (f : Fin k × Fin 3) :
    6 ≤ (rim kind f).card ∧ 2 ∣ (rim kind f).card := by
  unfold rim
  rw [embed_card]
  exact (local_count kind).2 f.2

theorem same_tag (kind : Kind) (v : Fin 15) :
    ∀ e t : Link, Sum.inr v ∈ ends kind e → Sum.inr v ∈ ends kind t →
      ∃ a, e ∈ base kind a ∧ t ∈ base kind a := by
  revert v
  cases kind <;> decide +kernel

theorem private_pair (kind : Kind) (v : Fin 15) (i : Fin k)
    (e t : E k) (ve : Sum.inr (i,v) ∈ (graph k kind).ends e)
    (vt : Sum.inr (i,v) ∈ (graph k kind).ends t) :
    ∃ f, e ∈ rim kind f ∧ t ∈ rim kind f := by
  rcases e with ⟨j,e⟩
  rcases t with ⟨l,t⟩
  obtain ⟨je,he⟩ := (internal kind j i e v).mp ve
  obtain ⟨lt,ht⟩ := (internal kind l i t v).mp vt
  subst j
  subst l
  obtain ⟨a,ea,ta⟩ := same_tag kind v e t he ht
  have same : e.val < 6 ↔ t.val < 6 :=
    ((valid kind).2.2.2 e v he).symm.trans ((valid kind).2.2.2 t v ht)
  refine ⟨(locate i e a,a),hit.mpr ⟨ea,rfl⟩,hit.mpr ⟨ta,?_⟩⟩
  simp only [locate,same]

def simpleTip (b : Hub) : Link := if b then 5 else 0
def splitTip (kind : Kind) (b : Hub) : Link :=
  if b then (match kind with | .r => 7 | _ => 8) else 6

theorem tips_data (kind : Kind) (b : Hub) :
    (∀ e : Link, Sum.inl b ∈ ends kind e ↔ e = simpleTip b ∨ e = splitTip kind b) ∧
    (simpleTip b).val < 6 ∧ ¬ (splitTip kind b).val < 6 ∧
    simpleTip b ∈ base kind 1 ∧ splitTip kind b ∈ base kind 1 ∧
    simpleTip b ∈ base kind 2 ∧ splitTip kind b ∈ base kind 2 := by
  cases kind <;> cases b <;> decide +kernel

theorem turn (p : Fin k → Prop) (same : ∀ i, p i ↔ p (finRotate k i)) (i j : Fin k) :
    p i ↔ p j := by
  have : NeZero k := NeZero.of_pos i.pos
  have many (n : ℕ) : p i ↔ p ((finRotate k)^[n] i) := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [Function.iterate_succ',Function.comp_apply]
      exact ih.trans (same _)
  have eq : (finRotate k)^[(j-i).val] i = j := by
    rw [← finCycle_eq_finRotate_iterate,finCycle_apply]
    abel
  simpa only [eq] using many (j-i).val

theorem hub_link (kind : Kind) (b : Hub) (A : Finset (E k))
    (closed : ∀ e t, Sum.inl b ∈ (graph k kind).ends e →
      Sum.inl b ∈ (graph k kind).ends t → ∀ f, e ∈ rim kind f → t ∈ rim kind f →
      (e ∈ A ↔ t ∈ A)) (x y : E k)
    (vx : Sum.inl b ∈ (graph k kind).ends x)
    (vy : Sum.inl b ∈ (graph k kind).ends y) : x ∈ A ↔ y ∈ A := by
  obtain ⟨shape,sm,big,s1,d1,s2,d2⟩ := tips_data kind b
  let s := simpleTip b
  let d := splitTip kind b
  have vs (i : Fin k) : Sum.inl b ∈ (graph k kind).ends (i,s) :=
    (terminal kind i s b).mpr ((shape s).mpr (Or.inl rfl))
  have vd (i : Fin k) : Sum.inl b ∈ (graph k kind).ends (i,d) :=
    (terminal kind i d b).mpr ((shape d).mpr (Or.inr rfl))
  have same (i : Fin k) : (i,s) ∈ A ↔ (i,d) ∈ A :=
    closed _ _ (vs i) (vd i) (i,1) (hit.mpr ⟨s1,rfl⟩) (hit.mpr ⟨d1,rfl⟩)
  have step (i : Fin k) : (i,s) ∈ A ↔ (finRotate k i,s) ∈ A := by
    refine (same i).trans (closed _ _ (vd i) (vs _) (i,2) (hit.mpr ⟨d2,?_⟩) (hit.mpr ⟨s2,?_⟩))
    · simp [locate,d,big]
    rw [locate,ite_eq_left ⟨rfl,sm⟩,Equiv.symm_apply_apply]
  have localize (e : E k) (he : Sum.inl b ∈ (graph k kind).ends e) :
      e ∈ A ↔ (e.1,s) ∈ A := by
    rcases e with ⟨i,e⟩
    rcases (shape e).mp ((terminal kind i e b).mp he) with rfl|rfl
    · rfl
    exact (same i).symm
  exact (localize x vx).trans ((turn (fun i => (i,s) ∈ A) step x.1 y.1).trans (localize y vy).symm)

theorem all_links (kind : Kind) (v : V k) (A : Finset (E k))
    (sub : A ⊂ (graph k kind).edgeStar univ v) (nz : A.Nonempty) :
    ∃ e ∈ A, ∃ t ∈ (graph k kind).edgeStar univ v \ A,
      ∃ f, e ∈ rim kind f ∧ t ∈ rim kind f := by
  obtain ⟨e,ea⟩ := nz
  obtain ⟨t,mt⟩ := sdiff_nonempty.mpr sub.2
  have ve := (mem_filter.mp (sub.1 ea)).2
  have vt := (mem_filter.mp (mem_sdiff.mp mt).1).2
  rcases v with b|⟨i,z⟩
  · by_contra bad
    have forward (x y : E k) (vy : Sum.inl b ∈ (graph k kind).ends y)
        (f : Fin k × Fin 3) (xf : x ∈ rim kind f) (yf : y ∈ rim kind f) (xa : x ∈ A) :
        y ∈ A := by
      by_contra out
      exact bad ⟨x,xa,y,mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ _,vy⟩,out⟩,f,xf,yf⟩
    have eq := hub_link kind b A
      (fun x y vx vy f xf yf => ⟨forward x y vy f xf yf,forward y x vx f yf xf⟩) e t ve vt
    exact (mem_sdiff.mp mt).2 (eq.mp ea)
  exact ⟨e,ea,t,mt,private_pair kind z i e t ve vt⟩

def cells (k : ℕ) [NeZero k] (kind : Kind) : (graph k kind).Cellular (Fin k × Fin 3) where
  rim := rim kind
  connected := connected kind
  proper := noncycle kind
  regular := circle kind
  occupied := cover kind
  link := all_links kind
  size := length kind



end Surface.Strips.Net.Links
end

-- SurfaceCopies.lean
section


namespace Surface.Strips

open Finset

set_option maxHeartbeats 1200000

/-- Pick the inner cycle and the external six-edge through path.
For the t and r rows a different split strip can supply this path. -/
abbrev Code (family : Kind) (k : ℕ) :=
  ((Fin k) × (Fin k)) ⊕ {p : (Fin k) × (Fin k) // p.1 ≠ p.2 ∧ family ≠ .q}

def diagonal (k : ℕ) : Fin k ≃ {p : Fin k × Fin k // p.1 = p.2} where
  toFun i := ⟨(i,i),rfl⟩
  invFun p := p.val.1
  left_inv _ := rfl
  right_inv p := by
    apply Subtype.ext
    exact Prod.ext rfl p.property

theorem off_diagonal (k : ℕ) :
    Fintype.card {p : Fin k × Fin k // ¬ p.1 = p.2} = k*k-k := by
  rw [Fintype.card_subtype_compl (fun p : Fin k × Fin k => p.1 = p.2),
    ← Fintype.card_congr (diagonal k)]
  simp

theorem code_count (family : Kind) (k : ℕ) :
    (Fintype.card (Code family k) : ℤ) =
      if family = .q then (k:ℤ)^2 else (k:ℤ)*(2*k-1) := by
  have le : k ≤ k*k := by nlinarith
  unfold Code
  rw [Fintype.card_sum,Fintype.card_prod,Fintype.card_fin]
  by_cases tq : family = .q
  · subst family
    simp [pow_two]
  have card : Fintype.card {p : Fin k × Fin k // p.1 ≠ p.2 ∧ family ≠ .q} = k*k-k := by
    rw [← off_diagonal k]
    exact Fintype.card_congr
      { toFun := fun p => ⟨p.val,p.property.1⟩
        invFun := fun p => ⟨p.val,p.property,tq⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
  rw [card,ite_eq_right tq]
  push_cast [le]
  ring

namespace Selection

variable {k : ℕ} {family : Kind}

def emit : Code family k → Selection k
  | .inl p => ⟨{p.2}, fun i => if i = p.1 then whole else emptyCell⟩
  | .inr p => ⟨∅, fun i => if i = p.val.1 then whole else if i = p.val.2 then through else emptyCell⟩

theorem identity_of_tight {s u : Selection k} (hs : tight family s) (hu : tight family u)
    (w : s.wholes = u.wholes) (p : s.plain = u.plain) (r : s.shorts = u.shorts) :
    s = u := by
  have eq : s.split = u.split := by
    funext i
    have he : s.split i = whole ↔ u.split i = whole := by
      have : i ∈ s.wholes ↔ i ∈ u.wholes := by rw [w]
      simpa [wholes] using this
    have hq : s.split i = through ↔ u.split i = through := by
      have : i ∈ s.shorts ↔ i ∈ u.shorts := by rw [r]
      simpa [shorts] using this
    rcases hs i with x|x|⟨x,_⟩ <;> rcases hu i with y|y|⟨y,_⟩ <;>
      simp [x,y,whole,through,emptyCell] at he hq ⊢
  cases s
  cases u
  simp_all only

theorem emit_tight (c : Code family k) : tight family (emit c) := by
  intro i
  cases c with
  | inl p =>
    simp only [emit]
    split <;> simp
  | inr p =>
    have nq := p.property.2
    simp only [emit]
    split_ifs <;> simp [nq]

theorem left_values (p : Fin k × Fin k) :
    (emit (family := family) (.inl p)).wholes = {p.1} ∧
    (emit (family := family) (.inl p)).plain = {p.2} ∧
    (emit (family := family) (.inl p)).shorts = ∅ := by
  refine ⟨?_,rfl,?_⟩
  · ext i
    by_cases eq : i = p.1 <;> simp [wholes,emit,eq,whole,emptyCell]
  · apply eq_empty_iff_forall_notMem.mpr
    intro i hi
    have z := (mem_filter.mp hi).2
    simp only [emit] at z
    split_ifs at z <;> simp [whole,through,emptyCell] at z

theorem right_values (p : {p : Fin k × Fin k // p.1 ≠ p.2 ∧ family ≠ .q}) :
    (emit (family := family) (.inr p)).wholes = {p.val.1} ∧
    (emit (family := family) (.inr p)).plain = ∅ ∧
    (emit (family := family) (.inr p)).shorts = {p.val.2} := by
  have ne := p.property.1
  refine ⟨?_,rfl,?_⟩ <;> ext i <;>
    simp [wholes,shorts,emit] <;> split_ifs <;> simp_all [whole,through,emptyCell]

theorem emit_inj : Function.Injective (@emit k family) := by
  intro c d eq
  have hw := congrArg wholes eq
  have hp := congrArg plain eq
  have hr := congrArg shorts eq
  cases c with
  | inl p =>
    obtain ⟨pw,pp,pr⟩ := left_values (family := family) p
    cases d with
    | inl q =>
      obtain ⟨qw,qp,qr⟩ := left_values (family := family) q
      rw [pw,qw] at hw
      rw [pp,qp] at hp
      exact congrArg Sum.inl (Prod.ext (singleton_inj.mp hw) (singleton_inj.mp hp))
    | inr q =>
      rw [pp,(right_values q).2.1] at hp
      simp at hp
  | inr p =>
    obtain ⟨pw,pp,pr⟩ := right_values p
    cases d with
    | inl q =>
      rw [pp,(left_values (family := family) q).2.1] at hp
      simp at hp
    | inr q =>
      obtain ⟨qw,qp,qr⟩ := right_values q
      rw [pw,qw] at hw
      rw [pr,qr] at hr
      exact congrArg Sum.inr (Subtype.ext (Prod.ext (singleton_inj.mp hw) (singleton_inj.mp hr)))

/-- The support has 17 vertices, 18 edges and contains an inner cycle.
The only other tight support consists of three six-edge through paths. -/
def selected (family : Kind) (s : Selection k) : Prop :=
  vertices family s true true = 17 ∧ edges family s = 18 ∧ s.wholes.Nonempty

theorem realized (c : Code family k) : selected family (emit c) := by
  let s := emit c
  have h : tight family s := emit_tight c
  have count : s.wholes.card = 1 ∧ s.plain.card+s.shorts.card = 1 := by
    dsimp [s]
    cases c with
    | inl p =>
      obtain ⟨w,f,j⟩ := left_values (family := family) p
      simp [w,f,j]
    | inr p =>
      obtain ⟨w,f,j⟩ := right_values p
      simp [w,f,j]
  have eq := only_tight family s h
  have gain3 : s.gain = 3 := by omega
  have costs : cost family s = 5*s.gain := by
    have hl : ∑ i, Cell.cost family (s.split i) = ∑ i, 5*(s.split i).gain :=
      sum_congr rfl (fun i _ => ((Cell.estimates _ _).2.2.2.2.mpr (h i)).symm)
    unfold cost gain
    rw [hl,← Finset.mul_sum]
    omega
  have e := accounting family s
  change vertices family s true true = 17 ∧ edges family s = 18 ∧ s.wholes.Nonempty
  simp only [vertices,bit,ite_true]
  exact ⟨by omega,by omega,card_pos.mp (by omega)⟩

theorem exhaustive (s : Selection k) (h : selected family s) : ∃ c : Code family k, emit c = s := by
  have hv : s.valid true true := by simp [valid]
  obtain ⟨tight',hc⟩ := shape family s true true hv h.1 h.2.1
  have pos := card_pos.mpr h.2.2
  obtain ⟨i,wi⟩ := card_eq_one.mp (by omega : s.wholes.card = 1)
  have count : s.plain.card = 1 ∨ s.shorts.card = 1 := by omega
  rcases count with count|count
  · obtain ⟨j,pj⟩ := card_eq_one.mp count
    have sz := card_eq_zero.mp (by omega : s.shorts.card = 0)
    refine ⟨.inl (i,j),?_⟩
    obtain ⟨w,p,r⟩ := left_values (family := family) (i,j)
    exact identity_of_tight (emit_tight _) tight' (w.trans wi.symm) (p.trans pj.symm) (r.trans sz.symm)
  · obtain ⟨j,sj⟩ := card_eq_one.mp count
    have pz := card_eq_zero.mp (by omega : s.plain.card = 0)
    have hi : s.split i = whole := by
      have : i ∈ s.wholes := by simp [wi]
      simpa [wholes] using this
    have hj : s.split j = through := by
      have : j ∈ s.shorts := by simp [sj]
      simpa [shorts] using this
    have ne : i ≠ j := by
      intro he
      subst j
      simp [hi,whole,through] at hj
    have nq : family ≠ .q := by
      have := tight' j
      simp [hj,through,whole,emptyCell] at this
      exact this
    let u : {p : Fin k × Fin k // p.1 ≠ p.2 ∧ family ≠ .q} := ⟨(i,j),ne,nq⟩
    obtain ⟨w,p,r⟩ := right_values u
    exact ⟨.inr u,identity_of_tight (emit_tight _) tight' (w.trans wi.symm)
      (p.trans pz.symm) (r.trans sj.symm)⟩

noncomputable def copies (family : Kind) (k : ℕ) : ℤ :=
  (Nat.card {s : Selection k // selected family s} : ℤ)

theorem copies_exact (family : Kind) (k : ℕ) :
    copies family k = if family = .q then (k:ℤ)^2 else (k:ℤ)*(2*k-1) := by
  let f : Code family k → {s : Selection k // selected family s} := fun c => ⟨emit c,realized c⟩
  have inj : Function.Injective f := by
    intro c d eq
    exact emit_inj (congrArg Subtype.val eq)
  have onto : Function.Surjective f := by
    intro s
    obtain ⟨c,hc⟩ := exhaustive s.val s.property
    exact ⟨c,Subtype.ext hc⟩
  unfold copies
  rw [← Nat.card_congr (Equiv.ofBijective f ⟨inj,onto⟩),Nat.card_eq_fintype_card]
  exact code_count family k

end Selection

def entire (k : ℕ) : Selection k := ⟨univ,fun _ => whole⟩

/-- Place plain and split strips in alternating order. The three faces
per pair are the inner polygon and the two neighboring strip interfaces. -/
def facial (family : Kind) (k : ℕ) : List ℤ :=
  List.replicate k (a family+b family) ++
  List.replicate k (6+a family+2*arm family) ++ List.replicate k (6+b family+2*arm family)

theorem strip_counts (family : Kind) (k : ℕ) :
    Selection.vertices family (entire k) true true = 15*(k:ℤ)+2 ∧
    Selection.edges family (entire k) = 18*(k:ℤ) ∧
    (facial family k).length = 3*k ∧
    (∀ j ∈ facial family k, 8 ≤ j ∧ 2 ∣ j) ∧
    (facial family k).sum = 36*(k:ℤ) ∧
    Selection.vertices family (entire k) true true - Selection.edges family (entire k)
      + (facial family k).length = 2 := by
  have face : ∀ j ∈ facial family k, 8 ≤ j ∧ 2 ∣ j := by
    intro j hj
    simp only [facial,List.mem_append,List.mem_replicate] at hj
    cases family <;> simp [a,b,arm] at hj <;> omega
  have count : (facial family k).length = 3*k := by simp [facial]; omega
  have ve : Selection.vertices family (entire k) true true = 15*(k:ℤ)+2 ∧
      Selection.edges family (entire k) = 18*(k:ℤ) := by
    cases family <;> simp [Selection.vertices,Selection.cost,Selection.edges,entire,Cell.cost,Cell.ports,
      Cell.edges,whole,bit,a,b,arm] <;> omega
  have perimeter : (facial family k).sum = 36*(k:ℤ) := by
    cases family <;> simp [facial,List.sum_replicate,a,b,arm] <;> omega
  exact ⟨ve.1,ve.2,count,face,perimeter,by omega⟩



end Surface.Strips
end

-- SurfaceStripTypes.lean
section


namespace Surface.Strips
open Finset

abbrev Triple := ℤ × ℤ × ℤ

def target (family : Kind) : Triple := (a family,b family,2*arm family+6)

/-- The outside lengths of the plain and the eligible shorter routes.
A short route within a split lane costs exactly 6 when it is tight. -/
def bypass {k : ℕ} (family : Kind) (s : Selection k) : ℤ :=
  6*(s.plain.card : ℤ)+(a family+2*arm family)*(s.shorts.card : ℤ)

def branches {k : ℕ} (family : Kind) (s : Selection k) : Triple :=
  if s.wholes.Nonempty then (a family,b family,2*arm family+bypass family s) else (6,6,6)

theorem selected_route {k : ℕ} {family : Kind} {s : Selection k} (h : Selection.selected family s) :
    bypass family s = 6 ∧ branches family s = target family := by
  obtain ⟨c,rfl⟩ := Selection.exhaustive s h
  have out : bypass family (Selection.emit c) = 6 := by
    unfold bypass
    cases c with
    | inl p =>
      obtain ⟨_,hp,hs⟩ := Selection.left_values (family := family) p
      simp [hp,hs]
    | inr p =>
      obtain ⟨_,hp,hs⟩ := Selection.right_values p
      have ht := p.property.2
      cases family <;> simp [a,arm,hp,hs] at ht ⊢
  exact ⟨out,by simp [branches,h.2.2,out,target]⟩

/-- The length triple comes from the three between-terminal paths if
there is no full cell. Otherwise its first two branches are the two arcs
of the unique whole inner cycle. The third uses the two arms and the
other lane. The support classification proves there are no other shapes. -/
theorem tight_route {k : ℕ} {family : Kind} {s : Selection k}
    (n : Selection.vertices family s true true = 17) (m : Selection.edges family s = 18) :
    (s.wholes.card = 0 ∧ s.plain.card+s.shorts.card = 3 ∧ branches family s = (6,6,6)) ∨
    (s.wholes.card = 1 ∧ s.plain.card+s.shorts.card = 1 ∧ branches family s = target family) := by
  have hv : s.valid true true := by simp [Selection.valid]
  rcases (Selection.shape family s true true hv n m).2 with ⟨a,b⟩|⟨a,b⟩
  · have nz : ¬ s.wholes.Nonempty := fun h => by have := card_pos.mpr h; omega
    exact Or.inl ⟨a,b,by simp [branches,nz]⟩
  · exact Or.inr ⟨a,b,(selected_route ⟨n,m,card_pos.mp (by omega)⟩).2⟩

def carrier {k : ℕ} (family : Kind) (p : Triple) (s : Selection k) : Prop :=
  Selection.vertices family s true true = 17 ∧ Selection.edges family s = 18 ∧ branches family s = p

noncomputable def amount (family : Kind) (k : ℕ) (p : Triple) : ℤ :=
  (Nat.card {s : Selection k // carrier family p s} : ℤ)

theorem count_target (family : Kind) (k : ℕ) (p : Triple) (diff : p ≠ (6,6,6)) :
    amount family k p =
      if target family = p then (if family = .q then (k:ℤ)^2 else (k:ℤ)*(2*k-1)) else 0 := by
  by_cases same : target family = p
  · rw [ite_eq_left same,← Selection.copies_exact]
    have ext : (@carrier k family p) = Selection.selected family := by
      funext s
      apply propext
      constructor
      · rintro ⟨n,m,l⟩
        rcases tight_route n m with ⟨_,_,tr⟩|⟨h,_,_⟩
        · exact False.elim (diff (l.symm.trans tr))
        exact ⟨n,m,card_pos.mp (by omega)⟩
      · intro h
        exact ⟨h.1,h.2.1,(selected_route h).2.trans same⟩
    unfold amount Selection.copies
    rw [ext]
  · rw [ite_eq_right same]
    have : IsEmpty {s : Selection k // carrier family p s} := by
      constructor
      rintro ⟨s,n,m,l⟩
      rcases tight_route n m with ⟨_,_,tr⟩|⟨_,_,tr⟩
      · exact diff (l.symm.trans tr)
      exact same (tr.symm.trans l)
    simp [amount]

theorem all_rows (family : Kind) (k : ℕ) :
    amount family k (2,8,8) = 0 ∧
    amount family k (2,6,10) = (if family = .t then (k:ℤ)*(2*k-1) else 0) ∧
    amount family k (4,6,8) = (if family = .r then (k:ℤ)*(2*k-1) else 0) ∧
    amount family k (4,4,10) = (if family = .q then (k:ℤ)^2 else 0) := by
  rw [count_target _ _ _ (by decide),count_target _ _ _ (by decide),
    count_target _ _ _ (by decide),count_target _ _ _ (by decide)]
  cases family <;> norm_num [target,a,b,arm]





end Surface.Strips
end

-- SurfaceRibbon.lean
section


/-!
An orientable combinatorial map for every signed strip example. A positive
number k of pairs is indexed by Fin (j+1). Each of the 5 weighted edges
per pair has two darts. Face successor and edge reversal determine the
vertex rotations. Equality of all invariant colourings is used as the
connectedness criterion for a finite permutation orbit.
-/

namespace Surface.Strips.Ribbon

variable {j : ℕ}

abbrev Index (j : ℕ) := Fin (j+1)

inductive Dart (j : ℕ) where
  | plain (i : Index j) | back (i : Index j)
  | toL (i : Index j) | fromL (i : Index j)
  | toR (i : Index j) | fromR (i : Index j)
  | alongA (i : Index j) | revA (i : Index j)
  | alongB (i : Index j) | revB (i : Index j)
  deriving DecidableEq

inductive Place (j : ℕ) where
  | source | sink | left (i : Index j) | right (i : Index j)
  deriving DecidableEq

inductive Region (j : ℕ) where
  | inner (i : Index j) | sideA (i : Index j) | sideB (i : Index j)
  deriving DecidableEq

open Dart

def next (i : Index j) := finRotate (j+1) i
def prev (i : Index j) := (finRotate (j+1)).symm i

@[simp] theorem next_prev (i : Index j) : next (prev i) = i := by
  exact (finRotate _).apply_symm_apply i

@[simp] theorem prev_next (i : Index j) : prev (next i) = i := by
  exact (finRotate _).symm_apply_apply i

def rev : Dart j → Dart j
  | plain i => back i | back i => plain i
  | toL i => fromL i | fromL i => toL i
  | toR i => fromR i | fromR i => toR i
  | alongA i => revA i | revA i => alongA i
  | alongB i => revB i | revB i => alongB i

def atVertex : Dart j → Place j
  | plain _ | toL _ => .source
  | back _ | toR _ => .sink
  | fromL i | alongA i | alongB i => .left i
  | fromR i | revA i | revB i => .right i

def atFace : Dart j → Region j
  | revA i | alongB i => .inner i
  | back i | toL i | alongA i | fromR i => .sideA i
  | plain i => .sideB (prev i)
  | toR i | revB i | fromL i => .sideB i

def succF : Dart j → Dart j
  | toL i => alongA i | alongA i => fromR i | fromR i => back i | back i => toL i
  | plain i => toR (prev i) | toR i => revB i | revB i => fromL i | fromL i => plain (next i)
  | revA i => alongB i | alongB i => revA i

def predF : Dart j → Dart j
  | toL i => back i | alongA i => toL i | fromR i => alongA i | back i => fromR i
  | plain i => fromL (prev i) | toR i => plain (next i) | revB i => toR i | fromL i => revB i
  | revA i => alongB i | alongB i => revA i

def rot (d : Dart j) := succF (rev d)

def weight (family : Kind) : Dart j → ℤ
  | plain _ | back _ => 6
  | toL _ | fromL _ | toR _ | fromR _ => arm family
  | alongA _ | revA _ => a family
  | alongB _ | revB _ => b family

theorem incidence (family : Kind) (d : Dart j) :
    rev (rev d) = d ∧ rev d ≠ d ∧ predF (succF d) = d ∧ succF (predF d) = d ∧
    atVertex (rev d) = atVertex (succF d) ∧ atVertex (rev d) ≠ atVertex d ∧
    atVertex (rot d) = atVertex d ∧ atFace (succF d) = atFace d ∧
    weight family (rev d) = weight family d ∧ 1 ≤ weight family d := by
  cases d <;> cases family <;> simp [rev,predF,succF,atVertex,rot,atFace,weight,arm,a,b]

theorem orbit_const (f : Index j → Bool) (h : ∀ i, f (next i) = f i) (i : Index j) :
    f i = f 0 := by
  obtain ⟨n,hn⟩ := i
  induction n with
  | zero => rfl
  | succ n ih =>
    have lt : n < j := Nat.lt_of_succ_lt_succ hn
    have eq := h ⟨n,lt.trans_le j.le_succ⟩
    unfold next at eq
    rw [finRotate_of_lt lt] at eq
    exact eq.trans (ih (lt.trans_le j.le_succ))

def repV : Place j → Dart j
  | .source => plain 0 | .sink => back 0
  | .left i => fromL i | .right i => fromR i

def repF : Region j → Dart j
  | .inner i => revA i | .sideA i => toL i | .sideB i => fromL i

theorem reps (v : Place j) (r : Region j) :
    atVertex (repV v) = v ∧ atFace (repF r) = r := by
  constructor
  · cases v <;> rfl
  · cases r <;> rfl

/-- Every fibre of the vertex label is one cyclic link, including the two
high-degree terminals and the degree-two terminals at k=1. -/
theorem vertex_orbits (f : Dart j → Bool) (h : ∀ d, f (rot d) = f d) (d : Dart j) :
    f d = f (repV (atVertex d)) := by
  have pl (i : Index j) : f (plain i) = f (plain 0) := by
    apply orbit_const (fun x => f (plain x)) _ i
    intro x
    exact (h (toL x)).trans (h (plain x))
  have ba (i : Index j) : f (back i) = f (back 0) := by
    apply orbit_const (fun x => f (back x)) _ i
    intro x
    have a := h (back (next x))
    simp only [rot,rev,succF,prev_next] at a
    exact a.symm.trans (h (toR x)).symm
  cases d with
  | plain i => exact pl i
  | back i => exact ba i
  | toL i => exact (h (plain i)).trans (pl i)
  | toR i => exact (h (toR i)).symm.trans (ba i)
  | fromL i | fromR i => rfl
  | alongA i => exact h (fromL i)
  | alongB i => exact (h (alongB i)).symm
  | revA i => exact (h (revA i)).symm
  | revB i => exact h (fromR i)

theorem face_orbits (f : Dart j → Bool) (h : ∀ d, f (succF d) = f d) (d : Dart j) :
    f d = f (repF (atFace d)) := by
  cases d with
  | revA i | toL i | fromL i => rfl
  | alongB i => exact h (revA i)
  | alongA i => exact h (toL i)
  | fromR i => exact (h (alongA i)).trans (h (toL i))
  | back i => exact (h (back i)).symm
  | revB i => exact (h (revB i)).symm
  | toR i => exact (h (toR i)).symm.trans (h (revB i)).symm
  | plain i =>
    have z := h (fromL (prev i))
    simp only [succF,next_prev] at z
    exact z

theorem connected (f : Dart j → Bool) (h : ∀ d, f (rot d) = f d)
    (r : ∀ d, f (rev d) = f d) (d : Dart j) : f d = f (plain 0) := by
  rw [vertex_orbits f h d]
  cases atVertex d with
  | source => rfl
  | sink => exact r (plain 0)
  | left i => exact (r (toL i)).trans (vertex_orbits f h (toL i))
  | right i =>
    exact (r (toR i)).trans ((vertex_orbits f h (toR i)).trans (r (plain 0)))

def boundary : Region j → List (Dart j)
  | .inner i => [revA i,alongB i]
  | .sideA i => [toL i,alongA i,fromR i,back i]
  | .sideB i => [fromL i,plain (next i),toR i,revB i]

theorem face_lengths (family : Kind) (r : Region j) :
    (boundary r).Nodup ∧ (boundary r).map succF = (boundary r).drop 1 ++ (boundary r).take 1 ∧
    ((boundary r).map (weight family)).sum =
      match r with
      | .inner _ => a family+b family
      | .sideA _ => 6+a family+2*arm family
      | .sideB _ => 6+b family+2*arm family := by
  cases r <;> simp [boundary,succF,weight] <;> omega

/-- Darts on unsubdivided edges cannot give two parallel edges in the
expanded graph. All longer edges have separate private interiors. -/
theorem simple_unit (family : Kind) (d e : Dart j) (hd : weight family d = 1) (he : weight family e = 1)
    (start : atVertex d = atVertex e) (upto : atVertex (rev d) = atVertex (rev e)) :
    d = e := by
  cases family <;> cases d <;> cases e <;>
    simp [rev,weight,atVertex,a,b,arm] at hd he start upto ⊢ <;> assumption







end Surface.Strips.Ribbon
end

-- SurfacePatch.lean
section

namespace Surface.Patch

/-- A k by k patch, with 75 internal triangulation edges per tile,
three eastward, five northward, and one northeast diagonal per tile.
The number of stretched edges is 32 per tile. -/
def incidence (k : ℤ) :=
  75*k^2+3*k*(k+1)+5*k*(k+1)+((k+1)^2-2)
def edges (k : ℤ) := incidence k + 2*(32*k^2)
def vertices (k : ℤ) := edges k - 28*k^2 + 1

theorem counts (k : ℤ) :
    incidence k = 84*k^2+10*k-1 ∧ edges k = 148*k^2+10*k-1 ∧
    vertices k = 120*k^2+10*k ∧ 37*vertices k-30*edges k = 70*k+30 := by
  unfold vertices edges incidence
  constructor
  · ring
  constructor
  · ring
  constructor <;> ring

theorem sharp_slope (c b : ℝ) (h : c < 37/30) (N : ℕ) :
    ∃ k : ℕ, N < k ∧ c*(vertices k : ℝ)+b < (edges k : ℝ) := by
  have pos : 0 < 148-120*c := by linarith
  obtain ⟨k,hk⟩ := exists_nat_gt
    (max (N:ℝ) (max 1 ((|10*c-10|+|b+1|)/(148-120*c))))
  obtain ⟨n,ht⟩ := max_lt_iff.mp hk
  obtain ⟨one,big⟩ := max_lt_iff.mp ht
  refine ⟨k,by exact_mod_cast n,?_⟩
  have eq := counts k
  rw [eq.2.2.1,eq.2.1]
  push_cast
  have pay := (div_lt_iff₀ pos).mp big
  have kp := mul_lt_mul_of_pos_right pay (by linarith : (0:ℝ) < k)
  have a := mul_le_mul_of_nonneg_right (le_abs_self (10*c-10)) (by linarith : (0:ℝ) ≤ k)
  have z := mul_le_mul_of_nonneg_left one.le (abs_nonneg (b+1))
  linarith only [kp,a,z,le_abs_self (b+1)]

theorem torus_counts (k : ℤ) :
    84*k^2+2*(32*k^2) = 148*k^2 ∧
    148*k^2-28*k^2 = 120*k^2 ∧
    37*(120*k^2) = 30*(148*k^2) := by
  constructor
  · ring
  constructor <;> ring


end Surface.Patch
end

-- SurfaceWitness.lean
section
/-
Finite rotation systems for sharp sphere witnesses, in the Lean kernel.
Each byte encodes a directed edge to (byte / 4) of length 1 + byte % 4.
Three successive bytes list the counterclockwise order at one vertex.
Each edge of weight j stands for its own j-edge path.
-/
namespace Surface.Witness
set_option maxRecDepth 12000
set_option maxHeartbeats 16000000

structure Cubic where
  order : Nat
  code : Nat

def row (g : Cubic) (v i : Nat) : Nat := (g.code >>> (24*v + 8*i)) % 256

def sides (g : Cubic) (v : Nat) : List Nat := [row g v 0, row g v 1, row g v 2]

def dest (e : Nat) := e / 4
def wt (e : Nat) := e % 4 + 1

/-- Symmetry of directed weights, simplicity and a descending spanning tree. -/
def cubic (g : Cubic) : Bool :=
  g.order > 0 && (List.range g.order).all fun v =>
    let a := dest (row g v 0)
    let b := dest (row g v 1)
    let c := dest (row g v 2)
    a != b && b != c && a != c && (v == 0 || a < v || b < v || c < v) &&
      (sides g v).all fun e =>
        let u := dest e
        u < g.order && u != v && (sides g u).contains (4*v + e%4)

/-- One face step, following the successor in the rotation at v. -/
def turn (g : Cubic) (prev v : Nat) : Nat :=
  if dest (row g v 0) == prev then row g v 1
  else if dest (row g v 1) == prev then row g v 2
  else row g v 0

/-- Positive entries return closed facial lengths at the least vertex of the
oriented boundary, zero denotes a noncanonical root. A failed closure returns 1.
Repeated vertices are rejected for the small sphere witnesses. -/
def faceStep (g : Cubic) (base first : Nat) : Nat → Nat → Nat → Nat → Nat → Nat
  | 0, _, _, _, _ => 1
  | fuel+1, prev, edge, used, d =>
    let v := dest edge
    let len := d + wt edge
    if v == base then
      if turn g prev v == first then len else 1
    else if v < base then 0
    else if used &&& (1 <<< v) != 0 then 1
    else faceStep g base first fuel v (turn g prev v) (used ||| (1 <<< v)) len

def faces (g : Cubic) : List Nat :=
  (List.range g.order).flatMap (fun v =>
    (sides g v).map (fun e => faceStep g v e 12 v e 0 0)) |>.filter (· != 0)

def edgeCount (g : Cubic) : Nat :=
  ((List.range g.order).map (fun v => ((sides g v).map wt).sum)).sum / 2

def vertexCount (g : Cubic) : Nat := g.order + edgeCount g - 3*g.order/2

def sphere (g : Cubic) : Bool :=
  cubic g && (faces g).all (fun d => d >= 6 && d % 2 == 0) &&
    vertexCount g + (faces g).length == edgeCount g + 2

/-- Each entry records a vertex and its cumulative distance along the boundary.
The entries occur in reverse order. -/
structure Cycle where
  len : Nat
  verts : List (Nat × Nat)
  mask : Nat
  deriving Repr

/-- Enumerate short simple cycles, once at the least vertex, directed toward
the smaller of the two incident neighbors. Each step costs at least one. -/
def walk (g : Cubic) (base first : Nat) :
    Nat → Nat → Nat → Nat → List (Nat × Nat) → List Cycle
  | 0, _, _, _, _ => []
  | fuel+1, u, d, seen, path =>
    (sides g u).flatMap fun e =>
      let v := dest e
      let z := d + wt e
      if z > 12 then []
      else if v == base then
        if first < u then [⟨z, path, seen⟩] else []
      else if v < base || seen &&& (1 <<< v) != 0 || z == 12 then []
      else walk g base first fuel v z (seen ||| (1 <<< v)) ((v,z)::path)

def cycles (g : Cubic) : List Cycle :=
  (List.range g.order).flatMap fun v =>
    (sides g v).flatMap fun e =>
      let u := dest e
      if u <= v then [] else
        walk g v u 11 u (wt e) ((1 <<< v) ||| (1 <<< u)) [(u,wt e),(v,0)]

abbrev Triple := Nat × Nat × Nat

def touches (cy : Cycle) (u v : Nat) : Bool :=
  let vs := cy.verts.map Prod.fst
  (vs.zip (vs.drop 1 ++ vs.take 1)).any fun (x,y) =>
    (x == u && y == v) || (x == v && y == u)

/-- Grow a simple ear off one cycle vertex, halting on first return. A
triple is reported only when the ear is at least as long as both arcs
(the base cycle is shortest), and the end labels break orientation ties. -/
def grow (g : Cubic) (cy : Cycle) (x p : Nat) :
    Nat → Nat → Nat → Nat → List Triple
  | 0, _, _, _ => []
  | fuel+1, u, d, seen =>
    (sides g u).flatMap fun e =>
      let v := dest e
      let z := d + wt e
      if cy.len + z > 18 || seen &&& (1 <<< v) != 0 then []
      else if cy.mask &&& (1 <<< v) != 0 then
        if v <= x || (d == 0 && touches cy x v) then [] else
          let q := ((cy.verts.find? (fun w => w.1 == v)).getD (0,0)).2
          let a := p-q + (q-p)
          let b := cy.len-a
          if max a b <= z then [(min a b,max a b,z)] else []
      else grow g cy x p fuel v z (seen ||| (1 <<< v))

def triples (g : Cubic) (cs : List Cycle) : List Triple :=
  cs.flatMap fun c => c.verts.flatMap fun (x,p) => grow g c x p (18-c.len) x 0 (1 <<< x)

/-- A bridge between disjoint cycles of lengths at least 8 spanning at
most 16 vertices must be a single edge between two octagons. For the
17-vertex check below all cycles have length at least 10. -/
def separated (g : Cubic) (cs : List Cycle) : Bool :=
  let os := cs.filter (fun c => c.len == 8)
  os.all fun c => os.all fun b =>
    c.mask &&& b.mask != 0 || c.verts.all fun (u,_) =>
      (sides g u).all fun e => wt e > 1 || b.mask &&& (1 <<< dest e) == 0

def sparse (g : Cubic) (k : Nat) : Bool :=
  let cs := cycles g
  (k == 16 || k == 17) &&
    cs.all (fun c => c.len >= (if k == 16 then 8 else 10) && c.len % 2 == 0) &&
    separated g cs && (triples g cs).all (fun (a,b,c) => a + b + c >= k+2)

/-- The shortest cycle is unique for t, r and q. In s there are two
shortest cycles, so we require twice the proposed value exactly. -/
def check (g : Cubic) (k n m s t r q : Nat) : Bool :=
  let ts := triples g (cycles g)
  sphere g && sparse g k && vertexCount g == n && edgeCount g == m &&
    ts.count (2,8,8) == 2*s && ts.count (2,6,10) == t &&
    ts.count (4,6,8) == r && ts.count (4,4,10) == q

/-- Weighted cubic map, 6 vertices before subdivision. -/
def prism : Cubic := ⟨6, 0xF1308170F041317001407030B10030C0B07⟩

/-- Weighted cubic map, 20 vertices before subdivision. -/
def dodecahedron : Cubic := ⟨20, 0x4945414D3D314D352D394D294939253D412145311D354919294515412D11193D0D39110D1535093125092D1D052129052521011D1901111501090D05⟩

/-- Weighted cubic map, 24 vertices before subdivision. -/
def truncated : Cubic := ⟨24, 0x5955514D5D495D4D45415D3D5559395935312D5529355125512D254D211D4941192149193D4515451D15413D1139310D29390D3135092D29050925051D21011911011115010D0905⟩

/-- Weighted cubic map, 60 vertices before subdivision. -/
def polar : Cubic := ⟨60, 0xEAE6DCEED4CEEECEC8D2D6BCBCECB8CAC6B8E8E2AAE2B0AAE6EAA4DAE4A2DAA29CAEB290E0DC90DCD88C9E9A8CD0C282C28482D6D27CCC7C78C6CA78B6C476B676706E8664C0BC64B8B460726A60AC965EB2AE58A4A858A0A4549A9E548A98525E964C8A52489490448C8840866E3C7C803C7478386A72386C36322E682A346424602C24585C2050541C4E441A204E1A404A164A1C164440103C300C28380C3236082E2A040A24061C20001812021214020C0A06⟩

theorem prism_check : check prism 16 24 27 0 0 6 0 = true := by decide +kernel

theorem dodecahedron_check : check dodecahedron 16 50 60 30 0 0 0 = true := by decide +kernel

theorem truncated_check : check truncated 16 60 72 0 24 0 0 = true := by decide +kernel

theorem polar_check : check polar 17 140 170 0 0 0 0 = true := by decide +kernel


end Surface.Witness
end

-- SurfaceRegion.lean
section


/-! # The signed coefficient problem as a sharp implication of the
endpoint counts and three quadratic families

The numerical envelope below is explicit. Geometric application also
requires a proof that all embedding counts lie inside this envelope,
and that the listed examples are realized by embeddings. -/

noncomputable section
namespace Surface.Region

structure Stats where
  n : ℤ
  m : ℤ
  χ : ℤ
  s : ℤ
  t : ℤ
  r : ℤ
  q : ℤ

def Envelope (d : Stats) : Prop :=
  0 ≤ d.s ∧ 0 ≤ d.t ∧ 0 ≤ d.r ∧ 0 ≤ d.q ∧
  0 ≤ 10*d.n - 8*d.m - 10*d.χ ∧
  180*d.m+240*d.χ ≤ 222*d.n+6*d.s+5*d.t+2*d.r ∧
  136*d.m+180*d.χ ≤ 168*d.n+4*d.s+3*d.t ∧
  70*d.m+90*d.χ ≤ 87*d.n+d.s

def Bound (α A B C J : ℝ) (d : Stats) : Prop :=
  (8*α-2)*d.m+10*α*d.χ ≤ (10*α-3)*d.n+A*d.s+B*d.t+C*d.r+J*d.q

def Admissible (α A B C J : ℝ) : Prop :=
  4 ≤ α ∧ 1 ≤ A ∧ max 0 (3/2-α/6) ≤ B ∧ max 0 (3-2*α/3) ≤ C ∧ 0 ≤ J

variable {α A B C J : ℝ}

theorem sufficient_real {n m χ s t r q : ℝ}
    (hs : 0 ≤ s) (ht : 0 ≤ t) (hr : 0 ≤ r) (hq : 0 ≤ q)
    (hinf : 0 ≤ 10*n-8*m-10*χ)
    (h4 : 180*m+240*χ ≤ 222*n+6*s+5*t+2*r)
    (h45 : 136*m+180*χ ≤ 168*n+4*s+3*t)
    (h9 : 70*m+90*χ ≤ 87*n+s)
    (hreg : Admissible α A B C J) :
    (8*α-2)*m+10*α*χ ≤ (10*α-3)*n+A*s+B*t+C*r+J*q := by
  obtain ⟨hα,hA,hB,hC,hJ⟩ := hreg
  obtain ⟨hb,hb'⟩ := max_le_iff.mp hB
  obtain ⟨hc,hc'⟩ := max_le_iff.mp hC
  have hsa := mul_le_mul_of_nonneg_right hA hs
  have hqj := mul_nonneg hJ hq
  rcases le_total α (9/2) with hu|hu
  · linarith only [mul_le_mul_of_nonneg_left h4 (sub_nonneg.mpr hu),
      mul_le_mul_of_nonneg_left h45 (sub_nonneg.mpr hα),hsa,hqj,
      mul_le_mul_of_nonneg_right hb' ht,mul_le_mul_of_nonneg_right hc' hr]
  rcases le_total α 9 with hv|hv
  · linarith only [mul_le_mul_of_nonneg_left h45 (sub_nonneg.mpr hv),
      mul_le_mul_of_nonneg_left h9 (sub_nonneg.mpr hu),hsa,hqj,
      mul_le_mul_of_nonneg_right hb' ht,mul_nonneg hc hr]
  · linarith only [h9,mul_nonneg (sub_nonneg.mpr hv) hinf,hsa,hqj,
      mul_nonneg hb ht,mul_nonneg hc hr]

theorem sufficient {d : Stats} (he : Envelope d) (hg : Admissible α A B C J) :
    Bound α A B C J d := by
  obtain ⟨hs,ht,hr,hq,hinf,h4,h45,h9⟩ := he
  apply sufficient_real _ _ _ _ _ _ _ _ hg
  all_goals norm_cast

def prism : Stats := ⟨24,27,2,0,0,6,0⟩
def dodecahedron : Stats := ⟨50,60,2,30,0,0,0⟩
def truncated : Stats := ⟨60,72,2,0,24,0,0⟩
def polar : Stats := ⟨140,170,2,0,0,0,0⟩
def stripQ (k : ℕ) : Stats := ⟨15*k+2,18*k,2,0,0,0,k^2⟩
def stripT (k : ℕ) : Stats := ⟨15*k+2,18*k,2,0,k*(2*k-1),0,0⟩
def stripR (k : ℕ) : Stats := ⟨15*k+2,18*k,2,0,0,k*(2*k-1),0⟩

def Contains (S : Set Stats) : Prop :=
  prism ∈ S ∧ dodecahedron ∈ S ∧ truncated ∈ S ∧ polar ∈ S ∧
  ∀ k : ℕ, 1 ≤ k → stripQ k ∈ S ∧ stripT k ∈ S ∧ stripR k ∈ S

/-- A fixed negative coefficient cannot pay for quadratically many copies. -/
theorem many_forces_sign (a b : ℝ) (f : ℕ → ℝ)
    (hf : ∀ k : ℕ, 1 ≤ k → (k:ℝ)^2 ≤ f k)
    (hh : ∀ k : ℕ, 1 ≤ k → 6+(9-6*a)*k ≤ b*f k) : 0 ≤ b := by
  by_contra! hb
  obtain ⟨k,hk⟩ := exists_nat_gt (max 1 ((6*a-9)/(-b)))
  obtain ⟨hp,ht⟩ := max_lt_iff.mp hk
  have hkp : 1 ≤ k := by exact_mod_cast hp.le
  have hw := (div_lt_iff₀ (by linarith : 0 < -b)).mp ht
  have hi : 0 < (k:ℝ) := by linarith
  linarith only [mul_lt_mul_of_pos_right hw hi,hh k hkp,
    mul_le_mul_of_nonpos_left (hf k hkp) hb.le]

theorem necessary {S : Set Stats} (he : Contains S)
    (hu : ∀ d ∈ S, Bound α A B C J d) : Admissible α A B C J := by
  obtain ⟨hP,hD,hT,hZ,hk⟩ := he
  have hp := hu prism hP
  have hd := hu dodecahedron hD
  have ht := hu truncated hT
  have hz := hu polar hZ
  norm_num [Bound,prism,dodecahedron,truncated,polar] at hp hd ht hz
  have hh : ∀ k : ℕ, 1 ≤ k → (k:ℝ)^2 ≤ (k:ℝ)*(2*k-1) := by
    intro k hi
    have hi' : (1:ℝ) ≤ k := by exact_mod_cast hi
    nlinarith
  refine ⟨by linarith only [hz],by linarith only [hd],max_le ?_ (by linarith only [ht]),
    max_le ?_ (by linarith only [hp]),?_⟩
  · apply many_forces_sign α B _ hh
    intro k hi
    have hv := hu _ (hk k hi).2.1
    simp [Bound,stripT] at hv
    linarith only [hv]
  · apply many_forces_sign α C _ hh
    intro k hi
    have hv := hu _ (hk k hi).2.2
    simp [Bound,stripR] at hv
    linarith only [hv]
  · apply many_forces_sign α J (fun k => (k:ℝ)^2) (fun _ _ => le_rfl)
    intro k hi
    have hv := hu _ (hk k hi).1
    simp [Bound,stripQ] at hv
    linarith only [hv]

theorem signed_iff {S : Set Stats} (hS : ∀ d ∈ S, Envelope d) (he : Contains S) :
    (∀ d ∈ S, Bound α A B C J d) ↔ Admissible α A B C J :=
  ⟨necessary he,fun hr d hd => sufficient (hS d hd) hr⟩

theorem envelope_contains : Contains {d | Envelope d} := by
  refine ⟨?_,?_,?_,?_,?_⟩
  all_goals try (simp only [Set.mem_ofPred_eq,Envelope,prism,dodecahedron,truncated,polar]; decide)
  intro k hk
  have hki : (1:ℤ) ≤ k := by exact_mod_cast hk
  have hv : 0 ≤ (k:ℤ)*(2*k-1) := mul_nonneg (by omega) (by omega)
  have hw := sq_nonneg (k:ℤ)
  simp only [Set.mem_ofPred_eq,Envelope,stripQ,stripT,stripR]
  split_ands <;> omega

theorem numerical_region :
    (∀ d : Stats, Envelope d → Bound α A B C J d) ↔ Admissible α A B C J :=
  signed_iff (fun _ h => h) envelope_contains




end Surface.Region
end
end

-- SurfaceComparison.lean
section


/-!
This vector is only a numerical separation, with no realization claim.
It satisfies the listed earlier aggregate upper bounds when all
obstruction and excess variables are zero. It violates the α=4 row.
-/
namespace Surface.Comparison
open Region

def test : Stats := ⟨1000,1232,2,0,0,0,0⟩

theorem separation :
    let n := test.n
    let m := test.m
    let χ := test.χ
    8*m+10*χ ≤ 10*n ∧
    70*m+90*χ ≤ 87*n ∧
    1602*m+2058*χ ≤ 1991*n ∧
    46*m+60*χ ≤ 57*n ∧
    38*m+50*χ ≤ 47*n ∧
    34*m+45*χ ≤ 42*n ∧
    37*n < 30*m+40*χ := by decide +kernel


end Surface.Comparison
end

-- SurfaceSignedLink.lean
section



namespace Surface.Strips

noncomputable def stats (family : Kind) (k : ℕ) : Surface.Region.Stats :=
  let n := Selection.vertices family (entire k) true true
  let m := Selection.edges family (entire k)
  ⟨n,m,n-m+(facial family k).length,
    amount family k (2,8,8),amount family k (2,6,10),amount family k (4,6,8),amount family k (4,4,10)⟩

theorem stats_exact (family : Kind) (k : ℕ) :
    stats family k = match family with
    | .q => Surface.Region.stripQ k
    | .t => Surface.Region.stripT k
    | .r => Surface.Region.stripR k := by
  have ⟨n,m,_,_,_,e⟩ := strip_counts family k
  have ⟨hs,ht,hr,hq⟩ := all_rows family k
  unfold stats
  dsimp only
  rw [e,n,m,hs,ht,hr,hq]
  cases family <;> rfl

theorem supplies (S : Set Surface.Region.Stats)
    (hp : Surface.Region.prism ∈ S)
    (hd : Surface.Region.dodecahedron ∈ S)
    (ht : Surface.Region.truncated ∈ S)
    (hz : Surface.Region.polar ∈ S)
    (strips : ∀ k, 1 ≤ k → ∀ family, stats family k ∈ S) :
    Surface.Region.Contains S := by
  refine ⟨hp,hd,ht,hz,?_⟩
  intro k hk
  have q := strips k hk .q
  have family := strips k hk .t
  have r := strips k hk .r
  rw [stats_exact] at q family r
  exact ⟨q,family,r⟩



end Surface.Strips
end

-- SurfaceApplication.lean
section



namespace Surface.Graph.Polygonal
open Finset Region
noncomputable section

variable {V E F : Type} [DecidableEq V] [DecidableEq E] [DecidableEq F]
  [Fintype V] [Fintype E] [Fintype F] {G : Graph V E} (P : G.Polygonal F)

/-- Statistics computed from this map and the carrier edge sets in its graph. -/
def statistics (_P : G.Polygonal F) : Stats :=
  ⟨Fintype.card V,Fintype.card E,(Fintype.card V:ℤ)-Fintype.card E+Fintype.card F,
    G.copies 2 8 8,G.copies 2 6 10,G.copies 4 6 8,G.copies 4 4 10⟩

theorem envelope (H : G.Sparse 16) (occupied : G.supp univ = univ) :
    Envelope P.statistics :=
  ⟨Int.natCast_nonneg _,Int.natCast_nonneg _,Int.natCast_nonneg _,Int.natCast_nonneg _,
    P.endpoints H occupied⟩

theorem signed {α A B C J : ℝ}
    (H : G.Sparse 16) (occupied : G.supp univ = univ)
    (rates : Surface.Region.Admissible α A B C J) :
    Bound α A B C J P.statistics :=
  sufficient (P.envelope H occupied) rates

/-- Statistics attainable in the class under discussion. -/
def realized (k : ℕ) : Set Stats := {d |
  ∃ (X Y Z : Type) (_ : DecidableEq X) (_ : DecidableEq Y) (_ : DecidableEq Z)
    (_ : Fintype X) (_ : Fintype Y) (_ : Fintype Z)
    (D : Graph X Y) (W : D.Polygonal Z),
    D.Sparse k ∧ D.supp univ = univ ∧ W.statistics = d}

theorem realizes {k : ℕ} (H : G.Sparse k) (occupied : G.supp univ = univ) :
    P.statistics ∈ realized k :=
  ⟨V,E,F,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,
    G,P,H,occupied,rfl⟩

theorem realized_envelope (d : Stats) (h : d ∈ realized 16) : Envelope d := by
  obtain ⟨X,Y,Z,dx,dy,dz,fx,fy,fz,D,W,H,occupied,rfl⟩ := h
  exact W.envelope H occupied



end
end Surface.Graph.Polygonal
end

-- SurfaceStatement.lean
section



namespace Surface.Graph.Polygonal
open Finset
variable {V E F : Type} [DecidableEq V] [DecidableEq E] [DecidableEq F]
  [Fintype V] [Fintype E] [Fintype F] {G : Graph V E} (P : G.Polygonal F)

include P in
/-- The statement in the rational normalization of the manuscript,
with the original hypothesis on connected subgraphs only. -/
theorem surface_bound (H : G.OneCycle 16) (occupied : G.supp univ = univ) :
    let n : ℚ := Fintype.card V
    let m : ℚ := Fintype.card E
    let χ : ℚ := n-m+Fintype.card F
    let s : ℚ := G.copies 2 8 8
    let t : ℚ := G.copies 2 6 10
    let r : ℚ := G.copies 4 6 8
    30*m+40*χ ≤ 37*n+s+5*t/6+r/3 := by
  have raw := P.q_free H.sparse occupied
  have scaled : 180*(Fintype.card E:ℚ)+240*((Fintype.card V:ℚ)-Fintype.card E+Fintype.card F)
      ≤ 222*(Fintype.card V:ℚ)+6*G.copies 2 8 8+5*G.copies 2 6 10+2*G.copies 4 6 8 := by
    exact_mod_cast raw
  dsimp only
  linarith only [scaled]

include P in
theorem count_free_connected (H : G.OneCycle 17) (occupied : G.supp univ = univ) :
    30*(Fintype.card E : ℤ)+40*((Fintype.card V : ℤ)-Fintype.card E+Fintype.card F)
      ≤ 37*(Fintype.card V : ℤ) :=
  P.count_free H.sparse occupied



end Surface.Graph.Polygonal
end

-- SurfaceClassical.lean
section



namespace Surface.Graph.Cellular
open Finset Region
variable {V E F : Type} [DecidableEq V] [DecidableEq E] [DecidableEq F]
  [Fintype V] [Fintype E] [Fintype F] {G : Graph V E} (M : G.Cellular F)

include M in
/-- A geometric corollary for connected closed combinatorial surfaces
given by a list of simple facial circuits with cyclic vertex links. -/
theorem surface_bound (H : G.OneCycle 16) (occupied : G.supp univ = univ) :
    let n : ℚ := Fintype.card V
    let m : ℚ := Fintype.card E
    let χ : ℚ := n-m+Fintype.card F
    let s : ℚ := G.copies 2 8 8
    let t : ℚ := G.copies 2 6 10
    let r : ℚ := G.copies 4 6 8
    30*m+40*χ ≤ 37*n+s+5*t/6+r/3 := M.map.surface_bound H occupied

theorem signed {α A B C J : ℝ} (H : G.OneCycle 16)
    (occupied : G.supp univ = univ)
    (rates : Surface.Region.Admissible α A B C J) :
    Bound α A B C J M.map.statistics :=
  M.map.signed H.sparse occupied rates

include M in
theorem count_free (H : G.OneCycle 17) (occupied : G.supp univ = univ) :
    30*(Fintype.card E : ℤ)+40*((Fintype.card V : ℤ)-Fintype.card E+Fintype.card F)
      ≤ 37*(Fintype.card V : ℤ) := M.map.count_free_connected H occupied




end Surface.Graph.Cellular
end

-- SurfaceFlagResult.lean
section


namespace Surface.Graph.Flags
open Finset Region
variable {V E F D : Type} [DecidableEq V] [DecidableEq E] [DecidableEq F]
  [DecidableEq D] [Fintype V] [Fintype E] [Fintype F] [Fintype D]
  {G : Graph V E} (M : G.Flags F D)

include M in
/-- Closed combinatorial surface version. A facial walk can repeat
vertices and edges. Its length is half its number of flags. -/
theorem surface_bound (H : G.OneCycle 16) :
    let n : ℚ := Fintype.card V
    let m : ℚ := Fintype.card E
    let χ : ℚ := n-m+Fintype.card F
    let s : ℚ := G.copies 2 8 8
    let t : ℚ := G.copies 2 6 10
    let r : ℚ := G.copies 4 6 8
    30*m+40*χ ≤ 37*n+s+5*t/6+r/3 := M.map.surface_bound H M.occupied_vertices

include M in
theorem count_free (H : G.OneCycle 17) :
    30*(Fintype.card E : ℤ)+40*((Fintype.card V : ℤ)-Fintype.card E+Fintype.card F)
      ≤ 37*(Fintype.card V : ℤ) := M.map.count_free_connected H M.occupied_vertices

theorem signed {α A B C J : ℝ} (H : G.OneCycle 16)
    (r : Surface.Region.Admissible α A B C J) : Bound α A B C J M.map.statistics :=
  M.map.signed H.sparse M.occupied_vertices r




end Surface.Graph.Flags
end

-- SurfaceNatural.lean
section



namespace Surface.Graph.Flags
open Finset
variable {V E F D : Type} [DecidableEq V] [DecidableEq E] [DecidableEq F]
  [DecidableEq D] [Fintype V] [Fintype E] [Fintype F] [Fintype D]
  {G : Graph V E} (M : G.Flags F D)

include M in
/-- All quantities in terms of the original input, using three
internally disjoint paths for every theta subgraph. -/
theorem branches_bound (H : G.OneCycle 16) :
    let n : ℚ := Fintype.card V
    let m : ℚ := Fintype.card E
    let χ : ℚ := n-m+Fintype.card F
    let s : ℚ := Nat.card {p : Finset E // G.ThreeBranches 2 8 8 p}
    let t : ℚ := Nat.card {p : Finset E // G.ThreeBranches 2 6 10 p}
    let r : ℚ := Nat.card {p : Finset E // G.ThreeBranches 4 6 8 p}
    30*m+40*χ ≤ 37*n+s+5*t/6+r/3 := by
  have claim := M.surface_bound H
  dsimp only at claim ⊢
  rw [G.copies_eq_branches,G.copies_eq_branches,G.copies_eq_branches] at claim
  push_cast at claim
  exact claim


end Surface.Graph.Flags






end

-- SurfaceSharp17.lean
section


namespace Surface.Graph.Polygonal
open Finset Region

variable {V E F : Type} [DecidableEq V] [DecidableEq E] [DecidableEq F]
  [Fintype V] [Fintype E] [Fintype F] {G : Graph V E} (P : G.Polygonal F)

include P in
theorem witness17 (H : G.Sparse 17) (occupied : G.supp univ = univ) :
    (⟨Fintype.card V,Fintype.card E,(Fintype.card V : ℤ)-Fintype.card E+Fintype.card F,
      0,0,0,0⟩ : Stats) ∈ realized 17 := by
  have h := P.realizes H occupied
  unfold statistics at h
  rw [noCopies H (by decide : 2+8+8 ≤ 17+1),noCopies H (by decide : 2+6+10 ≤ 17+1),
    noCopies H (by decide : 4+6+8 ≤ 17+1),noCopies H (by decide : 4+4+10 ≤ 17+1)] at h
  exact h

theorem included {k m : ℕ} (km : k ≤ m) : realized m ⊆ realized k := by
  rintro d ⟨X,Y,Z,dx,dy,dz,fx,fy,fz,D,W,H,occ,rfl⟩
  exact W.realizes (H.weaken km) occ



end Surface.Graph.Polygonal
end

-- SurfaceSphere.lean
section



namespace Surface.Graph.Polygonal
open Finset Region
variable {V E F : Type} [DecidableEq V] [DecidableEq E] [DecidableEq F]
  [Fintype V] [Fintype E] [Fintype F] {G : Graph V E} (P : G.Polygonal F)

/-- The smaller class of actual closed connected polygonal maps with
simple facial circuits and one connected cyclic link at every vertex. -/
def regularStats (k : ℕ) : Set Stats := {d |
  ∃ (X Y Z : Type) (_ : DecidableEq X) (_ : DecidableEq Y) (_ : DecidableEq Z)
    (_ : Fintype X) (_ : Fintype Y) (_ : Fintype Z)
    (D : Graph X Y) (W : D.Polygonal Z),
    D.Sparse k ∧ D.supp univ = univ ∧ W.RegularMap ∧ W.statistics = d}

theorem regular_realizes {k : ℕ} (H : G.Sparse k)
    (used : G.supp univ = univ) (reg : P.RegularMap) :
    P.statistics ∈ regularStats k :=
  ⟨V,E,F,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,
    G,P,H,used,reg,rfl⟩

theorem regular_subset {k : ℕ} : regularStats k ⊆ realized k := by
  rintro d ⟨X,Y,Z,dx,dy,dz,fx,fy,fz,D,W,H,used,_,rfl⟩
  exact W.realizes H used

theorem regular_included {k m : ℕ} (km : k ≤ m) : regularStats m ⊆ regularStats k := by
  rintro d ⟨X,Y,Z,dx,dy,dz,fx,fy,fz,D,W,H,used,reg,rfl⟩
  exact W.regular_realizes (H.weaken km) used reg

theorem regular17 (H : G.Sparse 17) (occupied : G.supp univ = univ)
    (reg : P.RegularMap) :
    (⟨Fintype.card V,Fintype.card E,(Fintype.card V : ℤ)-Fintype.card E+Fintype.card F,
      0,0,0,0⟩ : Stats) ∈ regularStats 17 := by
  have h := P.regular_realizes H occupied reg
  unfold statistics at h
  rw [noCopies H (by decide : 2+8+8 ≤ 17+1),noCopies H (by decide : 2+6+10 ≤ 17+1),
    noCopies H (by decide : 4+6+8 ≤ 17+1),noCopies H (by decide : 4+4+10 ≤ 17+1)] at h
  exact h



end Surface.Graph.Polygonal
end

-- SurfaceRound.lean
section



namespace Surface.Layout
open Finset Surface.Graph Region
set_option maxHeartbeats 900000
variable {V E F I : Type} [DecidableEq V] [DecidableEq E] [DecidableEq F] [DecidableEq I]
  [Fintype V] [Fintype E] [Fintype F] [Fintype I] (L : Layout V E F I)

omit [DecidableEq I] in
/-- The endpoint inequality itself certifies the reverse inequalities
on the three carrier counts at an equality example. The fourth count
is zero by the catalogue and nonnegativity. -/
theorem certified_stats (h : L.Valid) {k : ℕ} {d : Stats}
    (H : (L.graph h).Sparse k) (search : ∀ e, (L.catalogue h).verify 14 e = true)
    (ge : 16 ≤ k)
    (nv : (Fintype.card V : ℤ) = d.n) (me : (Fintype.card E : ℤ) = d.m)
    (chi : (Fintype.card V : ℤ)-Fintype.card E+Fintype.card F = d.χ)
    (tight : 180*d.m+240*d.χ = 222*d.n+6*d.s+5*d.t+2*d.r)
    (q0 : d.q = 0)
    (s : (((L.catalogue h).carriers 2 8 8).card:ℤ) = d.s)
    (t : (((L.catalogue h).carriers 2 6 10).card:ℤ) = d.t)
    (r : (((L.catalogue h).carriers 4 6 8).card:ℤ) = d.r)
    (q : (((L.catalogue h).carriers 4 4 10).card:ℤ) = d.q) :
    (L.map h).statistics = d := by
  have a := (L.catalogue h).under (a:=2) (b:=8) (c:=8) search (by decide) (by decide)
  have b := (L.catalogue h).under (a:=2) (b:=6) (c:=10) search (by decide) (by decide)
  have c := (L.catalogue h).under (a:=4) (b:=6) (c:=8) search (by decide) (by decide)
  have x := (L.catalogue h).under (a:=4) (b:=4) (c:=10) search (by decide) (by decide)
  rw [s] at a
  rw [t] at b
  rw [r] at c
  rw [q] at x
  have lo := (L.map h).q_free (H.weaken ge) (L.occupied h)
  rw [chi,nv,me] at lo
  have pos : 0 ≤ (L.graph h).copies 4 4 10 := Int.natCast_nonneg _
  have eq : (L.map h).statistics = d := by
    cases d
    unfold Graph.Polygonal.statistics
    simp only [Stats.mk.injEq]
    dsimp only at *
    exact ⟨nv,me,chi,by omega,by omega,by omega,by omega⟩
  exact eq

omit [DecidableEq I] in
theorem certified (h : L.Valid) (cubic : ∀ v, (L.star v).card ≤ 3) {k : ℕ} {d : Stats}
    (H : (L.graph h).Sparse k) (search : ∀ e, (L.catalogue h).verify 14 e = true)
    (ge : 16 ≤ k)
    (nv : (Fintype.card V : ℤ) = d.n) (me : (Fintype.card E : ℤ) = d.m)
    (chi : (Fintype.card V : ℤ)-Fintype.card E+Fintype.card F = d.χ)
    (tight : 180*d.m+240*d.χ = 222*d.n+6*d.s+5*d.t+2*d.r)
    (q0 : d.q = 0)
    (s : (((L.catalogue h).carriers 2 8 8).card:ℤ) = d.s)
    (t : (((L.catalogue h).carriers 2 6 10).card:ℤ) = d.t)
    (r : (((L.catalogue h).carriers 4 6 8).card:ℤ) = d.r)
    (q : (((L.catalogue h).carriers 4 4 10).card:ℤ) = d.q) :
    d ∈ Graph.Polygonal.regularStats k := by
  rw [← L.certified_stats h (d := d) H search ge nv me chi tight q0 s t r q]
  exact (L.map h).regular_realizes H (L.occupied h) (L.regularMap h cubic)


end Surface.Layout
end

-- SurfacePrism.lean
section


namespace Surface.Examples.Prism
open Layout Surface.Graph Region
set_option maxRecDepth 25000
set_option maxHeartbeats 4000000

def data : Layout (Fin 24) (Fin 27) (Fin 5) (Fin 11) where
  x := entry 0x15160D0C0405020201010405020113100A07120F09060303000000
  y := entry 0x16170E0D15170E050C0414110B0814110B0813100A07120F090603
  adj := line 4 0x00191502001A1902001A160200100C02000C080200080402000F0B02000B070200070302001814020018170200171202000E0A02000A060200060202000D0902000905020005010215130F03161110030403000314130E0312110D0302010003
  side := line 3 0x040302040302030102030102040302040302030102030202030102030002040002040202020102010002040002040202020102010002040002040202020102010002040002040202020102010002020002
  cycle := line 15 0x0000000011161A191513141817120A000003070B0F15191A16100C08040C03070B0F131418171211100C08040E00000105090D121718140E0A06020C0105090D11161A1915130E0A06020E0004080C10161A1915130E0A06020E0004080C1011121718140E0A06020E000000000003070B0F130E0A06020A000000000004080C10110D0905010A0003070B0F13141817120D0905010E0003070B0F15191A16110D0905010E
  face := entry 0x090A030702
  names := line 7 0x00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000A010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000090802000000000000000000000007060205040302010006
  rank := Fin.val
  parent := entry 0x16151412100F0E0E0D0D0C0B0A0908070605040302010000000000
  root := 0
  pole := 0

theorem valid : data.Valid := by decide +kernel

theorem cubic : ∀ v, (data.star v).card ≤ 3 := by decide +kernel

def book := data.catalogue valid

theorem search : ∀ e, book.verify 14 e = true := by decide +kernel
theorem girth : ∀ i, 8 ≤ (book.circuitSet i).card := by decide +kernel
theorem pairs : ∀ i j, book.pairSafe 16 i j := by decide +kernel
theorem s : (book.carriers 2 8 8).card = 0 := by decide +kernel
theorem t : (book.carriers 2 6 10).card = 0 := by decide +kernel
theorem r : (book.carriers 4 6 8).card = 6 := by decide +kernel
theorem q : (book.carriers 4 4 10).card = 0 := by decide +kernel

theorem regular : prism ∈ Graph.Polygonal.regularStats 16 := by
  have H := book.sparse (k := 16) (g := 8) (by decide) search girth pairs
  refine data.certified valid cubic H search (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) ?_ ?_ ?_ ?_
  · exact congrArg (fun x : ℕ => (x:ℤ)) s
  · exact congrArg (fun x : ℕ => (x:ℤ)) t
  · exact congrArg (fun x : ℕ => (x:ℤ)) r
  · exact congrArg (fun x : ℕ => (x:ℤ)) q

theorem sample : prism ∈ Graph.Polygonal.realized 16 := Graph.Polygonal.regular_subset regular



end Surface.Examples.Prism
end

-- SurfaceDodecahedron.lean
section


namespace Surface.Examples.Dodecahedron
open Layout Surface.Graph Region
set_option maxRecDepth 25000
set_option maxHeartbeats 4000000

def data : Layout (Fin 50) (Fin 60) (Fin 12) (Fin 12) where
  x := entry 0x1313131210111112121010110D0D0C0C0F0F0E0E0A0A0B0B0D0C0F0E0A0B070706060909080804040505070609080405020203030101020301000000
  y := entry 0x312F30312F302B292E2C27282B2A2A292E2D2D2C27262826232225241D20231F22212521241E1E1D201F1A191C1B18171A191C1B1817161514161514
  adj := line 4 0x003B380200393602003A370200332B02002A29020032280200352F02002E2D0200342C02003025020031270200262402002119020020170200231D0200221B02001A1802001E1302001C120200161502001F1402000F0902000E080200110B0200100A02000D0702000C06020005020200040102000300023B3A39033834330336353003373231032B2A2103292820032F2E23032D2C220325241E0327261F0319180F0317160E031D1C11031B1A100313120C0315140D03090804030B0A05030706030302010003
  side := line 3 0x0B0A020B09020A09020B0A020B09020A09020A07020A08020B08020B06020906020907020A07020A04020A04020A08020B08020B05020B05020B0602090602090302090702090302070402080402080502060502060302070302070402070002080402080102080502080102060502060202060202060302070302070002040002040102050102050202030202030002040002040102050102050202030202030002010002020102020002010002020102020002
  cycle := line 11 0x2C34383B3936352F2E2D0A2832373A3B38332B2A290A24262731373A393630250A181A1B222C34332B21190A141F27313228201716150A121C1D232F3530251E130A0A101B222D2E231D110B0A080E1720292A21190F090A060C131E24261F140D070A0104090F181A100A05020A0003060C121C110B05020A0003070D15160E0804010A
  face := entry 0x0A0B09080607040503000201
  names := line 3 0x000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000B01000000000000000000000A01000000000000000000000901000000000000000000000000000000000000000000000000000000000000000000000801000000000000000000000701000000000601000000000000000000000000000000000000000000000501000000000401000000000301000000000000000000000000000201010002
  rank := Fin.val
  parent := entry 0x3837363331302F2C2B28272523232222212120201F1F1E1E1D1B19171413111110100F0F0E0E0D0D0C0C0B0A09080706050504040303020100000000
  root := 0
  pole := 0

theorem valid : data.Valid := by decide +kernel

theorem cubic : ∀ v, (data.star v).card ≤ 3 := by decide +kernel

def book := data.catalogue valid

theorem search : ∀ e, book.verify 14 e = true := by decide +kernel
theorem girth : ∀ i, 8 ≤ (book.circuitSet i).card := by decide +kernel
theorem pairs : ∀ i j, book.pairSafe 16 i j := by decide +kernel
theorem s : (book.carriers 2 8 8).card = 30 := by decide +kernel
theorem t : (book.carriers 2 6 10).card = 0 := by decide +kernel
theorem r : (book.carriers 4 6 8).card = 0 := by decide +kernel
theorem q : (book.carriers 4 4 10).card = 0 := by decide +kernel

theorem regular : dodecahedron ∈ Graph.Polygonal.regularStats 16 := by
  have H := book.sparse (k := 16) (g := 8) (by decide) search girth pairs
  refine data.certified valid cubic H search (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) ?_ ?_ ?_ ?_
  · exact congrArg (fun x : ℕ => (x:ℤ)) s
  · exact congrArg (fun x : ℕ => (x:ℤ)) t
  · exact congrArg (fun x : ℕ => (x:ℤ)) r
  · exact congrArg (fun x : ℕ => (x:ℤ)) q

theorem sample : dodecahedron ∈ Graph.Polygonal.realized 16 := Graph.Polygonal.regular_subset regular



end Surface.Examples.Dodecahedron
end

-- SurfaceTruncated.lean
section


namespace Surface.Examples.Truncated
open Layout Surface.Graph Region
set_option maxRecDepth 25000
set_option maxHeartbeats 4000000

def data : Layout (Fin 60) (Fin 72) (Fin 14) (Fin 14) where
  x := entry 0x171717161415151616141415131312100F1113121210100F0F11110E0C0D0D09090B0B0A0A0E0E0C0C0D090B0A070708080606040505070806040405030302020101030201000000
  y := entry 0x3B393A3B393A383736343335383736343335322F31302B2A2E2D2C322F31302B2A2E2D2C272629282524212322272629282524212322201F1E1D1C1B201F1E1D1C1B1A19181A1918
  adj := line 4 0x00474402004542020046430200413B0200403A02003F3902003C3602003E3802003D370200352C0200332A020032290200342B02002F2602002E2502002D24020031280200302702002118020020170200231A0200221902001F1602001E1502001C1302001B1202001D140200110B0200100A02000F0902000E0802000D0702000C06020005020200040102000300024746450344403F0342413C03433E3D033B3A350339343303362E2D033832310337302F032C2221032A291E032B201F0326251C0324231B0328271D03181710031A19110316150F0313120C03140E0D030B0A0503090804030706030302010003
  side := line 3 0x0D0C020C0B020D0B020D0C020C0B020D0B020D08020D09020C09020C0A020B0A020B08020D08020D09020C09020C0A020B0A020B08020908020907020C07020C04020A04020A03020B03020B06020806020908020907020C07020C04020A04020A03020B03020B0602080602080002080502090502090202070202070402040302060302060002080002080502090502090202070202070402040302060302060002050002050202040202040102030102030002050002050202040202040102030102030002020002020102010002020002020102010002
  cycle := line 13 0x000000003A4044474542413B082932383E434647443F39332A0C000000002730373D3E38312808252E363C424546433D372F260C19222C353B413C362D24231A0C17202B34393F403A352C21180C00000000151E2A33342B1F160800000000121B242D2E251C1308000000000A1018212219110B08080E141D283132291E150F090C060C131C262F30271D140D070C0104090F161F2017100A05020C0003060C121B231A110B05020C000000000003070D0E08040108
  face := entry 0x0D0C0A0B08090706050403020001
  names := line 3 0x000000000000000000000000000000000000000000000000000000000000000000000000000000000D01000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000C01000000000B01000000000A01000000000000000000000000000000000000000000000000000000000000000000000901000000000801000000000701000000000000000601000000000000000000000000000000000000000000000501000000000401000000000301000000000000000000000000000201010002
  rank := Fin.val
  parent := entry 0x4443423F3D3C3B3A39383736353533312F2D2C2B2A292827262524211F1E1E1D1D1C1C1B1A1918171615141312111110100F0F0D0C0C0B0A09080706050504040303020100000000
  root := 0
  pole := 0

theorem valid : data.Valid := by decide +kernel

theorem cubic : ∀ v, (data.star v).card ≤ 3 := by decide +kernel

def book := data.catalogue valid

theorem search : ∀ e, book.verify 14 e = true := by decide +kernel
theorem girth : ∀ i, 8 ≤ (book.circuitSet i).card := by decide +kernel
theorem pairs : ∀ i j, book.pairSafe 16 i j := by decide +kernel
theorem s : (book.carriers 2 8 8).card = 0 := by decide +kernel
theorem t : (book.carriers 2 6 10).card = 24 := by decide +kernel
theorem r : (book.carriers 4 6 8).card = 0 := by decide +kernel
theorem q : (book.carriers 4 4 10).card = 0 := by decide +kernel

theorem regular : truncated ∈ Graph.Polygonal.regularStats 16 := by
  have H := book.sparse (k := 16) (g := 8) (by decide) search girth pairs
  refine data.certified valid cubic H search (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) ?_ ?_ ?_ ?_
  · exact congrArg (fun x : ℕ => (x:ℤ)) s
  · exact congrArg (fun x : ℕ => (x:ℤ)) t
  · exact congrArg (fun x : ℕ => (x:ℤ)) r
  · exact congrArg (fun x : ℕ => (x:ℤ)) q

theorem sample : truncated ∈ Graph.Polygonal.realized 16 := Graph.Polygonal.regular_subset regular



end Surface.Examples.Truncated
end

-- SurfacePolar.lean
section



namespace Surface.Examples.Polar
open Layout Surface.Graph Region
set_option maxRecDepth 25000
set_option maxHeartbeats 4000000

def data : Layout (Fin 140) (Fin 170) (Fin 32) (Fin 32) where
  x := entry 0x373B3B2F2F2E2E38388A36883624242323303086843A7E392D7C2D19191818257A7835353425393A32326E31226C2211106A2C2C2B35345E82803132272760265C0D0D09090B0B21212C2B7674521B3333727026271C1C4E1A0D040B211B68662A2A131329282864621A1C1212044804465A5820201F1F131E1E1D1D56541242060640050517171616504A151514144C44020201010F0F0C0C0E0E0A0A0201080807073E3C0303000000
  y := entry 0x3B8B893837373687858B7F897D302F2E2D7B7987858A7F886F7D6D252423226B7B79863A845F83817E396F7C616D5D19186B7A347877755F838173716E31616C5D521111104E106A2B69677775535E82807371656360264F5C4909475B5969677674531B337270656357554F1A434941475B5968662A29512928646257554D434A484146445A58201F514B1E1D56544D45420640051716504B15144C453F3D0F0C0E0A3F3D08073E3C03
  adj := line 4 0x00A8A00200A0940200A79E02009E920200A296020096870200A19502009585020083710200715A020082700200705902009F930200938102009D900200907E020098890200897702009788020088750200745E02005E490200735D02005D4802006F580200584402006E57020057430200917F02007F6D02008F7C02007C6A02008A78020078620200604B02004B3602005F4A02004A35020056420200422F020055410200412E02007D6B02006B54020084720200725B02007B690200695102004D380200382402004C37020037230200402D02002D1C02003F2C02002C1B02005C470200685C02003220020020120200523E0200645202002B1A02001A0E02001F110200291F0200503B02003B2802004E39020039260200190D0200251902003C2A02002A1802003A270200271602000C060200060202000B050200050102A9A8A7039486820392838003A6A2A103A9A5A403A39F9D0387867403857673035A59450381806E037E6F6C039C989703A6A59B03A4A39A0399918F037776600375615F034948340345333103444330036D6C55036A5653038E8A84039C9B8D039A998C038B7D7B0362614D03363522033433210331301E032F2E1D0354533F035B4C460351403D038E8D7A038C8B790324231403222113031E1D10031C1B0F03474632033E3D2B037A6766037965630314130A03100F0803686750031211090364634E030E0D070366654F030A0904030807030329281703262515034F3C3A030403000318170C0316150B0302010003
  side := line 3 0x1E1D021F1E021F1D021E1A021E0A021D0A021D19021E1C021C1A021F1E021D1B021F1D021B19021A14021A0A02190A021913021A18021814021E1C021C1A021F1E021D1B021F1D021915021B1902151302140C02140A02130A02130B021412021A18021814021E1C021E17021C1A02120C021F16021F17021D1B021D16021915021B1902130F021513020F0B020C0A020B0A021412021A18021A11021814021C17021C1102120C021F16021F17021B10021B1602191502191002130F021513020F0B020C07020C04020A04020A03020B06020B0302141202140E02181102180E021C17021C11020C0702120C021F16021F17021B10021B1602150D02151002130F02130D020B06020F0B02070402040302060302120E02120902181102180E021C17021C11020C07020C09021716021B10021B1602150D021510020F08020F0D020B06020B0802040102070402030102060302120E02120902181102180E02171102170502090702160502161002150D021510020F08020F0D02080602040102070202070402030102060302060002120E02120902110E02110502090702070202100502100D020F08020F0D020806020600020401020402020301020300020E09020E05020907020702020D05020D0802080602060002020102010002090502090202080502080002020102010002050202050002020102010002020002
  cycle := line 13 0x00008694A0A8A9A5A6A296870A000080929EA7A9A4A39F93810A0000768595A1A69B9C9889770A00006C7E909DA39A99917F6D0A000065798C9AA4A59B8D7A660A0000617588979C8D8E8A78620A59708294A0A8A79E9283715A0C0000536A7C8F998C8B7D6B540A485D738595A1A29687745E490C0000465B72848E7A67685C470A43576E81939F9D907E6F58440C00003D51697B8B796364523E0A354A5F758897988977604B360C0000334559708286745E49340A00003043576E8083715A45310A2E41556D7F918F7C6A56422F0C23374C5B72848A78624D38240C00002134485D7376604B36220A00001D2E41556C6F5844301E0A1B2C3F546B7D7B6951402D1C0C000017283B5067664F3C2A180A00001526394E63654F3A27160A00001322354A5F614D3824140A111F29283B50685C473220120C00000F1B2C3F5356422F1D100A0D192526394E64523E2B1A0E0C000009122032464C3723140A0A0000070E1A2B3D402D1C0F080A00000308101E313321130A040A01050B16273A3C2A180C06020C0000000409111F29170C06020A00000003070D1925150B05010A
  face := entry 0x191F1E17151D1C131211101A180F0E0D0C090716141B05040806030B0A010200
  names := line 3 0x000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001F01000000000000000000000000000000001E01000000000000000000000000000000000000000000000000000000001D01000000000000000000000000000000000000000000000000000000001C01000000000000000000000000000000000000001B01000000000000000000001A01000000000000000000000000000000000000000000001901000000000000000000000000000000001801000000000000000000000000000000000000000000000000000000000000001701000000001601000000000000001501000000000000000000000000000000001401000000000000000000000000000000000000000000001301000000001201000000000000001101000000001001000000000000000000000000000000000000000000000000000000000000000F01000000000E01000000000000000000000D01000000000C01000000000000000000000B01000000000A01000000000901000000000801000000000701000000000601000000000000000000000501000000000401000000000000000000000301000000000201010002
  rank := Fin.val
  parent := entry 0xA4A09E9B9B9A9A9695949392908D8D8C8C898887858281807F7E7C7A7A79797877757474737271706E6E6D6C6B6A6966636260605F5E5D5B5A595857555554535150504F4F4E4E4D4D4B4A494847464545444342413F3F3E3D3B3A3938373635343432323130302F2E2D2C2B2B2A282726242322222121201E1E1D1D1C1B1A18171716151514141313121110100F0F0E0D0C0C0B0B0A0A09090808070706050404030302010000000000
  root := 0
  pole := 0

theorem valid : data.Valid := by decide +kernel

theorem cubic : ∀ v, (data.star v).card ≤ 3 := by decide +kernel

def book := data.catalogue valid

theorem search : ∀ e, book.verify 14 e = true := by decide +kernel
theorem girth : ∀ i, 10 ≤ (book.circuitSet i).card := by decide +kernel
theorem pairs : ∀ i j, book.pairSafe 17 i j := by decide +kernel

theorem regular : polar ∈ Graph.Polygonal.regularStats 17 := by
  have H := book.sparse (k := 17) (g := 10) (by decide) search girth pairs
  have eq : (⟨Fintype.card (Fin 140),Fintype.card (Fin 170),
      (Fintype.card (Fin 140):ℤ)-Fintype.card (Fin 170)+Fintype.card (Fin 32),0,0,0,0⟩ : Stats) =
      polar := by simp [polar]
  rw [← eq]
  exact (data.map valid).regular17 H (data.occupied valid) (data.regularMap valid cubic)

theorem sample : polar ∈ Graph.Polygonal.realized 17 := Graph.Polygonal.regular_subset regular

theorem standard : polar ∈ Graph.Polygonal.realized 16 :=
  Graph.Polygonal.included (by decide : 16 ≤ 17) sample




end Surface.Examples.Polar
end

-- SurfaceExact.lean
section






namespace Surface.Examples
open Graph.Polygonal Region

theorem nonnegative_region {α A B C J : ℝ} (b : 0 ≤ B) (c : 0 ≤ C) (j : 0 ≤ J) :
    (∀ d ∈ realized 16, Bound α A B C J d) ↔ Surface.Region.Admissible α A B C J := by
  constructor
  · intro hu
    have hp := hu prism Prism.sample
    have hd := hu dodecahedron Dodecahedron.sample
    have ht := hu truncated Truncated.sample
    have hz := hu polar Polar.standard
    norm_num [Bound,prism,dodecahedron,truncated,polar] at hp hd ht hz
    exact ⟨by linarith only [hz],by linarith only [hd],
      max_le b (by linarith only [ht]),max_le c (by linarith only [hp]),j⟩
  exact fun reg d mem => sufficient (realized_envelope d mem) reg

theorem signed_from_strips {α A B C J : ℝ}
    (strips : ∀ k, 1 ≤ k → ∀ family, Strips.stats family k ∈ realized 16) :
    (∀ d ∈ realized 16, Bound α A B C J d) ↔ Surface.Region.Admissible α A B C J :=
  signed_iff realized_envelope (Strips.supplies _ Prism.sample Dodecahedron.sample
    Truncated.sample Polar.standard strips)

theorem sharp_euler :
    (∀ d ∈ realized 17, 30*d.m+40*d.χ ≤ 37*d.n) ∧
    ∀ c : ℝ, (∀ d ∈ realized 17, 30*(d.m:ℝ)+c*d.χ ≤ 37*d.n) → c ≤ 40 := by
  constructor
  · rintro d ⟨X,Y,Z,dx,dy,dz,fx,fy,fz,D,W,H,occ,rfl⟩
    exact W.count_free H occ
  intro c bound
  have point := bound polar Polar.sample
  norm_num [polar] at point
  linarith




end Surface.Examples
end

-- SurfaceSpherical.lean
section

namespace Surface.Examples
open Graph.Polygonal Region

/-- The Euler-two subfamily of regular polygonal maps. -/
def spherical (k : ℕ) : Set Stats := {d | d ∈ regularStats k ∧ d.χ = 2}

theorem composable {k : ℕ} : spherical k ⊆ realized k :=
  fun _ h => regular_subset h.1

theorem sphere_prism : prism ∈ spherical 16 := ⟨Prism.regular,rfl⟩
theorem sphere_dodecahedron : dodecahedron ∈ spherical 16 := ⟨Dodecahedron.regular,rfl⟩
theorem sphere_truncated : truncated ∈ spherical 16 := ⟨Truncated.regular,rfl⟩
theorem sphere_polar : polar ∈ spherical 17 := ⟨Polar.regular,rfl⟩
theorem sphere_polar16 : polar ∈ spherical 16 :=
  ⟨regular_included (by decide : 16 ≤ 17) Polar.regular,rfl⟩

theorem sphere_euler :
    (∀ d ∈ spherical 17, 30*d.m+40*d.χ ≤ 37*d.n) ∧
    ∀ c : ℝ, (∀ d ∈ spherical 17, 30*(d.m:ℝ)+c*d.χ ≤ 37*d.n) → c ≤ 40 := by
  refine ⟨fun d h => sharp_euler.1 d (composable h),?_⟩
  intro c bound
  have point := bound polar sphere_polar
  norm_num [polar] at point
  linarith only [point]

theorem sphere_nonnegative {α A B C J : ℝ} (b : 0 ≤ B) (c : 0 ≤ C) (j : 0 ≤ J) :
    (∀ d ∈ spherical 16, Bound α A B C J d) ↔ Surface.Region.Admissible α A B C J := by
  constructor
  · intro hu
    have hp := hu prism sphere_prism
    have hd := hu dodecahedron sphere_dodecahedron
    have ht := hu truncated sphere_truncated
    have hz := hu polar sphere_polar16
    norm_num [Bound,prism,dodecahedron,truncated,polar] at hp hd ht hz
    exact ⟨by linarith only [hz],by linarith only [hd],
      max_le b (by linarith only [ht]),max_le c (by linarith only [hp]),j⟩
  exact fun reg d mem => sufficient (realized_envelope d (composable mem)) reg

theorem sphere_signed_from_strips {α A B C J : ℝ}
    (strips : ∀ k, 1 ≤ k → ∀ family, Strips.stats family k ∈ spherical 16) :
    (∀ d ∈ spherical 16, Bound α A B C J d) ↔ Surface.Region.Admissible α A B C J :=
  signed_iff (fun d m => realized_envelope d (composable m))
    (Strips.supplies _ sphere_prism sphere_dodecahedron sphere_truncated sphere_polar16 strips)




end Surface.Examples
end

-- SurfaceOctagons.lean
section


namespace Surface.Examples.Octagons
open Layout Surface.Graph Finset
set_option maxHeartbeats 1200000
set_option maxRecDepth 12000

/-- Two 8-cycles, with two three-edge paths joining antipodal vertices. -/
def data : Layout (Fin 20) (Fin 22) (Fin 4) (Fin 6) where
  x := ![0, 1, 2, 3, 4, 5, 6, 7, 0, 16, 17, 8, 9, 10, 11, 12, 13, 14, 15, 4, 18, 19]
  y := ![1, 2, 3, 4, 5, 6, 7, 0, 16, 17, 8, 9, 10, 11, 12, 13, 14, 15, 8, 18, 19, 12]
  adj := ![[0, 7, 8], [0, 1], [1, 2], [2, 3], [3, 4, 19], [4, 5], [5, 6], [6, 7], [10, 11, 18], [11, 12], [12, 13], [13, 14], [14, 15, 21], [15, 16], [16, 17], [17, 18], [8, 9], [9, 10], [19, 20], [20, 21]]
  side := ![[0, 2], [0, 2], [0, 2], [0, 2], [0, 3], [0, 3], [0, 3], [0, 3], [2, 3], [2, 3], [2, 3], [1, 2], [1, 2], [1, 2], [1, 2], [1, 3], [1, 3], [1, 3], [1, 3], [2, 3], [2, 3], [2, 3]]
  cycle := ![[7, 6, 5, 4, 3, 2, 1, 0], [18, 17, 16, 15, 14, 13, 12, 11], [8, 9, 10, 11, 12, 13, 14, 21, 20, 19, 3, 2, 1, 0], [8, 9, 10, 18, 17, 16, 15, 21, 20, 19, 3, 2, 1, 0], [19, 20, 21, 14, 13, 12, 11, 10, 9, 8, 7, 6, 5, 4], [19, 20, 21, 15, 16, 17, 18, 10, 9, 8, 7, 6, 5, 4]]
  face := ![0, 1, 2, 5]
  names := ![[0, 2, 3], [], [], [], [4, 5], [], [], [], [], [], [], [1], [], [], [], [], [], [], [], [], [], []]
  parent := ![0, 0, 1, 2, 3, 4, 5, 0, 0, 8, 9, 10, 11, 12, 13, 14, 15, 16, 10, 3, 19, 14]
  rank := Fin.val
  root := 0
  pole := 0

theorem valid : data.Valid := by decide +kernel
theorem cubic : ∀ v, (data.star v).card ≤ 3 := by decide +kernel
abbrev M := data.graph valid
def book := data.catalogue valid

theorem search : ∀ e, book.verify 14 e = true := by decide +kernel
theorem girth : ∀ i, 8 ≤ (book.circuitSet i).card := by decide +kernel
theorem pairs : ∀ i j, book.pairSafe 16 i j := by decide +kernel
theorem sparse : M.Sparse 16 :=
  book.sparse (k := 16) (g := 8) (by decide) search girth pairs

def small : Fin 4 → Fin 6 := ![0,0,1,1]
def large : Fin 4 → Fin 6 := ![2,3,2,4]
def shared (i : Fin 4) : List (Fin 22) := if i.val < 2 then [0,1,2,3] else [11,12,13,14]
def left (i : Fin 4) := data.ring (small i)
def right (i : Fin 4) := data.ring (large i)
def carrier (i : Fin 4) := left i ∪ right i

theorem shape : ∀ i : Fin 4,
    (left i).card = 8 ∧ (right i).card = 14 ∧
    left i ∩ right i = (shared i).toFinset ∧
    (shared i).toFinset.card = 4 ∧
    M.supp (left i) ∩ M.supp (right i) = M.supp (left i ∩ right i) ∧
    (shared i).toFinset.Nonempty ∧
    (shared i).IsChain (fun e d => (M.ends e ∩ M.ends d).Nonempty) ∧
    (∀ v ∈ M.supp (shared i).toFinset, M.deg (shared i).toFinset v ≤ 2) ∧
    (M.supp (shared i).toFinset).card = (shared i).toFinset.card + 1 := by
  decide +kernel

theorem theta (i : Fin 4) : M.HasTheta 4 4 10 (carrier i) := by
  obtain ⟨l,r,eq,n,touch,nz,c,low,size⟩ := shape i
  have p : M.Path (shared i).toFinset := ⟨nz,Graph.joined_chain c,low,size⟩
  exact ⟨left i,right i,data.circuit valid _,data.circuit valid _,l,r,rfl,
    by rw [eq]; exact p,by rw [eq]; exact n,touch⟩

theorem separate : ∀ i j, carrier i = carrier j → i = j := by decide +kernel

theorem lower : 4 ≤ M.copies 4 4 10 := by
  let φ : Fin 4 → {s : Finset (Fin 22) // M.HasTheta 4 4 10 s} := fun i => ⟨carrier i,theta i⟩
  have inj : Function.Injective φ := fun i j eq => separate i j (congrArg Subtype.val eq)
  have h := Nat.card_le_card_of_injective φ inj
  rw [Nat.card_fin] at h
  unfold Graph.copies
  omega

theorem values :
    M.copies 2 8 8 = 0 ∧ M.copies 2 6 10 = 0 ∧ M.copies 4 6 8 = 0 ∧ M.copies 4 4 10 = 4 := by
  have s := book.under (a:=2) (b:=8) (c:=8) search (by decide) (by decide)
  have t := book.under (a:=2) (b:=6) (c:=10) search (by decide) (by decide)
  have r := book.under (a:=4) (b:=6) (c:=8) search (by decide) (by decide)
  have q := book.under (a:=4) (b:=4) (c:=10) search (by decide) (by decide)
  rw [show (book.carriers 2 8 8).card = 0 by decide +kernel] at s
  rw [show (book.carriers 2 6 10).card = 0 by decide +kernel] at t
  rw [show (book.carriers 4 6 8).card = 0 by decide +kernel] at r
  rw [show (book.carriers 4 4 10).card = 4 by decide +kernel] at q
  have h := lower
  simp only [M,Graph.copies] at s t r q h ⊢
  omega




end Surface.Examples.Octagons
end

-- SurfaceFourth.lean
section



namespace Surface.Examples.Octagons
open Graph.Polygonal Region

def point : Stats := ⟨20,22,2,0,0,0,4⟩

theorem attained : point ∈ Examples.spherical 16 := by
  have p := (data.map valid).regular_realizes sparse (data.occupied valid)
    (data.regularMap valid cubic)
  obtain ⟨s,t,r,q⟩ := values
  have eq : (data.map valid).statistics = point := by
    unfold statistics
    unfold M at s t r q
    rw [s,t,r,q]
    simp [point]
  exact ⟨eq ▸ p,rfl⟩

theorem tight : 30*point.m+40*point.χ = 37*point.n ∧ point.q = 4 := by decide +kernel

/-- Even this one finite example forces the sign of the fourth weight
at α=4, regardless of all three other weights. -/
theorem zero_optimal (A B C J : ℝ)
    (hu : ∀ d ∈ Examples.spherical 16, Bound 4 A B C J d) : 0 ≤ J := by
  have h := hu point attained
  norm_num [Bound,point] at h
  linarith only [h]




end Surface.Examples.Octagons



end

-- SurfaceFlagSpectrum.lean
section




namespace Surface.Graph.Flags
open Finset Region Polygonal

/-- The class given by genuine flag presentations, allowing repeated
edges on a face and arbitrary twists. The cut definition of connected
also allows the empty system. The positive_region theorem explicitly
imposes a positive vertex count. -/
def counts (k : ℕ) : Set Stats := {d |
  ∃ (X Y Z U : Type) (_ : DecidableEq X) (_ : DecidableEq Y) (_ : DecidableEq Z)
    (_ : DecidableEq U) (_ : Fintype X) (_ : Fintype Y) (_ : Fintype Z) (_ : Fintype U)
    (D : Graph X Y) (M : D.Flags Z U), D.OneCycle k ∧ M.map.statistics = d}

theorem regular_to_flags {k : ℕ} : regularStats k ⊆ counts k := by
  rintro d ⟨X,Y,Z,dx,dy,dz,fx,fy,fz,G,P,H,used,reg,rfl⟩
  exact ⟨X,Y,Z,P.Flag,dx,dy,dz,inferInstance,fx,fy,fz,inferInstance,
    G,P.flags reg used,H.oneCycle,rfl⟩

theorem flags_to_general {k : ℕ} : counts k ⊆ realized k := by
  rintro d ⟨X,Y,Z,U,dx,dy,dz,du,fx,fy,fz,fu,D,M,H,rfl⟩
  exact M.map.realizes H.sparse M.occupied_vertices

theorem euler_sharp :
    (∀ d ∈ counts 17, 30*d.m+40*d.χ ≤ 37*d.n) ∧
    ∀ c : ℝ, (∀ d ∈ counts 17, 30*(d.m:ℝ)+c*d.χ ≤ 37*d.n) → c ≤ 40 := by
  refine ⟨fun d m => Examples.sharp_euler.1 d (flags_to_general m),?_⟩
  exact fun c h => Examples.sphere_euler.2 c (fun d m => h d (regular_to_flags m.1))

theorem nonnegative {α A B C J : ℝ} (b : 0 ≤ B) (c : 0 ≤ C) (j : 0 ≤ J) :
    (∀ d ∈ counts 16, Bound α A B C J d) ↔ Surface.Region.Admissible α A B C J := by
  constructor
  · exact fun h => (Examples.sphere_nonnegative b c j).mp
      (fun d m => h d (regular_to_flags m.1))
  exact fun r d m => sufficient (realized_envelope d (flags_to_general m)) r





end Surface.Graph.Flags
end

-- SurfaceSlice.lean
section


namespace Surface.Graph
open Finset
set_option maxHeartbeats 750000
variable {V E : Type} [DecidableEq V] [DecidableEq E] (G : Graph V E) (s : Finset E)

theorem back {X : Type} [DecidableEq X] {a b : Finset X} (ab : a ⊆ b) :
    (a.subtype (· ∈ b)).image Subtype.val = a := by
  ext v
  constructor
  · intro m
    obtain ⟨x,hx,rfl⟩ := mem_image.mp m
    exact mem_subtype.mp hx
  exact fun m => mem_image.mpr ⟨⟨v,ab m⟩,mem_subtype.mpr m,rfl⟩

theorem back_all {X : Type} [DecidableEq X] (a : Finset X) :
    (univ : Finset ↥a).image Subtype.val = a := by
  ext v
  exact ⟨fun m => by obtain ⟨x,_,rfl⟩ := mem_image.mp m; exact x.property,
    fun m => mem_image.mpr ⟨⟨v,m⟩,mem_univ _,rfl⟩⟩

omit [DecidableEq E] in
theorem edge_in (e : ↥s) : G.ends e.val ⊆ G.supp s :=
  fun _ hv => (G.mem_supp _ _).mpr ⟨e.val,e.property,hv⟩

def slice : Graph ↥(G.supp s) ↥s where
  ends e := (G.ends e.val).subtype (· ∈ G.supp s)
  two e := by
    rw [← card_image_of_injective _ Subtype.val_injective,back (G.edge_in s e),G.two]
  simple := by
    intro e t eq
    change (G.ends e.val).subtype (· ∈ G.supp s) = (G.ends t.val).subtype (· ∈ G.supp s) at eq
    apply Subtype.ext
    apply G.simple
    rw [← back (G.edge_in s e),← back (G.edge_in s t),eq]

theorem slice_support (a : Finset ↥s) :
    ((G.slice s).supp a).image Subtype.val = G.supp (a.image Subtype.val) := by
  ext v
  constructor
  · intro hv
    obtain ⟨w,hw,rfl⟩ := mem_image.mp hv
    obtain ⟨e,he,m⟩ := ((G.slice s).mem_supp _ _).mp hw
    exact (G.mem_supp _ _).mpr ⟨e.val,mem_image_of_mem _ he,mem_subtype.mp m⟩
  intro hv
  obtain ⟨i,hi,m⟩ := (G.mem_supp _ _).mp hv
  obtain ⟨e,he,rfl⟩ := mem_image.mp hi
  refine mem_image.mpr ⟨⟨v,G.edge_in s e m⟩,?_,rfl⟩
  exact ((G.slice s).mem_supp _ _).mpr ⟨e,he,mem_subtype.mpr m⟩

theorem slice_occupied : (G.slice s).supp univ = univ := by
  have eq := G.slice_support s univ
  rw [back_all] at eq
  apply eq_univ_of_forall
  intro v
  obtain ⟨x,hx,ex⟩ := mem_image.mp (eq.symm ▸ v.property :
    v.val ∈ ((G.slice s).supp univ).image Subtype.val)
  exact (show x = v from Subtype.ext ex) ▸ hx

theorem slice_degree (a : Finset ↥s) (v : ↥(G.supp s)) :
    (G.slice s).deg a v = G.deg (a.image Subtype.val) v.val := by
  have eq : ((G.slice s).edgeStar a v).image Subtype.val =
      G.edgeStar (a.image Subtype.val) v.val := by
    ext e
    constructor
    · intro m
      obtain ⟨i,mi,rfl⟩ := mem_image.mp m
      obtain ⟨ma,vm⟩ := mem_filter.mp mi
      exact mem_filter.mpr ⟨mem_image_of_mem _ ma,mem_subtype.mp vm⟩
    intro m
    obtain ⟨ma,vm⟩ := mem_filter.mp m
    obtain ⟨i,mi,rfl⟩ := mem_image.mp ma
    exact mem_image.mpr ⟨i,mem_filter.mpr ⟨mi,mem_subtype.mpr vm⟩,rfl⟩
  unfold deg
  rw [← eq,card_image_of_injective _ Subtype.val_injective]

theorem slice_joined {a : Finset ↥s}
    (j : G.Joined (a.image Subtype.val)) : (G.slice s).Joined a := by
  intro b hb nz
  have sub : b.image Subtype.val ⊂ a.image Subtype.val := by
    refine ⟨image_mono _ hb.1,?_⟩
    intro le
    have n := card_le_card le
    rw [card_image_of_injective _ Subtype.val_injective,
      card_image_of_injective _ Subtype.val_injective] at n
    exact (Nat.not_le.mpr (card_lt_card hb)) n
  obtain ⟨v,hv,w⟩ := j _ sub (nz.image _)
  rw [← image_sdiff _ _ Subtype.val_injective,← G.slice_support] at w
  rw [← G.slice_support] at hv
  obtain ⟨x,hx,eq⟩ := mem_image.mp hv
  obtain ⟨y,hy,ey⟩ := mem_image.mp w
  exact ⟨x,hx,(show y = x from Subtype.ext (ey.trans eq.symm)) ▸ hy⟩

theorem slice_circuit {a : Finset ↥s}
    (c : G.Circuit (a.image Subtype.val)) : (G.slice s).Circuit a := by
  refine ⟨?_,G.slice_joined s c.connected,?_⟩
  · obtain ⟨e,he⟩ := c.nonempty
    obtain ⟨i,mi,_⟩ := mem_image.mp he
    exact ⟨i,mi⟩
  intro v hv
  rw [G.slice_degree]
  apply c.regular
  rw [← G.slice_support]
  exact mem_image_of_mem _ hv

theorem slice_sparse {k : ℕ} (H : G.Sparse k) : (G.slice s).Sparse k := by
  intro a small
  have eq := congrArg Finset.card (G.slice_support s a)
  rw [card_image_of_injective _ Subtype.val_injective] at eq
  have h := H (a.image Subtype.val) (by omega)
  rw [card_image_of_injective _ Subtype.val_injective] at h
  omega

variable {F : Type} [DecidableEq F] [Fintype F]

def slice_cells (rim : F → Finset E)
    (sub : ∀ f, rim f ⊆ s)
    (joined : G.Joined s) (notTwo : ∃ v ∈ G.supp s, G.deg s v = 3)
    (circuits : ∀ f, G.Circuit (rim f))
    (counts : ∀ e ∈ s, (univ.filter fun f => e ∈ rim f).card = 2)
    (low : ∀ v, G.deg s v ≤ 3)
    (size : ∀ f, 6 ≤ (rim f).card ∧ 2 ∣ (rim f).card) : (G.slice s).Cells F where
  rim f := (rim f).subtype (· ∈ s)
  connected := G.slice_joined s (by rw [back_all]; exact joined)
  proper := by
    intro c
    obtain ⟨v,hv,k⟩ := notTwo
    have f := c.regular ⟨v,hv⟩ (by rw [G.slice_occupied]; exact mem_univ _)
    rw [G.slice_degree,back_all] at f
    change G.deg s v = 2 at f
    omega
  regular f := G.slice_circuit s (by rw [back (sub f)]; exact circuits f)
  occupied e := by simpa only [mem_subtype] using counts e.val e.property
  subcubic v := by rw [G.slice_degree,back_all]; exact low v.val
  size f := by
    have eq := congrArg Finset.card (back (sub f))
    rw [card_image_of_injective _ Subtype.val_injective] at eq
    rw [eq]
    exact size f



end Surface.Graph
end

-- SurfaceVoltage.lean
section

namespace Surface.Graph
open Finset
set_option maxHeartbeats 650000

variable {V E A B : Type} [DecidableEq V] [DecidableEq E] [DecidableEq A]
  [DecidableEq B] [AddGroup A] [AddGroup B] (G : Graph V E)

def translated (d : E → V → A) (e : A × E) (v : V) : A × V :=
  (e.1+d e.2 v,v)

def potential (d : E → V → A) : Graph (A × V) (A × E) where
  ends e := (G.ends e.2).image (translated d e)
  two e := by
    have inj : Function.Injective (translated d e) := fun _ _ eq => congrArg Prod.snd eq
    rw [card_image_of_injective _ inj,G.two]
  simple := by
    rintro ⟨i,e⟩ ⟨j,t⟩ h
    change (G.ends e).image (translated d (i,e)) = (G.ends t).image (translated d (j,t)) at h
    have eq : e = t := by
      apply G.simple
      have on := congrArg (Finset.image Prod.snd) h
      simpa [image_image,Function.comp_def,translated] using on
    subst t
    obtain ⟨v,hv⟩ := card_pos.mp (show 0 < (G.ends e).card by rw [G.two]; decide)
    have m : translated d (i,e) v ∈ (G.ends e).image (translated d (j,e)) := by
      rw [← h]
      exact mem_image_of_mem _ hv
    obtain ⟨w,_,k⟩ := mem_image.mp m
    have same : w = v := congrArg Prod.snd k
    subst w
    have ij : j+d e v = i+d e v := congrArg Prod.fst k
    rw [add_right_cancel ij]

omit [DecidableEq E] in
@[simp] theorem potential_mem (d : E → V → A) {v : A × V} {e : A × E} :
    v ∈ (G.potential d).ends e ↔ v.2 ∈ G.ends e.2 ∧ v.1 = e.1+d e.2 v.2 := by
  constructor
  · intro m
    obtain ⟨x,hx,rfl⟩ := mem_image.mp m
    exact ⟨hx,rfl⟩
  intro m
  exact mem_image.mpr ⟨v.2,m.1,Prod.ext m.2.symm rfl⟩

omit [DecidableEq E] in
theorem potential_unique (d : E → V → A) (v : A × V) (e t : A × E)
    (ve : v ∈ (G.potential d).ends e) (vt : v ∈ (G.potential d).ends t) (same : e.2 = t.2) :
    e = t := by
  apply Prod.ext _ same
  have z := ((G.potential_mem d).mp ve).2.symm.trans ((G.potential_mem d).mp vt).2
  rw [same] at z
  exact add_right_cancel z

/-- Projecting a voltage cover onto its base graph is locally injective. -/
def project (d : E → V → A) : Immersion (G.potential d) G where
  vertex := Prod.snd
  edge := Prod.snd
  incidence e := by simp [potential,image_image,Function.comp_def,translated]
  locally := G.potential_unique d

def changeGroup (d : E → V → A) (q : A →+ B) :
    Immersion (G.potential d) (G.potential (fun e v => q (d e v))) where
  vertex v := (q v.1,v.2)
  edge e := (q e.1,e.2)
  incidence e := by simp [potential,image_image,Function.comp_def,translated]; rfl
  locally v e t ve vt same := G.potential_unique d v e t ve vt
    (congrArg (fun u : B × E => u.2) same)

/-- The degree at any level is bounded by the degree in the base. -/
theorem Immersion.cap [Fintype E] {X Y : Type} [DecidableEq X] [DecidableEq Y]
    {J : Graph X Y} {G : Graph V E} (p : Immersion J G)
    (s : Finset Y) (v : X) : J.deg s v ≤ G.deg univ (p.vertex v) := by
  have inj : Set.InjOn p.edge ↑(J.edgeStar s v) := by
    intro e he d hd eq
    exact p.locally v e d (mem_filter.mp he).2 (mem_filter.mp hd).2 eq
  have sub : (J.edgeStar s v).image p.edge ⊆ G.edgeStar univ (p.vertex v) := by
    intro t m
    obtain ⟨e,he,rfl⟩ := mem_image.mp m
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    rw [← p.incidence]
    exact mem_image_of_mem _ (mem_filter.mp he).2
  have := card_le_card sub
  rw [card_image_iff.mpr inj] at this
  exact this



end Surface.Graph
end

-- SurfaceColors.lean
section



namespace Surface.Graph
open Finset
set_option maxHeartbeats 650000
variable {V E W D : Type} [DecidableEq V] [DecidableEq E] [DecidableEq W] [DecidableEq D]
  {G : Graph V E} {K : Graph W D}

/-- The two ends of every edge have the two different colors. -/
def Bipartite (G : Graph V E) : Prop :=
  ∃ c : V → Bool, ∀ e : E, (G.ends e).image c = univ

omit [DecidableEq E] [DecidableEq D] in
theorem Immersion.bipartite (f : G.Immersion K) (h : K.Bipartite) : G.Bipartite := by
  obtain ⟨c,col⟩ := h
  refine ⟨c ∘ f.vertex,fun e => ?_⟩
  rw [← image_image,f.incidence,col]

omit [DecidableEq E] in
theorem Bipartite.slice (h : G.Bipartite) (s : Finset E) : (G.slice s).Bipartite := by
  obtain ⟨c,col⟩ := h
  refine ⟨c ∘ Subtype.val,fun e => ?_⟩
  change ((G.ends e.val).subtype (· ∈ G.supp s)).image (c ∘ Subtype.val) = univ
  rw [← image_image,back (G.edge_in s e),col]



end Surface.Graph
end

-- SurfaceWindow.lean
section

namespace Surface.Band
open Finset
set_option maxHeartbeats 700000
variable {A E F : Type} [DecidableEq A] [DecidableEq E] [DecidableEq F]

def move (n : ℤ) (u : ℤ × A) := (n+u.1,u.2)

omit [DecidableEq A] in
theorem move_inj (n : ℤ) : Function.Injective (@move A n) := by
  intro x y eq
  have first := congrArg Prod.fst eq
  have second := congrArg Prod.snd eq
  exact Prod.ext (add_left_cancel (show n+x.1 = n+y.1 from first)) second

omit [DecidableEq A] in
@[simp] theorem undo (n : ℤ) (u : ℤ × A) : move (-n) (move n u) = u := by
  simp [move]

def translate (n : ℤ) (s : Finset (ℤ × A)) := s.image (move n)
@[simp] theorem mem_translate {n : ℤ} {s : Finset (ℤ × A)} {u : ℤ × A} :
    u ∈ translate n s ↔ move (-n) u ∈ s := by
  constructor
  · intro m
    obtain ⟨x,hx,rfl⟩ := mem_image.mp m
    simpa using hx
  exact fun m => mem_image.mpr ⟨_,m,by simp [move]⟩

@[simp] theorem card_translate (n : ℤ) (s : Finset (ℤ × A)) :
    (translate n s).card = s.card := card_image_of_injective _ (move_inj _)

def flipSigma (p : Σ _ : A, ℤ) : ℤ × A := (p.2,p.1)
omit [DecidableEq A] in
theorem flip_injective : Function.Injective (@flipSigma A) := by
  rintro ⟨a,i⟩ ⟨b,j⟩ eq
  simp [flipSigma] at eq
  rcases eq with ⟨rfl,rfl⟩
  rfl

def window [Fintype A] (width : A → ℕ) (k : ℕ) :=
  (univ.sigma fun a => Ico (-(width a:ℤ)) (k:ℤ)).image flipSigma

@[simp] theorem mem_window [Fintype A] {width : A → ℕ} {k : ℕ} {x : ℤ × A} :
    x ∈ window width k ↔ -(width x.2:ℤ) ≤ x.1 ∧ x.1 < k := by
  constructor
  · intro m
    obtain ⟨⟨i,a⟩,h,rfl⟩ := mem_image.mp m
    exact mem_Ico.mp (mem_sigma.mp h).2
  intro h
  exact mem_image.mpr ⟨⟨x.2,x.1⟩,mem_sigma.mpr ⟨mem_univ _,mem_Ico.mpr h⟩,rfl⟩

theorem card_window [Fintype A] (width : A → ℕ) (k : ℕ) :
    (window width k).card = Fintype.card A*k + ∑ a, width a := by
  rw [window,card_image_of_injective _ flip_injective,card_sigma]
  have eq (a : A) : (Ico (-(width a:ℤ)) (k:ℤ)).card = k + width a := by
    rw [Int.card_Ico]
    omega
  simp only [eq,sum_add_distrib,sum_const,card_univ,smul_eq_mul]

structure Table (E F : Type) [DecidableEq E] where
  rise : E → ℕ
  near : E → F
  far : E → F
  diff : ∀ e, rise e = 0 → near e ≠ far e
  row : F → Finset (ℤ × E)
  lookup : ∀ f x, x ∈ row f ↔ (x.1 = 0 ∧ near x.2 = f) ∨
    (x.1 = -(rise x.2:ℤ) ∧ far x.2 = f)

namespace Table
variable [Fintype E] (T : Table E F)
abbrev Face (F : Type) (k : ℕ) := Bool ⊕ (Fin k × F)

def rim {k : ℕ} : Face F k → Finset (ℤ × E)
  | .inl false => window T.rise 0
  | .inl true => translate k (window T.rise 0)
  | .inr (i,f) => translate i.val (T.row f)

omit [DecidableEq F] in
theorem inner {k : ℕ} (i : Fin k) (f : F) (e : ℤ × E) :
    e ∈ T.rim (k:=k) (.inr (i,f)) ↔
      (e.1 = i.val ∧ T.near e.2 = f) ∨
      (e.1+T.rise e.2 = i.val ∧ T.far e.2 = f) := by
  simp only [rim,mem_translate,T.lookup,move]
  have a : -(i.val:ℤ)+e.1 = 0 ↔ e.1 = i.val := by omega
  have b : -(i.val:ℤ)+e.1 = -(T.rise e.2:ℤ) ↔ e.1+T.rise e.2 = i.val := by omega
  rw [a,b]

omit [DecidableEq F] in
theorem inside {k : ℕ} (f : Face F k) : T.rim f ⊆ window T.rise k := by
  intro e he
  rw [mem_window]
  rcases f with (b|⟨i,t⟩)
  · cases b <;> simp only [rim,mem_translate,mem_window,move] at he <;> omega
  rw [T.inner] at he
  omega

variable {k : ℕ} {e : ℤ × E}

def lower (m : e ∈ window T.rise k) : Face F k :=
  if h : e.1 < 0 then .inl false
  else .inr (⟨e.1.toNat,by have := mem_window.mp m; omega⟩,T.near e.2)

def upper (m : e ∈ window T.rise k) : Face F k :=
  if h : (k:ℤ) ≤ e.1+T.rise e.2 then .inl true
  else .inr (⟨(e.1+T.rise e.2).toNat,by have := mem_window.mp m; omega⟩,T.far e.2)

omit [DecidableEq F] in
theorem distinct_tags (m : e ∈ window T.rise k) : T.lower m ≠ T.upper m := by
  unfold lower upper
  split_ifs with a b
  · simp
  · simp
  · simp
  intro eq
  have z := Sum.inr.inj eq
  have dist := congrArg (fun u : Fin k × F => u.1.val) z
  have same := congrArg (fun u : Fin k × F => u.2) z
  dsimp only at dist same
  exact T.diff e.2 (by omega) same

omit [DecidableEq F] in
theorem sides (m : e ∈ window T.rise k) (f : Face F k) :
    e ∈ T.rim f ↔ T.lower m = f ∨ T.upper m = f := by
  have inside := mem_window.mp m
  rcases f with (b|⟨i,t⟩)
  · cases b <;> unfold lower upper <;> split_ifs <;>
      simp [rim,move] <;> omega
  have a : T.lower m = .inr (i,t) ↔ (e.1 = i.val ∧ T.near e.2 = t) := by
    unfold lower
    split
    · simp only [reduceCtorEq,false_iff,not_and]
      intro eq
      omega
    simp only [Sum.inr.injEq,Prod.mk.injEq,Fin.ext_iff]
    exact and_congr (by omega) Iff.rfl
  have b : T.upper m = .inr (i,t) ↔
      (e.1 + T.rise e.2 = i.val ∧ T.far e.2 = t) := by
    unfold upper
    split
    · simp only [reduceCtorEq,false_iff,not_and]
      intro eq
      omega
    simp only [Sum.inr.injEq,Prod.mk.injEq,Fin.ext_iff]
    exact and_congr (by omega) Iff.rfl
  rw [T.inner,a,b]

theorem twice [Fintype F] (k : ℕ) (e : ℤ × E) (m : e ∈ window T.rise k) :
    (univ.filter fun f : Face F k => e ∈ T.rim f).card = 2 := by
  have eq : (univ.filter fun f : Face F k => e ∈ T.rim f) = {T.lower m,T.upper m} := by
    ext f
    simp only [mem_filter,mem_univ,true_and,T.sides m,mem_insert,mem_singleton]
    exact or_congr eq_comm eq_comm
  rw [eq,card_insert_of_notMem (by simpa using T.distinct_tags m),card_singleton]

end Table


end Surface.Band
end

-- SurfaceRelabel.lean
section




namespace Surface.Graph
open Finset
set_option maxHeartbeats 600000

variable {V E W D : Type} [DecidableEq V] [DecidableEq E] [DecidableEq W] [DecidableEq D]
  {G : Graph V E} {K : Graph W D} (p : G.Immersion K)
namespace Immersion

omit [DecidableEq E] [DecidableEq D] in
theorem meet (e d : E) (m : (G.ends e ∩ G.ends d).Nonempty) :
    (K.ends (p.edge e) ∩ K.ends (p.edge d)).Nonempty := by
  obtain ⟨v,hv⟩ := m
  obtain ⟨ve,vd⟩ := mem_inter.mp hv
  rw [← p.incidence,← p.incidence]
  exact ⟨p.vertex v,mem_inter.mpr ⟨mem_image_of_mem _ ve,mem_image_of_mem _ vd⟩⟩

theorem joined {s : Finset E} (j : G.Joined s) : K.Joined (s.image p.edge) :=
  j.image p.meet

omit [DecidableEq E] in
theorem support (s : Finset E) : K.supp (s.image p.edge) = (G.supp s).image p.vertex := by
  ext v
  constructor
  · intro h
    obtain ⟨d,md,vd⟩ := (K.mem_supp _ _).mp h
    obtain ⟨e,me,rfl⟩ := mem_image.mp md
    rw [← p.incidence] at vd
    obtain ⟨u,mu,rfl⟩ := mem_image.mp vd
    exact mem_image.mpr ⟨u,(G.mem_supp _ _).mpr ⟨e,me,mu⟩,rfl⟩
  intro h
  obtain ⟨x,m,rfl⟩ := mem_image.mp h
  obtain ⟨e,me,ve⟩ := (G.mem_supp _ _).mp m
  exact (K.mem_supp _ _).mpr ⟨_,mem_image_of_mem p.edge me,
    by rw [← p.incidence]; exact mem_image_of_mem _ ve⟩

theorem circuit {s : Finset E} (c : G.Circuit s) (inj : Set.InjOn p.vertex ↑(G.supp s)) :
    K.Circuit (s.image p.edge) := by
  refine ⟨c.nonempty.image _,p.joined c.connected,?_⟩
  intro w hw
  rw [p.support] at hw
  obtain ⟨v,m,rfl⟩ := mem_image.mp hw
  have local_inj : Set.InjOn p.edge ↑(G.edgeStar s v) :=
    fun e me t mt h => p.locally v e t (mem_filter.mp me).2 (mem_filter.mp mt).2 h
  have eq : K.edgeStar (s.image p.edge) (p.vertex v) = (G.edgeStar s v).image p.edge := by
    ext d
    constructor
    · intro h
      obtain ⟨md,vd⟩ := mem_filter.mp h
      obtain ⟨e,me,rfl⟩ := mem_image.mp md
      rw [← p.incidence] at vd
      obtain ⟨z,mz,same⟩ := mem_image.mp vd
      have eq : z = v := inj ((G.mem_supp _ _).mpr ⟨e,me,mz⟩) m same
      subst z
      exact mem_image.mpr ⟨e,mem_filter.mpr ⟨me,mz⟩,rfl⟩
    intro h
    obtain ⟨e,m,rfl⟩ := mem_image.mp h
    obtain ⟨me,ve⟩ := mem_filter.mp m
    exact mem_filter.mpr ⟨mem_image_of_mem _ me,
      by rw [← p.incidence]; exact mem_image_of_mem _ ve⟩
  rw [deg,eq,card_image_iff.mpr local_inj]
  exact c.regular v m

end Immersion

open Band
variable (G) (d : E → V → ℤ)

def shifted (n : ℤ) : Immersion (G.potential d) (G.potential d) where
  vertex := move n
  edge := move n
  incidence e := by simp [move,potential,image_image,Function.comp_def,translated,← add_assoc]; rfl
  locally _ _ _ _ _ eq := move_inj n eq

theorem moved_circuit (n : ℤ) {s : Finset (ℤ × E)} (c : (G.potential d).Circuit s) :
    (G.potential d).Circuit (translate n s) :=
  (G.shifted d n).circuit c (move_inj n).injOn

theorem moved_joined (n : ℤ) {s : Finset (ℤ × E)} (c : (G.potential d).Joined s) :
    (G.potential d).Joined (translate n s) :=
  (G.shifted d n).joined c


end Surface.Graph
end

-- SurfaceConnection.lean
section

namespace Surface.Graph
open Finset
set_option maxHeartbeats 750000

variable {V E I : Type} [DecidableEq V] [DecidableEq E]
  [Fintype I] {G : Graph V E}

theorem joined_cover (r : I → Finset E) (rank : I → ℕ) (root : I)
    (each : ∀ i, G.Joined (r i))
    (step : ∀ i, i ≠ root → ∃ j, rank j < rank i ∧ (r i ∩ r j).Nonempty) :
    G.Joined (univ.biUnion r) := by
  apply joined_of_uniform
  intro p u e he d hd pe
  let marked := fun i => ∃ x ∈ r i, p x
  have same (i j : I) (m : (r i ∩ r j).Nonempty) (mi : marked i) : marked j := by
    obtain ⟨x,hx⟩ := m
    obtain ⟨a,b⟩ := mem_inter.mp hx
    obtain ⟨w,mw,k⟩ := mi
    have sub : r i ⊆ univ.biUnion r := fun _ h => mem_biUnion.mpr ⟨i,mem_univ _,h⟩
    exact ⟨x,b,(each i).constant (u.sub sub) mw a k⟩
  have all (n : ℕ) (i : I) (le : rank i ≤ n) : marked i ↔ marked root := by
    induction n generalizing i with
    | zero =>
      by_cases eq : i = root
      · rw [eq]
      obtain ⟨j,h,_⟩ := step i eq
      omega
    | succ n ih =>
      by_cases eq : i = root
      · rw [eq]
      obtain ⟨j,h,m⟩ := step i eq
      exact Iff.trans ⟨same i j m,same j i (by rwa [inter_comm])⟩ (ih j (by omega))
  obtain ⟨i,_,mi⟩ := mem_biUnion.mp he
  obtain ⟨j,_,mj⟩ := mem_biUnion.mp hd
  have hit := (all _ i le_rfl).mp ⟨e,mi,pe⟩
  obtain ⟨x,mx,k⟩ := (all _ j le_rfl).mpr hit
  have sub : r j ⊆ univ.biUnion r := fun _ h => mem_biUnion.mpr ⟨j,mem_univ _,h⟩
  exact (each j).constant (u.sub sub) mx mj k

end Surface.Graph
namespace Surface.Band.Table
open Finset
set_option maxHeartbeats 750000
variable {V E F : Type} [DecidableEq V] [DecidableEq E] [DecidableEq F]
  [Fintype E] [Fintype F] (T : Table E F)

def tile := univ.biUnion T.row

omit [DecidableEq F] in
theorem cover {k : ℕ} (hk : 2 ≤ k) (short : ∀ e, T.rise e ≤ 2) :
    window T.rise k = univ.biUnion (fun i : Fin k => translate i.val T.tile) := by
  ext e
  constructor
  · intro m
    obtain ⟨l,h⟩ := mem_window.mp m
    by_cases z : e.1 < 0
    · have b := short e.2
      let j : Fin k := ⟨(e.1+T.rise e.2).toNat,by omega⟩
      refine mem_biUnion.mpr ⟨j,mem_univ _,mem_translate.mpr
        (mem_biUnion.mpr ⟨T.far e.2,mem_univ _,?_⟩)⟩
      rw [T.lookup]
      right
      exact ⟨by simp only [j,move]; omega,rfl⟩
    let i : Fin k := ⟨e.1.toNat,by omega⟩
    refine mem_biUnion.mpr ⟨i,mem_univ _,mem_translate.mpr
      (mem_biUnion.mpr ⟨T.near e.2,mem_univ _,?_⟩)⟩
    rw [T.lookup]
    left
    exact ⟨by simp only [i,move]; omega,rfl⟩
  intro m
  obtain ⟨i,_,mi⟩ := mem_biUnion.mp m
  obtain ⟨f,_,mf⟩ := mem_biUnion.mp (mem_translate.mp mi)
  exact T.inside (.inr (i,f)) (mem_translate.mpr mf)

omit [DecidableEq F] in
theorem assembled {G : Graph V E} {d : E → V → ℤ}
    {k : ℕ} (hk : 2 ≤ k) (short : ∀ e, T.rise e ≤ 2)
    (join : (G.potential d).Joined T.tile)
    (meet : (T.tile ∩ translate 1 T.tile).Nonempty) :
    (G.potential d).Joined (window T.rise k) := by
  rw [T.cover hk short]
  apply Graph.joined_cover _ Fin.val ⟨0,by omega⟩
  · intro i
    exact G.moved_joined d _ join
  intro i ne
  have pos : 0 < i.val := by
    by_contra h
    exact ne (Fin.ext (by simp; omega))
  let j : Fin k := ⟨i.val-1,by omega⟩
  obtain ⟨e,he⟩ := meet
  obtain ⟨m,n⟩ := mem_inter.mp he
  refine ⟨j,by simp only [j]; omega,move j.val e,mem_inter.mpr ⟨?_,mem_image_of_mem _ m⟩⟩
  rw [mem_translate] at n ⊢
  have eq : move (-(i.val:ℤ)) (move j.val e) = move (-1) e := by
    refine Prod.ext ?_ rfl
    simp only [j,move]
    omega
  rw [eq]
  exact n


end Surface.Band.Table
end

-- SurfaceBlueprint.lean
section


namespace Surface.Band
open Finset
set_option maxHeartbeats 900000

/-- Finite orbit data for an indexed cylindrical graph. An edge and a
vertex use the least adjacent tile index as their own index. -/
structure Plan (V E F : Type) where
  x : E → V
  y : E → V
  dx : E → ℤ
  dy : E → ℤ
  adj : V → List E
  pole : V
  rise : E → ℕ
  width : V → ℕ
  near : E → F
  far : E → F
  circuit : F → List (ℤ × E)
  seam : List (ℤ × E)
  root : F
  rank : F → ℕ
  parent : F → F

namespace Plan
variable {V E F : Type} [DecidableEq V] [DecidableEq E] [DecidableEq F]
  [Fintype V] [Fintype E] [Fintype F] (L : Plan V E F)

def nodes (e : E) : Finset V := {L.x e,L.y e}
def delta (e : E) (v : V) := if v = L.x e then L.dx e else L.dy e
def ends (e : ℤ × E) := (L.nodes e.2).image (Graph.translated L.delta e)
def row (f : F) := (L.circuit f).toFinset
def star (v : V) := (L.adj v).toFinset

def edgeOK (e : E) : Prop :=
  L.x e ≠ L.y e ∧
  (∀ v ∈ L.nodes e, e ∈ L.star v) ∧
  (∀ a ∈ L.star (L.x e), L.nodes e = L.nodes a → e = a) ∧
  (∀ v ∈ L.nodes e, L.delta e v ≤ 0 ∧ (L.rise e:ℤ) ≤ L.delta e v + L.width v) ∧
  L.rise e ≤ 2 ∧ (L.rise e = 0 → L.near e ≠ L.far e) ∧
  (0,e) ∈ L.row (L.near e) ∧ (-(L.rise e:ℤ),e) ∈ L.row (L.far e)

def vertexOK (v : V) : Prop :=
  (∀ e ∈ L.star v, v ∈ L.nodes e) ∧ (L.star v).card ≤ 3 ∧
  L.width v ≤ 2 ∧ (∃ e ∈ L.star v, L.delta e v = 0) ∧
  ∃ e ∈ L.star v, L.delta e v + L.width v = L.rise e

def circuitOK (l : List (ℤ × E)) : Prop :=
  l.toFinset.Nonempty ∧ l.IsChain (fun e t => (L.ends e ∩ L.ends t).Nonempty) ∧
  ∀ e ∈ l.toFinset, ∀ v ∈ L.ends e, (l.toFinset.filter fun t => v ∈ L.ends t).card = 2

instance (l : List (ℤ × E)) : Decidable (L.circuitOK l) := by unfold circuitOK; infer_instance

def faceOK (f : F) : Prop :=
  L.circuitOK (L.circuit f) ∧ 6 ≤ (L.row f).card ∧ 2 ∣ (L.row f).card ∧
  (∀ e ∈ L.row f, (e.1 = 0 ∧ L.near e.2 = f) ∨
    (e.1 = -(L.rise e.2:ℤ) ∧ L.far e.2 = f)) ∧
  (f = L.root ∨ (L.rank (L.parent f) < L.rank f ∧ (L.row f ∩ L.row (L.parent f)).Nonempty))

def capOK : Prop :=
  L.circuitOK L.seam ∧ L.seam.toFinset = window L.rise 0 ∧ L.seam.toFinset.card = 14 ∧
  (L.star L.pole).card = 3 ∧ (∀ e ∈ L.star L.pole, L.delta e L.pole = 0) ∧
  (∃ f g, (L.row f ∩ translate 1 (L.row g)).Nonempty)

instance (e : E) : Decidable (L.edgeOK e) := by unfold edgeOK; infer_instance
instance (v : V) : Decidable (L.vertexOK v) := by unfold vertexOK; infer_instance
instance (f : F) : Decidable (L.faceOK f) := by unfold faceOK; infer_instance
instance : Decidable L.capOK := by unfold capOK; infer_instance

def Valid : Prop :=
  (∀ e, L.edgeOK e) ∧ (∀ v, L.vertexOK v) ∧ (∀ f, L.faceOK f) ∧ L.capOK

variable (h : L.Valid)

def graph (h : L.Valid) : Graph V E where
  ends := L.nodes
  two e := by simp [nodes,(h.1 e).1,card_insert_of_notMem]
  simple := by
    intro e t same
    apply (h.1 e).2.2.1 t _ same
    apply (h.1 t).2.1
    rw [← same]
    simp [nodes]

def table (h : L.Valid) : Table E F where
  rise := L.rise
  near := L.near
  far := L.far
  diff e := (h.1 e).2.2.2.2.2.1
  row := L.row
  lookup f e := by
    refine ⟨(h.2.2.1 f).2.2.2.1 e,?_⟩
    rcases e with ⟨i,j⟩
    dsimp only
    rintro (⟨rfl,rfl⟩|⟨rfl,rfl⟩)
    · exact (h.1 j).2.2.2.2.2.2.1
    exact (h.1 j).2.2.2.2.2.2.2

abbrev strip (h : L.Valid) := (L.graph h).potential L.delta

omit [DecidableEq F] [Fintype V] [Fintype F] in
theorem edges_at (v : V) : (L.graph h).edgeStar univ v = L.star v := by
  ext e
  simp only [Graph.edgeStar,mem_filter,mem_univ,true_and]
  exact ⟨(h.1 e).2.1 v,(h.2.1 v).1 e⟩

omit [DecidableEq F] [Fintype V] [Fintype F] in
include h in
theorem ring {l : List (ℤ × E)} (c : L.circuitOK l) :
    (L.strip h).Circuit l.toFinset := by
  refine ⟨c.1,Graph.joined_chain (G := L.strip h) c.2.1,?_⟩
  intro v mv
  obtain ⟨e,me,ve⟩ := ((L.strip h).mem_supp _ _).mp mv
  exact c.2.2 e me v ve

omit [DecidableEq F] [Fintype V] [Fintype F] in
theorem rings {k : ℕ} (f : Table.Face F k) :
    (L.strip h).Circuit ((L.table h).rim f) := by
  have cap := L.ring h h.2.2.2.1
  rw [h.2.2.2.2.1] at cap
  rcases f with (b|⟨i,t⟩)
  · cases b
    · exact cap
    exact (L.graph h).moved_circuit L.delta k cap
  exact (L.graph h).moved_circuit L.delta i.val (L.ring h (h.2.2.1 t).1)

omit [DecidableEq F] [Fintype V] [Fintype F] in
theorem sizes {k : ℕ} (f : Table.Face F k) :
    6 ≤ ((L.table h).rim f).card ∧ 2 ∣ ((L.table h).rim f).card := by
  have cap : (window L.rise 0).card = 14 := by rw [← h.2.2.2.2.1,h.2.2.2.2.2.1]
  rcases f with (b|⟨i,t⟩)
  · cases b <;> simp [Table.rim,table,cap]
  rw [Table.rim,card_translate]
  exact ⟨(h.2.2.1 t).2.1,(h.2.2.1 t).2.2.1⟩

omit [DecidableEq F] [Fintype V] in
theorem tile_joined : (L.strip h).Joined (L.table h).tile := by
  apply Graph.joined_cover L.row L.rank L.root
  · exact fun f => (L.ring h (h.2.2.1 f).1).connected
  intro i ne
  exact ⟨L.parent i,((h.2.2.1 i).2.2.2.2).resolve_left ne⟩

omit [Fintype V] [DecidableEq F] in
theorem connected {k : ℕ} (hk : 2 ≤ k) : (L.strip h).Joined (window L.rise k) := by
  apply (L.table h).assembled hk (fun e => (h.1 e).2.2.2.2.1) (L.tile_joined h)
  obtain ⟨f,g,e,m⟩ := h.2.2.2.2.2.2.2.2
  obtain ⟨a,b⟩ := mem_inter.mp m
  exact ⟨e,mem_inter.mpr ⟨mem_biUnion.mpr ⟨f,mem_univ _,a⟩,
    mem_translate.mpr (mem_biUnion.mpr ⟨g,mem_univ _,mem_translate.mp b⟩)⟩⟩


end Plan
end Surface.Band
end

-- SurfaceBand.lean
section


namespace Surface.Band.Plan
open Finset
set_option maxHeartbeats 800000
variable {V E F : Type} [DecidableEq V] [DecidableEq E] [DecidableEq F]
  [Fintype V] [Fintype E] [Fintype F] (L : Plan V E F) (h : L.Valid)

omit [DecidableEq F] [Fintype V] [Fintype F] in
theorem low (k : ℕ) (v : ℤ × V) : (L.strip h).deg (window L.rise k) v ≤ 3 := by
  have le := ((L.graph h).project L.delta).cap (window L.rise k) v
  change (L.strip h).deg (window L.rise k) v ≤
    ((L.graph h).edgeStar univ v.2).card at le
  rw [L.edges_at] at le
  exact le.trans (h.2.1 v.2).2.1

omit [DecidableEq F] [Fintype V] [Fintype F] in
theorem witness {k : ℕ} (hk : 2 ≤ k) :
    ∃ v ∈ (L.strip h).supp (window L.rise k), (L.strip h).deg (window L.rise k) v = 3 := by
  let v : ℤ × V := (0,L.pole)
  let s := (L.strip h).edgeStar (window L.rise k) v
  have sub : L.star L.pole ⊆ s.image Prod.snd := by
    intro e me
    have inbase : L.pole ∈ (L.graph h).ends e := (h.2.1 L.pole).1 e me
    have shift : L.delta e L.pole = 0 := h.2.2.2.2.2.2.2.1 e me
    refine mem_image.mpr ⟨(0,e),mem_filter.mpr ⟨?_,?_⟩,rfl⟩
    · rw [mem_window]
      simp only
      omega
    rw [strip,Graph.potential_mem]
    exact ⟨inbase,by simp [v,shift]⟩
  have ge : 3 ≤ (L.strip h).deg (window L.rise k) v := by
    have n : (L.star L.pole).card = 3 := h.2.2.2.2.2.2.1
    exact n ▸ (card_le_card sub).trans card_image_le
  have nz := card_pos.mp (show 0 < s.card from lt_of_lt_of_le (by decide : 0 < 3) ge)
  obtain ⟨e,me⟩ := nz
  exact ⟨v,((L.strip h).mem_supp _ _).mpr ⟨e,(mem_filter.mp me).1,(mem_filter.mp me).2⟩,
    le_antisymm (L.low h k v) ge⟩

omit [DecidableEq F] [Fintype F] in
theorem support {k : ℕ} (hk : 2 ≤ k) :
    (L.strip h).supp (window L.rise k) = window L.width k := by
  ext x
  rcases x with ⟨i,v⟩
  rw [Graph.mem_supp,mem_window]
  constructor
  · rintro ⟨⟨j,e⟩,m,inc⟩
    rw [mem_window] at m
    rw [strip,Graph.potential_mem] at inc
    have a := (h.1 e).2.2.2.1 v inc.1
    dsimp only at m inc ⊢
    omega
  intro m
  obtain ⟨a,_,n,⟨e,me,z⟩,⟨d,md,r⟩⟩ := h.2.1 v
  dsimp only at m
  by_cases pos : 0 ≤ i
  · refine ⟨(i,e),mem_window.mpr ⟨?_,m.2⟩,?_⟩
    · dsimp only
      omega
    rw [strip,Graph.potential_mem]
    exact ⟨a e me,by simp [z]⟩
  have low := (h.1 d).2.2.2.1 v (a d md)
  refine ⟨(i-L.delta d v,d),mem_window.mpr ?_,?_⟩
  · dsimp only
    omega
  rw [strip,Graph.potential_mem]
  exact ⟨a d md,by simp⟩

def cells {k : ℕ} (hk : 2 ≤ k) :
    ((L.strip h).slice (window L.rise k)).Cells (Table.Face F k) :=
  (L.strip h).slice_cells (window L.rise k) (L.table h).rim
    (L.table h).inside (L.connected h hk) (L.witness h hk) (L.rings h)
    ((L.table h).twice k) (L.low h k) (L.sizes h)

def reduce : ℤ →+ ZMod 5 := (Int.castRingHom (ZMod 5)).toAddMonoidHom

abbrev finiteGraph := (L.graph h).potential fun e v => reduce (L.delta e v)

omit [DecidableEq F] [Fintype V] [Fintype F] in
theorem local_sparse {k : ℕ} (H : (L.finiteGraph h).Sparse 17) :
    ((L.strip h).slice (window L.rise k)).Sparse 17 :=
  (L.strip h).slice_sparse _ (((L.graph h).changeGroup L.delta reduce).sparse H)



end Surface.Band.Plan
end

-- SurfaceTorus.lean
section



namespace Surface.Band.Plan
open Finset
set_option maxHeartbeats 820000

variable {V E F X : Type} [DecidableEq V] [DecidableEq E] [DecidableEq F]
  [Fintype V] [Fintype E] [Fintype F] (L : Plan V E F) (h : L.Valid)

abbrev C := ZMod 5

def deck (z : C) (p : ℤ × X) : C × X := (z+reduce p.1,p.2)

def liftAt (z : C) : Graph.Immersion (L.strip h) (L.finiteGraph h) where
  vertex := deck z
  edge := deck z
  incidence e := by
    simp [strip,finiteGraph,Graph.potential,deck,image_image,Function.comp_def,
      Graph.translated,← add_assoc]
    rfl
  locally v e t ve vt same :=
    (L.graph h).potential_unique L.delta v e t ve vt (congrArg (fun x : C × E => x.2) same)

def orbit (i : C × F) := (L.row i.2).image (deck i.1)

def goodOrbit (f : F) : Prop :=
  10 ≤ (L.row f).card ∧
  ((L.row f).image Prod.snd).card = (L.row f).card ∧
  (((L.row f).biUnion L.ends).image Prod.snd).card = (L.row f).card

instance (f : F) : Decidable (L.goodOrbit f) := by unfold goodOrbit; infer_instance

omit [DecidableEq F] [Fintype V] [Fintype F] in
theorem orbit_valid (ok : ∀ f, L.goodOrbit f) (i : C × F) :
    (L.finiteGraph h).Circuit (L.orbit i) := by
  have c : (L.strip h).Circuit (L.row i.2) := L.ring h (h.2.2.1 i.2).1
  have clean : (((L.strip h).supp (L.row i.2)).image Prod.snd).card =
      ((L.strip h).supp (L.row i.2)).card := by
    rw [c.card]
    exact (ok i.2).2.2
  apply (L.liftAt h i.1).circuit c
  intro u hu v hv eq
  have ep := congrArg Prod.snd eq
  exact (card_image_iff.mp clean) hu hv ep

omit [DecidableEq F] [Fintype V] [Fintype E] [Fintype F] in
theorem orbit_length (ok : ∀ f, L.goodOrbit f) (i : C × F) :
    10 ≤ (L.orbit i).card := by
  obtain ⟨lo,eq,_⟩ := ok i.2
  have inj : Set.InjOn (@deck E i.1) ↑(L.row i.2) := by
    intro u hu v hv same
    have ep := congrArg Prod.snd same
    exact (card_image_iff.mp eq) hu hv ep
  rw [orbit,card_image_iff.mpr inj]
  exact lo

omit [DecidableEq F] [Fintype V] [Fintype F] in
include h in
theorem incident_orbit {i : C × F} {e : C × E} (m : e ∈ L.orbit i) :
    i = (e.1,L.near e.2) ∨ i = (e.1+reduce (L.rise e.2),L.far e.2) := by
  obtain ⟨x,mx,rfl⟩ := mem_image.mp m
  have a : x ∈ (L.table h).row i.2 := mx
  rw [(L.table h).lookup] at a
  change (x.1 = 0 ∧ L.near x.2 = i.2) ∨
    (x.1 = -(L.rise x.2:ℤ) ∧ L.far x.2 = i.2) at a
  rcases a with ⟨eq,m⟩|⟨eq,m⟩
  · left
    apply Prod.ext
    · simp [deck,eq]
    exact m.symm
  right
  apply Prod.ext
  · simp [deck,eq]
  exact m.symm

def twist (z : C) (p : C × X) := (z+p.1,p.2)

omit [DecidableEq V] [DecidableEq F] [Fintype V] [Fintype E] [Fintype F] in
theorem shift_orbit (z k : C) (f : F) :
    (L.orbit (k,f)).image (twist z) = L.orbit (z+k,f) := by
  simp [orbit,twist,image_image,Function.comp_def,deck,← add_assoc]
  rfl

def safeOrbit (e : E) : Prop :=
  19 ≤ (L.orbit (0,L.near e) ∪ L.orbit (reduce (L.rise e),L.far e)).card

instance (e : E) : Decidable (L.safeOrbit e) := by unfold safeOrbit; infer_instance

omit [DecidableEq V] [DecidableEq F] [Fintype V] [Fintype E] [Fintype F] in
theorem translated_pair (check : ∀ e, L.safeOrbit e) (e : C × E) :
    19 ≤ (L.orbit (e.1,L.near e.2) ∪ L.orbit (e.1+reduce (L.rise e.2),L.far e.2)).card := by
  have inj : Function.Injective (@twist E e.1) := by
    intro x y eq
    have first := congrArg Prod.fst eq
    have second := congrArg Prod.snd eq
    exact Prod.ext (add_left_cancel (show e.1+x.1 = e.1+y.1 from first)) second
  have a := check e.2
  unfold safeOrbit at a
  rw [← card_image_of_injective _ inj,image_union,L.shift_orbit,L.shift_orbit,add_zero] at a
  exact a

omit [DecidableEq F] [Fintype V] [Fintype F] in
include h in
theorem orbit_pair (ok : ∀ f, L.goodOrbit f) (check : ∀ e, L.safeOrbit e)
    (i j : C × F) (ne : L.orbit i ≠ L.orbit j) : 19 ≤ (L.orbit i ∪ L.orbit j).card := by
  by_cases meet : (L.orbit i ∩ L.orbit j).Nonempty
  · obtain ⟨e,he⟩ := meet
    obtain ⟨a,b⟩ := mem_inter.mp he
    rcases L.incident_orbit h a with rfl|rfl <;>
      rcases L.incident_orbit h b with rfl|rfl
    · contradiction
    · exact L.translated_pair check e
    · rw [union_comm]
      exact L.translated_pair check e
    contradiction
  have eq := not_nonempty_iff_eq_empty.mp meet
  have n := card_union_add_card_inter (L.orbit i) (L.orbit j)
  rw [eq,card_empty] at n
  have := L.orbit_length ok i
  have := L.orbit_length ok j
  omega


end Surface.Band.Plan
end

-- SurfaceDeck.lean
section


namespace Surface.Band.Plan
open Finset
set_option maxHeartbeats 690000

variable {V E F : Type} [DecidableEq V] [DecidableEq E] [DecidableEq F]
  [Fintype V] [Fintype E] [Fintype F] (L : Plan V E F) (h : L.Valid)
  (ok : ∀ f, L.goodOrbit f) (order : E → ℕ) (names : E → List (ℤ × F))

theorem mapped {X Y : Type} [DecidableEq X] [DecidableEq Y] (l : List X) (f : X → Y) :
    (l.map f).toFinset = l.toFinset.image f := by
  ext i
  simp

def adjacent (v : C × V) : List (C × E) :=
  (L.adj v.2).map fun e => (v.1-reduce (L.delta e v.2),e)

def catalogue (h : L.Valid) (ok : ∀ f, L.goodOrbit f)
    (order : E → ℕ) (names : E → List (ℤ × F)) : (L.finiteGraph h).Catalogue (C × F) where
  left e := (e.1 + reduce (L.dx e.2),L.x e.2)
  right e := (e.1 + reduce (L.dy e.2),L.y e.2)
  ends e := by
    have ne := (h.1 e.2).1
    simp [finiteGraph,Graph.potential,graph,nodes,Graph.translated,delta,Ne.symm ne]
  out := L.adjacent
  complete e v m := by
    rw [finiteGraph,Graph.potential_mem] at m
    have adj : e.2 ∈ L.adj v.2 := List.mem_toFinset.mp ((h.1 e.2).2.1 _ m.1)
    exact List.mem_map.mpr ⟨e.2,adj,Prod.ext (by simp [m.2]) rfl⟩
  rank e := order e.2
  row i := (L.circuit i.2).map (deck i.1)
  starts e := (names e.2).map (deck e.1)
  circuit i := by
    rw [mapped]
    exact L.orbit_valid h ok i

omit [DecidableEq F] [Fintype V] [Fintype F] in
theorem catalogue_row (i : C × F) :
    ((L.catalogue h ok order names).row i).toFinset = L.orbit i := by
  simp [catalogue,mapped,orbit,row]

omit [DecidableEq F] [Fintype V] [Fintype F] in
theorem finite_sparse (check : ∀ e, L.safeOrbit e)
    (walk : ∀ e, (L.catalogue h ok order names).verify 13 e = true) :
    (L.finiteGraph h).Sparse 17 := by
  have listed (s : Finset (C × E)) (cs : (L.finiteGraph h).Circuit s) (small : s.card ≤ 13) :
      ∃ i, L.orbit i = s := by
    obtain ⟨i,hi⟩ := (L.catalogue h ok order names).exhaustive walk cs small
    rw [L.catalogue_row] at hi
    exact ⟨i,hi⟩
  apply Graph.sparse17
  · intro s cs
    by_cases small : s.card ≤ 13
    · obtain ⟨i,rfl⟩ := listed s cs small
      exact L.orbit_length ok i
    omega
  intro a b ca cb ne ha hb
  obtain ⟨i,rfl⟩ := listed a ca ha
  obtain ⟨j,rfl⟩ := listed b cb hb
  have := L.orbit_pair h ok check i j ne
  have := card_union_add_card_inter (L.orbit i) (L.orbit j)
  omega


end Surface.Band.Plan
end

-- SurfaceOrbitSearch.lean
section


namespace Surface.Graph.Catalogue
set_option maxHeartbeats 680000
variable {V E I : Type} [DecidableEq V] [DecidableEq E] {G : Graph V E}
  (A : G.Catalogue I)

/-- A symmetry preserving the finite lists traversed by the certifier. -/
structure Symmetry where
  vertex : V → V
  edge : E → E
  index : I → I
  injV : Function.Injective vertex
  injE : Function.Injective edge
  left (e : E) : A.left (edge e) = vertex (A.left e)
  right (e : E) : A.right (edge e) = vertex (A.right e)
  out (v : V) : A.out (vertex v) = (A.out v).map edge
  rank (e : E) : A.rank (edge e) = A.rank e
  row (i : I) : A.row (index i) = (A.row i).map edge
  starts (e : E) : A.starts (edge e) = (A.starts e).map index

namespace Symmetry
variable {A} (T : A.Symmetry)

theorem next_image (v : V) (e : E) :
    A.next (T.vertex v) (T.edge e) = T.vertex (A.next v e) := by
  simp only [Catalogue.next,T.left,T.right,T.injV.eq_iff]
  split <;> rfl

theorem search_image (r : E) (n : ℕ) (p : E) (v : V) (x : List E) (y : List V)
    (ok : A.search r n p v x y = true) :
    A.search (T.edge r) n (T.edge p) (T.vertex v) (x.map T.edge) (y.map T.vertex) = true := by
  induction n generalizing p v x y with
  | zero => rfl
  | succ n ih =>
    rw [Catalogue.search,List.all_eq_true] at ok
    rw [Catalogue.search,List.all_eq_true,T.out]
    intro e me
    obtain ⟨a,ma,rfl⟩ := List.mem_map.mp me
    have step := ok a ma
    have blocked : T.vertex (A.next v a) ∈ y.map T.vertex ↔ A.next v a ∈ y := by
      simp only [List.mem_map,T.injV.eq_iff,exists_eq_right]
    simp only [T.injE.eq_iff,T.rank,T.next_image,T.left,T.injV.eq_iff,blocked]
    by_cases skip : a = p ∨ A.rank a < A.rank r
    · rw [ite_eq_left skip]
    rw [ite_eq_right skip] at step ⊢
    by_cases base : A.next v a = A.left r
    · simp only [ite_eq_left base,T.starts] at step ⊢
      obtain ⟨i,mi,ei⟩ := List.any_eq_true.mp step
      have ri : A.row i = a :: x := by simpa using ei
      exact List.any_eq_true.mpr ⟨T.index i,List.mem_map_of_mem mi,by simp [T.row,ri]⟩
    simp only [ite_eq_right base] at step ⊢
    by_cases seen : A.next v a ∈ y
    · rw [ite_eq_left seen]
    rw [ite_eq_right seen] at step ⊢
    exact ih _ _ (a::x) (v::y) step

theorem verify_image {n : ℕ} {e : E} (ok : A.verify n e = true) :
    A.verify n (T.edge e) = true := by
  unfold verify
  rw [T.right]
  exact T.search_image e (n-1) e (A.right e) [e] [] ok


end Symmetry
end Surface.Graph.Catalogue

namespace Surface.Band.Plan
set_option maxHeartbeats 790000
variable {V E F X : Type} [DecidableEq V] [DecidableEq E] [DecidableEq F]
  [Fintype V] [Fintype E] [Fintype F] (L : Plan V E F) (h : L.Valid)
  (ok : ∀ f, L.goodOrbit f) (order : E → ℕ) (names : E → List (ℤ × F))

def translate (z : C) (v : C × X) : C × X := (z+v.1,v.2)

theorem translate_inj (z : C) : Function.Injective (@translate X z) := by
  rintro ⟨x,v⟩ ⟨y,w⟩ h
  simpa [translate] using h

def symmetry (z : C) : (L.catalogue h ok order names).Symmetry where
  vertex := translate z
  edge := translate z
  index := translate z
  injV := translate_inj z
  injE := translate_inj z
  left e := by simp [catalogue,translate,add_assoc]
  right e := by simp [catalogue,translate,add_assoc]
  out v := by
    simp [catalogue,adjacent,translate,List.map_map,Function.comp_def,add_sub_assoc]
  rank e := rfl
  row i := by
    simp [catalogue,translate,deck,List.map_map,Function.comp_def,add_assoc]
  starts e := by
    simp [catalogue,translate,deck,List.map_map,Function.comp_def,add_assoc]

omit [DecidableEq F] [Fintype V] [Fintype F] in
theorem verify_period {n : ℕ}
    (base : ∀ e, (L.catalogue h ok order names).verify n (0,e) = true) :
    ∀ e, (L.catalogue h ok order names).verify n e = true := by
  rintro ⟨z,e⟩
  have result := (L.symmetry h ok order names z).verify_image (base e)
  change (L.catalogue h ok order names).verify n (z+0,e) = true at result
  rwa [add_zero] at result


end Surface.Band.Plan
end

-- SurfaceSlope.lean
section


namespace Surface.Band
open Graph.Polygonal Region Finset
set_option maxHeartbeats 700000

def data (k : ℕ) : Stats := ⟨120*k+14,148*k+14,2,0,0,0,0⟩

theorem realized_band (L : Plan (Fin 120) (Fin 148) (Fin 28)) (h : L.Valid)
    (sum : ∑ v, L.width v = 14) (H : (L.finiteGraph h).Sparse 17)
    {k : ℕ} (hk : 2 ≤ k) : data k ∈ regularStats 17 := by
  have cap : ∑ e, L.rise e = 14 := by
    have u : (window L.rise 0).card = 14 := by rw [← h.2.2.2.2.1,h.2.2.2.2.2.1]
    simpa [card_window] using u
  have ret := (L.cells h hk).map.regular17 (L.local_sparse h H)
    ((L.strip h).slice_occupied (window L.rise k)) (L.cells h hk).regularMap
  rw [Fintype.card_coe,Fintype.card_coe,L.support h hk,card_window,card_window,cap,sum] at ret
  simp only [Table.Face,Fintype.card_sum,Fintype.card_prod,Fintype.card_bool,Fintype.card_fin] at ret
  push_cast at ret
  have chi : 120*(k:ℤ)+14-(148*k+14)+(2+k*28) = 2 := by ring
  rw [chi] at ret
  exact ret

theorem slope_sharp
    (all : ∀ k, 2 ≤ k → data k ∈ regularStats 17)
    (c b : ℝ) (small : c < 37/30) (N : ℕ) :
    ∃ d ∈ regularStats 17, d.χ = 2 ∧ N < d.n ∧
      d.s = 0 ∧ d.t = 0 ∧ d.r = 0 ∧ d.q = 0 ∧ c*d.n + b < (d.m:ℝ) := by
  have pos : 0 < 148-120*c := by linarith
  obtain ⟨k,hk⟩ := exists_nat_gt (max (max (2:ℝ) N) ((14*c+b-14)/(148-120*c)))
  obtain ⟨aa,u⟩ := max_lt_iff.mp hk
  obtain ⟨t,n⟩ := max_lt_iff.mp aa
  have two : 2 ≤ k := by exact_mod_cast t.le
  have big : N < k := by exact_mod_cast n
  refine ⟨data k,all k two,rfl,?_,rfl,rfl,rfl,rfl,?_⟩
  · simp only [data]
    omega
  have pay := (div_lt_iff₀ pos).mp u
  simp only [data]
  push_cast
  linarith only [pay]



end Surface.Band
end

-- SurfacePeriod.lean
section



namespace Surface.Band.Check
open Layout
set_option maxRecDepth 36000
set_option maxHeartbeats 12000000

def wordAux {n : ℕ} [NeZero n] (s : ℤ) (x y j : ℕ) : ℕ → List (ℤ × Fin n)
  | 0 => []
  | k+1 => (s*byte y j,readEntry x j) :: wordAux s x y (j+1) k

def word {m n : ℕ} [NeZero n] (s : ℤ) (d x y : ℕ) (i : Fin m) : List (ℤ × Fin n) :=
  wordAux s x y (d*i.val+1) (byte x (d*i.val))

def block : Plan (Fin 120) (Fin 148) (Fin 28) where
  x := entry 0x323031303477762B2F75742C737225292C7170266F6E1F23266D6C206B6A191D2069681A676613171A65641463620D111461600E5F5E070B0E5D5C085B5A01050833365958020502343557562A2E2B55542A53522428252A5150244F4E1E221F244D4C1E4B4A181C191E49481847461216131845441243420C100D1241400C3F3E060A070C3D3C063B3A00040106393800040300
  y := entry 0x33313732372C7776322D75742673722F2F277170206F6E2929216D6C1A6B6A23231B69681467661D1D1565640E636217170F6160085F5E1111095D5C025B5A0B0B3637035958330535362B575631342D55542553522E2D2E2751501F4F4E282728214D4C194B4A2221221B49481347461C1B1C1545440D43421615160F4140073F3E100F10093D3C013B3A0A090A033938303504
  dx := fun i => -(byte 0x00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 i.val:ℤ)
  dy := fun i => -(byte 0x00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000010000000200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020100 i.val:ℤ)
  adj := line 4 0x008E8D02008D8C02008A89020089880200878602008685020082810200818002007F7E02007E7D02007A79020079780200777602007675020072710200717002006F6E02006E6D02006A69020069680200676602006665020062610200616002005F5E02005E5D02005A590200595802005756020056550200504F02004F4E02004948020048470200444302004342020041400200403F02003B3A02003A390200383702003736020032310200313002002F2E02002E2D020029280200282702002625020025240200201F02001F1E02001D1C02001C1B0200171602001615020014130200131202000E0D02000D0C02000B0A02000A09020005040200040302918F510352514A034B4A01038F4B450393524D0393908B0392914603929002038B848303463E3C038A443D038E8883038C49450347423C03847C7B033E353303823B340387807B0385413D033F3933037C747303352C2A037A322B037F7873037D38340336302A03746C6B032C2321037229220377706B03752F2B032D2721036C646303231A18036A2019036F6863036D262203241E1803645C5B031A110F036217100367605B03651D19031B150F035C545303110806035A0E07035F5853035D141003120C0603544D4C030802000350050103574E4C03550B070309030003
  pole := 0
  rise := fun i => byte 0x02020202010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000201000000000001010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 i.val
  width := fun i => byte 0x000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000202010102020202000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 i.val
  near := entry 0x13111111111111111110101010101010100F0F0F0F0F0F0F0F0E0E0E0E0E0E0E0E0D0D0D0D0D0D0D0D0C0C0C0C0C0C0C0C0B0B0B0B0B0B0B0B0A0A0A0A0A0A0A0A0909090909090908080808080808070707070707070707060606060606060606050505050505050505040404040404040404030303030303030303020202020202020202010101010101010101000000000000
  far := entry 0x00120800091B1B1B131B1B1B1A1A1A13111A1A1A1919191310191919181818130F181818171717130E171717161616130D161616151515130C151515141414130B0008141414130A09001B1B1B12111B1B1B1A1A1A1210081A1A1A191919120F07191919181818120E06181818171717120D05171717161616120C04161616151515120B03151515141414120A02141414120901
  circuit := word (-1) 13 0x88898A4443424748498C8D8E0C393A3B82818087868541403F0C387D7E7F78797A32313036370C2F7576777071722928272D2E0C206A69686F6E6D2625241E1F0C6061621716151B1C1D6566670C58595A0E0D0C1213145D5E5F0C030405504F4E5756550B0A090C0000934D545C646C747C848B0A00000292463E352C231A11080A0000918F458C8D8E838B90920A0000848388898A3D8586877B0A0000737C7B808182347D7E7F0A000073746B7776752B7A79780A00006C6B707172226D6E6F630A00005B646368696A196566670A00005B5C535F5E5D106261600A0000545358595A075556574C0A0000014B8F51524D4C4E4F500A000091514A4B454948473C460A00003D4443423C3E333F40410A00003533393A3B343837362A0A00002B3231302A2C212D2E2F0A0000232127282922262524180A000019201F1E181A0F1B1C1D0A0000110F15161710141312060A0000070E0D0C060800090A0B0A000093524A010504030002900A 0x0000000000000000000000000C0000000000000000000000000C0000000000000000000000000C0000000000000000000000000C0000000000000000000000000C0000000000000000000000000C0000000000000000000000000C0000000000000000000000000C0000000000000000000000000A0000000200000000000000000A0000000000000000000000000A0000000000000000000000000A0000000000000000000000000A0000000000000000000000000A0000000000000000000000000A0000000000000000000000000A0000000000000000000000000A0000000000000000000000000A0000000101000000000000000A0000020100000000000000000A0000000000000000000000000A0000000000000000000000000A0000000000000000000000000A0000000000000000000000000A0000000000000000000000000A0000000000000000000000000A0000000000000000000000000A0000020201000000000000020A
  seam := [(-2,82),(-1,74),(-1,75),(-1,143),(-1,145),(-1,146),(-1,144),(-1,147),(-1,82),(-1,81),(-2,145),(-2,146),(-2,144),(-2,147)]
  root := 0
  rank := fun i => byte 0x1B1A19181710070408031615141312110F06020E0D0C0B0A09050100 i.val
  parent := entry 0x07060504030201000900131313131313020100121212121212010000

def order (e : Fin 148) := byte 0x01930092911C908F8E8D8C198B8A890688878685848382811A807F7E7D7C7B7A0A79787776757403737271706F6E6D6C6B6A6924686766650B64632162616005155F5E5D5C5B5A175922585756550C54535251504F4E104D4C4B1F1E4A49070D1448474620454443124241403F3E3D3C040E161D3B3A39383736133534333231302F090F182E2D2C2B2A2928112726252302081B e.val
def names : Fin 148 → List (ℤ × Fin 28) := word (1) 3 0x130002000000110802000000000000000000000000000000000000000000000000001B010000000000000000000010010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000F0E02000000000000000000000000000000000000000D010000000000000000000000000000000000000000000000000000000000000000000016010000000000000000000000000C0B02000000000000001501000000000000000000000A01000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000701000000000000000000001A01001901000000000000000601000000000000000000000000000000001801000000000000000000000501000000000000000000000000000000000000000000000401000000000000001701000000000000000000000000000000000000000301000000000000000000000000000000000000000000000201000000000000000000000000000000000000000000000000000000000101000000000000000000001401001201000901000000 0x000202000000000202000000000000000000000000000000000000000000000000000001000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000002000000000000000001000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000001000001000000000000000001000000000000000000000000000000000001000000000000000000000001000000000000000000000000000000000000000000000001000000000000000001000000000000000000000000000000000000000001000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000001000000000000000000000001000001000001000000

theorem edges : ∀ e, block.edgeOK e := by decide +kernel
theorem vertices : ∀ v, block.vertexOK v := by decide +kernel
theorem faces : ∀ f, block.faceOK f := by decide +kernel
theorem caps : block.capOK := by
  refine ⟨?_,?_,?_,?_,?_,8,0,?_⟩ <;> decide +kernel

theorem valid : block.Valid := ⟨edges,vertices,faces,caps⟩
theorem width : ∑ v, block.width v = 14 := by decide +kernel
theorem good : ∀ f, block.goodOrbit f := by decide +kernel
theorem safe : ∀ e, block.safeOrbit e := by decide +kernel

def book := block.catalogue valid good order names

theorem roots : ∀ e, book.verify 13 (0,e) = true := by decide +kernel

theorem search : ∀ e, book.verify 13 e = true :=
  block.verify_period valid good order names roots

theorem sparse : (block.finiteGraph valid).Sparse 17 :=
  block.finite_sparse valid good order names safe search



end Surface.Band.Check
end

-- SurfaceAsymptotic.lean
section


namespace Surface.Band
open Graph.Polygonal

theorem all_bands (k : ℕ) (hk : 2 ≤ k) : data k ∈ regularStats 17 :=
  realized_band Check.block Check.valid Check.width Check.sparse hk

theorem optimal (c b : ℝ) (small : c < 37/30) (N : ℕ) :
    ∃ d ∈ regularStats 17, d.χ = 2 ∧ N < d.n ∧
      d.s = 0 ∧ d.t = 0 ∧ d.r = 0 ∧ d.q = 0 ∧ c*d.n + b < (d.m:ℝ) :=
  slope_sharp all_bands c b small N



end Surface.Band
end

-- SurfaceFlagSlope.lean
section


namespace Surface.Graph.Flags

theorem every_band (k : ℕ) (hk : 2 ≤ k) : Band.data k ∈ counts 17 :=
  regular_to_flags (Band.all_bands k hk)

theorem slope_sharp (c b : ℝ) (small : c < 37/30) (N : ℕ) :
    ∃ d ∈ counts 17, d.χ = 2 ∧ N < d.n ∧
      d.s = 0 ∧ d.t = 0 ∧ d.r = 0 ∧ d.q = 0 ∧ c*d.n + b < (d.m:ℝ) := by
  obtain ⟨d,m,w⟩ := Band.optimal c b small N
  exact ⟨d,regular_to_flags m,w⟩



end Surface.Graph.Flags
end

-- SurfaceStripRows.lean
section

/-! Private vertices reduce every minimum-degree-two graph to five bits per row. -/
namespace Surface.Strips.Net
open Finset
set_option maxHeartbeats 3200000
variable {k : ℕ} {kind : Kind}

def slice (s : Finset (E k)) (i : Fin k) := univ.filter (fun e : Link => (i,e) ∈ s)

@[simp] theorem mem_slice {s : Finset (E k)} {i : Fin k} {e : Link} :
    e ∈ slice s i ↔ (i,e) ∈ s := by simp [slice]

theorem card_by_rows {α : Type} [Fintype α] [DecidableEq α] (s : Finset (Fin k × α)) :
    s.card = ∑ i : Fin k, (univ.filter (fun e : α => (i,e) ∈ s)).card := by
  calc
    s.card = ∑ x : Fin k × α, if x ∈ s then 1 else (0:ℕ) := by
      rw [← sum_filter]
      simp
    _ = _ := by
      rw [Fintype.sum_prod_type]
      exact sum_congr rfl fun i _ => by rw [← sum_filter]; simp

theorem edge_total (s : Finset (E k)) : s.card = ∑ i, (slice s i).card :=
  card_by_rows s

def countInside (kind : Kind) (p : Finset Link) :=
  (univ.filter (fun v : Fin 15 => Sum.inr v ∈ (localGraph kind).supp p)).card

theorem in_slice (kind : Kind) (s : Finset (E k)) (i : Fin k) (v : Fin 15) :
    Sum.inr (i,v) ∈ (graph k kind).supp s ↔ Sum.inr v ∈ (localGraph kind).supp (slice s i) := by
  rw [Graph.mem_supp,Graph.mem_supp]
  constructor
  · rintro ⟨⟨j,e⟩,h,he⟩
    obtain ⟨rfl,hv⟩ := (internal kind j i e v).mp he
    exact ⟨e,mem_slice.mpr h,hv⟩
  · rintro ⟨e,h,he⟩
    exact ⟨(i,e),mem_slice.mp h,(internal kind i i e v).mpr ⟨rfl,he⟩⟩

theorem at_hub (kind : Kind) (s : Finset (E k)) (b : Hub) :
    Sum.inl b ∈ (graph k kind).supp s ↔
      ∃ i : Fin k, Sum.inl b ∈ (localGraph kind).supp (slice s i) := by
  constructor
  · intro h
    obtain ⟨⟨i,e⟩,hm,he⟩ := (Graph.mem_supp _ _ _).mp h
    exact ⟨i,(Graph.mem_supp _ _ _).mpr ⟨e,mem_slice.mpr hm,(terminal kind i e b).mp he⟩⟩
  · rintro ⟨i,h⟩
    obtain ⟨e,hm,he⟩ := (Graph.mem_supp _ _ _).mp h
    exact (Graph.mem_supp _ _ _).mpr ⟨(i,e),mem_slice.mp hm,(terminal kind i e b).mpr he⟩

theorem split_support (s : Finset (V k)) :
    s.card = (if Sum.inl false ∈ s then 1 else 0) + (if Sum.inl true ∈ s then 1 else 0) +
      ∑ i : Fin k, (univ.filter (fun v : Fin 15 => Sum.inr (i,v) ∈ s)).card := by
  calc
    s.card = ∑ x : V k, if x ∈ s then 1 else (0:ℕ) := by
      rw [← sum_filter]
      simp
    _ = _ := by
      rw [Fintype.sum_sum_type, Fintype.sum_prod_type]
      congr 1
      · rw [Fintype.sum_bool,add_comm]
      · exact sum_congr rfl fun i _ => by rw [← sum_filter]; simp

theorem vertex_total (kind : Kind) (s : Finset (E k)) :
    ((graph k kind).supp s).card = (if Sum.inl false ∈ (graph k kind).supp s then 1 else 0) +
      (if Sum.inl true ∈ (graph k kind).supp s then 1 else 0) +
      ∑ i : Fin k, countInside kind (slice s i) := by
  rw [split_support]
  simp only [in_slice,countInside]

theorem private_star (kind : Kind) (s : Finset (E k)) (i : Fin k) (v : Fin 15) :
    (graph k kind).edgeStar s (.inr (i,v)) =
      ((localGraph kind).edgeStar (slice s i) (.inr v)).image (Prod.mk i) := by
  ext ⟨j,e⟩
  rw [Graph.edgeStar,Graph.edgeStar,mem_filter,mem_image]
  constructor
  · rintro ⟨hm,he⟩
    obtain ⟨rfl,hv⟩ := (internal kind j i e v).mp he
    exact ⟨e,mem_filter.mpr ⟨mem_slice.mpr hm,hv⟩,rfl⟩
  · rintro ⟨e',hp,h⟩
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
    obtain ⟨hm,he⟩ := mem_filter.mp hp
    exact ⟨mem_slice.mp hm,(internal kind _ _ _ v).mpr ⟨rfl,he⟩⟩

theorem private_degree (kind : Kind) (s : Finset (E k)) (i : Fin k) (v : Fin 15) :
    (graph k kind).deg s (.inr (i,v)) = (localGraph kind).deg (slice s i) (.inr v) := by
  have h : Function.Injective (Prod.mk i : Link → E k) := fun _ _ eq => (Prod.mk.inj eq).2
  rw [Graph.deg, private_star, card_image_of_injective _ h]
  rfl

theorem hub_degree (kind : Kind) (s : Finset (E k)) (b : Hub) :
    (graph k kind).deg s (.inl b) = ∑ i, (localGraph kind).deg (slice s i) (.inl b) := by
  rw [Graph.deg,card_by_rows]
  apply sum_congr rfl
  intro i _
  apply congrArg Finset.card
  ext e
  simp only [Graph.edgeStar,mem_filter,mem_univ,true_and,mem_slice]
  change (i,e) ∈ s ∧ Sum.inl b ∈ tips kind (i,e) ↔ (i,e) ∈ s ∧ Sum.inl b ∈ ends kind e
  rw [terminal]

def headOf : Kind → Link → Link
  | .q => ![0,0,0,0,0,0,6,6,8,8,10,10,10,10,14,14,14,14]
  | .t => ![0,0,0,0,0,0,6,6,8,8,10,10,12,12,12,12,12,12]
  | .r => ![0,0,0,0,0,0,6,7,8,8,8,8,12,12,12,12,12,12]

def headR : Kind → Link | .r => 7 | _ => 8
def headA : Kind → Link | .r => 8 | _ => 10
def headB : Kind → Link | .q => 14 | _ => 12

def prevVertex : Link → Fin 15 := ![0,0,1,2,3,4,0,7,0,8,0,9,10,11,0,12,13,14]

def middle : Kind → Link → Fin 15
  | .q => prevVertex
  | .t => ![0,0,1,2,3,4,0,7,0,8,0,9,0,10,11,12,13,14]
  | .r => ![0,0,1,2,3,4,0,0,0,7,8,9,0,10,11,12,13,14]

theorem consecutive (kind : Kind) :
    ∀ e : Link, headOf kind e = e ∨
      ((e-1).val < e.val ∧ headOf kind (e-1) = headOf kind e ∧
        (localGraph kind).edgeStar univ (.inr (middle kind e)) = {e,e-1}) := by
  cases kind <;> decide +kernel

def Packed (kind : Kind) (p : Finset Link) := ∀ v : Fin 15, (localGraph kind).deg p (.inr v) ≠ 1

theorem follows {p : Finset Link} (h : Packed kind p) (e : Link) :
    e ∈ p ↔ headOf kind e ∈ p := by
  induction e using WellFounded.induction (measure (fun z : Link => z.val)).wf with
  | h e ih =>
    rcases consecutive kind e with same|⟨lt,leader,pair⟩
    · rw [same]
    have ih' := ih (e-1) lt
    rw [leader] at ih'
    apply Iff.trans _ ih'
    have neq : e ≠ e-1 := fun eq => (ne_of_lt lt) (congrArg Fin.val eq.symm)
    have star : (localGraph kind).edgeStar p (.inr (middle kind e)) = p ∩ {e,e-1} := by
      rw [← pair]
      ext z
      simp [Graph.edgeStar]
    have hn := h (middle kind e)
    rw [Graph.deg,star,inter_comm] at hn
    by_cases ha : e ∈ p <;> by_cases hb : e-1 ∈ p <;>
      simp [ha,hb,Finset.insert_inter_of_mem, Finset.insert_inter_of_notMem, neq] at hn ⊢

def lanes (kind : Kind) (o l r a b : Bool) : Finset Link :=
  (if o then plain else ∅) ∪ (if l then left kind else ∅) ∪ (if r then right kind else ∅) ∪
  (if a then arcA kind else ∅) ∪ (if b then arcB kind else ∅)

theorem by_head (kind : Kind) : ∀ e : Link,
    ((e ∈ plain ∧ headOf kind e = 0) ∨ (e ∈ left kind ∧ headOf kind e = 6) ∨
    (e ∈ right kind ∧ headOf kind e = headR kind) ∨
    (e ∈ arcA kind ∧ headOf kind e = headA kind) ∨ (e ∈ arcB kind ∧ headOf kind e = headB kind)) ∧
    (e ∈ plain → headOf kind e = 0) ∧ (e ∈ left kind → headOf kind e = 6) ∧
    (e ∈ right kind → headOf kind e = headR kind) ∧
    (e ∈ arcA kind → headOf kind e = headA kind) ∧ (e ∈ arcB kind → headOf kind e = headB kind) := by
  cases kind <;> decide +kernel

theorem mem_active (e : Link) (q : Finset Link) (p : Prop) [Decidable p] :
    e ∈ (if decide p then q else ∅) ↔ p ∧ e ∈ q := by
  by_cases hp : p <;> simp [hp]

theorem split_packed {p : Finset Link} (h : Packed kind p) :
    ∃ o l r a b : Bool, p = lanes kind o l r a b := by
  refine ⟨decide (0 ∈ p),decide (6 ∈ p),decide (headR kind ∈ p),
    decide (headA kind ∈ p),decide (headB kind ∈ p),?_⟩
  ext e
  obtain ⟨parts,h0,h1,h2,h3,h4⟩ := by_head kind e
  rw [follows h e]
  simp only [lanes,mem_union,mem_active]
  grind

end Surface.Strips.Net
end

-- SurfaceStripSparse.lean
section

/-! # Sparsity for all subsets of the actual finite strips -/
namespace Surface.Strips.Net
open Finset
set_option maxHeartbeats 4000000
variable {k : ℕ} {kind : Kind}

def NoTips {V E : Type} [DecidableEq V] (G : Graph V E) (s : Finset E) :=
  ∀ v, G.deg s v ≠ 1

theorem of_no_tips {V E : Type} [DecidableEq V] [DecidableEq E] (G : Graph V E)
    (m : ℕ) (H : ∀ s, NoTips G s → (G.supp s).card ≤ m → s.card ≤ (G.supp s).card) :
    G.Sparse m := by
  intro s
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    intro small
    by_cases h : NoTips G s
    · exact H s h small
    unfold NoTips at h
    push Not at h
    obtain ⟨v,hv⟩ := h
    obtain ⟨e,he⟩ := Finset.card_eq_one.mp hv
    have hmem : e ∈ G.edgeStar s v := by rw [he]; simp
    obtain ⟨hs,ht⟩ := mem_filter.mp hmem
    have sub : G.supp (s.erase e) ⊂ G.supp s := by
      refine ⟨G.supp_mono (erase_subset _ _),?_⟩
      intro rev
      have hold : v ∈ G.supp s := (G.mem_supp _ _).mpr ⟨e,hs,ht⟩
      obtain ⟨f,hf,hv'⟩ := (G.mem_supp _ _).mp (rev hold)
      obtain ⟨hne,hm⟩ := mem_erase.mp hf
      have ff : f ∈ G.edgeStar s v := mem_filter.mpr ⟨hm,hv'⟩
      rw [he,mem_singleton] at ff
      exact hne ff
    have lt := card_lt_card sub
    have count := ih (s.erase e) (erase_ssubset hs) (by omega)
    have := card_erase_add_one hs
    omega

def Limits (kind : Kind) (p : Finset Link) : Prop :=
  5*p.card ≤ 6*countInside kind p ∧
  ((X ∉ (localGraph kind).supp p ∨ Y ∉ (localGraph kind).supp p) →
    9*p.card ≤ 10*countInside kind p) ∧
  (X ∉ (localGraph kind).supp p → Y ∉ (localGraph kind).supp p → p.card ≤ countInside kind p)

instance (kind : Kind) (p : Finset Link) : Decidable (Limits kind p) := by
  unfold Limits
  infer_instance

theorem limits {p : Finset Link} (h : Packed kind p) : Limits kind p := by
  obtain ⟨o,l,r,a,b,rfl⟩ := split_packed h
  cases kind <;> cases o <;> cases l <;> cases r <;> cases a <;> cases b <;> decide +kernel

theorem packed_slice {s : Finset (E k)} (h : NoTips (graph k kind) s) (i : Fin k) :
    Packed kind (slice s i) := by
  intro v
  rw [← private_degree]
  exact h _

theorem sparse (k : ℕ) (kind : Kind) : (graph k kind).Sparse 16 := by
  apply of_no_tips
  intro s minD small
  have valid (i : Fin k) : Limits kind (slice s i) := limits (packed_slice minD i)
  have missing (b : Hub) (h : Sum.inl b ∉ (graph k kind).supp s) (i : Fin k) :
      Sum.inl b ∉ (localGraph kind).supp (slice s i) :=
    fun hi => h ((at_hub kind s b).mpr ⟨i,hi⟩)
  have missing_one (h : Sum.inl false ∉ (graph k kind).supp s ∨
                        Sum.inl true ∉ (graph k kind).supp s) :
      9*s.card ≤ 10*∑ i, countInside kind (slice s i) := by
    rw [edge_total,Finset.mul_sum,Finset.mul_sum]
    exact sum_le_sum (fun i _ => (valid i).2.1 (h.imp (fun f => missing false f i)
                                                        (fun f => missing true f i)))
  have unconditional : 5*s.card ≤ 6*∑ i, countInside kind (slice s i) := by
    rw [edge_total,Finset.mul_sum,Finset.mul_sum]
    exact sum_le_sum (fun i _ => (valid i).1)
  rw [vertex_total] at small ⊢
  by_cases hX : Sum.inl false ∈ (graph k kind).supp s
  · by_cases hY : Sum.inl true ∈ (graph k kind).supp s
    · simp only [ite_eq_left hX,ite_eq_left hY] at small ⊢
      omega
    · have := missing_one (Or.inr hY)
      simp only [ite_eq_left hX,ite_eq_right hY] at small ⊢
      omega
  · by_cases hY : Sum.inl true ∈ (graph k kind).supp s
    · have := missing_one (Or.inl hX)
      simp only [ite_eq_right hX,ite_eq_left hY] at small ⊢
      omega
    · simp only [ite_eq_right hX,ite_eq_right hY,zero_add]
      rw [edge_total]
      exact sum_le_sum (fun i _ => (valid i).2.2 (missing false hX i) (missing true hY i))

end Surface.Strips.Net
end

-- SurfaceStripShape.lean
section



/-! # Short circuits and copies on the actual strip graphs -/
namespace Surface.Strips.Net
open Finset
set_option maxHeartbeats 4200000
variable {k : ℕ} {kind : Kind} {s : Finset (E k)}

theorem deg_case {V E : Type} [DecidableEq V] [DecidableEq E] {G : Graph V E}
    {w : Finset E} (c : G.Circuit w) (v : V) :
    G.deg w v = 0 ∨ G.deg w v = 2 := by
  by_cases h : v ∈ G.supp w
  · exact Or.inr (c.regular v h)
  · left
    rw [Graph.deg,card_eq_zero]
    apply eq_empty_iff_forall_notMem.mpr
    intro e he
    obtain ⟨hm,hv⟩ := mem_filter.mp he
    exact h ((G.mem_supp _ _).mpr ⟨e,hm,hv⟩)

def Normal (kind : Kind) (p : Finset Link) : Prop :=
  6*(localGraph kind).deg p X ≤ p.card ∧
  ((localGraph kind).deg p X = 0 → p = ∅ ∨ p = inner kind) ∧
  ((inner kind ∩ p).card = 0 ∨ (inner kind ∩ p).card = (inner kind).card ∨
   (inner kind ∩ p).card = (arcA kind).card ∨ (inner kind ∩ p).card = (arcB kind).card)

instance (kind : Kind) (p : Finset Link) : Decidable (Normal kind p) := by
  unfold Normal
  infer_instance

theorem row_shape (kind : Kind) (o l r a b : Bool) :
    let p := lanes kind o l r a b
    ((localGraph kind).deg p (.inr 5) = 0 ∨ (localGraph kind).deg p (.inr 5) = 2) →
    ((localGraph kind).deg p (.inr 6) = 0 ∨ (localGraph kind).deg p (.inr 6) = 2) →
    Normal kind p := by
  cases kind <;> cases o <;> cases l <;> cases r <;> cases a <;> cases b <;> decide +kernel

theorem normal_slice (h : (graph k kind).Circuit s) (i : Fin k) :
    Normal kind (slice s i) := by
  have pack : NoTips (graph k kind) s := by
    intro v
    have := deg_case h v
    omega
  have h5 := deg_case h (.inr (i,5))
  have h6 := deg_case h (.inr (i,6))
  obtain ⟨o,l,r,a,b,eq⟩ := split_packed (packed_slice pack i)
  rw [private_degree,eq] at h5 h6
  rw [eq]
  exact row_shape kind o l r a b h5 h6

theorem short_shape (h : (graph k kind).Circuit s) (short : s.card ≤ 10) :
    ∃ i : Fin k, s = embed i i (inner kind) := by
  have low : 6*(graph k kind).deg s (.inl false) ≤ s.card := by
    rw [hub_degree,Finset.mul_sum,edge_total]
    exact sum_le_sum (fun i _ => (normal_slice h i).1)
  have hzero : (graph k kind).deg s (.inl false) = 0 := by
    have := deg_case h (.inl false)
    omega
  obtain ⟨⟨i,e⟩,he⟩ := h.nonempty
  have hlocal : (localGraph kind).deg (slice s i) X = 0 := by
    rw [hub_degree] at hzero
    exact (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => Nat.zero_le _)).mp hzero i (mem_univ _)
  have eq := ((normal_slice h i).2.1 hlocal).resolve_left
    (Finset.nonempty_iff_ne_empty.mp ⟨e,mem_slice.mpr he⟩)
  refine ⟨i,(h.anti (circuit_inner kind i i) ?_).symm⟩
  intro z hz
  obtain ⟨a,ha,rfl⟩ := mem_image.mp hz
  have hh : (i,a) ∈ s := mem_slice.mp (eq.symm ▸ ha)
  simpa [link] using hh

theorem cut_card (i : Fin k) (p : Finset Link) (s : Finset (E k)) :
    (embed i i p ∩ s).card = (p ∩ slice s i).card := by
  rw [← embed_card i i (p ∩ slice s i)]
  apply congrArg Finset.card
  ext z
  rw [mem_inter,embed,embed,mem_image,mem_image]
  constructor
  · rintro ⟨⟨e,he,rfl⟩,hm⟩
    exact ⟨e,mem_inter.mpr ⟨he,mem_slice.mpr (by simpa [link] using hm)⟩,rfl⟩
  · rintro ⟨e,he,rfl⟩
    obtain ⟨hp,hs⟩ := mem_inter.mp he
    exact ⟨⟨e,hp,rfl⟩,by simpa [link] using (mem_slice.mp hs)⟩

def Possible (kind : Kind) (a b : ℕ) :=
  (inner kind).card = a+b ∧ ((arcA kind).card = a ∨ (arcB kind).card = a)

instance (kind : Kind) (a b : ℕ) : Decidable (Possible kind a b) := by
  unfold Possible
  infer_instance

theorem possible {a b c : ℕ} (theta : (graph k kind).HasTheta a b c s)
    (sa : 0 < a) (sb : 0 < b) (small : a+b ≤ 10) : Possible kind a b := by
  obtain ⟨u,v,hu,hv,eu,_,_,_,same,_⟩ := theta
  obtain ⟨i,rfl⟩ := short_shape hu (by omega)
  rw [embed_card] at eu
  rw [cut_card] at same
  have := (normal_slice hv i).2.2
  unfold Possible
  omega

theorem excluded (k : ℕ) (kind : Kind) (a b c : ℕ)
    (ha : 0 < a) (hb : 0 < b) (small : a+b ≤ 10)
    (hne : ¬ Possible kind a b) : (graph k kind).copies a b c = 0 := by
  have empty : IsEmpty {z : Finset (E k) // (graph k kind).HasTheta a b c z} :=
    ⟨fun z => hne (possible z.property ha hb small)⟩
  unfold Graph.copies
  rw [Nat.card_eq_zero.mpr (Or.inl empty)]
  rfl

theorem no_other (k : ℕ) (kind : Kind) :
    (graph k kind).copies 2 8 8 = 0 ∧
    (kind ≠ .t → (graph k kind).copies 2 6 10 = 0) ∧
    (kind ≠ .r → (graph k kind).copies 4 6 8 = 0) ∧
    (kind ≠ .q → (graph k kind).copies 4 4 10 = 0) := by
  cases kind <;> refine ⟨?_,?_,?_,?_⟩
  all_goals try intro h
  all_goals first | contradiction | apply excluded <;> decide +kernel

end Surface.Strips.Net
end

-- SurfaceStripMany.lean
section

/-! The actual graph contains at least k² distinct carriers of the designated type. -/
namespace Surface.Strips.Net
open Finset
set_option maxHeartbeats 2000000
variable {k : ℕ}

theorem cover (kind : Kind) :
    inner kind ∪ flankA kind = univ ∧ arcA kind ⊆ inner kind ∧ arcA kind ⊆ flankA kind ∧
    (inner kind).card ≠ (flankA kind).card := by
  cases kind <;> decide +kernel

theorem built (kind : Kind) (i j : Fin k) {a b c : ℕ}
    (H : (arcA kind).card = a ∧ (inner kind).card = a+b ∧ (flankA kind).card = a+c ∧
          a+b+c=18) : (graph k kind).HasTheta a b c (embed i j univ) := by
  obtain ⟨h1,h2,h3,h4⟩ := H
  obtain ⟨join,in1,in2,neq⟩ := cover kind
  have pair : embed i j univ = embed i j (inner kind) ∪ embed i j (flankA kind) := by
    rw [← join,embed,image_union]
    rfl
  rw [pair]
  apply Graph.theta_of_contact (sparse k kind) (circuit_inner kind i j) (circuit_A kind i j) _
    (path_A kind i j) _ _ _ _ h4
  · intro h
    apply neq
    rw [← embed_card i j (inner kind),h,embed_card]
  · exact subset_inter (image_mono (link i j) in1) (image_mono (link i j) in2)
  · rw [embed_card,h1]
  · rw [embed_card,h2]
  · rw [embed_card,h3]

theorem unique_indices (i j u v : Fin k)
    (eq : embed i j univ = embed u v univ) : i = u ∧ j = v := by
  have test (e : Link) : link i j e = link u v e := by
    have hm : link i j e ∈ embed u v univ := by
      rw [← eq]
      exact mem_image_of_mem _ (mem_univ e)
    obtain ⟨f,_,h⟩ := mem_image.mp hm
    have hfe : f = e := congrArg Prod.snd h
    subst f
    exact h.symm
  have hi : link i j 6 = link u v 6 := test 6
  have hj : link i j 0 = link u v 0 := test 0
  exact ⟨(Prod.mk.inj (show (i,(6:Link)) = (u,6) from hi)).1,
         (Prod.mk.inj (show (j,(0:Link)) = (v,0) from hj)).1⟩

theorem count_many (k : ℕ) (kind : Kind) (a b c : ℕ)
    (H : (arcA kind).card = a ∧ (inner kind).card = a+b ∧ (flankA kind).card = a+c ∧
      a+b+c=18) : (k:ℤ)^2 ≤ (graph k kind).copies a b c := by
  let f : Fin k × Fin k → {s : Finset (E k) // (graph k kind).HasTheta a b c s} :=
    fun x => ⟨embed x.1 x.2 univ, built kind x.1 x.2 H⟩
  have inj : Function.Injective f := by
    rintro ⟨i,j⟩ ⟨u,v⟩ h
    obtain ⟨h1,h2⟩ := unique_indices i j u v (congrArg Subtype.val h)
    exact Prod.ext h1 h2
  have le := Nat.card_le_card_of_injective f inj
  rw [Nat.card_prod,Nat.card_fin] at le
  rw [Graph.copies,sq]
  exact_mod_cast le

theorem many (k : ℕ) :
    (k:ℤ)^2 ≤ (graph k .q).copies 4 4 10 ∧
    (k:ℤ)^2 ≤ (graph k .t).copies 2 6 10 ∧
    (k:ℤ)^2 ≤ (graph k .r).copies 4 6 8 :=
  ⟨count_many k .q 4 4 10 (by decide +kernel),
   count_many k .t 2 6 10 (by decide +kernel),
   count_many k .r 4 6 8 (by decide +kernel)⟩

end Surface.Strips.Net
end

-- SurfaceStripAlternative.lean
section



namespace Surface.Strips.Net.Exact
open Finset
set_option maxHeartbeats 3000000
set_option maxRecDepth 13000
variable {k : ℕ} {i j u v : Fin k} {kind : Kind}

def index (i j : Fin k) (a : Fin 2) := if a = 0 then i else j
def liftEdge (i j : Fin k) (e : E 2) : E k := (index i j e.1,e.2)
def liftNode (i j : Fin k) : V 2 → V k
  | .inl b => .inl b
  | .inr (a,v) => .inr (index i j a,v)

theorem index_inj (ne : i ≠ j) : Function.Injective (index i j) := by
  intro x y h
  fin_cases x <;> fin_cases y <;> simp [index,ne,Ne.symm ne] at h ⊢

theorem lift_edge_inj (ne : i ≠ j) : Function.Injective (liftEdge i j) := by
  rintro ⟨a,e⟩ ⟨b,t⟩ eq
  exact Prod.ext (index_inj ne (congrArg (fun x : E k => x.1) eq)) (congrArg (fun x : E k => x.2) eq)

theorem lift_node_inj (ne : i ≠ j) : Function.Injective (liftNode i j) := by
  rintro (b|⟨a,x⟩) (d|⟨c,y⟩) <;> simp [liftNode,(index_inj ne).eq_iff]

def liftMap (kind : Kind) (ne : i ≠ j) :
    Graph.Immersion (graph 2 kind) (graph k kind) where
  vertex := liftNode i j
  edge := liftEdge i j
  incidence e := by
    change (tips kind e).image (liftNode i j) = tips kind (liftEdge i j e)
    simp only [tips,image_image,liftEdge]
    apply image_congr
    rintro (b|v) _ <;> rfl
  locally _ _ _ _ _ eq := lift_edge_inj ne eq

def shortRoute : Kind → List Link
  | .r => [6,8,9,10,11,7]
  | _ => [6,7,10,11,9,8]

def loop (kind : Kind) : List (E 2) :=
  (shortRoute kind).map (Prod.mk 0) ++ (shortRoute kind).reverse.map (Prod.mk 1)

def core (kind : Kind) : Finset (E 2) :=
  embed 0 0 (inner kind) ∪ (loop kind).toFinset

theorem alternate_data (kind : Kind) (ok : kind ≠ .q) :
    (loop kind).toFinset.Nonempty ∧
    (loop kind).IsChain (fun e d => ((graph 2 kind).ends e ∩ (graph 2 kind).ends d).Nonempty) ∧
    (∀ z ∈ (graph 2 kind).supp (loop kind).toFinset,
      (graph 2 kind).deg (loop kind).toFinset z = 2) ∧
    (loop kind).toFinset.card = (flankA kind).card ∧
    embed 0 0 (arcA kind) ⊆ (loop kind).toFinset ∧
    (∀ x ∈ core kind, x.2 ≠ 0) ∧
    (0,headB kind) ∈ core kind ∧
    (∀ x ∈ core kind, x.2 = headB kind → x.1 = 0) ∧
    (1,6) ∈ core kind := by
  cases kind
  · contradiction
  · decide +kernel
  · decide +kernel

def advance (kind : Kind) (i j : Fin k) := (core kind).image (liftEdge i j)

theorem alternate (kind : Kind) (ne : i ≠ j) (ok : kind ≠ .q)
    {A B C : ℕ}
    (H : (arcA kind).card = A ∧ (inner kind).card = A+B ∧ (flankA kind).card = A+C ∧
          A+B+C=18) : (graph k kind).HasTheta A B C (advance kind i j) := by
  obtain ⟨a,b,c,all⟩ := H
  obtain ⟨nz,chain,reg,num,sub,_⟩ := alternate_data kind ok
  have second : (graph 2 kind).Circuit (loop kind).toFinset :=
    ⟨nz,Graph.joined_chain chain,reg⟩
  let p := liftMap kind ne
  have ci : (graph k kind).Circuit ((embed (0 : Fin 2) 0 (inner kind)).image (liftEdge i j)) :=
    p.circuit (circuit_inner _ _ _) (lift_node_inj ne).injOn
  have cj : (graph k kind).Circuit ((loop kind).toFinset.image (liftEdge i j)) :=
    p.circuit second (lift_node_inj ne).injOn
  have sz : ((embed (0 : Fin 2) 0 (inner kind)).image (liftEdge i j)).card = (inner kind).card := by
    rw [card_image_of_injective _ (lift_edge_inj ne),embed_card]
  have len : ((loop kind).toFinset.image (liftEdge i j)).card = (flankA kind).card := by
    rw [card_image_of_injective _ (lift_edge_inj ne),num]
  have distinct : (embed (0 : Fin 2) 0 (inner kind)).image (liftEdge i j) ≠
      (loop kind).toFinset.image (liftEdge i j) := by
    intro same
    apply (cover kind).2.2.2
    exact sz.symm.trans ((congrArg Finset.card same).trans len)
  have lifted : (embed (0 : Fin 2) 0 (arcA kind)).image (liftEdge i j) = embed i i (arcA kind) := by
    rw [embed,embed,image_image]
    apply image_congr
    intro e _
    simp [link,liftEdge,index]
  rw [advance,core,image_union]
  refine Graph.theta_of_contact (sparse k kind) ci cj distinct (path_A kind i i)
    ?_ ?_ (sz.trans b) (len.trans c) all
  · rw [← lifted]
    exact subset_inter
      (image_mono (liftEdge i j) (image_mono (link (0 : Fin 2) 0) (cover kind).2.1))
      (image_mono (liftEdge i j) sub)
  rw [embed_card,a]

theorem different (kind : Kind) (ok : kind ≠ .q) (i j u v : Fin k) :
    embed i j univ ≠ advance kind u v := by
  intro same
  have m : link i j 0 ∈ advance kind u v := by
    rw [← same]
    exact mem_image_of_mem _ (mem_univ _)
  obtain ⟨e,me,eq⟩ := mem_image.mp m
  exact (alternate_data kind ok).2.2.2.2.2.1 e me (congrArg Prod.snd eq)

theorem unique_advance (ok : kind ≠ .q) (ne : i ≠ j)
    (same : advance kind i j = advance kind u v) : i = u ∧ j = v := by
  obtain ⟨_,_,_,_,_,_,mb,only,mt⟩ := alternate_data kind ok
  have first : i = u := by
    have m : (i,headB kind) ∈ advance kind u v := by
      rw [← same]
      exact mem_image.mpr ⟨_,mb,rfl⟩
    obtain ⟨x,mx,hx⟩ := mem_image.mp m
    have tag := only x mx (congrArg Prod.snd hx)
    have eq : index u v x.1 = i := congrArg Prod.fst hx
    simpa [index,tag] using eq.symm
  subst u
  refine ⟨rfl,?_⟩
  have m : (j,(6:Link)) ∈ advance kind i v := by
    rw [← same]
    exact mem_image.mpr ⟨_,mt,rfl⟩
  obtain ⟨x,mx,hx⟩ := mem_image.mp m
  have eq : index i v x.1 = j := congrArg Prod.fst hx
  unfold index at eq
  split at eq
  · contradiction
  exact eq.symm



end Surface.Strips.Net.Exact
end

-- SurfaceStripDecode.lean
section




namespace Surface.Strips.Net.Exact
open Finset
set_option maxHeartbeats 5200000
set_option maxRecDepth 13000
variable {kind : Kind} {k : ℕ} {s : Finset (E k)} {A B C : ℕ}

def decodeCell (kind : Kind) (p : Finset Link) : Cell :=
  ⟨decide (6 ∈ p),decide (headA kind ∈ p),decide (headB kind ∈ p),decide (headR kind ∈ p)⟩

def decode (kind : Kind) (s : Finset (E k)) : Selection k :=
  ⟨univ.filter fun i => 0 ∈ slice s i,fun i => decodeCell kind (slice s i)⟩

def cellData (kind : Kind) (p : Finset Link) : Prop :=
  let c := decodeCell kind p
  p = lanes kind (decide (0 ∈ p)) c.l c.r c.first c.second ∧
  (p.card:ℤ) = (if 0 ∈ p then 6 else 0) + Cell.edges kind c ∧
  (countInside kind p:ℤ) = (if 0 ∈ p then 5 else 0) + Cell.cost kind c ∧
  (0 ∈ p → X ∈ (localGraph kind).supp p ∧ Y ∈ (localGraph kind).supp p) ∧
  (c.l = true → X ∈ (localGraph kind).supp p) ∧
  (c.r = true → Y ∈ (localGraph kind).supp p) ∧
  (inner kind ⊆ p → c ≠ emptyCell ∧ c ≠ through)

instance (p : Finset Link) : Decidable (cellData kind p) := by
  unfold cellData
  infer_instance

theorem cell_data {p : Finset Link} (h : Packed kind p) : cellData kind p := by
  obtain ⟨o,l,r,a,b,rfl⟩ := split_packed h
  cases kind <;> cases o <;> cases l <;> cases r <;> cases a <;> cases b <;> decide +kernel

theorem decode_recovers (h : NoTips (graph k kind) s) (i : Fin k) :
    let x := decode kind s
    slice s i = lanes kind (decide (i ∈ x.plain)) (x.split i).l (x.split i).r
      (x.split i).first (x.split i).second := by
  dsimp only
  simp only [show decide (i ∈ (decode kind s).plain) = decide (0 ∈ slice s i) by
    simp [decode]]
  exact (cell_data (packed_slice h i)).1

theorem recover {u : Finset (E k)} (hs : NoTips (graph k kind) s)
    (hu : NoTips (graph k kind) u) (same : decode kind s = decode kind u) : s = u := by
  ext ⟨i,e⟩
  have row := decode_recovers hs i
  dsimp only at row
  rw [same] at row
  have eq := row.trans (decode_recovers hu i).symm
  rw [← mem_slice,eq,mem_slice]

def hub (kind : Kind) (s : Finset (E k)) (b : Bool) :=
  decide (Sum.inl b ∈ (graph k kind).supp s)

theorem decode_valid (h : NoTips (graph k kind) s) :
    (decode kind s).valid (hub kind s false) (hub kind s true) := by
  have send (b : Bool) (i : Fin k) (m : Sum.inl b ∈ (localGraph kind).supp (slice s i)) :
      hub kind s b = true := decide_eq_true ((at_hub kind s b).mpr ⟨i,m⟩)
  constructor
  · rintro ⟨i,m⟩
    have y := (cell_data (packed_slice h i)).2.2.2.1 (mem_filter.mp m).2
    exact ⟨send false i y.1,send true i y.2⟩
  intro i
  have y := (cell_data (packed_slice h i)).2.2.2.2
  exact ⟨fun he => send false i (y.1 he),fun he => send true i (y.2.1 he)⟩

theorem edges (h : NoTips (graph k kind) s) :
    (s.card:ℤ) = Selection.edges kind (decode kind s) := by
  calc
    _ = ∑ i, ((slice s i).card:ℤ) := by rw [edge_total,Nat.cast_sum]
    _ = ∑ i, ((if 0 ∈ slice s i then (6:ℤ) else 0) + Cell.edges kind ((decode kind s).split i)) :=
      sum_congr rfl (fun i _ => (cell_data (packed_slice h i)).2.1)
    _ = _ := by
      rw [sum_add_distrib,← sum_filter,sum_const,nsmul_eq_mul,mul_comm]
      rfl

theorem private_count (h : NoTips (graph k kind) s) :
    ((∑ i, countInside kind (slice s i) : ℕ):ℤ) = Selection.cost kind (decode kind s) := by
  calc
    _ = ∑ i, (countInside kind (slice s i):ℤ) := by rw [Nat.cast_sum]
    _ = ∑ i, ((if 0 ∈ slice s i then (5:ℤ) else 0) + Cell.cost kind ((decode kind s).split i)) :=
      sum_congr rfl (fun i _ => (cell_data (packed_slice h i)).2.2.1)
    _ = _ := by
      rw [sum_add_distrib,← sum_filter,sum_const,nsmul_eq_mul,mul_comm]
      rfl

theorem vertices (h : NoTips (graph k kind) s) :
    (((graph k kind).supp s).card:ℤ) = Selection.vertices kind (decode kind s)
      (hub kind s false) (hub kind s true) := by
  have bit_eq (b : Bool) :
      ((if Sum.inl b ∈ (graph k kind).supp s then 1 else 0 : ℕ):ℤ) = bit (hub kind s b) := by
    by_cases m : Sum.inl b ∈ (graph k kind).supp s <;> simp [m,bit,hub]
  rw [vertex_total,Nat.cast_add,Nat.cast_add,private_count h,bit_eq,bit_eq]
  rfl

theorem safe (theta : (graph k kind).HasTheta A B C s) : NoTips (graph k kind) s := by
  obtain ⟨l,r,cl,cr,_,_,rfl,_⟩ := theta
  intro v one
  have hit := ((graph k kind).positive_iff (l ∪ r) v).mp (show 0 < _ by omega)
  rw [Graph.supp_union,mem_union] at hit
  rcases hit with a|b
  · have := (graph k kind).deg_mono (show l ⊆ l ∪ r from subset_union_left) v
    have := cl.regular v a
    omega
  have := (graph k kind).deg_mono (show r ⊆ l ∪ r from subset_union_right) v
  have := cr.regular v b
  omega

theorem selected (theta : (graph k kind).HasTheta A B C s)
    (short : A+B ≤ 10) (all : A+B+C = 18) :
    Selection.selected kind (decode kind s) := by
  obtain ⟨n,m⟩ := theta.sizes
  have clean := safe theta
  have he := edges clean
  have hv := vertices clean
  obtain ⟨x,y,p,q,_,tight⟩ := Selection.classify kind _ _ _ (decode_valid clean) (by omega) (by omega)
  rw [x,y] at p
  refine ⟨p,q,?_⟩
  obtain ⟨l,r,cl,cr,ll,_,e,_⟩ := theta
  obtain ⟨i,hi⟩ := short_shape cl (by omega)
  have sub : inner kind ⊆ slice s i := by
    intro d md
    have h : link i i d ∈ embed i i (inner kind) := mem_image_of_mem _ md
    rw [← hi] at h
    have h' : (i,d) ∈ l := by simpa [link] using h
    exact mem_slice.mpr (e ▸ (mem_union.mpr (Or.inl h') : (i,d) ∈ l ∪ r))
  have impossible := (cell_data (packed_slice clean i)).2.2.2.2.2.2 sub
  refine ⟨i,mem_filter.mpr ⟨mem_univ _,?_⟩⟩
  exact ((tight i).resolve_left impossible.1).resolve_right (fun h => impossible.2 h.1)

theorem upper (k : ℕ) (kind : Kind) (A B C : ℕ)
    (short : A+B ≤ 10) (all : A+B+C = 18) :
    (graph k kind).copies A B C ≤ Selection.copies kind k := by
  have : Finite (Selection k) := Finite.of_injective
    (fun x : Selection k => (x.plain,x.split))
    (by rintro ⟨p,x⟩ ⟨q,y⟩ h;simpa using h)
  let f : {s : Finset (E k) // (graph k kind).HasTheta A B C s} →
      {x : Selection k // Selection.selected kind x} :=
    fun s => ⟨decode kind s.val,selected s.property short all⟩
  have inj : Function.Injective f := by
    intro a b same
    exact Subtype.ext (recover (safe a.property) (safe b.property) (congrArg Subtype.val same))
  have count := Nat.card_le_card_of_injective f inj
  unfold Graph.copies Selection.copies
  omega



end Surface.Strips.Net.Exact
end

-- SurfaceStripGraphCounts.lean
section



namespace Surface.Strips.Net.Exact
open Finset
set_option maxHeartbeats 1400000

def carrier {kind : Kind} {k : ℕ} : Code kind k → Finset (E k)
  | .inl p => embed p.1 p.2 univ
  | .inr p => advance kind p.val.1 p.val.2

theorem carrier_inj {kind : Kind} {k : ℕ} :
    Function.Injective (@carrier kind k) := by
  intro a b h
  rcases a with x|x <;> rcases b with y|y
  · obtain ⟨a,b⟩ := unique_indices x.1 x.2 y.1 y.2 h
    exact congrArg Sum.inl (Prod.ext a b)
  · exact False.elim (different kind y.property.2 _ _ _ _ h)
  · exact False.elim (different kind x.property.2 _ _ _ _ h.symm)
  obtain ⟨a,b⟩ := unique_advance x.property.2 x.property.1 h
  exact congrArg Sum.inr (Subtype.ext (Prod.ext a b))

theorem lower (k : ℕ) (kind : Kind) (A B C : ℕ)
    (H : (arcA kind).card = A ∧ (inner kind).card = A+B ∧ (flankA kind).card = A+C ∧
          A+B+C=18) :
    Selection.copies kind k ≤ (graph k kind).copies A B C := by
  have ok (p : Code kind k) : (graph k kind).HasTheta A B C (carrier p) := by
    rcases p with x|x
    · exact built kind _ _ H
    exact alternate kind x.property.1 x.property.2 H
  let f : Code kind k → {p : Finset (E k) // (graph k kind).HasTheta A B C p} :=
    fun p => ⟨carrier p,ok p⟩
  have inj : Function.Injective f := fun _ _ eq => carrier_inj (congrArg Subtype.val eq)
  have h := Nat.card_le_card_of_injective f inj
  rw [Nat.card_eq_fintype_card (α:=Code kind k)] at h
  rw [Selection.copies_exact,← code_count,Graph.copies]
  exact_mod_cast h

theorem exact_count (k : ℕ) (kind : Kind) (A B C : ℕ)
    (short : A+B ≤ 10)
    (H : (arcA kind).card = A ∧ (inner kind).card = A+B ∧ (flankA kind).card = A+C ∧
          A+B+C=18) :
    (graph k kind).copies A B C =
      if kind = .q then (k:ℤ)^2 else (k:ℤ)*(2*k-1) := by
  rw [← Selection.copies_exact]
  exact le_antisymm (upper k kind A B C short H.2.2.2) (lower k kind A B C H)

theorem exact_rows (k : ℕ) (kind : Kind) :
    (graph k kind).copies 2 8 8 = 0 ∧
    (graph k kind).copies 2 6 10 = (if kind = .t then (k:ℤ)*(2*k-1) else 0) ∧
    (graph k kind).copies 4 6 8 = (if kind = .r then (k:ℤ)*(2*k-1) else 0) ∧
    (graph k kind).copies 4 4 10 = (if kind = .q then (k:ℤ)^2 else 0) := by
  obtain ⟨s,t,r,q⟩ := no_other k kind
  refine ⟨s,?_⟩
  cases kind with
  | q =>
    exact ⟨t (by decide),r (by decide),exact_count k .q 4 4 10 (by decide) (by decide +kernel)⟩
  | t =>
    exact ⟨exact_count k .t 2 6 10 (by decide) (by decide +kernel),r (by decide),q (by decide)⟩
  | r =>
    exact ⟨t (by decide),exact_count k .r 4 6 8 (by decide) (by decide +kernel),q (by decide)⟩




end Surface.Strips.Net.Exact
end

-- SurfaceStripSpherical.lean
section





namespace Surface.Strips.Net.Links
open Graph.Polygonal Region Examples

/-- Stats do not depend on the choice of face labelling or rotation on
a fixed graph with a fixed number of faces. This allows transport of
the count proof to the explicit one-link cellular map. -/
theorem transfer {k : ℕ} [NeZero k] {kind : Kind} {d : Stats}
    {W : (graph k kind).Polygonal (Fin k × Fin 3)}
    (h : W.statistics = d) (chi : d.χ = 2) : d ∈ Examples.spherical 16 := by
  let C := cells k kind
  have eq : C.map.statistics = d := h
  exact ⟨eq ▸ C.map.regular_realizes (sparse k kind) (occupied kind) C.regularMap,chi⟩

theorem transfer_stats {k : ℕ} [NeZero k] {kind : Kind}
    {W : (graph k kind).Polygonal (Fin k × Fin 3)}
    (h : W.statistics = stats kind k) : stats kind k ∈ Examples.spherical 16 := by
  refine transfer (W:=W) h ?_
  rw [stats_exact]
  cases kind <;> rfl


end Surface.Strips.Net.Links
end

-- SurfaceStripRealization.lean
section



namespace Surface.Strips.Net.Exact
open Graph.Polygonal Region

theorem statistics (k : ℕ) [NeZero k] (kind : Kind) :
    (Links.cells k kind).map.statistics = Strips.stats kind k := by
  obtain ⟨s,t,r,q⟩ := exact_rows k kind
  rw [stats_exact]
  unfold Graph.Polygonal.statistics
  rw [s,t,r,q]
  cases kind <;>
    simp [V,E,Hub,Link,Fintype.card_sum,Fintype.card_prod,stripQ,stripT,stripR] <;>
    split_ands <;> ring

theorem spherical (k : ℕ) (hk : 1 ≤ k) (kind : Kind) :
    Strips.stats kind k ∈ Examples.spherical 16 := by
  have : NeZero k := ⟨by omega⟩
  exact Links.transfer_stats (W:=(Links.cells k kind).map) (statistics k kind)

theorem concrete_region {α A B C J : ℝ} :
    (∀ d ∈ Graph.Flags.counts 16, Bound α A B C J d) ↔ Surface.Region.Admissible α A B C J := by
  constructor
  · exact fun hu => (Examples.sphere_signed_from_strips spherical).mp
      (fun d m => hu d (Graph.Flags.regular_to_flags m.1))
  exact fun rates d m => sufficient
    (realized_envelope d (Graph.Flags.flags_to_general m)) rates




end Surface.Strips.Net.Exact
end

-- SurfaceAffine.lean
section

namespace Surface.Region
set_option maxHeartbeats 1000000

/-- Any affine function of the size parameter is eventually larger
than a negative coefficient times a function growing at least quadratically. -/
theorem affine_forces_sign (w u b : ℝ) (f : ℕ → ℝ)
    (lo : ∀ k : ℕ, 1 ≤ k → (k:ℝ)^2 ≤ f k)
    (ineq : ∀ k : ℕ, 1 ≤ k → w+u*k ≤ b*f k) : 0 ≤ b := by
  apply many_forces_sign ((15-u+|w|)/6) b f lo
  intro k h
  have n : (1:ℝ) ≤ k := by exact_mod_cast h
  have prod := mul_nonneg (show 0 ≤ 6+|w| by positivity) (sub_nonneg.mpr n)
  linarith only [prod,neg_abs_le w,ineq k h]

/-- The three quadratic families separately force nonnegative signs,
even with arbitrary real linear coefficients and an additive constant. -/
theorem general_signs {S : Set Stats} (all : Contains S)
    (N M X D A B C J : ℝ)
    (h : ∀ d ∈ S, N*d.n+M*d.m+X*d.χ+D ≤ A*d.s+B*d.t+C*d.r+J*d.q) :
    0 ≤ B ∧ 0 ≤ C ∧ 0 ≤ J := by
  obtain ⟨_,_,_,_,strips⟩ := all
  have lo : ∀ k : ℕ, 1 ≤ k → (k:ℝ)^2 ≤ (k:ℝ)*(2*k-1) := by
    intro k ok
    have a : (1:ℝ) ≤ k := by exact_mod_cast ok
    nlinarith
  refine ⟨?_,?_,?_⟩
  · apply affine_forces_sign (2*N+2*X+D) (15*N+18*M) B _ lo
    intro k ok
    have v := h _ (strips k ok).2.1
    simp [stripT] at v
    linarith only [v]
  · apply affine_forces_sign (2*N+2*X+D) (15*N+18*M) C _ lo
    intro k ok
    have v := h _ (strips k ok).2.2
    simp [stripR] at v
    linarith only [v]
  apply affine_forces_sign (2*N+2*X+D) (15*N+18*M) J (fun k => (k:ℝ)^2) (fun _ _ => le_rfl)
  intro k ok
  have v := h _ (strips k ok).1
  simp [stripQ] at v
  linarith only [v]


end Surface.Region

namespace Surface.Graph.Flags
open Region

theorem all_signs (N M X D A B C J : ℝ)
    (h : ∀ d ∈ counts 16, N*d.n+M*d.m+X*d.χ+D ≤ A*d.s+B*d.t+C*d.r+J*d.q) :
    0 ≤ B ∧ 0 ≤ C ∧ 0 ≤ J := by
  have examples : Contains (counts 16) :=
    Strips.supplies _ (regular_to_flags Examples.sphere_prism.1)
      (regular_to_flags Examples.sphere_dodecahedron.1)
      (regular_to_flags Examples.sphere_truncated.1)
      (regular_to_flags Examples.sphere_polar16.1)
      (fun k hk family => regular_to_flags (Strips.Net.Exact.spherical k hk family).1)
  exact general_signs examples N M X D A B C J h


end Surface.Graph.Flags







end

-- SurfaceBipartite.lean
section



namespace Surface.Graph.Flags
open Finset Region Polygonal
set_option maxHeartbeats 960000
def colored (k : ℕ) : Set Stats := {d |
  ∃ (X Y Z U : Type) (_ : DecidableEq X) (_ : DecidableEq Y) (_ : DecidableEq Z)
    (_ : DecidableEq U) (_ : Fintype X) (_ : Fintype Y) (_ : Fintype Z) (_ : Fintype U)
    (D : Graph X Y) (M : D.Flags Z U), D.OneCycle k ∧ D.Bipartite ∧ M.map.statistics = d}

theorem colored_subset {k : ℕ} : colored k ⊆ counts k := by
  rintro d ⟨X,Y,Z,U,dx,dy,dz,du,fx,fy,fz,fu,D,M,H,_,eq⟩
  exact ⟨X,Y,Z,U,dx,dy,dz,du,fx,fy,fz,fu,D,M,H,eq⟩

variable {V E F : Type} [DecidableEq V] [DecidableEq E] [DecidableEq F]
  [Fintype V] [Fintype E] [Fintype F] {G : Graph V E} (P : G.Polygonal F)

theorem colored_member {k : ℕ} (H : G.Sparse k) (occupied : G.supp univ = univ)
    (reg : P.RegularMap) (b : G.Bipartite) : P.statistics ∈ colored k :=
  ⟨V,E,F,P.Flag,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,
    inferInstance,inferInstance,inferInstance,G,P.flags reg occupied,H.oneCycle,b,rfl⟩

include P in
theorem colored17 (H : G.Sparse 17) (occupied : G.supp univ = univ)
    (reg : P.RegularMap) (b : G.Bipartite) :
    (⟨Fintype.card V,Fintype.card E,(Fintype.card V : ℤ)-Fintype.card E+Fintype.card F,
      0,0,0,0⟩ : Stats) ∈ colored 17 := by
  have h := colored_member P H occupied reg b
  unfold statistics at h
  rw [noCopies H (by decide : 2+8+8 ≤ 17+1),noCopies H (by decide : 2+6+10 ≤ 17+1),
    noCopies H (by decide : 4+6+8 ≤ 17+1),noCopies H (by decide : 4+4+10 ≤ 17+1)] at h
  exact h

namespace Color
set_option maxHeartbeats 2800000
set_option maxRecDepth 25000
open Band Band.Check

def bandColor (v : Fin 120) := Nat.testBit 0x69696969a5a5a5a55617a17a17a17a v.val

theorem period : (block.graph valid).Bipartite :=
  ⟨bandColor,by decide +kernel⟩

def poleColor (v : Fin 140) := Nat.testBit 0x5aaa5555aaaa55aa55a583fe003ff00fe0e v.val

theorem pole : (Examples.Polar.data.graph Examples.Polar.valid).Bipartite :=
  ⟨poleColor,by decide +kernel⟩

theorem arbitrary_band (L : Plan (Fin 120) (Fin 148) (Fin 28)) (h : L.Valid)
    (sum : ∑ v, L.width v = 14) (H : (L.finiteGraph h).Sparse 17) (b : (L.graph h).Bipartite)
    {k : ℕ} (hk : 2 ≤ k) : Band.data k ∈ colored 17 := by
  have bound : ∑ e, L.rise e = 14 := by
    have u : (window L.rise 0).card = 14 := by rw [← h.2.2.2.2.1,h.2.2.2.2.2.1]
    simpa [card_window] using u
  have bp : (L.strip h).Bipartite := ((L.graph h).project L.delta).bipartite b
  have ret := colored17 (L.cells h hk).map (L.local_sparse h H)
    ((L.strip h).slice_occupied (window L.rise k)) (L.cells h hk).regularMap
    (bp.slice (window L.rise k))
  rw [Fintype.card_coe,Fintype.card_coe,L.support h hk,card_window,card_window,bound,sum] at ret
  simp only [Table.Face,Fintype.card_sum,Fintype.card_prod,Fintype.card_bool,Fintype.card_fin] at ret
  push_cast at ret
  have chi : 120*(k:ℤ)+14-(148*k+14)+(2+k*28) = 2 := by ring
  rw [chi] at ret
  exact ret

theorem bands (k : ℕ) (hk : 2 ≤ k) : Band.data k ∈ colored 17 :=
  arbitrary_band block valid width sparse period hk

theorem polar_point : Surface.Region.polar ∈ colored 17 := by
  have H := Examples.Polar.book.sparse (k := 17) (g := 10) (by decide)
    Examples.Polar.search Examples.Polar.girth Examples.Polar.pairs
  have eq : (⟨Fintype.card (Fin 140),Fintype.card (Fin 170),
      (Fintype.card (Fin 140):ℤ)-Fintype.card (Fin 170)+Fintype.card (Fin 32),0,0,0,0⟩ : Stats) =
      Surface.Region.polar := by simp [Surface.Region.polar]
  rw [← eq]
  exact colored17 (Examples.Polar.data.map Examples.Polar.valid) H
    (Examples.Polar.data.occupied Examples.Polar.valid)
    (Examples.Polar.data.regularMap Examples.Polar.valid Examples.Polar.cubic) pole

end Color

/-- The Euler coefficient is best possible even for bipartite maps with Euler characteristic two. -/
theorem colored_euler :
    (∀ d ∈ colored 17, 30*d.m+40*d.χ ≤ 37*d.n) ∧
    ∀ c : ℝ, (∀ d ∈ colored 17, d.χ = 2 → 30*(d.m:ℝ)+c*d.χ ≤ 37*d.n) → c ≤ 40 := by
  refine ⟨fun d m => euler_sharp.1 d (colored_subset m),?_⟩
  intro c h
  have ht := h polar Color.polar_point rfl
  norm_num [polar] at ht
  linarith only [ht]

/-- Bipartite Euler-two witnesses with no counted copies, arbitrarily large,
ruling out every smaller leading coefficient, even with an additive constant. -/
theorem colored_slope (c b : ℝ) (small : c < 37/30) (N : ℕ) :
    ∃ d ∈ colored 17, d.χ = 2 ∧ N < d.n ∧
      d.s = 0 ∧ d.t = 0 ∧ d.r = 0 ∧ d.q = 0 ∧ c*d.n + b < (d.m:ℝ) := by
  have pos : 0 < 148-120*c := by linarith
  obtain ⟨k,hk⟩ := exists_nat_gt (max (max (2:ℝ) N) ((14*c+b-14)/(148-120*c)))
  obtain ⟨aa,u⟩ := max_lt_iff.mp hk
  obtain ⟨t,n⟩ := max_lt_iff.mp aa
  have two : 2 ≤ k := by exact_mod_cast t.le
  have big : N < k := by exact_mod_cast n
  refine ⟨Band.data k,Color.bands k two,rfl,?_,rfl,rfl,rfl,rfl,?_⟩
  · simp only [Band.data]
    omega
  have pay := (div_lt_iff₀ pos).mp u
  simp only [Band.data]
  push_cast
  linarith only [pay]







end Surface.Graph.Flags





end

-- SurfaceQuotient.lean
section


namespace Surface.Band.Plan
open Finset
set_option maxHeartbeats 940000
variable {V E F X : Type} [DecidableEq V] [DecidableEq E] [DecidableEq F]
  [Fintype V] [Fintype E] [Fintype F] (L : Plan V E F) (h : L.Valid)

theorem all_levels (z : C) : ∃ n : ℕ, n < 5 ∧ reduce n = z := by
  refine ⟨z.val,ZMod.val_lt z,?_⟩
  simp [reduce]

theorem full_window [DecidableEq X] [Fintype X] (w : X → ℕ) :
    (window w 5).image (deck 0) = univ := by
  apply eq_univ_of_forall
  rintro ⟨z,v⟩
  obtain ⟨n,b,rfl⟩ := all_levels z
  refine mem_image.mpr ⟨(n,v),mem_window.mpr ?_,?_⟩
  · dsimp only
    omega
  simp [deck]

omit [DecidableEq F] [Fintype V] in
theorem closed_connected : (L.finiteGraph h).Joined univ := by
  have m := (L.liftAt h 0).joined (L.connected h (by decide : 2 ≤ 5))
  change (L.finiteGraph h).Joined ((window L.rise 5).image (deck 0)) at m
  rw [full_window] at m
  exact m

omit [DecidableEq F] [Fintype F] in
theorem closed_support : (L.finiteGraph h).supp univ = univ := by
  have m := (L.liftAt h 0).support (window L.rise 5)
  change (L.finiteGraph h).supp ((window L.rise 5).image (deck 0)) =
    ((L.strip h).supp (window L.rise 5)).image (deck 0) at m
  rw [L.support h (by decide : 2 ≤ 5),full_window,full_window] at m
  exact m

omit [DecidableEq F] [Fintype V] [Fintype F] in
theorem closed_low (v : C × V) : (L.finiteGraph h).deg univ v ≤ 3 := by
  have le := ((L.graph h).project fun e v => reduce (L.delta e v)).cap univ v
  change (L.finiteGraph h).deg univ v ≤ ((L.graph h).edgeStar univ v.2).card at le
  rw [L.edges_at] at le
  exact le.trans (h.2.1 v.2).2.1

omit [DecidableEq F] [Fintype V] [Fintype F] in
include h in
theorem incident_both (e : C × E) :
    e ∈ L.orbit (e.1,L.near e.2) ∧ e ∈ L.orbit (e.1+reduce (L.rise e.2),L.far e.2) := by
  have x := (h.1 e.2).2.2.2.2.2.2
  refine ⟨mem_image.mpr ⟨_,x.1,?_⟩,mem_image.mpr ⟨_,x.2,?_⟩⟩ <;> simp [deck]

omit [DecidableEq F] [Fintype V] [Fintype F] in
include h in
theorem different_faces (e : C × E) :
    (e.1,L.near e.2) ≠ (e.1+reduce (L.rise e.2),L.far e.2) := by
  intro eq
  have hh := (h.1 e.2).2.2.2.2
  have small := hh.1
  have z : reduce (L.rise e.2) = 0 := by
    have a := (Prod.mk.inj eq).1
    exact add_left_cancel (a.symm.trans (add_zero e.1).symm)
  have same := (Prod.mk.inj eq).2
  have ne : L.rise e.2 ≠ 0 := fun a => hh.2.1 a same
  rcases (by omega : L.rise e.2 = 1 ∨ L.rise e.2 = 2) with a|a <;> rw [a] at z
  · exact (by decide +kernel : reduce (1:ℕ) ≠ 0) z
  exact (by decide +kernel : reduce (2:ℕ) ≠ 0) z

omit [Fintype V] in
include h in
theorem closed_two (e : C × E) :
    (univ.filter fun i => e ∈ L.orbit i).card = 2 := by
  have eq : (univ.filter fun i => e ∈ L.orbit i) =
      {(e.1,L.near e.2),(e.1+reduce (L.rise e.2),L.far e.2)} := by
    ext i
    simp only [mem_filter,mem_univ,true_and,mem_insert,mem_singleton]
    refine ⟨L.incident_orbit h,?_⟩
    rintro (rfl|rfl)
    · exact (L.incident_both h e).1
    exact (L.incident_both h e).2
  rw [eq]
  simp [L.different_faces h e]

omit [DecidableEq F] [Fintype V] [Fintype E] [Fintype F] in
theorem same_degree (ok : ∀ f, L.goodOrbit f) (i : C × F) :
    (L.orbit i).card = (L.row i.2).card := by
  apply card_image_iff.mpr
  intro e he t ht same
  have ep := congrArg Prod.snd same
  exact (card_image_iff.mp (ok i.2).2.1) he ht ep

def quotient (ok : ∀ f, L.goodOrbit f) (different : Fintype.card E ≠ Fintype.card V) :
    (L.finiteGraph h).Cells (C × F) where
  rim := L.orbit
  connected := L.closed_connected h
  proper := by
    intro c
    have eq := c.card
    rw [L.closed_support h,card_univ,card_univ,Fintype.card_prod,Fintype.card_prod] at eq
    exact different ((Nat.eq_of_mul_eq_mul_left Fintype.card_pos eq).symm)
  regular := L.orbit_valid h ok
  occupied := L.closed_two h
  subcubic := L.closed_low h
  size i := by
    rw [L.same_degree ok]
    exact ⟨(h.2.2.1 i.2).2.1,(h.2.2.1 i.2).2.2.1⟩


end Surface.Band.Plan
end

-- SurfaceOrientation.lean
section


namespace Surface.Graph.Cells
open Finset
variable {V E F : Type} [DecidableEq V] [DecidableEq E] [DecidableEq F]
  [Fintype E] [Fintype F] {G : Graph V E}

/-- For each occurrence in a simple face choose the source of the directed
side. Every face has one outgoing side at each corner, and each edge is
traversed in the opposite direction by its other incident face. -/
def Oriented (P : G.Cells F) : Prop :=
  ∃ src : F → E → V,
    (∀ i e, e ∈ P.rim i → src i e ∈ G.ends e) ∧
    (∀ i, (P.rim i).image (src i) = G.supp (P.rim i)) ∧
    (∀ i j e, i ≠ j → e ∈ P.rim i → e ∈ P.rim j → src i e ≠ src j e)
end Surface.Graph.Cells

namespace Surface.Band.Plan
open Finset
set_option maxHeartbeats 1350000
variable {V E F : Type} [DecidableEq V] [DecidableEq E] [DecidableEq F]
  [Fintype V] [Fintype E] [Fintype F] (L : Plan V E F) (h : L.Valid) (mark : E → Bool)

def launch (i : C × F) (e : C × E) :=
  if decide (i = (e.1,L.near e.2)) = mark e.2 then L.x e.2 else L.y e.2

def origin (i : C × F) (e : C × E) :=
  Graph.translated (fun d v => reduce (L.delta d v)) e (L.launch mark i e)

def turns (f : F) : Prop :=
  ((L.row f).image (L.launch mark (0,f) ∘ deck 0)).card = (L.row f).card

instance (f : F) : Decidable (L.turns mark f) := by unfold turns; infer_instance

omit [DecidableEq V] [DecidableEq E] [Fintype V] [Fintype E] [Fintype F] in
theorem periodic_launch (z : C) (f : F) :
    L.launch mark (z,f) ∘ deck z = L.launch mark (0,f) ∘ deck 0 := by
  funext e
  simp [launch,deck,Prod.mk.injEq]
  have key : decide (reduce e.1 = 0) = decide (0 = reduce e.1) := by
    by_cases h0 : reduce e.1 = 0
    · simp [h0]
    simp [h0,Ne.symm h0]
  rw [key]

omit [Fintype V] [Fintype F] in
theorem source_in (i : C × F) (e : C × E) :
    L.origin mark i e ∈ (L.finiteGraph h).ends e := by
  apply mem_image_of_mem
  change L.launch mark i e ∈ L.nodes e.2
  unfold launch
  split <;> simp [nodes]

omit [Fintype V] [Fintype F] in
theorem all_starts (ok : ∀ f, L.goodOrbit f) (cert : ∀ f, L.turns mark f) (i : C × F) :
    (L.orbit i).image (L.origin mark i) = (L.finiteGraph h).supp (L.orbit i) := by
  apply eq_of_subset_of_card_le
  · intro v m
    obtain ⟨e,me,rfl⟩ := mem_image.mp m
    exact ((L.finiteGraph h).mem_supp _ _).mpr ⟨e,me,L.source_in h mark i e⟩
  rw [(L.orbit_valid h ok i).card,L.same_degree ok]
  have low := card_image_le (s := (L.orbit i).image (L.origin mark i)) (f := Prod.snd)
  rw [image_image] at low
  change ((L.orbit i).image (L.launch mark i)).card ≤ _ at low
  obtain ⟨z,f⟩ := i
  rw [orbit,image_image,L.periodic_launch] at low
  have eq := cert f
  unfold turns at eq
  exact eq.symm.le.trans low

omit [Fintype V] [Fintype F] in
include h in
theorem opposing (i j : C × F) (e : C × E) (ne : i ≠ j)
    (m : e ∈ L.orbit i) (n : e ∈ L.orbit j) :
    L.origin mark i e ≠ L.origin mark j e := by
  intro bad
  have eq : L.launch mark i e = L.launch mark j e := congrArg Prod.snd bad
  have diff := (h.1 e.2).1
  rcases L.incident_orbit h m with rfl|rfl <;>
    rcases L.incident_orbit h n with rfl|rfl
  · contradiction
  · have lt := decide_eq_false (Ne.symm ne)
    unfold launch at eq
    rw [lt] at eq
    cases tag : mark e.2 <;> simp [tag,diff,Ne.symm diff] at eq
  · have lt := decide_eq_false ne
    unfold launch at eq
    rw [lt] at eq
    cases tag : mark e.2 <;> simp [tag,diff,Ne.symm diff] at eq
  contradiction

theorem oriented_quotient (ok : ∀ f, L.goodOrbit f) (different : Fintype.card E ≠ Fintype.card V)
    (cert : ∀ f, L.turns mark f) : (L.quotient h ok different).Oriented :=
  ⟨L.origin mark,fun i e _ => L.source_in h mark i e,L.all_starts h mark ok cert,L.opposing h mark⟩


end Surface.Band.Plan

namespace Surface.Band.Check
open Surface.Graph Region
set_option maxHeartbeats 3300000
set_option maxRecDepth 26000

def mark (e : Fin 148) := Nat.testBit 0x9800808080808080e305c4e271389c4e2713a e.val
theorem orientation_data : ∀ f, block.turns mark f := by decide +kernel
theorem different : Fintype.card (Fin 148) ≠ Fintype.card (Fin 120) := by simp

/-- A finite oriented map with 600 vertices, 740 edges and 140 faces.
The Euler characteristic is zero, and the sharp slope is attained exactly. -/
theorem toroidal :
    (block.quotient valid good different).Oriented ∧
    (⟨600,740,0,0,0,0,0⟩ : Stats) ∈ Graph.Flags.colored 17 ∧
    30*740 = 37*600 := by
  have col := ((block.graph valid).project fun e v => Plan.reduce (block.delta e v)).bipartite
    Graph.Flags.Color.period
  let C := block.quotient valid good different
  have h := Graph.Flags.colored17 C.map sparse (block.closed_support valid) C.regularMap col
  refine ⟨block.oriented_quotient valid mark good different orientation_data,?_,by decide⟩
  simpa [Plan.C,Fintype.card_prod,ZMod.card] using h



end Surface.Band.Check
end

-- SurfaceStripColor.lean
section



namespace Surface.Strips.Net
open Finset
set_option maxHeartbeats 1500000
variable {k : ℕ}

/-- Both hubs are assigned color false, as the full lanes are even. -/
def colorMask : Kind → ℕ
  | .q => 0x5b95
  | .t => 0x5795
  | .r => 0x2975

def localColor (kind : Kind) : Spot → Bool
  | .inl _ => false
  | .inr v => Nat.testBit (colorMask kind) v.val

def paint (kind : Kind) : V k → Bool
  | .inl _ => false
  | .inr p => Nat.testBit (colorMask kind) p.2.val

theorem colored_lanes (kind : Kind) : ∀ e, (ends kind e).image (localColor kind) = univ := by
  cases kind <;> decide +kernel

theorem bipartite (k : ℕ) (kind : Kind) : (graph k kind).Bipartite := by
  refine ⟨paint kind,?_⟩
  rintro ⟨i,e⟩
  change ((ends kind e).image (place i)).image (paint kind) = univ
  have eq : paint kind ∘ place i = localColor kind := by
    funext v
    cases v <;> rfl
  rw [image_image,eq,colored_lanes]

theorem girth (kind : Kind) {s : Finset (E k)} (c : (graph k kind).Circuit s) :
    8 ≤ s.card := by
  by_contra! h
  obtain ⟨i,rfl⟩ := short_shape c (by omega)
  rw [embed_card] at h
  have low : 8 ≤ (inner kind).card := by cases kind <;> decide +kernel
  omega

theorem colored_strip (k : ℕ) (hk : 1 ≤ k) (kind : Kind) :
    Strips.stats kind k ∈ Graph.Flags.colored 16 ∧ (Strips.stats kind k).χ = 2 := by
  have : NeZero k := ⟨by omega⟩
  let C := Links.cells k kind
  have reg := C.regularMap
  have b := bipartite k kind
  have o : (graph k kind).supp univ = univ := occupied kind
  refine ⟨?_,(Exact.spherical k hk kind).2⟩
  rw [← Exact.statistics k kind]
  exact Graph.Flags.colored_member C.map (sparse k kind) o reg b




end Surface.Strips.Net
end

-- SurfaceConclusions.lean
section




namespace Surface.Graph.Flags
open Region
variable {V E F D : Type} [DecidableEq V] [DecidableEq E] [DecidableEq F]
  [DecidableEq D] [Fintype V] [Fintype E] [Fintype F] [Fintype D]
  {G : Graph V E} (M : G.Flags F D)

include M in
/-- Three zero counts already suffice. There is no condition on the fourth count. -/
theorem three_zero (H : G.OneCycle 16) (s : G.copies 2 8 8 = 0)
    (t : G.copies 2 6 10 = 0) (r : G.copies 4 6 8 = 0) :
    30*(Fintype.card E : ℤ)+40*((Fintype.card V : ℤ)-Fintype.card E+Fintype.card F)
      ≤ 37*(Fintype.card V : ℤ) := by
  have h := M.map.q_free H.sparse M.occupied_vertices
  rw [s,t,r] at h
  omega

theorem endpoint_iff {A B C J : ℝ} :
    (∀ d ∈ counts 16, Bound 4 A B C J d) ↔ 1 ≤ A ∧ 5/6 ≤ B ∧ 1/3 ≤ C ∧ 0 ≤ J := by
  rw [Strips.Net.Exact.concrete_region]
  norm_num [Surface.Region.Admissible,max_def]

theorem fourth_optimal {J : ℝ} :
    (∀ d ∈ counts 16, Bound 4 1 (5/6) (1/3) J d) ↔ 0 ≤ J := by
  rw [endpoint_iff]
  simp

theorem minima {α : ℝ} :
    (∀ d ∈ counts 16, Bound α 1 (max 0 (3/2-α/6)) (max 0 (3-2*α/3)) 0 d) ↔ 4 ≤ α := by
  rw [Strips.Net.Exact.concrete_region]
  simp [Surface.Region.Admissible]

theorem between {α : ℝ} (lo : 4 ≤ α) (hi : α ≤ 9/2) :
    ∀ d ∈ counts 16, Bound α 1 (3/2-α/6) (3-2*α/3) 0 d := by
  apply Strips.Net.Exact.concrete_region.mpr
  exact ⟨lo,le_rfl,max_le (by linarith) le_rfl,max_le (by linarith) le_rfl,le_rfl⟩

/-- The witnesses used to prove necessity all have a positive number
of vertices and Euler characteristic two. -/
def positiveSpheres : Set Stats := {d | d ∈ counts 16 ∧ 0 < d.n ∧ d.χ = 2}

theorem positive_examples : Contains positiveSpheres := by
  refine Strips.supplies positiveSpheres
    ⟨regular_to_flags Examples.sphere_prism.1,by decide,rfl⟩
    ⟨regular_to_flags Examples.sphere_dodecahedron.1,by decide,rfl⟩
    ⟨regular_to_flags Examples.sphere_truncated.1,by decide,rfl⟩
    ⟨regular_to_flags Examples.sphere_polar16.1,by decide,rfl⟩ ?_
  intro k hk family
  have member := Strips.Net.Exact.spherical k hk family
  refine ⟨regular_to_flags member.1,?_,member.2⟩
  rw [Strips.stats_exact]
  cases family <;> change 0 < 15*(k:ℤ)+2 <;> omega

/-- The full signed region is already forced by nonempty Euler-two maps. -/
theorem positive_euler_two {α A B C J : ℝ} :
    (∀ d ∈ counts 16, 0 < d.n → d.χ = 2 → Bound α A B C J d) ↔
      Surface.Region.Admissible α A B C J := by
  constructor
  · exact fun h => necessary positive_examples (fun d m => h d m.1 m.2.1 m.2.2)
  exact fun r d m _ _ => Strips.Net.Exact.concrete_region.mpr r d m

/-- The same characterization with a positive-size convention for connected graphs. -/
theorem positive_region {α A B C J : ℝ} :
    (∀ d ∈ counts 16, 0 < d.n → Bound α A B C J d) ↔
      Surface.Region.Admissible α A B C J := by
  constructor
  · exact fun h => positive_euler_two.mp (fun d m n _ => h d m n)
  exact fun r d m _ => Strips.Net.Exact.concrete_region.mpr r d m

theorem positive_signs (N M X D A B C J : ℝ)
    (h : ∀ d ∈ counts 16, 0 < d.n → d.χ = 2 →
       N*d.n+M*d.m+X*d.χ+D ≤ A*d.s+B*d.t+C*d.r+J*d.q) :
    0 ≤ B ∧ 0 ≤ C ∧ 0 ≤ J :=
  general_signs positive_examples N M X D A B C J (fun d m => h d m.1 m.2.1 m.2.2)














end Surface.Graph.Flags
end

-- SurfaceColoredRegion.lean
section



/-!
The sharp signed obstruction already occurs among nonempty bipartite
maps of Euler characteristic two. Every color certificate is verified
on the actual graph, without appealing to surface classification.
-/
namespace Surface.Layout
open Finset Surface.Graph Region
set_option maxHeartbeats 900000
variable {V E F I : Type} [DecidableEq V] [DecidableEq E] [DecidableEq F] [DecidableEq I]
  [Fintype V] [Fintype E] [Fintype F] [Fintype I] (L : Layout V E F I)

omit [DecidableEq I] in
theorem colored_certificate (h : L.Valid) (cubic : ∀ v, (L.star v).card ≤ 3) {d : Stats}
    (H : (L.graph h).Sparse 16) (search : ∀ e, (L.catalogue h).verify 14 e = true)
    (paint : (L.graph h).Bipartite)
    (nv : (Fintype.card V : ℤ) = d.n) (me : (Fintype.card E : ℤ) = d.m)
    (chi : (Fintype.card V : ℤ)-Fintype.card E+Fintype.card F = d.χ)
    (tight : 180*d.m+240*d.χ = 222*d.n+6*d.s+5*d.t+2*d.r)
    (q0 : d.q = 0)
    (s : (((L.catalogue h).carriers 2 8 8).card:ℤ) = d.s)
    (t : (((L.catalogue h).carriers 2 6 10).card:ℤ) = d.t)
    (r : (((L.catalogue h).carriers 4 6 8).card:ℤ) = d.r)
    (q : (((L.catalogue h).carriers 4 4 10).card:ℤ) = d.q) :
    d ∈ Graph.Flags.colored 16 := by
  rw [← L.certified_stats h (d := d) H search le_rfl nv me chi tight q0 s t r q]
  exact Graph.Flags.colored_member (L.map h) H (L.occupied h) (L.regularMap h cubic) paint

end Surface.Layout

namespace Surface.Examples.Prism
open Region
set_option maxRecDepth 25000
set_option maxHeartbeats 2500000

theorem two_colored : (data.graph valid).Bipartite :=
  ⟨fun v => Nat.testBit 0x495b78 v.val,by decide +kernel⟩

theorem colored_point : prism ∈ Graph.Flags.colored 16 := by
  have H := book.sparse (k := 16) (g := 8) (by decide) search girth pairs
  refine data.colored_certificate valid cubic H search two_colored (by decide) (by decide) (by decide)
    (by decide) (by decide) ?_ ?_ ?_ ?_
  · exact congrArg (fun x : ℕ => (x:ℤ)) s
  · exact congrArg (fun x : ℕ => (x:ℤ)) t
  · exact congrArg (fun x : ℕ => (x:ℤ)) r
  · exact congrArg (fun x : ℕ => (x:ℤ)) q

end Surface.Examples.Prism

namespace Surface.Examples.Dodecahedron
open Region
set_option maxRecDepth 25000
set_option maxHeartbeats 2500000

theorem two_colored : (data.graph valid).Bipartite :=
  ⟨fun v => Nat.testBit 0x3fffffff00000 v.val,by decide +kernel⟩

theorem colored_point : dodecahedron ∈ Graph.Flags.colored 16 := by
  have H := book.sparse (k := 16) (g := 8) (by decide) search girth pairs
  refine data.colored_certificate valid cubic H search two_colored (by decide) (by decide) (by decide)
    (by decide) (by decide) ?_ ?_ ?_ ?_
  · exact congrArg (fun x : ℕ => (x:ℤ)) s
  · exact congrArg (fun x : ℕ => (x:ℤ)) t
  · exact congrArg (fun x : ℕ => (x:ℤ)) r
  · exact congrArg (fun x : ℕ => (x:ℤ)) q

end Surface.Examples.Dodecahedron

namespace Surface.Examples.Truncated
open Region
set_option maxRecDepth 25000
set_option maxHeartbeats 2500000

theorem two_colored : (data.graph valid).Bipartite :=
  ⟨fun v => Nat.testBit 0xfffffffff000000 v.val,by decide +kernel⟩

theorem colored_point : truncated ∈ Graph.Flags.colored 16 := by
  have H := book.sparse (k := 16) (g := 8) (by decide) search girth pairs
  refine data.colored_certificate valid cubic H search two_colored (by decide) (by decide) (by decide)
    (by decide) (by decide) ?_ ?_ ?_ ?_
  · exact congrArg (fun x : ℕ => (x:ℤ)) s
  · exact congrArg (fun x : ℕ => (x:ℤ)) t
  · exact congrArg (fun x : ℕ => (x:ℤ)) r
  · exact congrArg (fun x : ℕ => (x:ℤ)) q

end Surface.Examples.Truncated

namespace Surface.Graph.Flags
open Region

theorem colored_included {l k : ℕ} (le : l ≤ k) : colored k ⊆ colored l := by
  rintro d ⟨X,Y,Z,U,dx,dy,dz,du,fx,fy,fz,fu,D,M,H,b,eq⟩
  exact ⟨X,Y,Z,U,dx,dy,dz,du,fx,fy,fz,fu,D,M,(H.sparse.weaken le).oneCycle,b,eq⟩

def coloredSpheres : Set Stats := {d | d ∈ colored 16 ∧ 0 < d.n ∧ d.χ = 2}

theorem colored_examples : Contains coloredSpheres := by
  refine Strips.supplies coloredSpheres
    ⟨Examples.Prism.colored_point,by decide,rfl⟩
    ⟨Examples.Dodecahedron.colored_point,by decide,rfl⟩
    ⟨Examples.Truncated.colored_point,by decide,rfl⟩
    ⟨colored_included (by decide : 16 ≤ 17) Color.polar_point,by decide,rfl⟩ ?_
  intro k hk family
  obtain ⟨member,chi⟩ := Strips.Net.colored_strip k hk family
  refine ⟨member,?_,chi⟩
  rw [Strips.stats_exact]
  cases family <;> change 0 < 15*(k:ℤ)+2 <;> omega

/-- All sharp inequalities and signs already follow from the bipartite
nonempty Euler-two subclass. -/
theorem colored_region {α A B C J : ℝ} :
    (∀ d ∈ colored 16, 0 < d.n → d.χ = 2 → Bound α A B C J d) ↔
      Surface.Region.Admissible α A B C J := by
  constructor
  · exact fun h => necessary colored_examples (fun d m => h d m.1 m.2.1 m.2.2)
  exact fun r d m => positive_euler_two.mpr r d (colored_subset m)

theorem colored_signs (N M X D A B C J : ℝ)
    (h : ∀ d ∈ colored 16, 0 < d.n → d.χ = 2 →
       N*d.n+M*d.m+X*d.χ+D ≤ A*d.s+B*d.t+C*d.r+J*d.q) :
    0 ≤ B ∧ 0 ≤ C ∧ 0 ≤ J :=
  general_signs colored_examples N M X D A B C J (fun d m => h d m.1 m.2.1 m.2.2)



end Surface.Graph.Flags
end

-- SurfaceRule.lean
section



/-! Integral reference points for an independent calculation. -/
namespace Surface.Rule
open Region Graph.Polygonal
set_option maxHeartbeats 740000

def lhs (d : Stats) := 180*d.m + 240*d.χ
def rhs (d : Stats) := 222*d.n + 6*d.s + 5*d.t + 2*d.r
def slack (d : Stats) := rhs d - lhs d
def torus : Stats := ⟨600,740,0,0,0,0,0⟩

theorem nonnegative (d : Stats) (h : d ∈ Graph.Flags.counts 16) : 0 ≤ slack d := by
  have a := realized_envelope d (Graph.Flags.flags_to_general h)
  exact sub_nonneg.mpr a.2.2.2.2.2.1

theorem six :
    (lhs prism,rhs prism) = (5340,5340) ∧
    (lhs dodecahedron,rhs dodecahedron) = (11280,11280) ∧
    (lhs truncated,rhs truncated) = (13440,13440) ∧
    (lhs polar,rhs polar) = (31080,31080) ∧
    (lhs Examples.Octagons.point,rhs Examples.Octagons.point) = (4440,4440) ∧
    (lhs torus,rhs torus) = (133200,133200) := by decide +kernel

theorem included {d : Stats} (m : d ∈ Graph.Flags.counts 17) : d ∈ Graph.Flags.counts 16 := by
  obtain ⟨X,Y,Z,U,dx,dy,dz,du,fx,fy,fz,fu,G,M,H,rfl⟩ := m
  exact ⟨X,Y,Z,U,dx,dy,dz,du,fx,fy,fz,fu,G,M,
    (H.sparse.weaken (by decide : 16 ≤ 17)).oneCycle,rfl⟩

theorem attained :
    prism ∈ Graph.Flags.counts 16 ∧ dodecahedron ∈ Graph.Flags.counts 16 ∧
    truncated ∈ Graph.Flags.counts 16 ∧ polar ∈ Graph.Flags.counts 16 ∧
    Examples.Octagons.point ∈ Graph.Flags.counts 16 ∧ torus ∈ Graph.Flags.counts 16 :=
  ⟨Graph.Flags.regular_to_flags Examples.sphere_prism.1,
    Graph.Flags.regular_to_flags Examples.sphere_dodecahedron.1,
    Graph.Flags.regular_to_flags Examples.sphere_truncated.1,
    Graph.Flags.regular_to_flags Examples.sphere_polar16.1,
    Graph.Flags.regular_to_flags Examples.Octagons.attained.1,
    included (Graph.Flags.colored_subset Band.Check.toroidal.2.1)⟩

theorem bands (k : ℕ) (hk : 2 ≤ k) :
    Band.data k ∈ Graph.Flags.counts 16 ∧
    lhs (Band.data k) = 26640*(k:ℤ)+3000 ∧
    rhs (Band.data k) = 26640*(k:ℤ)+3108 ∧ slack (Band.data k) = 108 := by
  refine ⟨included (Graph.Flags.every_band k hk),?_⟩
  simp only [slack,lhs,rhs,Band.data]
  try push_cast
  exact ⟨by ring,by ring,by ring⟩

theorem controls :
    slack {prism with r := 5} = -2 ∧ slack {dodecahedron with s := 29} = -6 ∧
    slack {truncated with t := 23} = -5 ∧ slack {Examples.Octagons.point with q := 999} = 0 :=
  by decide +kernel






end Surface.Rule
end

-- Check every theorem in this unit.
#print axioms Surface.total_nil
#print axioms Surface.total_cons
#print axioms Surface.two_list
#print axioms Surface.Block.size_wt
#print axioms Surface.Block.block12
#print axioms Surface.Block.ends_low
#print axioms Surface.Block.edge14
#print axioms Surface.price_bounds
#print axioms Surface.active_decagon
#print axioms Surface.block_totals
#print axioms Surface.block_totals12
#print axioms Surface.Contact.bounds
#print axioms Surface.Contact.residual_bounds
#print axioms Surface.gap_single12
#print axioms Surface.Block.mid12
#print axioms Surface.gap_multi12
#print axioms Surface.gap12_estimate
#print axioms Surface.sum12
#print axioms Surface.pair12
#print axioms Surface.lengths12
#print axioms Surface.twelve_solvency
#print axioms Surface.twelve_O
#print axioms Surface.twelve_noO
#print axioms Surface.gap14_estimate
#print axioms Surface.sum14
#print axioms Surface.aligned14
#print axioms Surface.pair14
#print axioms Surface.fourteen_O
#print axioms Surface.long_easy
#print axioms Surface.plain_long
#print axioms Surface.one_oct
#print axioms Surface.many_oct
#print axioms Surface.only_hex
#print axioms Surface.mixed_many
#print axioms Surface.mixed_pair
#print axioms Surface.clear_block
#print axioms Surface.corridor_estimate
#print axioms Surface.Piece.local_estimate
#print axioms Surface.Piece.chain_count
#print axioms Surface.Piece.transitions
#print axioms Surface.Piece.runs_totals
#print axioms Surface.Piece.only_h_weight
#print axioms Surface.Piece.mixed_weight
#print axioms Surface.Piece.two_full_even
#print axioms Surface.long_frame
#print axioms Surface.Sector.slot_local
#print axioms Surface.Sector.cost_bound
#print axioms Surface.Sector.cost_zero
#print axioms Surface.Sector.all_use
#print axioms Surface.Sector.four_check
#print axioms Surface.Sector.five_check
#print axioms Surface.Sector.small4
#print axioms Surface.Sector.small5
#print axioms Surface.Sector.vertex_budget
#print axioms Surface.Vertex.single
#print axioms Surface.Vertex.all_vertices
#print axioms Surface.Graph.mem_supp
#print axioms Surface.Graph.supp_union
#print axioms Surface.Graph.supp_mono
#print axioms Surface.Graph.deg_mono
#print axioms Surface.Graph.deg_strict
#print axioms Surface.Graph.handshake
#print axioms Surface.Graph.Circuit.card
#print axioms Surface.Graph.Circuit.forest
#print axioms Surface.Graph.Circuit.anti
#print axioms Surface.Graph.Circuit.common
#print axioms Surface.Graph.pair_excess
#print axioms Surface.Graph.pair_span
#print axioms Surface.Graph.saturates
#print axioms Surface.Graph.short_unique
#print axioms Surface.Graph.excursion_excess
#print axioms Surface.Graph.return_bound
#print axioms Surface.Graph.gap_bound
#print axioms Surface.Graph.circuit_of_closed
#print axioms Surface.Graph.theta_of_contact
#print axioms Surface.Graph.contact_injection
#print axioms Surface.Graph.positive_iff
#print axioms Surface.Graph.outside
#print axioms Surface.Graph.avoid
#print axioms Surface.Graph.xor_degrees
#print axioms Surface.Graph.Arc.left
#print axioms Surface.Graph.Arc.right
#print axioms Surface.Graph.even_inside
#print axioms Surface.Graph.unique_short_arc
#print axioms Surface.Graph.no_detour
#print axioms Surface.Graph.active_A_connector
#print axioms Surface.Graph.complementary_end
#print axioms Surface.Graph.separated_hex_ends
#print axioms Surface.Graph.incompatible_M
#print axioms Surface.Graph.Polygonal.mem_edges
#print axioms Surface.Graph.Polygonal.total_sides
#print axioms Surface.Graph.Polygonal.sum_boundary
#print axioms Surface.Graph.Polygonal.support_len
#print axioms Surface.Graph.Polygonal.adjacent
#print axioms Surface.Graph.Polygonal.lower
#print axioms Surface.Graph.Polygonal.short_circuit
#print axioms Surface.Graph.Polygonal.high_on_circuit
#print axioms Surface.Graph.Polygonal.angle_of_pair
#print axioms Surface.Graph.Polygonal.angle_propagation
#print axioms Surface.Graph.Polygonal.simple_uses
#print axioms Surface.Graph.Polygonal.simple_length
#print axioms Surface.Graph.Polygonal.distinct
#print axioms Surface.Graph.Polygonal.overlap
#print axioms Surface.Graph.Polygonal.short_neighbors
#print axioms Surface.Graph.Polygonal.third_side
#print axioms Surface.Graph.Polygonal.different_contacts
#print axioms Surface.Graph.Polygonal.complete_octagon
#print axioms Surface.Graph.Polygonal.active_A_impossible
#print axioms Surface.Graph.Polygonal.cubic_sector
#print axioms Surface.Graph.Polygonal.cubic_transfer
#print axioms Surface.adjust
#print axioms Surface.description_balance
#print axioms Surface.active_assignment
#print axioms Surface.receipts_cover
#print axioms Surface.slot_budget
#print axioms Surface.Node.ledger
#print axioms Surface.LongFace.ledger
#print axioms Surface.account_endpoints
#print axioms Surface.Graph.choices_bound
#print axioms Surface.certified_endpoints
#print axioms Surface.certified_q_free
#print axioms Surface.Graph.low_path
#print axioms Surface.Graph.star_injective
#print axioms Surface.Graph.Polygonal.low_star
#print axioms Surface.Graph.Polygonal.two_short
#print axioms Surface.Graph.Polygonal.decagons
#print axioms Surface.Graph.Polygonal.noLong_le_s
#print axioms Surface.Graph.Polygonal.neighbor_long
#print axioms Surface.Graph.Polygonal.twelve_pair
#print axioms Surface.Graph.Polygonal.cut_faces
#print axioms Surface.Graph.Polygonal.face_card
#print axioms Surface.Graph.Polygonal.class_count
#print axioms Surface.Graph.Polygonal.side_count
#print axioms Surface.Graph.Polygonal.opposite_count
#print axioms Surface.Graph.Polygonal.marker_count
#print axioms Surface.Graph.Polygonal.total_map
#print axioms Surface.Graph.Polygonal.under_allocation
#print axioms Surface.Graph.basepoint
#print axioms Surface.Graph.match_parity
#print axioms Surface.Graph.even_subset
#print axioms Surface.Graph.EvenSet.contains
#print axioms Surface.Graph.small_even
#print axioms Surface.Graph.xor_triangle
#print axioms Surface.Graph.xor_card
#print axioms Surface.Graph.two_cycles
#print axioms Surface.Graph.two_short
#print axioms Surface.Graph.sparse17
#print axioms Surface.Graph.OneCycle.connected
#print axioms Surface.Graph.OneCycle.sparse
#print axioms Surface.Graph.Sparse.oneCycle
#print axioms Surface.Graph.oneCycle_iff
#print axioms Surface.Graph.Circuit.path_of_count
#print axioms Surface.Graph.overlap_path
#print axioms Surface.Graph.Circuit.internal_bound
#print axioms Surface.Graph.two_degree_bound
#print axioms Surface.Graph.Polygonal.no_three
#print axioms Surface.Graph.Polygonal.commonLow_deg
#print axioms Surface.Graph.Polygonal.twelve_dec
#print axioms Surface.Graph.Polygonal.covered_count
#print axioms Surface.Graph.Polygonal.lone_bound
#print axioms Surface.Graph.Polygonal.sum_common
#print axioms Surface.Graph.Polygonal.decagon_budget
#print axioms Surface.Graph.Polygonal.mark_shape
#print axioms Surface.Graph.Polygonal.mark_contact
#print axioms Surface.Graph.Polygonal.unequal_pair
#print axioms Surface.Graph.Polygonal.mark_bound
#print axioms Surface.Graph.Polygonal.debit_sum
#print axioms Surface.Graph.Polygonal.debit_long
#print axioms Surface.Graph.Polygonal.has_debit
#print axioms Surface.Graph.Polygonal.second_face
#print axioms Surface.Graph.Polygonal.size_split
#print axioms Surface.Graph.Polygonal.vertex_debit
#print axioms Surface.Graph.Polygonal.face_costs
#print axioms Surface.Graph.Polygonal.budgets
#print axioms Surface.Graph.Polygonal.sum_costs
#print axioms Surface.Graph.Polygonal.minimum
#print axioms Surface.Graph.Polygonal.total_debit
#print axioms Surface.Graph.Polygonal.from_decagons
#print axioms Surface.Graph.Sparse.weaken
#print axioms Surface.Graph.ends_pair
#print axioms Surface.Graph.other_end
#print axioms Surface.Graph.supp_insert
#print axioms Surface.Graph.no_extra
#print axioms Surface.Graph.Near.mono
#print axioms Surface.Graph.Near.next
#print axioms Surface.Graph.Near.fill
#print axioms Surface.Graph.at_most_one
#print axioms Surface.Graph.off_cycle
#print axioms Surface.Graph.separate
#print axioms Surface.Graph.Catalogue.walk_edge
#print axioms Surface.Graph.Catalogue.raise_at
#print axioms Surface.Graph.Catalogue.extend
#print axioms Surface.Graph.Catalogue.finds
#print axioms Surface.Graph.Catalogue.exhaustive
#print axioms Surface.Graph.Catalogue.sparse
#print axioms Surface.Graph.Catalogue.under
#print axioms Surface.Graph.Uniform.sub
#print axioms Surface.Graph.Joined.constant
#print axioms Surface.Graph.joined_of_uniform
#print axioms Surface.Graph.joined_chain
#print axioms Surface.Graph.Joined.combine
#print axioms Surface.Graph.Joined.image
#print axioms Surface.Graph.Path.two_terminals
#print axioms Surface.Graph.deg_union_disjoint
#print axioms Surface.Graph.Circuit.junction
#print axioms Surface.Graph.Circuit.remainder
#print axioms Surface.Graph.Joined.at_vertex
#print axioms Surface.Graph.Path.away
#print axioms Surface.Graph.Path.pair
#print axioms Surface.Graph.theta_branches
#print axioms Surface.Graph.copies_eq_branches
#print axioms Surface.Layout.edgeStar
#print axioms Surface.Layout.ringJoined
#print axioms Surface.Layout.circuit
#print axioms Surface.Layout.connected
#print axioms Surface.Layout.occupied
#print axioms Surface.Layout.noncycle
#print axioms Surface.Layout.correspondence
#print axioms Surface.Layout.support
#print axioms Surface.Layout.size
#print axioms Surface.Layout.row
#print axioms Surface.Layout.unique
#print axioms Surface.Graph.Cells.mem_around
#print axioms Surface.Graph.Cells.joint
#print axioms Surface.Graph.Cells.support
#print axioms Surface.Graph.Cells.row
#print axioms Surface.Graph.Cells.unique
#print axioms Surface.Graph.Polygonal.incident_sector
#print axioms Surface.Graph.Polygonal.link_of_subcubic
#print axioms Surface.Graph.Polygonal.regular_side
#print axioms Surface.Layout.regularMap
#print axioms Surface.Graph.Cells.regularMap
#print axioms Surface.Graph.Cellular.mem_around
#print axioms Surface.Graph.Cellular.joint
#print axioms Surface.Graph.Cellular.support
#print axioms Surface.Graph.Cellular.row
#print axioms Surface.Graph.Cellular.unique
#print axioms Surface.Graph.Cellular.regularMap
#print axioms Surface.Graph.Flags.mem_around
#print axioms Surface.Graph.Flags.mem_side
#print axioms Surface.Graph.Flags.mem_whole
#print axioms Surface.Graph.Flags.base_mem
#print axioms Surface.Graph.Flags.along_move
#print axioms Surface.Graph.Flags.side_count
#print axioms Surface.Graph.Flags.twice
#print axioms Surface.Graph.Flags.rows
#print axioms Surface.Graph.Flags.face_edge
#print axioms Surface.Graph.Flags.length
#print axioms Surface.Graph.Flags.sizes
#print axioms Surface.Graph.Flags.support
#print axioms Surface.Graph.Flags.occupied
#print axioms Surface.Graph.Flags.boundary
#print axioms Surface.Graph.Flags.change_edge
#print axioms Surface.Graph.Flags.flip
#print axioms Surface.Graph.Flags.symmetry
#print axioms Surface.Graph.Flags.incident
#print axioms Surface.Graph.Flags.reduced
#print axioms Surface.Graph.Flags.full_pair
#print axioms Surface.Graph.Flags.uniqueness
#print axioms Surface.Graph.Flags.occupied_vertices
#print axioms Surface.Graph.Polygonal.PairChoice.spec
#print axioms Surface.Graph.Polygonal.PairChoice.unique
#print axioms Surface.Graph.Polygonal.flag_ext
#print axioms Surface.Graph.Polygonal.at_edge
#print axioms Surface.Graph.Polygonal.on_face
#print axioms Surface.Graph.Polygonal.rev_face
#print axioms Surface.Graph.Polygonal.rev_edge
#print axioms Surface.Graph.Polygonal.rev_diff
#print axioms Surface.Graph.Polygonal.rev_unique
#print axioms Surface.Graph.Polygonal.rev_inv
#print axioms Surface.Graph.Polygonal.at_sector
#print axioms Surface.Graph.Polygonal.two_at_sector
#print axioms Surface.Graph.Polygonal.step_face
#print axioms Surface.Graph.Polygonal.step_vertex
#print axioms Surface.Graph.Polygonal.step_diff
#print axioms Surface.Graph.Polygonal.step_unique
#print axioms Surface.Graph.Polygonal.step_inv
#print axioms Surface.Graph.Polygonal.step_moved
#print axioms Surface.Graph.Polygonal.links_at
#print axioms Surface.Graph.Polygonal.align
#print axioms Surface.Graph.Polygonal.one_boundary
#print axioms Surface.Graph.Polygonal.each_edge
#print axioms Surface.Graph.Polygonal.two_flags
#print axioms Surface.Graph.Polygonal.flag_edge_count
#print axioms Surface.Graph.Polygonal.flag_length
#print axioms Surface.Graph.Polygonal.flag_perimeter
#print axioms Surface.Graph.Polygonal.minimum_degree
#print axioms Surface.Graph.Immersion.level_sum
#print axioms Surface.Graph.Immersion.supports
#print axioms Surface.Graph.Immersion.sparse
#print axioms Surface.Graph.HasTheta.sizes
#print axioms Surface.Graph.noCopies
#print axioms Surface.Graph.cross_ends
#print axioms Surface.Graph.crosses
#print axioms Surface.Graph.Polygonal.even_vertex
#print axioms Surface.Graph.Polygonal.even_cut
#print axioms Surface.Graph.Polygonal.touches_cut
#print axioms Surface.Graph.Polygonal.not_inside
#print axioms Surface.Graph.mem_ball
#print axioms Surface.Graph.crossing_levels
#print axioms Surface.Graph.crossing_different
#print axioms Surface.Graph.Polygonal.size_cases
#print axioms Surface.Graph.Polygonal.belt_free
#print axioms Surface.Graph.Polygonal.disjoint_belt
#print axioms Surface.Graph.Polygonal.belt_paid
#print axioms Surface.Graph.Polygonal.belts_paid
#print axioms Surface.Graph.Polygonal.coverage
#print axioms Surface.Graph.Polygonal.share_once
#print axioms Surface.Graph.Polygonal.common_weight
#print axioms Surface.Graph.Polygonal.side_eq
#print axioms Surface.Graph.Polygonal.small_sum
#print axioms Surface.Graph.Polygonal.length_break
#print axioms Surface.Graph.Polygonal.overlap17
#print axioms Surface.Graph.Polygonal.internal_common
#print axioms Surface.Graph.Polygonal.short_profile
#print axioms Surface.Graph.Polygonal.face17_arithmetic
#print axioms Surface.Graph.Polygonal.face17
#print axioms Surface.Graph.Polygonal.sum17
#print axioms Surface.Graph.Polygonal.free_total
#print axioms Surface.Graph.Polygonal.bare_le
#print axioms Surface.Graph.Polygonal.long17
#print axioms Surface.Graph.Polygonal.low_faces_bound
#print axioms Surface.Graph.Polygonal.low_bound17
#print axioms Surface.Graph.Polygonal.handshake_floor
#print axioms Surface.Graph.Polygonal.count_free
#print axioms Surface.Graph.Polygonal.partial_sub
#print axioms Surface.Graph.Polygonal.partial_pay
#print axioms Surface.Graph.Polygonal.zone_pay
#print axioms Surface.Graph.Polygonal.layers_pay
#print axioms Surface.Graph.Polygonal.layers_source
#print axioms Surface.Graph.Polygonal.at_zero
#print axioms Surface.Graph.Polygonal.away
#print axioms Surface.Graph.Polygonal.inner_bound
#print axioms Surface.Graph.Polygonal.edge_bound
#print axioms Surface.Graph.Polygonal.side_limit
#print axioms Surface.Graph.Polygonal.three_layers
#print axioms Surface.Graph.Polygonal.protected_hex
#print axioms Surface.Graph.Polygonal.side_cap
#print axioms Surface.Graph.Polygonal.border_cost
#print axioms Surface.Graph.Polygonal.border_stars
#print axioms Surface.Graph.Polygonal.free_stars
#print axioms Surface.Graph.Polygonal.border_degree
#print axioms Surface.Graph.Polygonal.border_cubic
#print axioms Surface.Graph.Polygonal.local_credit
#print axioms Surface.Graph.Polygonal.vertex_credit
#print axioms Surface.Graph.Polygonal.short_low_le
#print axioms Surface.Graph.Polygonal.global_budget
#print axioms Surface.Graph.Polygonal.s16_d12
#print axioms Surface.Graph.Polygonal.s16_d14
#print axioms Surface.Graph.Polygonal.s16_d16
#print axioms Surface.Graph.Polygonal.s16_later
#print axioms Surface.Graph.Polygonal.s16_cost
#print axioms Surface.Graph.Polygonal.s16_bound
#print axioms Surface.Graph.Polygonal.face16_arithmetic
#print axioms Surface.Graph.Polygonal.short_profile16
#print axioms Surface.Graph.Polygonal.double_shape
#print axioms Surface.Graph.Polygonal.double_contact
#print axioms Surface.Graph.Polygonal.double_unique
#print axioms Surface.Graph.Polygonal.double_bound
#print axioms Surface.Graph.Polygonal.double_count
#print axioms Surface.Graph.Polygonal.face16
#print axioms Surface.Graph.Polygonal.units_sum
#print axioms Surface.Graph.Polygonal.endpoints16
#print axioms Surface.Graph.Polygonal.exposed
#print axioms Surface.Graph.Polygonal.layer_decagon
#print axioms Surface.Graph.Polygonal.layers_dec
#print axioms Surface.Graph.Polygonal.rare_shape
#print axioms Surface.Graph.Polygonal.rare_contact
#print axioms Surface.Graph.Polygonal.rare_unique
#print axioms Surface.Graph.Polygonal.rare_bound
#print axioms Surface.Graph.Polygonal.rare_count
#print axioms Surface.Graph.Polygonal.full_count
#print axioms Surface.Graph.Polygonal.bonus_bound
#print axioms Surface.Graph.Polygonal.tariff14
#print axioms Surface.Graph.Polygonal.tariff16
#print axioms Surface.Graph.Polygonal.tariff18
#print axioms Surface.Graph.Polygonal.tariff_later
#print axioms Surface.Graph.Polygonal.tariff_reduced
#print axioms Surface.Graph.Polygonal.tariff12
#print axioms Surface.Graph.Polygonal.tariffA_offset
#print axioms Surface.Graph.Polygonal.alpha4_arithmetic
#print axioms Surface.Graph.Polygonal.profile14_arithmetic
#print axioms Surface.Graph.Polygonal.face_alpha4
#print axioms Surface.Graph.Polygonal.original_alpha4
#print axioms Surface.Graph.Polygonal.no_rare
#print axioms Surface.Graph.Polygonal.without_theta4410
#print axioms Surface.Graph.Polygonal.endpoint_sum
#print axioms Surface.Graph.Polygonal.extra_total
#print axioms Surface.Graph.Polygonal.extra_credit
#print axioms Surface.Graph.Polygonal.reserve_total
#print axioms Surface.Graph.Polygonal.refined_budget
#print axioms Surface.Graph.Polygonal.extra_lower
#print axioms Surface.Graph.Polygonal.no_small_across
#print axioms Surface.Graph.Polygonal.on_border_limit
#print axioms Surface.Graph.Polygonal.front_many
#print axioms Surface.Graph.Polygonal.unique_decagon
#print axioms Surface.Graph.Polygonal.crossing_ends16
#print axioms Surface.Graph.Polygonal.free_crossing
#print axioms Surface.Graph.Polygonal.smooth_even
#print axioms Surface.Graph.Polygonal.border_endpoints
#print axioms Surface.Graph.Polygonal.parity_extra
#print axioms Surface.Graph.Polygonal.only_two
#print axioms Surface.Graph.Polygonal.if_covered
#print axioms Surface.Graph.Polygonal.no_deficit
#print axioms Surface.Graph.Polygonal.contact_cap
#print axioms Surface.Graph.Polygonal.ask_even
#print axioms Surface.Graph.Polygonal.contacts_even
#print axioms Surface.Graph.Polygonal.contact_bound
#print axioms Surface.Graph.Polygonal.reserve_nonneg
#print axioms Surface.Graph.Polygonal.direct_reserve
#print axioms Surface.Graph.Polygonal.outside_reserve
#print axioms Surface.Graph.Polygonal.contacts_face
#print axioms Surface.Graph.Polygonal.burden_bound
#print axioms Surface.Graph.Polygonal.total_reserve
#print axioms Surface.Graph.Polygonal.funded
#print axioms Surface.Graph.Polygonal.direct_core
#print axioms Surface.Graph.Polygonal.unique_core
#print axioms Surface.Graph.Polygonal.clients_cap
#print axioms Surface.Graph.Polygonal.direct_fee
#print axioms Surface.Graph.Polygonal.direct_sum
#print axioms Surface.Graph.Polygonal.no_active
#print axioms Surface.Graph.Polygonal.active_low
#print axioms Surface.Graph.Circuit.closed
#print axioms Surface.Graph.closedSet.xor
#print axioms Surface.Graph.closedSet.cannot_cut
#print axioms Surface.Graph.xor_shortened
#print axioms Surface.Graph.xor_small
#print axioms Surface.Graph.short_closing
#print axioms Surface.Graph.xor_shared_card
#print axioms Surface.Graph.remains
#print axioms Surface.Graph.Polygonal.active_pattern
#print axioms Surface.Graph.Polygonal.active_tight
#print axioms Surface.Graph.Polygonal.saturated_contact
#print axioms Surface.Graph.Polygonal.tight_size
#print axioms Surface.Graph.Polygonal.tight_adj
#print axioms Surface.Graph.Polygonal.fringe_touches
#print axioms Surface.Graph.Polygonal.short_touch
#print axioms Surface.Graph.Polygonal.core_contact
#print axioms Surface.Graph.Polygonal.long_side
#print axioms Surface.Graph.Polygonal.relay_bound
#print axioms Surface.Graph.Polygonal.far_low
#print axioms Surface.Graph.Polygonal.low_pair_free
#print axioms Surface.Graph.Polygonal.relay_low
#print axioms Surface.Graph.Polygonal.cubic_contact
#print axioms Surface.Graph.Polygonal.relay_needs_two
#print axioms Surface.Graph.Polygonal.protected_sum
#print axioms Surface.Graph.Polygonal.short_caps
#print axioms Surface.Graph.Polygonal.mixed_pay_arithmetic
#print axioms Surface.Graph.Polygonal.activeM_facts
#print axioms Surface.Graph.Polygonal.same_length_pair
#print axioms Surface.Graph.Polygonal.mixed_moves
#print axioms Surface.Graph.Polygonal.overlap_xor
#print axioms Surface.Graph.Polygonal.octagon_xor
#print axioms Surface.Graph.Polygonal.short_disjoint
#print axioms Surface.Graph.Polygonal.mixed_saturation
#print axioms Surface.Graph.Polygonal.no_mixed_receiver
#print axioms Surface.Graph.Polygonal.mixed_pay
#print axioms Surface.Graph.Polygonal.relay_weight
#print axioms Surface.Graph.Polygonal.free_support
#print axioms Surface.Graph.Polygonal.perM_sum
#print axioms Surface.Graph.Polygonal.paid_bound
#print axioms Surface.Graph.Polygonal.pay_if
#print axioms Surface.Graph.Polygonal.transfer_M
#print axioms Surface.Graph.Polygonal.ma_local
#print axioms Surface.Graph.Polygonal.without_activeA
#print axioms Surface.Graph.Polygonal.other_face
#print axioms Surface.Graph.Polygonal.sum_hits
#print axioms Surface.Graph.Polygonal.low_hits
#print axioms Surface.Graph.Polygonal.activeA_facts
#print axioms Surface.Graph.Polygonal.activeA_decagon
#print axioms Surface.Graph.Polygonal.activeA_octagon
#print axioms Surface.Graph.Polygonal.activeA_partner
#print axioms Surface.Graph.Polygonal.activeA_full
#print axioms Surface.Graph.Polygonal.activeA_exclusion
#print axioms Surface.Graph.Polygonal.octagon_uniqueness
#print axioms Surface.Graph.Polygonal.front_data
#print axioms Surface.Graph.Polygonal.front_two
#print axioms Surface.Graph.Polygonal.front_core
#print axioms Surface.Graph.Polygonal.decagon_core_unique
#print axioms Surface.Graph.Polygonal.hinge_exists
#print axioms Surface.Graph.Polygonal.two_hinges
#print axioms Surface.Graph.Polygonal.front_of_extra
#print axioms Surface.Graph.Polygonal.separate_d
#print axioms Surface.Graph.Polygonal.front_shared
#print axioms Surface.Graph.Polygonal.active_interval
#print axioms Surface.Graph.Polygonal.support_price
#print axioms Surface.Graph.Polygonal.active_interval_size
#print axioms Surface.Graph.Polygonal.decagon_uniqueness
#print axioms Surface.Graph.Polygonal.one_front
#print axioms Surface.Graph.Polygonal.loose12
#print axioms Surface.Graph.Polygonal.tight12
#print axioms Surface.Graph.Polygonal.hinge12
#print axioms Surface.Graph.Polygonal.hinge14
#print axioms Surface.Graph.Polygonal.toll_range
#print axioms Surface.Graph.Polygonal.solid_at
#print axioms Surface.Graph.Polygonal.d_small
#print axioms Surface.Graph.Polygonal.d_full_count
#print axioms Surface.Graph.Polygonal.d_count
#print axioms Surface.Graph.Polygonal.d_min
#print axioms Surface.Graph.Polygonal.reset_long
#print axioms Surface.Graph.Polygonal.record_costs
#print axioms Surface.Graph.Polygonal.routing
#print axioms Surface.Graph.Polygonal.Route.distinct_v
#print axioms Surface.Graph.Polygonal.Route.oct_inj
#print axioms Surface.Graph.Polygonal.Route.dec_inj
#print axioms Surface.Graph.Polygonal.Route.cost_data
#print axioms Surface.Graph.Polygonal.Route.book_size
#print axioms Surface.Graph.Polygonal.Route.book_cap
#print axioms Surface.Graph.Polygonal.Route.single_price
#print axioms Surface.Graph.Polygonal.Route.solid_inj
#print axioms Surface.Graph.Polygonal.Route.capped_costs
#print axioms Surface.Graph.Polygonal.noM_when_clear
#print axioms Surface.Graph.Polygonal.Route.outlay_cases
#print axioms Surface.Graph.Polygonal.Route.twelve_outlay
#print axioms Surface.Graph.Polygonal.Route.larger_outlay
#print axioms Surface.Graph.Polygonal.Route.positive_outlay
#print axioms Surface.Graph.Polygonal.Route.local_bound
#print axioms Surface.Graph.Polygonal.one_octagon_core
#print axioms Surface.Graph.Polygonal.exposed_no_free
#print axioms Surface.Graph.Polygonal.two_cut_sides
#print axioms Surface.Graph.Polygonal.high_unique
#print axioms Surface.Graph.Polygonal.outside_at_reset
#print axioms Surface.Graph.Polygonal.occupied_three
#print axioms Surface.Graph.Polygonal.cubic_forces_free
#print axioms Surface.Graph.Polygonal.switch_end
#print axioms Surface.Graph.Polygonal.Route.paid_pair
#print axioms Surface.Graph.Polygonal.Route.request_exists
#print axioms Surface.Graph.Polygonal.Route.distinct_edges
#print axioms Surface.Graph.Polygonal.Route.request_limit
#print axioms Surface.Graph.Polygonal.Route.joint_limit
#print axioms Surface.Graph.Polygonal.Route.all_tolls
#print axioms Surface.Graph.Polygonal.Route.all_extras
#print axioms Surface.Graph.Polygonal.Route.collected
#print axioms Surface.Graph.Polygonal.Route.joint_total
#print axioms Surface.Graph.Polygonal.Route.balance
#print axioms Surface.Graph.Polygonal.endpoints
#print axioms Surface.Graph.Polygonal.q_free
#print axioms Surface.Strips.partial_path
#print axioms Surface.Strips.whole_path
#print axioms Surface.Strips.Cell.count
#print axioms Surface.Strips.Cell.estimates
#print axioms Surface.Strips.Selection.accounting
#print axioms Surface.Strips.Selection.five
#print axioms Surface.Strips.Selection.zero_plain
#print axioms Surface.Strips.Selection.nine
#print axioms Surface.Strips.Selection.none
#print axioms Surface.Strips.Selection.equality
#print axioms Surface.Strips.Selection.classify
#print axioms Surface.Strips.Selection.sparse16
#print axioms Surface.Strips.Selection.expanded16
#print axioms Surface.Strips.Selection.only_tight
#print axioms Surface.Strips.Selection.shape
#print axioms Surface.Strips.Net.valid
#print axioms Surface.Strips.Net.place_inj
#print axioms Surface.Strips.Net.extend_inj
#print axioms Surface.Strips.Net.link_inj
#print axioms Surface.Strips.Net.tips_card
#print axioms Surface.Strips.Net.internal
#print axioms Surface.Strips.Net.terminal
#print axioms Surface.Strips.Net.tips_inj
#print axioms Surface.Strips.Net.link_ends
#print axioms Surface.Strips.Net.embed_card
#print axioms Surface.Strips.Net.embed_supp
#print axioms Surface.Strips.Net.embed_star
#print axioms Surface.Strips.Net.embed_deg
#print axioms Surface.Strips.Net.faces
#print axioms Surface.Strips.Net.whole_row
#print axioms Surface.Strips.Net.common_row
#print axioms Surface.Strips.Net.constant_row
#print axioms Surface.Strips.Net.joined_row
#print axioms Surface.Strips.Net.circle_lift
#print axioms Surface.Strips.Net.circuit_inner
#print axioms Surface.Strips.Net.circuit_A
#print axioms Surface.Strips.Net.circuit_B
#print axioms Surface.Strips.Net.path_A
#print axioms Surface.Strips.Net.occupied
#print axioms Surface.Strips.Net.hub_touch
#print axioms Surface.Strips.Net.connected
#print axioms Surface.Strips.Net.noncycle
#print axioms Surface.Strips.Net.Links.mem_embed
#print axioms Surface.Strips.Net.Links.hit
#print axioms Surface.Strips.Net.Links.local_count
#print axioms Surface.Strips.Net.Links.cover
#print axioms Surface.Strips.Net.Links.circle
#print axioms Surface.Strips.Net.Links.length
#print axioms Surface.Strips.Net.Links.same_tag
#print axioms Surface.Strips.Net.Links.private_pair
#print axioms Surface.Strips.Net.Links.tips_data
#print axioms Surface.Strips.Net.Links.turn
#print axioms Surface.Strips.Net.Links.hub_link
#print axioms Surface.Strips.Net.Links.all_links
#print axioms Surface.Strips.off_diagonal
#print axioms Surface.Strips.code_count
#print axioms Surface.Strips.Selection.identity_of_tight
#print axioms Surface.Strips.Selection.emit_tight
#print axioms Surface.Strips.Selection.left_values
#print axioms Surface.Strips.Selection.right_values
#print axioms Surface.Strips.Selection.emit_inj
#print axioms Surface.Strips.Selection.realized
#print axioms Surface.Strips.Selection.exhaustive
#print axioms Surface.Strips.Selection.copies_exact
#print axioms Surface.Strips.strip_counts
#print axioms Surface.Strips.selected_route
#print axioms Surface.Strips.tight_route
#print axioms Surface.Strips.count_target
#print axioms Surface.Strips.all_rows
#print axioms Surface.Strips.Ribbon.next_prev
#print axioms Surface.Strips.Ribbon.prev_next
#print axioms Surface.Strips.Ribbon.incidence
#print axioms Surface.Strips.Ribbon.orbit_const
#print axioms Surface.Strips.Ribbon.reps
#print axioms Surface.Strips.Ribbon.vertex_orbits
#print axioms Surface.Strips.Ribbon.face_orbits
#print axioms Surface.Strips.Ribbon.connected
#print axioms Surface.Strips.Ribbon.face_lengths
#print axioms Surface.Strips.Ribbon.simple_unit
#print axioms Surface.Patch.counts
#print axioms Surface.Patch.sharp_slope
#print axioms Surface.Patch.torus_counts
#print axioms Surface.Witness.prism_check
#print axioms Surface.Witness.dodecahedron_check
#print axioms Surface.Witness.truncated_check
#print axioms Surface.Witness.polar_check
#print axioms Surface.Region.sufficient_real
#print axioms Surface.Region.sufficient
#print axioms Surface.Region.many_forces_sign
#print axioms Surface.Region.necessary
#print axioms Surface.Region.signed_iff
#print axioms Surface.Region.envelope_contains
#print axioms Surface.Region.numerical_region
#print axioms Surface.Comparison.separation
#print axioms Surface.Strips.stats_exact
#print axioms Surface.Strips.supplies
#print axioms Surface.Graph.Polygonal.envelope
#print axioms Surface.Graph.Polygonal.signed
#print axioms Surface.Graph.Polygonal.realizes
#print axioms Surface.Graph.Polygonal.realized_envelope
#print axioms Surface.Graph.Polygonal.surface_bound
#print axioms Surface.Graph.Polygonal.count_free_connected
#print axioms Surface.Graph.Cellular.surface_bound
#print axioms Surface.Graph.Cellular.signed
#print axioms Surface.Graph.Cellular.count_free
#print axioms Surface.Graph.Flags.surface_bound
#print axioms Surface.Graph.Flags.count_free
#print axioms Surface.Graph.Flags.signed
#print axioms Surface.Graph.Flags.branches_bound
#print axioms Surface.Graph.Polygonal.witness17
#print axioms Surface.Graph.Polygonal.included
#print axioms Surface.Graph.Polygonal.regular_realizes
#print axioms Surface.Graph.Polygonal.regular_subset
#print axioms Surface.Graph.Polygonal.regular_included
#print axioms Surface.Graph.Polygonal.regular17
#print axioms Surface.Layout.certified_stats
#print axioms Surface.Layout.certified
#print axioms Surface.Examples.Prism.valid
#print axioms Surface.Examples.Prism.cubic
#print axioms Surface.Examples.Prism.search
#print axioms Surface.Examples.Prism.girth
#print axioms Surface.Examples.Prism.pairs
#print axioms Surface.Examples.Prism.s
#print axioms Surface.Examples.Prism.t
#print axioms Surface.Examples.Prism.r
#print axioms Surface.Examples.Prism.q
#print axioms Surface.Examples.Prism.regular
#print axioms Surface.Examples.Prism.sample
#print axioms Surface.Examples.Dodecahedron.valid
#print axioms Surface.Examples.Dodecahedron.cubic
#print axioms Surface.Examples.Dodecahedron.search
#print axioms Surface.Examples.Dodecahedron.girth
#print axioms Surface.Examples.Dodecahedron.pairs
#print axioms Surface.Examples.Dodecahedron.s
#print axioms Surface.Examples.Dodecahedron.t
#print axioms Surface.Examples.Dodecahedron.r
#print axioms Surface.Examples.Dodecahedron.q
#print axioms Surface.Examples.Dodecahedron.regular
#print axioms Surface.Examples.Dodecahedron.sample
#print axioms Surface.Examples.Truncated.valid
#print axioms Surface.Examples.Truncated.cubic
#print axioms Surface.Examples.Truncated.search
#print axioms Surface.Examples.Truncated.girth
#print axioms Surface.Examples.Truncated.pairs
#print axioms Surface.Examples.Truncated.s
#print axioms Surface.Examples.Truncated.t
#print axioms Surface.Examples.Truncated.r
#print axioms Surface.Examples.Truncated.q
#print axioms Surface.Examples.Truncated.regular
#print axioms Surface.Examples.Truncated.sample
#print axioms Surface.Examples.Polar.valid
#print axioms Surface.Examples.Polar.cubic
#print axioms Surface.Examples.Polar.search
#print axioms Surface.Examples.Polar.girth
#print axioms Surface.Examples.Polar.pairs
#print axioms Surface.Examples.Polar.regular
#print axioms Surface.Examples.Polar.sample
#print axioms Surface.Examples.Polar.standard
#print axioms Surface.Examples.nonnegative_region
#print axioms Surface.Examples.signed_from_strips
#print axioms Surface.Examples.sharp_euler
#print axioms Surface.Examples.composable
#print axioms Surface.Examples.sphere_prism
#print axioms Surface.Examples.sphere_dodecahedron
#print axioms Surface.Examples.sphere_truncated
#print axioms Surface.Examples.sphere_polar
#print axioms Surface.Examples.sphere_polar16
#print axioms Surface.Examples.sphere_euler
#print axioms Surface.Examples.sphere_nonnegative
#print axioms Surface.Examples.sphere_signed_from_strips
#print axioms Surface.Examples.Octagons.valid
#print axioms Surface.Examples.Octagons.cubic
#print axioms Surface.Examples.Octagons.search
#print axioms Surface.Examples.Octagons.girth
#print axioms Surface.Examples.Octagons.pairs
#print axioms Surface.Examples.Octagons.sparse
#print axioms Surface.Examples.Octagons.shape
#print axioms Surface.Examples.Octagons.theta
#print axioms Surface.Examples.Octagons.separate
#print axioms Surface.Examples.Octagons.lower
#print axioms Surface.Examples.Octagons.values
#print axioms Surface.Examples.Octagons.attained
#print axioms Surface.Examples.Octagons.tight
#print axioms Surface.Examples.Octagons.zero_optimal
#print axioms Surface.Graph.Flags.regular_to_flags
#print axioms Surface.Graph.Flags.flags_to_general
#print axioms Surface.Graph.Flags.euler_sharp
#print axioms Surface.Graph.Flags.nonnegative
#print axioms Surface.Graph.back
#print axioms Surface.Graph.back_all
#print axioms Surface.Graph.edge_in
#print axioms Surface.Graph.slice_support
#print axioms Surface.Graph.slice_occupied
#print axioms Surface.Graph.slice_degree
#print axioms Surface.Graph.slice_joined
#print axioms Surface.Graph.slice_circuit
#print axioms Surface.Graph.slice_sparse
#print axioms Surface.Graph.potential_mem
#print axioms Surface.Graph.potential_unique
#print axioms Surface.Graph.Immersion.cap
#print axioms Surface.Graph.Immersion.bipartite
#print axioms Surface.Graph.Bipartite.slice
#print axioms Surface.Band.move_inj
#print axioms Surface.Band.undo
#print axioms Surface.Band.mem_translate
#print axioms Surface.Band.card_translate
#print axioms Surface.Band.flip_injective
#print axioms Surface.Band.mem_window
#print axioms Surface.Band.card_window
#print axioms Surface.Band.Table.inner
#print axioms Surface.Band.Table.inside
#print axioms Surface.Band.Table.distinct_tags
#print axioms Surface.Band.Table.sides
#print axioms Surface.Band.Table.twice
#print axioms Surface.Graph.Immersion.meet
#print axioms Surface.Graph.Immersion.joined
#print axioms Surface.Graph.Immersion.support
#print axioms Surface.Graph.Immersion.circuit
#print axioms Surface.Graph.moved_circuit
#print axioms Surface.Graph.moved_joined
#print axioms Surface.Graph.joined_cover
#print axioms Surface.Band.Table.cover
#print axioms Surface.Band.Table.assembled
#print axioms Surface.Band.Plan.edges_at
#print axioms Surface.Band.Plan.ring
#print axioms Surface.Band.Plan.rings
#print axioms Surface.Band.Plan.sizes
#print axioms Surface.Band.Plan.tile_joined
#print axioms Surface.Band.Plan.connected
#print axioms Surface.Band.Plan.low
#print axioms Surface.Band.Plan.witness
#print axioms Surface.Band.Plan.support
#print axioms Surface.Band.Plan.local_sparse
#print axioms Surface.Band.Plan.orbit_valid
#print axioms Surface.Band.Plan.orbit_length
#print axioms Surface.Band.Plan.incident_orbit
#print axioms Surface.Band.Plan.shift_orbit
#print axioms Surface.Band.Plan.translated_pair
#print axioms Surface.Band.Plan.orbit_pair
#print axioms Surface.Band.Plan.mapped
#print axioms Surface.Band.Plan.catalogue_row
#print axioms Surface.Band.Plan.finite_sparse
#print axioms Surface.Graph.Catalogue.Symmetry.next_image
#print axioms Surface.Graph.Catalogue.Symmetry.search_image
#print axioms Surface.Graph.Catalogue.Symmetry.verify_image
#print axioms Surface.Band.Plan.translate_inj
#print axioms Surface.Band.Plan.verify_period
#print axioms Surface.Band.realized_band
#print axioms Surface.Band.slope_sharp
#print axioms Surface.Band.Check.edges
#print axioms Surface.Band.Check.vertices
#print axioms Surface.Band.Check.faces
#print axioms Surface.Band.Check.caps
#print axioms Surface.Band.Check.valid
#print axioms Surface.Band.Check.width
#print axioms Surface.Band.Check.good
#print axioms Surface.Band.Check.safe
#print axioms Surface.Band.Check.roots
#print axioms Surface.Band.Check.search
#print axioms Surface.Band.Check.sparse
#print axioms Surface.Band.all_bands
#print axioms Surface.Band.optimal
#print axioms Surface.Graph.Flags.every_band
#print axioms Surface.Graph.Flags.slope_sharp
#print axioms Surface.Strips.Net.mem_slice
#print axioms Surface.Strips.Net.card_by_rows
#print axioms Surface.Strips.Net.edge_total
#print axioms Surface.Strips.Net.in_slice
#print axioms Surface.Strips.Net.at_hub
#print axioms Surface.Strips.Net.split_support
#print axioms Surface.Strips.Net.vertex_total
#print axioms Surface.Strips.Net.private_star
#print axioms Surface.Strips.Net.private_degree
#print axioms Surface.Strips.Net.hub_degree
#print axioms Surface.Strips.Net.consecutive
#print axioms Surface.Strips.Net.follows
#print axioms Surface.Strips.Net.by_head
#print axioms Surface.Strips.Net.mem_active
#print axioms Surface.Strips.Net.split_packed
#print axioms Surface.Strips.Net.of_no_tips
#print axioms Surface.Strips.Net.limits
#print axioms Surface.Strips.Net.packed_slice
#print axioms Surface.Strips.Net.sparse
#print axioms Surface.Strips.Net.deg_case
#print axioms Surface.Strips.Net.row_shape
#print axioms Surface.Strips.Net.normal_slice
#print axioms Surface.Strips.Net.short_shape
#print axioms Surface.Strips.Net.cut_card
#print axioms Surface.Strips.Net.possible
#print axioms Surface.Strips.Net.excluded
#print axioms Surface.Strips.Net.no_other
#print axioms Surface.Strips.Net.cover
#print axioms Surface.Strips.Net.built
#print axioms Surface.Strips.Net.unique_indices
#print axioms Surface.Strips.Net.count_many
#print axioms Surface.Strips.Net.many
#print axioms Surface.Strips.Net.Exact.index_inj
#print axioms Surface.Strips.Net.Exact.lift_edge_inj
#print axioms Surface.Strips.Net.Exact.lift_node_inj
#print axioms Surface.Strips.Net.Exact.alternate_data
#print axioms Surface.Strips.Net.Exact.alternate
#print axioms Surface.Strips.Net.Exact.different
#print axioms Surface.Strips.Net.Exact.unique_advance
#print axioms Surface.Strips.Net.Exact.cell_data
#print axioms Surface.Strips.Net.Exact.decode_recovers
#print axioms Surface.Strips.Net.Exact.recover
#print axioms Surface.Strips.Net.Exact.decode_valid
#print axioms Surface.Strips.Net.Exact.edges
#print axioms Surface.Strips.Net.Exact.private_count
#print axioms Surface.Strips.Net.Exact.vertices
#print axioms Surface.Strips.Net.Exact.safe
#print axioms Surface.Strips.Net.Exact.selected
#print axioms Surface.Strips.Net.Exact.upper
#print axioms Surface.Strips.Net.Exact.carrier_inj
#print axioms Surface.Strips.Net.Exact.lower
#print axioms Surface.Strips.Net.Exact.exact_count
#print axioms Surface.Strips.Net.Exact.exact_rows
#print axioms Surface.Strips.Net.Links.transfer
#print axioms Surface.Strips.Net.Links.transfer_stats
#print axioms Surface.Strips.Net.Exact.statistics
#print axioms Surface.Strips.Net.Exact.spherical
#print axioms Surface.Strips.Net.Exact.concrete_region
#print axioms Surface.Region.affine_forces_sign
#print axioms Surface.Region.general_signs
#print axioms Surface.Graph.Flags.all_signs
#print axioms Surface.Graph.Flags.colored_subset
#print axioms Surface.Graph.Flags.colored_member
#print axioms Surface.Graph.Flags.colored17
#print axioms Surface.Graph.Flags.Color.period
#print axioms Surface.Graph.Flags.Color.pole
#print axioms Surface.Graph.Flags.Color.arbitrary_band
#print axioms Surface.Graph.Flags.Color.bands
#print axioms Surface.Graph.Flags.Color.polar_point
#print axioms Surface.Graph.Flags.colored_euler
#print axioms Surface.Graph.Flags.colored_slope
#print axioms Surface.Band.Plan.all_levels
#print axioms Surface.Band.Plan.full_window
#print axioms Surface.Band.Plan.closed_connected
#print axioms Surface.Band.Plan.closed_support
#print axioms Surface.Band.Plan.closed_low
#print axioms Surface.Band.Plan.incident_both
#print axioms Surface.Band.Plan.different_faces
#print axioms Surface.Band.Plan.closed_two
#print axioms Surface.Band.Plan.same_degree
#print axioms Surface.Band.Plan.periodic_launch
#print axioms Surface.Band.Plan.source_in
#print axioms Surface.Band.Plan.all_starts
#print axioms Surface.Band.Plan.opposing
#print axioms Surface.Band.Plan.oriented_quotient
#print axioms Surface.Band.Check.orientation_data
#print axioms Surface.Band.Check.different
#print axioms Surface.Band.Check.toroidal
#print axioms Surface.Strips.Net.colored_lanes
#print axioms Surface.Strips.Net.bipartite
#print axioms Surface.Strips.Net.girth
#print axioms Surface.Strips.Net.colored_strip
#print axioms Surface.Graph.Flags.three_zero
#print axioms Surface.Graph.Flags.endpoint_iff
#print axioms Surface.Graph.Flags.fourth_optimal
#print axioms Surface.Graph.Flags.minima
#print axioms Surface.Graph.Flags.between
#print axioms Surface.Graph.Flags.positive_examples
#print axioms Surface.Graph.Flags.positive_euler_two
#print axioms Surface.Graph.Flags.positive_region
#print axioms Surface.Graph.Flags.positive_signs
#print axioms Surface.Layout.colored_certificate
#print axioms Surface.Examples.Prism.two_colored
#print axioms Surface.Examples.Prism.colored_point
#print axioms Surface.Examples.Dodecahedron.two_colored
#print axioms Surface.Examples.Dodecahedron.colored_point
#print axioms Surface.Examples.Truncated.two_colored
#print axioms Surface.Examples.Truncated.colored_point
#print axioms Surface.Graph.Flags.colored_included
#print axioms Surface.Graph.Flags.colored_examples
#print axioms Surface.Graph.Flags.colored_region
#print axioms Surface.Graph.Flags.colored_signs
#print axioms Surface.Rule.nonnegative
#print axioms Surface.Rule.six
#print axioms Surface.Rule.included
#print axioms Surface.Rule.attained
#print axioms Surface.Rule.bands
#print axioms Surface.Rule.controls
