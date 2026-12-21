import SurveyFlow

/-!
The columns of a block are reused at many stages. Successive stages meet in
one connector. A single extra row balances all the other columns. The support
restriction on that row is essential to the recurrence.
-/
namespace SurveyAffine.Chain

variable {X Y C K : Type} {L : Nat}

private theorem cons (a : X) (l : List X) (f : X → Int) :
    sumOn (a::l) f = f a + sumOn l f := by simp [sumOn]

private theorem sZero (l : List X) : sumOn l (fun _ => 0) = 0 := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [cons,ih,Int.add_zero]

private theorem sAdd (l : List X) (f g : X → Int) :
    sumOn l (fun x => f x + g x) = sumOn l f + sumOn l g := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [cons, ih]; omega

private theorem sMul (l : List X) (a : Int) (f : X → Int) :
    sumOn l (fun x => a * f x) = a * sumOn l f := by
  induction l with
  | nil => simp [sumOn]
  | cons x l ih => simp only [cons, ih, Int.mul_add]

private theorem sNeg (l : List X) (f : X → Int) :
    sumOn l (fun x => -(f x)) = -(sumOn l f) := by
  simpa using sMul l (-1) f

private theorem exchange (l : List X) (m : List Y) (f : X → Y → Int) :
    sumOn l (fun x => sumOn m (f x)) = sumOn m (fun y => sumOn l (fun x => f x y)) := by
  induction l with
  | nil => simp only [show ∀ f : X → Int, sumOn [] f = 0 from fun _ => rfl, sZero]
  | cons a l ih => simp only [cons, ih, sAdd]

private theorem pick [DecidableEq X] (l : List X) (nd : l.Nodup) (x : X) (hx : x ∈ l)
    (f : X → Int) : sumOn l (fun a => if a = x then f a else 0) = f x := by
  have aux (r : List X) (d : r.Nodup) :
      sumOn r (fun a => if a = x then f a else 0) = if x ∈ r then f x else 0 := by
    induction r with
    | nil => simp [sumOn]
    | cons a r ih =>
      rw [List.nodup_cons] at d
      rw [cons, ih d.2]
      by_cases e : a = x
      · subst a; simp [d.1]
      · simp [e, Ne.symm e]
  rw [aux l nd, ite_eq_left hx]

private theorem reindex [DecidableEq X] [DecidableEq Y] (l : List X) (m : List Y)
    (ld : l.Nodup) (md : m.Nodup) (la : ∀ x, x ∈ l) (ma : ∀ y, y ∈ m)
    (slot : X → Y) (inj : ∀ x y, slot x = slot y → x = y)
    (f : Y → Int) (s : ∀ y, (¬ ∃ x, y = slot x) → f y = 0) :
    sumOn m f = sumOn l (fun x => f (slot x)) := by
  have one (y : Y) :
      sumOn l (fun x => if y = slot x then f y else 0) = f y := by
    by_cases e : ∃ x, y = slot x
    · obtain ⟨x,rfl⟩ := e
      have h (a : X) : slot x = slot a ↔ a = x :=
        ⟨fun t => (inj _ _ t).symm, fun t => by rw [t]⟩
      simp only [h]
      exact pick l ld x (la x) (fun _ => f (slot x))
    · simp [s y e,sZero]
  have h := exchange l m (fun x y => if y = slot x then f y else 0)
  simp only [one, fun x => pick m md (slot x) (ma _) f] at h
  exact h.symm

/-- The two orientations differ by a fixed set of complemented coordinates. -/
def turn (M : Block C K) (odd : Bool) (k : K) (c : C) : Bool :=
  if odd && (M.bit k M.src != M.bit k M.dst) then !(M.bit k c) else M.bit k c

private theorem turn_inv (M : Block C K) (p : Bool) (v : C → Int) :
    Vanish M.cols (turn M p) v ↔ Vanish M.cols M.bit v := by
  have flip (k : K) :
      sumOn M.cols (fun c => if !(M.bit k c) then v c else 0) +
      sumOn M.cols (fun c => if M.bit k c then v c else 0) = sumOn M.cols v := by
    rw [← sAdd]
    congr 1
    funext c
    cases M.bit k c <;> simp
  have eq (h : sumOn M.cols v = 0) (k : K) :
      sumOn M.cols (fun c => if turn M p k c then v c else 0) = 0 ↔
      sumOn M.cols (fun c => if M.bit k c then v c else 0) = 0 := by
    have := flip k
    unfold turn
    by_cases e : (p && (M.bit k M.src != M.bit k M.dst)) = true
    · simp only [ite_eq_left e]; omega
    · simp only [ite_eq_right e]
  exact ⟨fun h => ⟨h.1,fun k => (eq h.1 k).mp (h.2 k)⟩,
    fun h => ⟨h.1,fun k => (eq h.1 k).mpr (h.2 k)⟩⟩

def parity (n : Nat) : Bool := decide (n % 2 = 1)

private theorem next (M : Block C K) (k : K) (i : Nat) :
    turn M (parity (i+1)) k M.src = turn M (parity i) k M.dst := by
  have h : parity (i+1) = !(parity i) := by
    apply Bool.eq_iff_iff.mpr
    simp [parity]; omega
  rw [h]
  unfold turn
  cases parity i <;> cases M.bit k M.src <;> cases M.bit k M.dst <;> rfl

abbrev Local (M : Block C K) := {c : C // c ≠ M.src ∧ c ≠ M.dst}
abbrev Label (M : Block C K) (L : Nat) := Fin (L+1) ⊕ (Bool × Local M)
abbrev Row (L : Nat) := Option (Fin L)

private def localsOf (M : Block C K) (l : List C)
    (h : ∀ c ∈ l, c ≠ M.src ∧ c ≠ M.dst) : List (Local M) :=
  l.attachWith _ h

private theorem down (M : Block C K) (l : List C)
    (h : ∀ c ∈ l, c ≠ M.src ∧ c ≠ M.dst) :
    (localsOf M l h).map Subtype.val = l := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [localsOf,List.attachWith_cons,List.map_cons]
    exact congrArg (List.cons a) (ih _)

private theorem forgetNd {f : X → Y} {l : List X} (h : (l.map f).Nodup) : l.Nodup := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons,List.nodup_cons] at h
    exact List.nodup_cons.mpr ⟨fun e => h.1 (List.mem_map.mpr ⟨a,e,rfl⟩),ih h.2⟩

variable (M : Block C K) [DecidableEq C]

private def rest := (M.cols.erase M.src).erase M.dst

private theorem left (c : C) (h : c ∈ rest M) : c ≠ M.src ∧ c ≠ M.dst := by
  constructor
  · intro e
    subst c
    exact M.colNd.not_mem_erase (List.mem_of_mem_erase h)
  · intro e
    subst c
    exact (M.colNd.erase M.src).not_mem_erase h

def locals : List (Local M) := localsOf M (rest M) (left M)

private theorem localsNd : (locals M).Nodup := by
  apply forgetNd (f := Subtype.val)
  rw [locals,down]
  exact (M.colNd.erase M.src).erase M.dst

private theorem localsAll (c : Local M) : c ∈ locals M := by
  apply (List.mem_attachWith (left M) c).mpr
  rw [rest,List.mem_erase_of_ne c.2.2,List.mem_erase_of_ne c.2.1]
  exact M.colAll _

private theorem countLocals : (locals M).length + 2 = M.cols.length := by
  have leftOver : M.dst ∈ M.cols.erase M.src :=
    (List.mem_erase_of_ne (Ne.symm M.apart)).mpr (M.colAll _)
  have a := List.length_erase_of_mem (M.colAll M.src)
  have b := List.length_erase_of_mem leftOver
  have e := congrArg List.length (down M (rest M) (left M))
  have n := List.length_pos_of_mem (M.colAll M.src)
  have t := List.length_pos_of_mem leftOver
  simp only [List.length_map] at e
  unfold locals rest at *
  omega

def pool (L : Nat) (p : Bool) : List (Label M L) :=
  (locals M).map (fun c => Sum.inr (p,c))

def labels (L : Nat) : List (Label M L) :=
  (List.finRange (L+1)).map Sum.inl ++ (pool M L false ++ pool M L true)

private theorem labelsNd (L : Nat) : (labels M L).Nodup := by
  have nd (p : Bool) : (pool M L p).Nodup :=
    List.Pairwise.map _ (fun _ _ h he => h (by simpa using he)) (localsNd M)
  rw [labels,List.nodup_append,List.nodup_append]
  refine ⟨List.Pairwise.map _ (fun _ _ h he => h (Sum.inl.inj he))
      (List.nodup_finRange _), ⟨nd false,nd true,?_⟩,?_⟩
  · intro a ha b hb
    obtain ⟨x,_,rfl⟩ := List.mem_map.mp ha
    obtain ⟨y,_,rfl⟩ := List.mem_map.mp hb
    simp
  · intro a ha b hb
    obtain ⟨x,_,rfl⟩ := List.mem_map.mp ha
    rcases List.mem_append.mp hb with he|he <;>
      obtain ⟨y,_,rfl⟩ := List.mem_map.mp he <;> simp

private theorem labelsAll (b : Label M L) : b ∈ labels M L := by
  rcases b with j|⟨p,c⟩
  · simp [labels,List.mem_finRange]
  · cases p <;> simp [labels,pool,localsAll]

def slot (i : Fin L) (c : C) : Label M L :=
  if a : c = M.src then Sum.inl i.castSucc else
  if b : c = M.dst then Sum.inl i.succ else Sum.inr (parity i.val,⟨c,a,b⟩)

@[simp] theorem start (i : Fin L) : slot M i M.src = Sum.inl i.castSucc := by simp [slot]
@[simp] theorem stop (i : Fin L) : slot M i M.dst = Sum.inl i.succ := by
  simp [slot,Ne.symm M.apart]

private theorem slotInj (i : Fin L) (x y : C) (h : slot M i x = slot M i y) : x = y := by
  unfold slot at h
  split at h <;> split at h <;> try split at h <;> try split at h
  all_goals simp_all [Fin.ext_iff]

def mask (L : Nat) (k : K) : Label M L → Bool
  | .inl j => turn M (parity j.val) k M.src
  | .inr (p,c) => turn M p k c.val

private theorem slotMask (i : Fin L) (k : K) (c : C) :
    mask M L k (slot M i c) = turn M (parity i.val) k c := by
  by_cases a : c = M.src
  · subst c; rw [start]; rfl
  by_cases b : c = M.dst
  · subst c; rw [stop]; exact next M _ _
  simp only [slot,dite_eq_right a,dite_eq_right b,mask]

def internal (b : Label M L) : Prop :=
  ∃ i j : Fin L, i.val + 1 = j.val ∧ b = Sum.inl j.castSucc

def allowed : Row L → Label M L → Prop
  | some i, b => ∃ c, b = slot M i c
  | none, b => ¬ internal M b

def net (L : Nat) : Network (Row L) (Label M L) K where
  rows := none :: (List.finRange L).map some
  cols := labels M L
  keys := M.keys
  rowNd := by
    rw [List.nodup_cons]
    exact ⟨by simp, List.Pairwise.map _ (fun _ _ h he => h (Option.some.inj he))
      (List.nodup_finRange _)⟩
  colNd := labelsNd M L
  keyNd := M.keyNd
  rowAll := by intro r; cases r <;> simp [List.mem_finRange]
  colAll := labelsAll M
  keyAll := M.keyAll
  admit := allowed M
  bit := mask M L

theorem size (L : Nat) :
    (net M L).size + 1 = 2 * L + 2 * M.cols.length + M.keys.length := by
  have := countLocals M
  simp only [Network.size,net,labels,pool,List.length_cons,List.length_map,
    List.length_append,List.length_finRange]
  omega

private theorem rowIff (i : Fin L) (f : Label M L → Int)
    (s : ∀ b, ¬ allowed M (some i) b → f b = 0) :
    Vanish (labels M L) (mask M L) f ↔ Vanish M.cols M.bit (fun c => f (slot M i c)) := by
  have total := reindex M.cols (labels M L) M.colNd (labelsNd M L)
    M.colAll (labelsAll M) (slot M i) (slotInj M i) f s
  have bits (k : K) :
      sumOn (labels M L) (fun b => if mask M L k b then f b else 0) =
      sumOn M.cols (fun c => if turn M (parity i.val) k c then f (slot M i c) else 0) := by
    have h := reindex M.cols (labels M L) M.colNd (labelsNd M L) M.colAll
      (labelsAll M) (slot M i) (slotInj M i) (fun b => if mask M L k b then f b else 0)
      (by intro b hb; simp [s b hb])
    simpa only [slotMask] using h
  rw [← turn_inv M (parity i.val)]
  simp only [Vanish,total,bits]

omit [DecidableEq C] in
private theorem mulBase (a : Int) : Vanish M.cols M.bit (fun c => a * M.v c) := by
  constructor
  · rw [sMul,M.base.1,Int.mul_zero]
  · intro k
    have h (c : C) :
        (if M.bit k c then a * M.v c else 0) = a * (if M.bit k c then M.v c else 0) := by
      cases M.bit k c <;> simp
    simp only [h,sMul,M.base.2,Int.mul_zero]

def scale (n : Nat) : Int := (-(M.amp : Int)) ^ n

def stage (i : Fin L) (b : Label M L) : Int :=
  sumOn M.cols (fun c => if b = slot M i c then scale M i.val * M.v c else 0)

private theorem stageSlot (i : Fin L) (x : C) :
    stage M i (slot M i x) = scale M i.val * M.v x := by
  have h (c : C) : slot M i x = slot M i c ↔ c = x :=
    ⟨fun e => (slotInj M i _ _ e).symm, fun e => by rw [e]⟩
  unfold stage
  simp only [h]
  exact pick M.cols M.colNd x (M.colAll x) (fun c => scale M i.val * M.v c)

private theorem stageSupport (i : Fin L) (b : Label M L)
    (h : ¬ allowed M (some i) b) : stage M i b = 0 := by
  have hn (c : C) : b ≠ slot M i c := fun he => h ⟨c,he⟩
  simp [stage,hn,sZero]

private theorem stageVanish (i : Fin L) : Vanish (labels M L) (mask M L) (stage M i) := by
  rw [rowIff M i _ (stageSupport M i)]
  simp only [stageSlot]
  exact mulBase M _

private theorem edge (i j : Fin L) (e : i.val + 1 = j.val) :
    slot M i M.dst = slot M j M.src := by
  rw [stop,start]
  exact congrArg Sum.inl (Fin.ext e)

private theorem two (i j : Fin L) (e : i.val + 1 = j.val)
    (f : Fin L → Label M L → Int)
    (s : ∀ t b, ¬ allowed M (some t) b → f t b = 0) :
    sumOn (List.finRange L) (fun t => f t (slot M j M.src)) =
    f i (slot M i M.dst) + f j (slot M j M.src) := by
  have ne : i ≠ j := by intro h; subst j; omega
  let b := slot M j M.src
  have splitEdge (t : Fin L) :
      f t b = (if t = i then f t b else 0) + (if t = j then f t b else 0) := by
    by_cases ti : t = i
    · subst t; simp [ne]
    by_cases tj : t = j
    · subst t; simp [Ne.symm ne]
    simp only [ite_eq_right ti,ite_eq_right tj,Int.add_zero]
    apply s t b
    rintro ⟨c,h⟩
    change slot M j M.src = slot M t c at h
    rw [start] at h
    by_cases hs : c = M.src
    · subst c; rw [start] at h
      have he := congrArg (@Fin.val (L+1)) (Sum.inl.inj h).symm
      exact tj (Fin.ext he)
    by_cases ht : c = M.dst
    · subst c; rw [stop] at h
      have he : j.val = t.val + 1 := congrArg Fin.val (Sum.inl.inj h)
      exact ti (Fin.ext (by omega))
    simp [slot,hs,ht] at h
  rw [edge M i j e]
  change sumOn (List.finRange L) (fun t => f t b) = f i b + f j b
  have h := congrArg (sumOn (List.finRange L)) (funext splitEdge)
  rw [sAdd,pick _ (List.nodup_finRange _) i (List.mem_finRange i) (fun t => f t b),
      pick _ (List.nodup_finRange _) j (List.mem_finRange j) (fun t => f t b)] at h
  exact h

/-- Place the negative sum in the last row. Internal connectors already cancel. -/
def balanced : Row L → Label M L → Int
  | some i, b => stage M i b
  | none, b => -sumOn (List.finRange L) (fun i => stage M i b)

private theorem cancels (b : Label M L) (h : internal M b) : balanced M none b = 0 := by
  obtain ⟨i,j,e,rfl⟩ := h
  change -sumOn (List.finRange L) (fun t => stage M t (Sum.inl j.castSucc)) = 0
  rw [← start M j, two M i j e (stage M) (stageSupport M),stageSlot,stageSlot,M.source,M.target]
  simp only [scale,← e,Int.pow_succ,Int.mul_neg,Int.mul_one]
  omega

private theorem balance_support (r : Row L) (b : Label M L)
    (h : ¬ allowed M r b) : balanced M r b = 0 := by
  cases r with
  | none => exact cancels M b (Classical.byContradiction h)
  | some i => exact stageSupport M i b h

private theorem balance_row (L : Nat) : Vanish (labels M L) (mask M L) (balanced M none) := by
  constructor
  · change sumOn (labels M L) (fun b => -sumOn (List.finRange L) (fun i => stage M i b)) = 0
    rw [sNeg,← exchange (List.finRange L) (labels M L) (stage M)]
    simp only [fun i => (stageVanish M i).1,sZero,Int.neg_zero]
  · intro k
    have bits (b : Label M L) :
        (if mask M L k b then balanced M none b else 0) =
        -sumOn (List.finRange L) (fun i => if mask M L k b then stage M i b else 0) := by
      cases mask M L k b <;> simp [balanced,sZero]
    simp only [bits]
    rw [sNeg,← exchange (List.finRange L) (labels M L) (fun i b =>
      if mask M L k b then stage M i b else 0)]
    simp only [fun i => (stageVanish M i).2 k,sZero,Int.neg_zero]

private theorem column (L : Nat) (f : Row L → Int) :
    sumOn (none :: (List.finRange L).map some) f =
      f none + sumOn (List.finRange L) (fun i => f (some i)) := by
  simp [sumOn,List.map_map,Function.comp_def]

theorem valid (L : Nat) : (net M L).Flow (balanced M) where
  supported := balance_support M
  row r := by
    cases r with
    | none => exact balance_row M _
    | some i => exact stageVanish M i
  col b := by
    change sumOn (none :: (List.finRange L).map some) (fun r => balanced M r b) = 0
    rw [column]
    simp only [balanced]; omega

variable {g : Row L → Label M L → Int}

/-- The coefficient on the incoming connector determines the whole row. -/
theorem readRow (h : (net M L).Flow g) (i : Fin L) (c : C) :
    g (some i) (slot M i c) = g (some i) (slot M i M.src) * M.v c := by
  apply M.unique (fun x => g (some i) (slot M i x)) _ c
  exact (rowIff M i (g (some i)) (h.supported (some i))).mp (h.row _)

private theorem recurrence (h : (net M L).Flow g) (i j : Fin L) (e : i.val + 1 = j.val) :
    g (some j) (slot M j M.src) = g (some i) (slot M i M.src) * (-(M.amp : Int)) := by
  let b := slot M j M.src
  have hx : g none b = 0 := by
    apply h.supported
    intro hb
    exact hb ⟨i,j,e,start M j⟩
  have hc := h.col b
  change sumOn (none :: (List.finRange L).map some) (fun r => g r b) = 0 at hc
  rw [column,hx,Int.zero_add] at hc
  have pair := two M i j e (fun t => g (some t)) (fun t => h.supported (some t))
  have he := pair.symm.trans hc
  rw [readRow M h i M.dst,M.target] at he
  rw [Int.mul_neg]; omega

def initial (p : 0 < L) : Fin L := ⟨0,p⟩
def finalIndex (p : 0 < L) : Fin L := ⟨L-1,by omega⟩

private theorem scales (p : 0 < L) (h : (net M L).Flow g) (i : Fin L) :
    g (some i) (slot M i M.src) =
      g (some (initial p)) (slot M (initial p) M.src) * scale M i.val := by
  rcases i with ⟨n,hn⟩
  induction n with
  | zero => simp [initial,scale]
  | succ n ih =>
    let t : Fin L := ⟨n,by omega⟩
    rw [recurrence M h t ⟨n+1,hn⟩ rfl]
    have prev := ih t.isLt
    change g (some t) (slot M t M.src) = _ at prev
    rw [prev]
    simp only [scale,Int.pow_succ,Int.mul_assoc]

theorem rigid (p : 0 < L) (h : (net M L).Flow g) (r : Row L) (b : Label M L) :
    g r b = g (some (initial p)) (slot M (initial p) M.src) * balanced M r b := by
  let a := g (some (initial p)) (slot M (initial p) M.src)
  have sr (i : Fin L) (u : Label M L) : g (some i) u = a * stage M i u := by
    by_cases s : allowed M (some i) u
    · obtain ⟨c,rfl⟩ := s
      rw [readRow M h i c,scales M p h i,stageSlot,Int.mul_assoc]
    · rw [h.supported (some i) u s,stageSupport M i u s,Int.mul_zero]
  cases r with
  | some i => exact sr i b
  | none =>
    have hc := h.col b
    change sumOn (none :: (List.finRange L).map some) (fun r => g r b) = 0 at hc
    rw [column] at hc
    simp only [sr,sMul] at hc
    change g none b = a * -sumOn (List.finRange L) (fun i => stage M i b)
    rw [Int.mul_neg]; omega

def witness (p : 0 < L) : (net M L).Witness (M.amp ^ L) where
  val := balanced M
  flow := valid M L
  r₀ := some (initial p)
  b₀ := slot M (initial p) M.src
  r₁ := some (finalIndex p)
  b₁ := slot M (finalIndex p) M.dst
  unit := by
    change stage M _ _ = 1
    rw [stageSlot,M.source]
    simp [scale,initial]
  terminal := by
    change (stage M (finalIndex p) (slot M (finalIndex p) M.dst)).natAbs = _
    rw [stageSlot,M.target,Int.natAbs_mul]
    simp only [scale,finalIndex,Int.natAbs_pow,Int.natAbs_neg,Int.natAbs_natCast]
    rw [← Nat.pow_succ,show (L-1).succ = L by omega]
  unique _ h := rigid M p h

end SurveyAffine.Chain

#print axioms SurveyAffine.Chain.size
#print axioms SurveyAffine.Chain.valid
#print axioms SurveyAffine.Chain.readRow
#print axioms SurveyAffine.Chain.rigid
#print axioms SurveyAffine.Chain.witness
