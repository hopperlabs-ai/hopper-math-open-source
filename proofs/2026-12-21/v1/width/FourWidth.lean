import Width

set_option maxHeartbeats 1800000

-- WidthFour.lean
section

/-!
For finite width-two posets outside the ordinal sums of the singleton and
the one-relation order on three points, the infimum at incomparability
degree at most four equals the broken-rung ladder limit. This is the
degree-four clause of Ben Boren's Conjecture 6.1 (November 2026).
-/
namespace WidthTwo.Four
open Ch Orders Paths Ladder Filter Topology
noncomputable section
set_option maxHeartbeats 3500000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

variable {α β : Type} [PartialOrder α] [PartialOrder β]

open scoped Classical in
/-- Number of distinct elements incomparable to a point in the actual partial order. -/
def degree [Fintype α] (x : α) : ℕ := Fintype.card {y : α // Inc x y}

def Bounded (α : Type) [PartialOrder α] [Fintype α] := ∀ x : α, degree x ≤ 4

section
open scoped Classical
variable [Fintype α] [Fintype β]

theorem restrict_degree (f : β → α) (hf : ∀ x y, f x ≤ f y ↔ x≤y)
    (h : Bounded α) : Bounded β := by
  intro x
  let g : {y : β // Inc x y} → {z : α // Inc (f x) z} :=
    fun y => ⟨f y.val,fun he => y.property.1 ((hf _ _).mp he),
      fun he => y.property.2 ((hf _ _).mp he)⟩
  have hg : Function.Injective g := by
    intro u v he
    have hr : f u.val = f v.val := congrArg Subtype.val he
    exact Subtype.ext (le_antisymm ((hf _ _).mp hr.le) ((hf _ _).mp hr.ge))
  exact le_trans (Fintype.card_le_of_injective g hg) (h (f x))

theorem no_five (h : Bounded α) (x : α) (g : Fin 5 → α)
    (hg : Function.Injective g) (hi : ∀ t, Inc x (g t)) : False := by
  let f : Fin 5 → {y : α // Inc x y} := fun t => ⟨g t,hi t⟩
  have hf : Function.Injective f := fun _ _ he => hg (congrArg Subtype.val he)
  have hh := le_trans (Fintype.card_le_of_injective f hf) (h x)
  rw [Fintype.card_fin] at hh
  omega

end

/-- A second possible block after the prescribed sixteen-step cap. -/
def spike : Word := [P,R,R,L,L,L,R,R]

theorem spike_five [Fintype α] (C : Labeling α) (h : Bounded α) {b : Word}
    (hw : C.strip = Ladder.front ++ spike ++ b) : False := by
  have hs := C.sides
  rw [hw,bot_append,rightSum_append,
    show bot (Ladder.front++spike)=11 by decide +kernel,
    show rightSum (Ladder.front++spike)=11 by decide +kernel] at hs
  let i : Fin C.p := ⟨8,by omega⟩
  let j : Fin 5 → Fin C.q := fun t => ⟨6+t.val,by omega⟩
  let g : Fin 5 → α := fun t => C.e (.inr (j t))
  have hg : Function.Injective g := by
    intro u v he
    have hj : j u = j v := Sum.inr.inj (C.e.injective he)
    have hd : 6+u.val = 6+v.val := congrArg Fin.val hj
    exact Fin.ext (by omega)
  refine no_five h (C.e (.inl i)) g hg ?_
  intro t
  have ho : ∀ k : Fin 5,
      bot ((Ladder.front++spike).take (8+(6+k.val)+1)) ≤ 8 ∧
      rightSum ((Ladder.front++spike).take (6+k.val+8+1)) ≤ 6+k.val := by
    decide +kernel
  change ¬C.frame.xy i (j t) ∧ ¬C.frame.yx (j t) i
  rw [C.xcuts,C.ycuts,hw]
  have hx : i.val+(j t).val+1 ≤ (Ladder.front++spike).length := by
    change 8+(6+t.val)+1 ≤ 24
    omega
  have hy : (j t).val+i.val+1 ≤ (Ladder.front++spike).length := by omega
  rw [List.take_append_of_le_length hx,List.take_append_of_le_length hy]
  exact ⟨not_lt_of_ge (ho t).1,not_lt_of_ge (ho t).2⟩

/-- Recheck the unrestricted list of surviving first blocks, preserving the
alternative that was previously ruled out by the ladder hypothesis. -/
theorem first_dichotomy :
    (search 348844 1000000 [firstSeed] firstData).all
      (fun t => decide (t.w.take 8 = B ∨ t.w.take 8 = spike)) = true := by
  decide +kernel

theorem forced_or_spike {b : Word} {x y : ℕ}
    (hw : Low 348844 1000000 (Ladder.front++b))
    (hu : run (dual true b) [1]=[x,y]) (hz : 64728*x<100000*y) (hl : 11<b.length) :
    b.take 8 = B ∨ b.take 8 = spike := by
  have hv : run Ladder.front [1]=[2640,2004] := by decide +kernel
  have hs : firstSeed.atSeam 348844 1000000 Ladder.front b :=
    seed_matches hw hv hu (Mix.one _) (by decide) (by decide) hz
  obtain ⟨s,hm,he⟩ := search_prefix hw hs firstData (by rwa [firstLen])
  have hh := first_dichotomy
  simp only [List.all_eq_true,List.mem_range,decide_eq_true_eq] at hh
  have hc := hh s hm
  change s.w=[]++b.take firstData.length at he
  rw [he,List.nil_append,firstLen,List.take_take] at hc
  exact hc

theorem propagate {w : Word} (h : Low 348844 1000000 w) (hb : balance w ≤ infimum)
    (seed : ∃ b, w=cap 1++b) : False := by
  have all (m : ℕ) : ∃ b, w=cap (m+1)++b := by
    induction m with
    | zero => exact seed
    | succ m ih =>
      obtain ⟨b,hbe⟩ := ih
      have hv : Valid (cap (m+1)++b) := hbe ▸ h.ind.valid
      obtain ⟨x,y,hu,hz⟩ := seed_bound hv (hbe ▸ hb)
      obtain ⟨p,r,hv',hp,h₁,h₂,h₃⟩ := advance (m+1)
      obtain ⟨z,he⟩ := next_block (hbe ▸ h) hv' hu hp (h₃ (by omega)) h₂ hz
      exact ⟨z,by rw [hbe,he,cap_step (m+1),List.append_assoc]⟩
  obtain ⟨b,he⟩ := all w.length
  have hh := congrArg List.length he
  rw [List.length_append,cap_length] at hh
  omega

theorem spike_required {w : Word} (hi : Indecomp w) (hn : 41≤w.length)
    (hb : balance w ≤ infimum) (hh : Named w) :
    ∃ r, w=Ladder.front++spike++r := by
  have hc : Low 3488434595928 10000000000000 w :=
    ⟨by decide,by decide,hi,by simpa using lt_of_le_of_lt hb infimum_bounds.2⟩
  have hl : Low 348844 1000000 w :=
    ⟨by decide,by decide,hi,lt_of_le_of_lt hb (lt_trans infimum_bounds.2 (by norm_num))⟩
  obtain ⟨b,hbe⟩ := named_front hc hh hn
  have hv : Valid (cap 0++b) := hbe ▸ hi.valid
  obtain ⟨x,y,hu,hz⟩ := seed_bound hv (hbe ▸ hb)
  have ht := hn
  rw [hbe,List.length_append,show Ladder.front.length=16 by rfl] at ht
  rcases forced_or_spike (hbe ▸ hl) hu hz (by omega) with he|he
  · have hstep : b=B++b.drop 8 := by rw [←he,List.take_append_drop]
    rw [hstep] at hbe
    have hseed : w=cap 1++b.drop 8 := by
      change w=(Ladder.front++B)++b.drop 8
      rw [List.append_assoc]
      exact hbe
    exact (propagate hl hb ⟨b.drop 8,hseed⟩).elim
  have hstep : b=spike++b.drop 8 := by rw [←he,List.take_append_drop]
  rw [hstep] at hbe
  exact ⟨b.drop 8,by rw [List.append_assoc]; exact hbe⟩

theorem atomic_bound [Fintype α] (C : Labeling α) (h : Bounded α)
    (hi : Indecomp C.strip) (he : Essential C.strip) : infimum < balance C.strip := by
  obtain ⟨hn,hne⟩ := he
  by_cases h₂ : C.strip.length=2
  · have hb : (1:ℝ)/2 ≤ balance C.strip :=
      two_classified.minimum.2 ⟨C.strip,h₂,hi,rfl⟩
    exact lt_of_lt_of_le (lt_trans infimum_bounds.2 (by norm_num)) hb
  by_cases hu : C.strip.length≤40
  · exact lt_of_lt_of_le (small_gap (by omega) hu) (mu_lower hi)
  by_contra! hb
  have hc : Low 3488434595928 10000000000000 C.strip :=
    ⟨by decide,by decide,hi,by simpa using lt_of_le_of_lt hb infimum_bounds.2⟩
  rcases hc.normal with hh|hh
  · obtain ⟨r,hr⟩ := spike_required hi (by omega) hb hh
    exact spike_five C h hr
  obtain ⟨r,hr⟩ := spike_required hi.reflectWord (by rw [reflect_length];omega)
    (by rw [balance_reflect hi];exact hb) hh
  exact spike_five C.swap h (C.strip_swap.trans hr)

theorem strict_four [Fintype α] (hw : WidthExactlyTwo α) (hne : ¬Pagoda α)
    (h : Bounded α) : infimum < delta α := by
  obtain ⟨C⟩ := has_labeling hw.1
  obtain ⟨xs,hc⟩ := C.valid.components
  obtain ⟨x,hx,he⟩ := (C.nonpagoda_iff hc).mp hne
  have hi := (hc.2 x hx).indecomp he.1
  have hle := hc.le hx
  rw [C.balance_eq]
  refine lt_of_lt_of_le ?_ hle
  obtain ⟨a,b,rfl⟩ := List.mem_iff_append.mp hx
  have hv := valid_flatten (xs:=a) (fun z hz => hc.2 _ (by simp [hz]))
  have hh : C.strip=a.flatten++x++b.flatten := by
    rw [←hc.1,List.flatten_append,List.flatten_cons,List.append_assoc]
  have hd := restrict_degree (C.segment hh hi.valid) (C.segment_rel hh hv hi.valid) h
  have hA := atomic_bound (canonical x hi.valid) hd
    (by rw [realized];exact hi) (by rw [realized];exact he)
  rwa [realized] at hA

/-- Prefix bounds with initial and final offsets. The allowed offsets are
two for X and three for Y, which bound the interval of incomparable indices. -/
def Band (a b c d : ℕ) (w : Word) : Prop :=
  a + w.length = 2 * bot w + c ∧ b + w.length = 2 * rightSum w + d ∧
    ∀ t : Fin (w.length + 1),
      a + t.val ≤ 2 * bot (w.take t.val) + 2 ∧
      b + t.val ≤ 2 * rightSum (w.take t.val) + 3

theorem Band.join {a b c d e f : ℕ} {u v : Word}
    (hu : Band a b c d u) (hv : Band c d e f v) : Band a b e f (u++v) := by
  obtain ⟨hx,hy,hU⟩ := hu
  obtain ⟨hz,hw,hV⟩ := hv
  refine ⟨by rw [List.length_append,bot_append];omega,
    by rw [List.length_append,rightSum_append];omega,?_⟩
  intro t
  have ht := t.isLt
  have hlen : (u++v).length = u.length + v.length := by rw [List.length_append]
  by_cases h : t.val ≤ u.length
  · rw [List.take_append_of_le_length h]
    exact hU ⟨t.val,by omega⟩
  have hV' := hV ⟨t.val-u.length,by omega⟩
  change c+(t.val-u.length) ≤ 2*bot (v.take (t.val-u.length))+2 ∧
    d+(t.val-u.length) ≤ 2*rightSum (v.take (t.val-u.length))+3 at hV'
  have he : (u++v).take t.val = u++v.take (t.val-u.length) := by
    exact Eq.trans (congrArg (fun k => (u++v).take k)
      (show t.val=u.length+(t.val-u.length) by omega)) (take_follow _ _ _)
  rw [he,bot_append,rightSum_append]
  omega

theorem sample_band (m : ℕ) : Band 0 0 0 0 (sample m) := by
  have left : Band 0 0 0 2 (cap m) := by
    induction m with
    | zero => unfold Band;decide +kernel
    | succ m ih =>
      rw [cap_step]
      exact ih.join (show Band 0 2 0 2 B by unfold Band;decide +kernel)
  have right : Band 0 2 0 0 (dual true (cap m)) := by
    clear left
    induction m with
    | zero => unfold Band;decide +kernel
    | succ m ih =>
      rw [cap_step,dual_append]
      exact (show Band 0 2 0 2 (dual true B) by unfold Band;decide +kernel).join ih
  exact (left.join (show Band 0 2 0 2 [R,L] by unfold Band;decide +kernel)).join right

theorem narrow (C : Labeling α) (hw : Band 0 0 0 0 C.strip)
    (i : Fin C.p) (j : Fin C.q) (hi : Inc (C.e (.inl i)) (C.e (.inr j))) :
    j.val ≤ i.val+1 ∧ i.val ≤ j.val+2 := by
  have hn : C.strip.length = C.p+C.q := C.frame.corridor.length_word
  have h := hw.2.2 ⟨i.val+j.val+1,by omega⟩
  change ¬C.frame.xy i j ∧ ¬C.frame.yx j i at hi
  rw [C.xcuts,C.ycuts,Nat.add_comm j.val i.val] at hi
  change 0+(i.val+j.val+1) ≤ 2*bot (C.strip.take (i.val+j.val+1))+2 ∧
    0+(i.val+j.val+1) ≤ 2*rightSum (C.strip.take (i.val+j.val+1))+3 at h
  omega

section
open scoped Classical
variable [Fintype α]

theorem one_side (C : Labeling α) (i : Fin C.p) (s : ℕ)
    (hi : ∀ j : Fin C.q, Inc (C.e (.inl i)) (C.e (.inr j)) →
      i.val ≤ j.val+s ∧ j.val+s ≤ i.val+3) : degree (C.e (.inl i)) ≤ 4 := by
  let N := {y : α // Inc (C.e (.inl i)) y}
  have opp (y : N) : ∃ j : Fin C.q, C.e (.inr j) = y.val := by
    obtain ⟨k,hk⟩ := C.e.surjective y.val
    cases k with
    | inr j => exact ⟨j,hk⟩
    | inl j =>
      have H := y.property
      rw [←hk] at H
      rcases le_total i j with he|he
      · exact (H.1 ((C.X _ _).mpr he)).elim
      exact (H.2 ((C.X _ _).mpr he)).elim
  choose f hf using opp
  have hb (y : N) : i.val ≤ (f y).val+s ∧ (f y).val+s ≤ i.val+3 :=
    hi (f y) (by rw [hf]; exact y.property)
  let g : N → Fin 4 := fun y => ⟨(f y).val+s-i.val,by have := hb y;omega⟩
  have hg : Function.Injective g := by
    intro y z he
    have hy := hb y
    have hz := hb z
    have h₁ : (f y).val+s-i.val = (f z).val+s-i.val := congrArg Fin.val he
    have h₂ : f y = f z := Fin.ext (by omega)
    apply Subtype.ext
    rw [←hf y,←hf z,h₂]
  exact le_trans (Fintype.card_le_of_injective g hg) (by simp)

theorem band_bound (C : Labeling α) (hw : Band 0 0 0 0 C.strip) : Bounded α := by
  intro x
  obtain ⟨k,rfl⟩ := C.e.surjective x
  cases k with
  | inl i =>
    apply one_side C i 2
    intro j hi
    have hh := narrow C hw i j hi
    omega
  | inr j =>
    apply one_side C.swap j 1
    intro i hi
    change Inc (C.e (.inr j)) (C.e (.inl i)) at hi
    have hh := narrow C hw i j hi.flip
    change j.val ≤ i.val+1 ∧ i.val+1 ≤ j.val+3
    omega
end

def scores : Set ℝ :=
  {z | ∃ A : Poset, WidthExactlyTwo A.carrier ∧ ¬DirectPagoda A ∧
    Bounded A.carrier ∧ z=delta A.carrier}

theorem sample_mem (m : ℕ) : balance (sample m)∈scores := by
  have ha := sample_ind m
  let A := realize (sample m) ha.valid
  let C := canonical (sample m) ha.valid
  have hs : C.strip=sample m := realized (sample m) ha.valid
  have hw : WidthExactlyTwo A.carrier := (realized_atom _ ha).1
  have hb : Bounded A.carrier := band_bound C (by rw [hs];exact sample_band m)
  have hc : Components C.strip [sample m] := by
    rw [hs]
    exact ⟨by simp,by simpa using ha.atom⟩
  have he : Essential (sample m) := by unfold Essential;rw [sample_length];omega
  have hn : ¬Pagoda A.carrier := (C.nonpagoda_iff hc).mpr ⟨sample m,by simp,he⟩
  exact ⟨A,hw,mt (direct_iff A hw.1).mp hn,hb,(realized_delta (sample m) ha.valid).symm⟩

/-- Ben Boren, Conjecture 6.1, degree-four clause. The lower bound is
strict at each finite order and is approached by the exhibited samples. -/
theorem sharp_degree_four : IsGLB scores infimum ∧ infimum∉scores := by
  have h (z : ℝ) (hz : z∈scores) : infimum<z := by
    obtain ⟨A,hw,hp,hd,rfl⟩ := hz
    exact strict_four hw (mt (direct_iff A hw.1).mpr hp) hd
  refine ⟨⟨fun z hz => (h z hz).le,?_⟩,fun hz => lt_irrefl _ (h _ hz)⟩
  intro z hz
  by_contra! hh
  obtain ⟨m,hm⟩ := (cap_limit.eventually (gt_mem_nhds hh)).exists
  exact not_lt_of_ge (le_trans (hz (sample_mem m)) (sample_upper m)) hm








end
end WidthTwo.Four
end

-- Check every theorem in this unit.
#print axioms WidthTwo.Four.restrict_degree
#print axioms WidthTwo.Four.no_five
#print axioms WidthTwo.Four.spike_five
#print axioms WidthTwo.Four.first_dichotomy
#print axioms WidthTwo.Four.forced_or_spike
#print axioms WidthTwo.Four.propagate
#print axioms WidthTwo.Four.spike_required
#print axioms WidthTwo.Four.atomic_bound
#print axioms WidthTwo.Four.strict_four
#print axioms WidthTwo.Four.Band.join
#print axioms WidthTwo.Four.sample_band
#print axioms WidthTwo.Four.narrow
#print axioms WidthTwo.Four.one_side
#print axioms WidthTwo.Four.band_bound
#print axioms WidthTwo.Four.sample_mem
#print axioms WidthTwo.Four.sharp_degree_four
