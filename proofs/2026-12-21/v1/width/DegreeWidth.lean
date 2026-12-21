import FourWidth

set_option maxHeartbeats 1800000

-- WidthDegrees.lean
section

/-!
The complete hierarchy for maximum incomparability degree, over finite
nonexceptional posets of width two. The value is attained precisely for
the positive caps below four. The finite transition lists used below are
checked by the existing search soundness theorem.
-/
namespace WidthTwo.Degree
open Ch Orders Paths Filter Topology
noncomputable section
set_option maxHeartbeats 5500000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

variable {α β : Type} [PartialOrder α] [PartialOrder β] {d : ℕ}

def Bound (d : ℕ) (α : Type) [PartialOrder α] [Fintype α] :=
  ∀ x : α, Four.degree x ≤ d

def scores (d : ℕ) : Set ℝ :=
  {z | ∃ A : Poset, WidthExactlyTwo A.carrier ∧ ¬DirectPagoda A ∧
    Bound d A.carrier ∧ z=delta A.carrier}

section
open scoped Classical
variable [Fintype α] [Fintype β]

theorem restrict (f : β → α) (hf : ∀ x y, f x ≤ f y ↔ x ≤ y)
    (h : Bound d α) : Bound d β := by
  intro x
  let g : {y : β // Inc x y} → {z : α // Inc (f x) z} :=
    fun y => ⟨f y.val,fun he => y.property.1 ((hf _ _).mp he),
      fun he => y.property.2 ((hf _ _).mp he)⟩
  have hg : Function.Injective g := by
    intro u v he
    have hr : f u.val = f v.val := congrArg Subtype.val he
    exact Subtype.ext (le_antisymm ((hf _ _).mp hr.le) ((hf _ _).mp hr.ge))
  exact le_trans (Fintype.card_le_of_injective g hg) (h (f x))

theorem exclude_star (h : Bound d α) (x : α) (g : Fin (d+1) → α)
    (hg : Function.Injective g) (hi : ∀ t, Inc x (g t)) : False := by
  let f : Fin (d+1) → {y : α // Inc x y} := fun t => ⟨g t,hi t⟩
  have hf : Function.Injective f := fun _ _ he => hg (congrArg Subtype.val he)
  have hh := le_trans (Fintype.card_le_of_injective f hf) (h x)
  rw [Fintype.card_fin] at hh
  omega

end

theorem deg_zero : scores 0 = ∅ := by
  refine Set.eq_empty_of_forall_notMem ?_
  rintro z ⟨A,hw,_,hd,_⟩
  obtain ⟨x,y,hi⟩ := hw.2
  exact exclude_star hd x (fun _ => y) (fun a b _ => Fin.ext (by omega))
    (fun _ => hi)

theorem pass_to_component {z : ℝ}
    (base : ∀ (A : Poset) (C : Labeling A.carrier), Bound d A.carrier →
      Indecomp C.strip → Essential C.strip → z ≤ balance C.strip) :
    ∀ r ∈ scores d, z ≤ r := by
  rintro r ⟨A,hw,hne,h,rfl⟩
  obtain ⟨C⟩ := has_labeling hw.1
  obtain ⟨xs,hc⟩ := C.valid.components
  obtain ⟨x,hx,he⟩ := (C.nonpagoda_iff hc).mp (mt (direct_iff A hw.1).mpr hne)
  have hi := (hc.2 x hx).indecomp he.1
  have hle := hc.le hx
  rw [C.balance_eq]
  refine le_trans ?_ hle
  obtain ⟨a,b,rfl⟩ := List.mem_iff_append.mp hx
  have hv := valid_flatten (xs:=a) (fun z hz => hc.2 _ (by simp [hz]))
  have hh : C.strip=a.flatten++x++b.flatten := by
    rw [←hc.1,List.flatten_append,List.flatten_cons,List.append_assoc]
  have hd := restrict (C.segment hh hi.valid) (C.segment_rel hh hv hi.valid) h
  have hA := base (realize x hi.valid) (canonical x hi.valid) hd
    (by rw [realized];exact hi) (by rw [realized];exact he)
  rwa [realized] at hA

/-- The endpoint conditions force d+1 consecutive incomparable neighbours. -/
def Star (d i j : ℕ) (w : Word) :=
  i+j+d+1 ≤ w.length ∧ bot (w.take (i+j+d+1)) ≤ i ∧ rightSum (w.take (i+j+1)) ≤ j

theorem no_star [Fintype α] (C : Labeling α) (hd : Bound d α)
    {i j : ℕ} (h : Star d i j C.strip) : False := by
  obtain ⟨hl,hx,hy⟩ := h
  have hn : C.strip.length=C.p+C.q := C.frame.corridor.length_word
  have H := prefix_steps C.strip
  have hi := (pace_range H.2 (t:=i+j+1) (by omega) (le_refl C.strip.length)).2
  have hj := (pace_range H.1 (t:=i+j+d+1) hl (le_refl C.strip.length)).2
  rw [List.take_length,C.sides.2] at hi
  rw [List.take_length,C.sides.1] at hj
  let I : Fin C.p := ⟨i,by omega⟩
  let J : Fin (d+1) → Fin C.q := fun t => ⟨j+t.val,by omega⟩
  let g := fun t => C.e (.inr (J t))
  have hg : Function.Injective g := by
    intro u v he
    have hJ : J u = J v := Sum.inr.inj (C.e.injective he)
    have h' : j+u.val = j+v.val := congrArg Fin.val hJ
    exact Fin.ext (by omega)
  refine exclude_star hd (C.e (.inl I)) g hg ?_
  intro t
  change ¬C.frame.xy I (J t) ∧ ¬C.frame.yx (J t) I
  rw [C.xcuts,C.ycuts]
  change ¬(i < bot (C.strip.take (i+(j+t.val)+1))) ∧
    ¬(j+t.val < rightSum (C.strip.take (j+t.val+i+1)))
  have Hx := (pace_range H.1 (t:=i+(j+t.val)+1) (by omega) hl).1
  have Hy := (pace_range H.2 (t:=i+j+1) (u:=j+t.val+i+1) (by omega) (by omega)).2
  omega

theorem reverse_counts (w : Word) (n : ℕ) :
    bot ((reflect w).take n) = rightSum (w.take n) ∧
    rightSum ((reflect w).take n) = bot (w.take n) := by
  induction w generalizing n with
  | nil => simp [bot,rightSum]
  | cons c w ih =>
    cases n with
    | zero => simp [bot,rightSum]
    | succ n =>
      have hh := ih n
      simp only [reflect_cons,List.take_succ_cons,bot_cons,rightSum_cons,hh.1,hh.2]
      cases c <;> exact ⟨rfl,rfl⟩

theorem no_star_right [Fintype α] (C : Labeling α) (hd : Bound d α)
    (hl : d+1 ≤ C.strip.length) (hx : bot (C.strip.take 1)=0)
    (hy : rightSum (C.strip.take (d+1))=0) : False := by
  apply no_star C.swap hd (i:=0) (j:=0)
  unfold Star
  simp only [C.strip_swap,reflect_length,Nat.zero_add,(reverse_counts _ _).1,(reverse_counts _ _).2]
  exact ⟨hl,hy.le,hx.le⟩

theorem cap_one (A : Poset) (C : Labeling A.carrier) (hd : Bound 1 A.carrier)
    (hi : Indecomp C.strip) (he : Essential C.strip) : (1:ℝ)/2 ≤ balance C.strip := by
  by_cases ht : C.strip.length=2
  · exact two_classified.minimum.2 ⟨C.strip,ht,hi,rfl⟩
  have hn := he.1
  have h₁ := hi.atom.internal (t:=2) (by decide) (by omega)
  have h₂ := Live.sum (Live.init (w:=C.strip) hi.valid.2
    (List.take_append_drop 2 C.strip).symm)
  rw [List.length_take,min_eq_left hn] at h₂
  obtain ⟨b,hb,_⟩ := hi.first
  have hx : bot (C.strip.take 1)=0 := by rw [hb];rfl
  have hy : rightSum (C.strip.take 1)=0 := by rw [hb];rfl
  by_cases h : bot (C.strip.take 2)=0
  · exact (no_star C hd (i:=0) (j:=0) ⟨hn,h.le,hy.le⟩).elim
  have hr : rightSum (C.strip.take 2)=0 := by omega
  exact (no_star_right C hd hn hx hr).elim

/-- Normalize either choice of chain names. -/
theorem exclude_low (C : Labeling α) {A H n : ℕ}
    (h : Low A H C.strip) (hn : n ≤ C.strip.length)
    (bad : ∀ D : Labeling α, Low A H D.strip → n ≤ D.strip.length →
      Named D.strip → False) : False := by
  rcases h.normal with hh|hh
  · exact bad C h hn hh
  apply bad C.swap
  · rw [C.strip_swap];exact h.exchange
  · rw [C.strip_swap,reflect_length];exact hn
  rw [C.strip_swap];exact hh

def twoD0 : Sheet := [[[],[],[],[],[(2,0)],[],[],[]]]
def twoD1 : Sheet := [[[(1,4),(4,6)],[],[(1,4),(4,6)],[],[(1,0),(4,2)],[],[(1,0),(4,2)],[]],[[],[],[],[],[],[],[],[]]]
def twoD2 : Sheet := [[[],[],[],[],[(1,4),(6,18)],[],[(1,4),(6,18)],[]],[[],[],[],[],[(1,4),(6,18)],[],[(1,4),(6,18)],[]],[[(1,6),(6,32)],[],[(1,6),(6,32)],[],[(2,0)],[],[(2,0)],[]],[[(1,6),(6,32)],[],[(1,6),(6,32)],[],[(2,0)],[],[],[]],[[],[],[],[(0,10),(5,36)],[],[],[],[(0,10),(5,36)]],[[],[(0,4),(5,26)],[],[(5,0)],[],[(0,4),(5,26)],[],[]],[[(1,0),(6,14)],[],[(1,0),(6,14)],[],[(2,0)],[],[],[]]]
def twoLayers : List Sheet := [twoD0,twoD1,twoD2]
theorem two_length : twoLayers.length = 3 := by decide +kernel
def threeD0 : Sheet := [[[],[],[],[],[(2,0)],[],[],[]]]
def threeD1 : Sheet := [[[(1,22),(4,29)],[],[(1,22),(4,29)],[],[(1,36),(4,121)],[],[(1,0),(4,2)],[]],[[],[],[],[],[],[],[],[]]]
def threeD2 : Sheet := [[[(1,4),(5,81),(6,124)],[],[(1,4),(5,81),(6,124)],[],[(1,22),(6,82)],[],[(1,22),(6,82)],[]],[[(1,4),(5,81),(6,124)],[],[(1,4),(5,81),(6,124)],[],[(1,22),(6,82)],[],[(1,22),(6,82)],[]],[[(1,100),(6,428)],[],[(1,100),(6,428)],[],[(2,0)],[],[(2,0)],[]],[[(1,100),(6,428)],[],[(1,100),(6,428)],[],[(2,0)],[],[],[]],[[],[],[],[],[],[],[],[]],[[],[(0,68),(5,354)],[],[(5,0)],[],[(0,68),(5,354)],[],[]],[[(1,3),(6,48)],[],[(1,3),(6,48)],[],[(2,0)],[],[],[]]]
def threeD3 : Sheet := [[[],[],[],[],[],[(0,16),(3,297),(8,1221)],[],[(0,16),(3,297),(8,1221)]],[[],[],[],[(3,0)],[],[],[],[(3,0)]],[[],[(3,36),(8,174)],[],[(3,36),(8,174)],[],[(3,36),(8,174)],[],[(3,36),(8,174)]],[[],[],[],[(3,0)],[],[],[],[]]]
def threeD4 : Sheet := [[[],[(0,242),(5,349),(6,42)],[],[(0,838),(5,1038),(9,453)],[(2,76),(5,261),(10,773)],[(0,290),(5,1001),(6,720)],[(2,76),(5,261),(10,773)],[(0,768),(5,1138)]],[[],[(0,616),(5,766),(9,311)],[],[(0,236),(5,1140)],[(2,76),(5,261),(10,773)],[(0,694),(5,1000)],[(2,76),(5,261),(10,773)],[(0,301),(5,810)]],[[],[(0,78),(5,98),(9,33)],[],[(0,162),(5,1002)],[],[(0,620),(5,862)],[],[(0,4),(5,13)]],[[],[(0,620),(5,862)],[],[(0,4),(5,13)],[],[(0,620),(5,862)],[],[(0,4),(5,13)]],[[],[(0,275),(5,412)],[],[(0,460),(5,1446)],[],[(0,275),(5,412)],[],[(0,460),(5,1446)]],[[],[],[],[],[(2,0)],[],[],[]]]
def threeD5 : Sheet := [[[],[(3,3),(4,940),(7,1386)],[],[(4,768),(7,1138)],[],[(3,3),(4,940),(7,1386)],[],[(4,768),(7,1138)]],[[],[(4,768),(7,1138)],[],[(4,768),(7,1138)],[],[(4,768),(7,1138)],[],[(4,768),(7,1138)]],[[],[(4,694),(7,1000)],[],[(4,694),(7,1000)],[],[(4,694),(7,1000)],[],[(4,694),(7,1000)]],[[],[(0,217),(7,1106)],[],[(3,0)],[],[(0,217),(7,1106)],[],[(3,0)]],[[],[(0,694),(4,3577),(7,7598)],[],[(0,256),(7,950),(11,63)],[],[(0,694),(4,3577),(7,7598)],[],[(0,620),(7,2346)]],[[],[(0,162),(7,1002)],[],[(3,0)],[],[(0,217),(7,1000)],[],[(3,0)]],[[],[(0,694),(4,3577),(7,7598)],[],[(0,620),(7,2346)],[],[(0,694),(4,3577),(7,7598)],[],[(0,620),(7,2346)]],[[],[(0,217),(7,1000)],[],[(3,0)],[],[(0,217),(7,1000)],[],[(3,0)]],[[],[(0,694),(4,3577),(7,7598)],[],[(0,620),(7,2346)],[],[(0,694),(4,3577),(7,7598)],[],[(0,620),(7,2346)]],[[],[(0,217),(7,1000)],[],[(3,0)],[],[(0,217),(7,1000)],[],[(3,0)]],[[],[(0,694),(4,3577),(7,7598)],[],[(0,620),(7,2346)],[],[(0,694),(4,3577),(7,7598)],[],[(0,620),(7,2346)]],[[],[(0,217),(7,1000)],[],[(3,0)],[],[(0,217),(7,1000)],[],[]],[[],[],[],[(0,91),(7,384)],[],[],[],[(0,91),(7,384)]],[[],[(0,366),(7,1964)],[],[(3,0)],[],[(0,366),(7,1964)],[],[(3,0)]],[[],[],[],[(0,91),(7,384)],[],[],[],[(0,91),(7,384)]],[[],[(0,366),(7,1964)],[],[(3,0)],[],[(0,366),(7,1964)],[],[]],[[],[(3,20),(12,402)],[],[(3,20),(12,402)],[],[(3,20),(12,402)],[],[(3,20),(12,402)]],[[],[],[],[(3,0)],[],[],[],[]]]
def threeD6 : Sheet := [[[(2,4376),(5,2988),(9,3127)],[(0,1802),(5,2464),(6,501)],[(2,460),(9,969)],[(0,184),(9,450)],[(2,4376),(5,2988),(9,3127)],[(0,1859),(5,5600),(6,4198)],[(2,460),(9,969)],[(0,609),(5,820)]],[[(2,4376),(5,2988),(9,3127)],[(0,1859),(5,5600),(6,4198)],[(2,460),(9,969)],[(0,609),(5,820)],[(2,4376),(5,2988),(9,3127)],[(0,1859),(5,5600),(6,4198)],[(2,460),(9,969)],[(0,609),(5,820)]],[[(2,3548),(5,2824),(9,2847)],[(0,1833),(5,4934),(6,2982)],[(2,322),(9,895)],[(0,540),(5,783)],[(2,3548),(5,2824),(9,2847)],[(0,1833),(5,4934),(6,2982)],[(2,322),(9,895)],[(0,540),(5,783)]],[[],[],[(1,2126),(2,17545),(9,55268)],[],[(2,0)],[],[(2,0)],[]],[[],[],[],[],[],[],[],[]],[[(1,2),(14,738)],[],[(1,2),(14,738)],[],[(2,0)],[],[],[]]]
def threeD7 : Sheet := [[[(1,9356),(4,13734),(8,863)],[],[(1,2966),(4,4452)],[(3,1271),(4,7318),(11,19763)],[(1,3930),(4,2979),(8,18846)],[],[(1,2654),(4,7626)],[(4,228),(11,671)]],[[],[],[],[],[],[],[],[]],[[],[],[],[(3,0)],[],[],[],[(3,0)]],[[],[(3,14),(16,1362)],[],[(3,14),(16,1362)],[],[(3,14),(16,1362)],[],[(3,14),(16,1362)]],[[],[],[],[(3,0)],[],[],[],[]]]
def threeD8 : Sheet := [[[(1,9557),(5,52706),(6,183502),(13,260063)],[],[(1,14255),(5,423860),(6,1584027),(13,3551228)],[],[(1,2018),(6,11239),(13,11756)],[],[(1,10196),(6,100839),(13,235370)],[]],[[(1,245),(6,1290)],[],[(1,245),(6,1290)],[],[(2,0)],[],[(2,0)],[]],[[],[(0,13130),(5,18185),(6,2814)],[],[(0,30070),(5,26094),(9,31813)],[],[(0,20542),(5,66561),(6,49316)],[],[(0,6072),(5,8554)]],[[],[(0,6742),(5,5748),(9,7435)],[],[(0,414),(9,2870)],[],[(0,5554),(5,7588)],[],[(0,2357),(5,6174)]],[[],[(0,20542),(5,66561),(6,49316)],[],[(0,6072),(5,8554)],[(5,2),(18,261)],[(0,20542),(5,66561),(6,49316)],[(5,2),(18,261)],[(0,6072),(5,8554)]],[[],[(0,5554),(5,7588)],[],[(0,2357),(5,6174)],[],[(0,5554),(5,7588)],[(5,2),(18,261)],[(0,2357),(5,6174)]],[[],[(0,10386),(5,8398),(9,12801)],[],[(0,726),(9,7646)],[],[(0,5036),(5,6622)],[],[(0,2098),(5,5691)]],[[],[(0,5036),(5,6622)],[],[(0,2098),(5,5691)],[],[(0,5036),(5,6622)],[],[(0,2098),(5,5691)]],[[],[(0,2207),(5,3144)],[],[(0,1368),(5,4248)],[],[(0,2207),(5,3144)],[],[(0,3576),(5,11050)]],[[],[],[],[],[(2,0)],[],[],[]]]
def threeD9 : Sheet := [[[],[(3,20079),(4,85740),(7,87734)],[],[(0,858),(4,22421),(7,34594)],[],[(3,20079),(4,85740),(7,87734)],[],[(4,6072),(7,8554)]],[[],[(0,858),(4,22421),(7,34594)],[],[(0,858),(4,22421),(7,34594)],[],[(4,6072),(7,8554)],[],[(4,6072),(7,8554)]],[[],[(3,20079),(4,85740),(7,87734)],[],[(4,6072),(7,8554)],[],[(3,20079),(4,85740),(7,87734)],[],[(4,6072),(7,8554)]],[[],[(4,6072),(7,8554)],[],[(4,6072),(7,8554)],[],[(4,6072),(7,8554)],[],[(4,6072),(7,8554)]],[[],[(0,24406),(4,233127),(7,407720)],[],[(0,5554),(7,20308)],[],[(0,24406),(4,233127),(7,407720)],[],[(0,5554),(7,20308)]],[[],[(0,17038),(7,62807),(11,33678)],[],[(3,0)],[],[(0,1833),(7,8394)],[],[(3,0)]],[[],[(0,24406),(4,233127),(7,407720)],[],[(0,5554),(7,20308)],[],[(0,24406),(4,233127),(7,407720)],[],[(0,5554),(7,20308)]],[[],[(0,1833),(7,8394)],[],[(3,0)],[],[(0,1833),(7,8394)],[],[(3,0)]],[[],[(3,20079),(4,85740),(7,87734)],[],[(4,6072),(7,8554)],[],[(3,20079),(4,85740),(7,87734)],[],[(4,6072),(7,8554)]],[[],[(4,6072),(7,8554)],[],[(4,6072),(7,8554)],[],[(4,6072),(7,8554)],[],[(4,6072),(7,8554)]],[[],[(0,24406),(4,233127),(7,407720)],[],[(0,5554),(7,20308)],[],[(0,24406),(4,233127),(7,407720)],[],[(0,5554),(7,20308)]],[[],[(0,1833),(7,8394)],[],[(3,0)],[],[(0,1833),(7,8394)],[],[(3,0)]],[[],[(0,24406),(4,233127),(7,407720)],[],[(0,5554),(7,20308)],[],[(0,24406),(4,233127),(7,407720)],[],[(0,5554),(7,20308)]],[[],[(0,6622),(4,124901),(11,456986)],[],[(0,570),(11,5099)],[],[(0,6622),(4,124901),(11,456986)],[],[(0,1678),(7,5952)]],[[],[(0,726),(11,7646)],[],[(3,0)],[],[(0,1833),(7,7652)],[],[(3,0)]],[[],[(0,6622),(4,124901),(11,456986)],[],[(0,1678),(7,5952)],[],[(0,6622),(4,124901),(11,456986)],[],[(0,1678),(7,5952)]],[[],[(0,1833),(7,7652)],[],[(3,0)],[],[(0,1833),(7,7652)],[],[(3,0)]],[[],[(0,6622),(4,124901),(11,456986)],[],[(0,1678),(7,5952)],[],[(0,6622),(4,124901),(11,456986)],[],[(0,1678),(7,5952)]],[[],[(0,1833),(7,7652)],[],[(3,0)],[],[(0,1833),(7,7652)],[],[(3,0)]],[[],[(0,6622),(4,124901),(11,456986)],[],[(0,1678),(7,5952)],[],[(0,6622),(4,124901),(11,456986)],[],[(0,1678),(7,5952)]],[[],[(0,1833),(7,7652)],[],[(3,0)],[],[(0,1833),(7,7652)],[],[]],[[],[(0,3144),(4,41192),(11,217004)],[],[(0,31),(7,126)],[],[(0,3144),(4,41192),(11,217004)],[],[(0,31),(7,126)]],[[],[(0,3046),(7,14972)],[],[(3,0)],[],[(0,3046),(7,14972)],[],[(3,0)]],[[],[(0,3144),(4,41192),(11,217004)],[],[(0,31),(7,126)],[],[(0,3144),(4,41192),(11,217004)],[],[(0,31),(7,126)]],[[],[(0,3046),(7,14972)],[],[(3,0)],[],[(0,3046),(7,14972)],[],[]],[[],[],[],[],[],[],[],[]],[[],[(0,308),(11,13788)],[],[(3,0)],[],[(0,308),(11,13788)],[],[]]]
def threeLayers : List Sheet := [threeD0,threeD1,threeD2,threeD3,threeD4,threeD5,threeD6,threeD7,threeD8,threeD9]
theorem three_length : threeLayers.length = 10 := by decide +kernel

theorem two_check : (search 3 8 [initial 3 8] twoLayers).all
    (fun s => decide (rightSum (s.w.take 2)=0)) = true := by decide +kernel

def segment3 : Word := [L,P,M,R,L,P,M,R,P]

theorem three_check :
    forced segment3 (search 37 106 [initial 37 106] threeLayers) = true := by
  decide +kernel

theorem two_long [Fintype α] (C : Labeling α) (hd : Bound 2 α)
    (h : Low 3 8 C.strip) (hn : 5 ≤ C.strip.length) (hh : Named C.strip) : False := by
  obtain ⟨b,he,hc⟩ := hh
  rw [he] at h hn hc
  have h₀ : Low 3 8 ([P]++b) := h
  have h₁ := h.initial ⟨b,rfl,hc⟩
  obtain ⟨s,hm,hx⟩ := search_prefix h₀ h₁ twoLayers (by rw [two_length];simp at hn;omega)
  have hc := two_check
  simp only [List.all_eq_true,decide_eq_true_eq] at hc
  have hh' := hc s hm
  change s.w=[]++b.take twoLayers.length at hx
  rw [hx,List.nil_append,two_length,List.take_take] at hh'
  apply no_star_right C hd
  · rw [he];omega
  · rw [he];rfl
  rw [he]
  change rightSum (P::b.take 2)=0
  rw [rightSum_cons,show P.right=0 by rfl,Nat.zero_add]
  exact hh'

theorem three_long [Fintype α] (C : Labeling α) (hd : Bound 3 α)
    (h : Low 37 106 C.strip) (hn : 12 ≤ C.strip.length) (hh : Named C.strip) : False := by
  obtain ⟨b,he,hc⟩ := hh
  rw [he] at h hc
  have h₀ : Low 37 106 ([P]++b) := h
  have hs := h.initial ⟨b,rfl,hc⟩
  obtain ⟨r,hr⟩ := required_prefix h₀ hs rfl
    (os:=threeLayers) (by rw [three_length];rw [he] at hn;simp at hn;omega)
    (by rw [three_length];decide) three_check
  have he' : C.strip=(P::segment3)++r := by rw [he,hr];rfl
  apply no_star C hd (i:=4) (j:=2)
  unfold Star
  refine ⟨by omega,?_⟩
  rw [he',List.take_append_of_le_length (show 4+2+3+1 ≤ (P::segment3).length by decide),
    List.take_append_of_le_length (show 4+2+1 ≤ (P::segment3).length by decide)]
  decide +kernel

def table (A H n : ℕ) :=
  (List.range (n+1)).all fun i =>
    let e := smallEntry i
    decide (i<2 ∨ i=3 ∨ (0 < e.b ∧ A*e.b ≤ e.a*H))

theorem short_bound {A H n : ℕ} {w : Word} (hc : table A H n=true)
    (hp : 0 < H) (hn : n≤56) (h : Indecomp w) (he : Essential w)
    (hw : w.length ≤ n) : (A:ℝ)/H ≤ balance w := by
  simp only [table,List.all_eq_true,List.mem_range,decide_eq_true_eq] at hc
  obtain ⟨hb,hg⟩ := ((hc w.length (by omega)).resolve_left
    (not_lt_of_ge he.1)).resolve_left he.2
  apply le_trans _ (mu_lower h)
  rw [mu,ite_eq_left (hw.trans hn),Entry.value,
    div_le_div_iff₀ (by exact_mod_cast hp) (by exact_mod_cast hb)]
  exact_mod_cast hg

theorem cap_two (A : Poset) (C : Labeling A.carrier) (hd : Bound 2 A.carrier)
    (hi : Indecomp C.strip) (he : Essential C.strip) : (3:ℝ)/8 ≤ balance C.strip := by
  by_cases hu : C.strip.length≤4
  · simpa using short_bound (show table 3 8 4=true by decide +kernel)
      (by decide) (by decide) hi he hu
  by_contra! hb
  have hlo : Low 3 8 C.strip := ⟨by decide,by decide,hi,by simpa using hb⟩
  exact exclude_low C hlo (n:=5) (by omega) (fun D => two_long D hd)

theorem cap_three (A : Poset) (C : Labeling A.carrier) (hd : Bound 3 A.carrier)
    (hi : Indecomp C.strip) (he : Essential C.strip) : (37:ℝ)/106 ≤ balance C.strip := by
  by_cases hu : C.strip.length≤11
  · simpa using short_bound (show table 37 106 11=true by decide +kernel)
      (by decide) (by decide) hi he hu
  by_contra! hb
  have hlo : Low 37 106 C.strip := ⟨by decide,by decide,hi,by simpa using hb⟩
  exact exclude_low C hlo (n:=12) (by omega) (fun D => three_long D hd)

/-- A right-to-left scan keeps only the next d letters of the suffix and
the signed discrepancy between its two coordinate counts and its length. -/
structure Window where
  look : Word
  level : ℤ
  ok : Bool
  deriving DecidableEq

def emptyWindow : Window := ⟨[],0,true⟩

def addLetter (d : ℕ) (c : Ch) (s : Window) : Window :=
  let u := (c::s.look).take d
  let h := s.level + c.left + c.right - 1
  ⟨u,h,s.ok && decide (u.length < d ∨ (h ≤ bot u ∧ h ≤ rightSum u))⟩

def sweep (d : ℕ) (s : Window) : Word → Window
  | [] => s
  | c::w => addLetter d c (sweep d s w)

def test (d : ℕ) (w : Word) := (sweep d emptyWindow w).ok

theorem sweep_append (d : ℕ) (s : Window) (a b : Word) :
    sweep d s (a++b) = sweep d (sweep d s b) a := by
  induction a with
  | nil => rfl
  | cons c a ih => simp only [List.cons_append,sweep,ih]

theorem sweep_counts (d : ℕ) (w : Word) :
    (sweep d emptyWindow w).look = w.take d ∧
    (sweep d emptyWindow w).level = (bot w : ℤ) + rightSum w - w.length := by
  induction w with
  | nil => simp [sweep,emptyWindow,bot,rightSum]
  | cons c w ih =>
    constructor
    · change (c::(sweep d emptyWindow w).look).take d = (c::w).take d
      rw [ih.1]
      cases d with
      | zero => rfl
      | succ k => rw [List.take_succ_cons,List.take_succ_cons,List.take_take,min_eq_left (by omega)]
    change (sweep d emptyWindow w).level + c.left + c.right - 1 =
      (bot (c::w) : ℤ) + rightSum (c::w) - (c::w).length
    rw [ih.2,bot_cons,rightSum_cons,List.length_cons]
    omega

theorem sweep_suffix {u v : Word} (h : test d (u++v)=true) : test d v=true := by
  induction u with
  | nil => exact h
  | cons c u ih =>
    apply ih
    simp only [test,List.cons_append,sweep,addLetter,Bool.and_eq_true] at h
    exact h.1

theorem sweep_level {w : Word} (h : test d w=true) (hd : 0 < d) (hw : d ≤ w.length) :
    (bot w : ℤ) + rightSum w - w.length ≤ bot (w.take d) ∧
    (bot w : ℤ) + rightSum w - w.length ≤ rightSum (w.take d) := by
  cases w with
  | nil => simp at hw;omega
  | cons c w =>
    have hh : (sweep d emptyWindow (c::w)).look.length < d ∨
        ((sweep d emptyWindow (c::w)).level ≤ bot (sweep d emptyWindow (c::w)).look ∧
         (sweep d emptyWindow (c::w)).level ≤ rightSum (sweep d emptyWindow (c::w)).look) := by
      unfold test at h
      rw [sweep] at h
      simp only [addLetter,Bool.and_eq_true,decide_eq_true_eq] at h
      exact h.2
    rw [(sweep_counts _ _).1,(sweep_counts _ _).2,List.length_take,min_eq_left hw] at hh
    exact hh.resolve_left (lt_irrefl _)

theorem clearance {w : Word} (hw : Valid w) (ht : test d w=true)
    (hd : 0 < d) {n : ℕ} (hn : n+d ≤ w.length) :
    n ≤ bot (w.take (n+d)) + rightSum (w.take n) ∧
    n ≤ rightSum (w.take (n+d)) + bot (w.take n) := by
  have decomp : w = w.take n ++ w.drop n := (List.take_append_drop _ _).symm
  have hs : test d (w.take n ++ w.drop n)=true := by rw [List.take_append_drop];exact ht
  have hv := sweep_level (sweep_suffix hs) hd (by rw [List.length_drop];omega)
  have he := endpoints hw
  have hlen : (w.take n).length=n := List.length_take.trans (min_eq_left (by omega))
  have hn' : w.take (n+d)=w.take n ++ (w.drop n).take d := by
    have hh := take_follow (w.take n) (w.drop n) d
    rw [List.take_append_drop,hlen] at hh
    exact hh
  rw [decomp,bot_append,rightSum_append,List.length_append,hlen] at he
  rw [hn',bot_append,rightSum_append]
  omega

theorem x_span (C : Labeling α) (ht : test d C.strip=true) (hd : 0 < d)
    (i : Fin C.p) (j k : Fin C.q)
    (hj : Inc (C.e (.inl i)) (C.e (.inr j))) (hk : Inc (C.e (.inl i)) (C.e (.inr k))) :
    k.val < j.val+d := by
  by_contra! hk'
  have hn : C.strip.length=C.p+C.q := C.frame.corridor.length_word
  have hl : i.val+k.val+1 ≤ C.strip.length := by omega
  have hu : i.val+j.val+1+d ≤ C.strip.length := by omega
  have hf := (clearance C.valid ht hd hu).1
  have hm := (pace_range (prefix_steps C.strip).1 (t:=i.val+j.val+1+d) (by omega) hl).1
  have h₁ : ¬C.frame.yx j i := hj.2
  have h₂ : ¬C.frame.xy i k := hk.1
  rw [C.ycuts,Nat.add_comm j.val i.val] at h₁
  rw [C.xcuts] at h₂
  omega

theorem y_span (C : Labeling α) (ht : test d C.strip=true) (hd : 0 < d)
    (j : Fin C.q) (i k : Fin C.p)
    (hi : Inc (C.e (.inr j)) (C.e (.inl i))) (hk : Inc (C.e (.inr j)) (C.e (.inl k))) :
    k.val < i.val+d := by
  by_contra! hk'
  have hn : C.strip.length=C.p+C.q := C.frame.corridor.length_word
  have hl : j.val+k.val+1 ≤ C.strip.length := by omega
  have hu : j.val+i.val+1+d ≤ C.strip.length := by omega
  have hf := (clearance C.valid ht hd hu).2
  have hs := (pace_range (prefix_steps C.strip).2 (t:=j.val+i.val+1+d) (by omega) hl).1
  have h₁ : ¬C.frame.xy i j := hi.2
  have h₂ : ¬C.frame.yx j k := hk.1
  rw [C.xcuts,Nat.add_comm i.val j.val] at h₁
  rw [C.ycuts] at h₂
  omega

section
open scoped Classical
variable [Fintype α]
theorem diameter_card {N : Type} [Fintype N] (f : N → ℕ) (hf : Function.Injective f)
    (span : ∀ x y, f x < f y + d) : Fintype.card N ≤ d := by
  by_cases h : Nonempty N
  · obtain ⟨y,_,hy⟩ := Finset.exists_min_image Finset.univ f
      (show (Finset.univ : Finset N).Nonempty from ⟨Classical.choice h,Finset.mem_univ _⟩)
    let g : N → Fin d := fun x => ⟨f x-f y,by have h₁ := span x y;have h₂ := hy x (Finset.mem_univ _);omega⟩
    have hg : Function.Injective g := by
      intro x z he
      have h₁ := hy x (Finset.mem_univ _)
      have h₂ := hy z (Finset.mem_univ _)
      have h₃ : f x-f y=f z-f y := congrArg Fin.val he
      exact hf (by omega)
    exact le_trans (Fintype.card_le_of_injective g hg) (by simp)
  have h₀ : IsEmpty N := ⟨fun x => h ⟨x⟩⟩
  rw [Fintype.card_eq_zero_iff.mpr h₀]
  exact Nat.zero_le _

theorem one_chain (C : Labeling α) (i : Fin C.p)
    (span : ∀ j k : Fin C.q, Inc (C.e (.inl i)) (C.e (.inr j)) →
      Inc (C.e (.inl i)) (C.e (.inr k)) → k.val < j.val+d) :
    Four.degree (C.e (.inl i)) ≤ d := by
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
  have hb (y : N) : Inc (C.e (.inl i)) (C.e (.inr (f y))) := by
    rw [hf]
    exact y.property
  apply diameter_card (N:=N) (fun y => (f y).val)
  · intro x y he
    have hh : f x=f y := Fin.ext he
    apply Subtype.ext
    rw [←hf x,←hf y,hh]
  exact fun x y => span _ _ (hb y) (hb x)

theorem checked_bound (C : Labeling α) (ht : test d C.strip=true) (hd : 0 < d) : Bound d α := by
  intro x
  obtain ⟨k,rfl⟩ := C.e.surjective x
  cases k with
  | inl i => exact one_chain C i (x_span C ht hd i)
  | inr j => exact one_chain C.swap j (y_span C ht hd j)
end

def Witness (d n : ℕ) (z : ℝ) : Prop :=
  ∃ A : Poset, Fintype.card A.carrier=n ∧ WidthExactlyTwo A.carrier ∧
    ¬Separated A.carrier ∧ ¬DirectPagoda A ∧ Bound d A.carrier ∧ delta A.carrier=z

theorem Witness.member {n : ℕ} {z : ℝ} (h : Witness d n z) : z ∈ scores d := by
  obtain ⟨A,_,hw,_,hn,hb,he⟩ := h
  exact ⟨A,hw,hn,hb,he.symm⟩

theorem realize_winner {n : ℕ} {w : Word} (hn : 2 ≤ n) (he : n≠3) (hd : 0 < d)
    (hm : w ∈ winners n) (hc : test d w=true) : Witness d n (mu n) := by
  obtain ⟨hl,hi,hv⟩ := (all_minima n hn).wins w hm
  let A := realize w hi.valid
  let C := canonical w hi.valid
  have hs : C.strip=w := realized w hi.valid
  obtain ⟨hw,ha⟩ := realized_atom w hi
  have hb : Bound d A.carrier := checked_bound C (by rw [hs];exact hc) hd
  have hcmp : Components C.strip [w] := by rw [hs];simp [Components,hi.atom]
  have hess : Essential w := by unfold Essential;omega
  have hp : ¬Pagoda A.carrier := (C.nonpagoda_iff hcmp).mpr ⟨w,by simp,hess⟩
  exact ⟨A,(realized_card w hi.valid).trans hl,hw,ha,mt (direct_iff A hw.1).mp hp,hb,
    (realized_delta w hi.valid).trans hv⟩

theorem one_witness : Witness 1 2 (1/2) := by
  rw [show (1:ℝ)/2=mu 2 by norm_num [mu,smallEntry,E2,Entry.value]]
  exact realize_winner (w:=[P,M]) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel)

theorem two_witness : Witness 2 5 (3/8) := by
  rw [show (3:ℝ)/8=mu 5 by norm_num [mu,smallEntry,E5,Entry.value]]
  exact realize_winner (w:=[P,L,R,L,M]) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel)

theorem three_witness : Witness 3 10 (37/106) := by
  rw [show (37:ℝ)/106=mu 10 by norm_num [mu,smallEntry,E10,Entry.value]]
  exact realize_winner (w:=[P,L,P,M,R,L,P,M,R,M]) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel)

theorem minimum_one : IsLeast (scores 1) (1/2) :=
  ⟨one_witness.member,fun _ hz => pass_to_component cap_one _ hz⟩

theorem minimum_two : IsLeast (scores 2) (3/8) :=
  ⟨two_witness.member,fun _ hz => pass_to_component cap_two _ hz⟩

theorem minimum_three : IsLeast (scores 3) (37/106) :=
  ⟨three_witness.member,fun _ hz => pass_to_component cap_three _ hz⟩

theorem infimum_four : IsGLB (scores 4) Ladder.infimum ∧ Ladder.infimum ∉ scores 4 :=
  Four.sharp_degree_four

def outerWindow : Window := ⟨[P,R,M,L,P],1,true⟩
def bridgeWindow : Window := ⟨[R,L,P,R,M],1,true⟩
def innerWindow : Window := ⟨[R,L,P,M,R],1,true⟩

theorem scan_reverse (m : ℕ) : sweep 5 emptyWindow (dual true (stem (m+1))) = outerWindow := by
  induction m with
  | zero => decide +kernel
  | succ m ih =>
    rw [stem_succ (m+1),dual_append,sweep_append,ih]
    decide +kernel

theorem scan_bridge (m : ℕ) : sweep 5 (sweep 5 emptyWindow (dual true (stem m))) [R,L] = bridgeWindow := by
  cases m with
  | zero => decide +kernel
  | succ m => rw [scan_reverse];decide +kernel

theorem scan_forward (m : ℕ) : (sweep 5 innerWindow (stem m)).ok=true := by
  induction m with
  | zero => decide +kernel
  | succ m ih =>
    rw [stem_succ,sweep_append,show sweep 5 innerWindow B=innerWindow by decide +kernel]
    exact ih

theorem periodic_check (m : ℕ) : test 5 (full m true [R,L]) = true := by
  unfold test full
  rw [sweep_append,sweep_append,scan_bridge]
  cases m with
  | zero => decide +kernel
  | succ m =>
    rw [stem_succ,sweep_append,show sweep 5 bridgeWindow B=innerWindow by decide +kernel]
    exact scan_forward m

theorem five_witness (m : ℕ) : Witness 5 (58+16*m) (mu (58+16*m)) :=
  realize_winner (by omega) (by omega) (by decide) (reflected_mem m) (periodic_check m)

theorem large_cap {d : ℕ} (hd : 5 ≤ d) : IsGLB (scores d) D ∧ D ∉ scores d := by
  have h (z : ℝ) (hz : z ∈ scores d) : D < z := by
    obtain ⟨A,hw,hp,_,rfl⟩ := hz
    rcases width_two_gap A hw with hh | hh
    · exact (hp hh.1).elim
    exact hh.2
  refine ⟨⟨fun z hz => (h z hz).le,?_⟩,fun hz => lt_irrefl _ (h _ hz)⟩
  intro z hz
  by_contra! hh
  obtain ⟨m,hm⟩ := (reflected_limit.eventually (gt_mem_nhds hh)).exists
  have ht : delta (reflectedOrder m).carrier ∈ scores d := by
    rw [(reflected_spec m).2.2.2.2.1]
    obtain ⟨A,hw,hp,hb,he⟩ := (five_witness m).member
    exact ⟨A,hw,hp,fun x => (hb x).trans hd,he⟩
  exact not_lt_of_ge (hz ht) hm

/-- All integer upper bounds on the number of incomparable neighbours,
using the same class of actual finite partial orders throughout. -/
theorem degree_hierarchy :
    scores 0 = ∅ ∧
    IsLeast (scores 1) (1/2) ∧ IsLeast (scores 2) (3/8) ∧ IsLeast (scores 3) (37/106) ∧
    (IsGLB (scores 4) Ladder.infimum ∧ Ladder.infimum ∉ scores 4) ∧
    ∀ d : ℕ, 5 ≤ d → IsGLB (scores d) D ∧ D ∉ scores d :=
  ⟨deg_zero,minimum_one,minimum_two,minimum_three,infimum_four,fun _ hd => large_cap hd⟩











end
end WidthTwo.Degree
end

-- Check every theorem in this unit.
#print axioms WidthTwo.Degree.restrict
#print axioms WidthTwo.Degree.exclude_star
#print axioms WidthTwo.Degree.deg_zero
#print axioms WidthTwo.Degree.pass_to_component
#print axioms WidthTwo.Degree.no_star
#print axioms WidthTwo.Degree.reverse_counts
#print axioms WidthTwo.Degree.no_star_right
#print axioms WidthTwo.Degree.cap_one
#print axioms WidthTwo.Degree.exclude_low
#print axioms WidthTwo.Degree.two_length
#print axioms WidthTwo.Degree.three_length
#print axioms WidthTwo.Degree.two_check
#print axioms WidthTwo.Degree.three_check
#print axioms WidthTwo.Degree.two_long
#print axioms WidthTwo.Degree.three_long
#print axioms WidthTwo.Degree.short_bound
#print axioms WidthTwo.Degree.cap_two
#print axioms WidthTwo.Degree.cap_three
#print axioms WidthTwo.Degree.sweep_append
#print axioms WidthTwo.Degree.sweep_counts
#print axioms WidthTwo.Degree.sweep_suffix
#print axioms WidthTwo.Degree.sweep_level
#print axioms WidthTwo.Degree.clearance
#print axioms WidthTwo.Degree.x_span
#print axioms WidthTwo.Degree.y_span
#print axioms WidthTwo.Degree.diameter_card
#print axioms WidthTwo.Degree.one_chain
#print axioms WidthTwo.Degree.checked_bound
#print axioms WidthTwo.Degree.Witness.member
#print axioms WidthTwo.Degree.realize_winner
#print axioms WidthTwo.Degree.one_witness
#print axioms WidthTwo.Degree.two_witness
#print axioms WidthTwo.Degree.three_witness
#print axioms WidthTwo.Degree.minimum_one
#print axioms WidthTwo.Degree.minimum_two
#print axioms WidthTwo.Degree.minimum_three
#print axioms WidthTwo.Degree.infimum_four
#print axioms WidthTwo.Degree.scan_reverse
#print axioms WidthTwo.Degree.scan_bridge
#print axioms WidthTwo.Degree.scan_forward
#print axioms WidthTwo.Degree.periodic_check
#print axioms WidthTwo.Degree.five_witness
#print axioms WidthTwo.Degree.large_cap
#print axioms WidthTwo.Degree.degree_hierarchy
