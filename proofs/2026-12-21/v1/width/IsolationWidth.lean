import DegreeWidth

set_option maxHeartbeats 1800000

-- WidthIsolation.lean
section

/-!
Isolation and classification of the minimum under maximum incomparability
degree three. The statement about the possible ordinal summands below uses
bijections of actual partial orders. A separate finite certificate treats
every competitor on ten points, including orders close to the optimum.
-/
namespace WidthTwo.Isolation
open Ch Orders Paths Degree
noncomputable section
set_option maxHeartbeats 10000000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

def barrier : ℝ := 3492/10000
def bottom : ℝ := 37/106
def mark : Word := [P,L,P,M,R,L,P,M,R,M]

theorem gap : bottom < barrier := by norm_num [bottom,barrier]
theorem endpoint : mu 10=bottom := by norm_num [mu,smallEntry,E10,Entry.value,bottom]
theorem unique_word : winners 10=[mark] := by decide +kernel
theorem member : mark ∈ winners 10 := by rw [unique_word];simp
theorem mark_ind : Indecomp mark := ((all_minima 10 (by decide)).wins _ member).2.1
theorem mark_score : balance mark=bottom :=
  ((all_minima 10 (by decide)).wins _ member).2.2.trans endpoint

/-- The representative from the ordinary two-chain realization. -/
def ten : Poset := realize mark mark_ind.valid

theorem ten_spec : Fintype.card ten.carrier=10 ∧ WidthExactlyTwo ten.carrier ∧
    ¬Separated ten.carrier ∧ ¬DirectPagoda ten ∧ Bound 3 ten.carrier ∧ delta ten.carrier=bottom := by
  let C : Labeling ten.carrier := canonical mark mark_ind.valid
  have hi := realized_atom mark mark_ind
  have hd : delta ten.carrier=bottom := (realized_delta mark mark_ind.valid).trans mark_score
  have hs : C.strip=mark := realized mark mark_ind.valid
  have hb : Bound 3 ten.carrier :=
    checked_bound C (by rw [hs];decide +kernel) (by decide)
  have hn := above_third C (show (1:ℝ)/3 < delta ten.carrier by rw [hd];norm_num [bottom])
  exact ⟨realized_card mark mark_ind.valid,hi.1,hi.2,mt (direct_iff ten hi.1.1).mp hn,hb,hd⟩

/-- A slightly higher threshold than the one used in the minimum theorem. -/
def tenTest : Entry := ⟨10,3492,10000,[mark]⟩

theorem ten_checked :
    pairsPass (search 3510000 10000000 [initial 3510000 10000000] layers10r4)
      (search 3510000 10000000 [initial 3510000 10000000] layers10r4)
      (smallVerdict tenTest)=true := by decide +kernel

theorem ten_named {w : Word} (hl : w.length=10) (hi : Indecomp w) (hb : balance w < barrier)
    (hn : Named w) : w=mark := by
  have hg : Low 3510000 10000000 w :=
    ⟨by decide,by decide,hi,lt_trans hb (by norm_num [barrier])⟩
  obtain ⟨s,hs⟩ := hg.normalDual
  have hstart : ∀ z : Word, Low 3510000 10000000 z → Named z →
      ∃ t, z=[P]++t ∧ (initial 3510000 10000000).atSeam 3510000 10000000 [P] t := by
    intro z hz h
    obtain ⟨t,rfl,hx⟩ := h
    exact ⟨t,rfl,hz.initial ⟨t,rfl,hx⟩⟩
  obtain ⟨i,j,hw,hp⟩ := joined_pass (s:=s) hg (by simp) (by simp)
    (hstart w hg hn) (hstart _ (hg.dualWord s) hs) rfl rfl
    (by rw [hl];decide +kernel) ten_checked
  have hq : within 3492 10000 w=true :=
    (within_iff (A:=3492) (H:=10000) hi.valid (by decide)).mpr (by simpa [barrier] using hb.le)
  change w=(P::i)++dual s (P::j) at hw
  simpa only [smallVerdict,tenTest,←hw,hq,Bool.not_true,Bool.or_false,
    decide_eq_true_eq,List.mem_singleton] using hp

theorem at_ten {w : Word} (hl : w.length=10) (hi : Indecomp w) (hb : balance w < barrier) :
    w=mark ∨ w=reflect mark := by
  have hg : Low 3510000 10000000 w :=
    ⟨by decide,by decide,hi,lt_trans hb (by norm_num [barrier])⟩
  rcases hg.normal with hn|hn
  · exact Or.inl (ten_named hl hi hb hn)
  have hh := ten_named (show (reflect w).length=10 by rwa [reflect_length])
      hi.reflectWord (by rwa [balance_reflect hi]) hn
  exact Or.inr ((reflect_reflect _).symm.trans (congrArg reflect hh))

def strictD0 : Sheet := [[[],[],[],[],[(2,0)],[],[],[]]]
def strictD1 : Sheet := [[[(1,1626),(4,2122)],[],[(1,1626),(4,2122)],[],[(1,290),(4,958)],[],[(1,0),(4,2)],[]],[[],[],[],[],[],[],[],[]]]
def strictD2 : Sheet := [[[(1,356),(5,5793),(6,8848)],[],[(1,356),(5,5793),(6,8848)],[],[(1,1626),(6,5872)],[],[(1,1626),(6,5872)],[]],[[(1,356),(5,5793),(6,8848)],[],[(1,356),(5,5793),(6,8848)],[],[(1,1626),(6,5872)],[],[(1,1626),(6,5872)],[]],[[(1,2380),(6,10118)],[],[(1,2380),(6,10118)],[],[(2,0)],[],[(2,0)],[]],[[(1,2380),(6,10118)],[],[(1,2380),(6,10118)],[],[(2,0)],[],[],[]],[[],[],[],[],[],[],[],[]],[[],[(0,1626),(5,8372)],[],[(5,0)],[],[(0,1626),(5,8372)],[],[]],[[(1,376),(6,4622)],[],[(1,376),(6,4622)],[],[(2,0)],[],[],[]]]
def strictD3 : Sheet := [[[],[],[],[],[],[(0,396),(3,7023),(8,28828)],[],[(0,396),(3,7023),(8,28828)]],[[],[],[],[(3,0)],[],[],[],[(3,0)]],[[],[(3,872),(8,4126)],[],[(3,872),(8,4126)],[],[(3,872),(8,4126)],[],[(3,872),(8,4126)]],[[],[],[],[(3,0)],[],[],[],[]]]
def strictD4 : Sheet := [[[],[(0,5714),(5,8253),(6,1030)],[],[(0,19800),(5,24560),(9,10637)],[(2,601),(5,2056),(10,6090)],[(0,6902),(5,23649),(6,16946)],[(2,601),(5,2056),(10,6090)],[(0,402),(5,596)]],[[],[(0,14562),(5,18132),(9,7303)],[],[(0,1118),(5,5380)],[(2,601),(5,2056),(10,6090)],[(0,16388),(5,23610)],[(2,601),(5,2056),(10,6090)],[(0,7122),(5,19126)]],[[],[(0,1864),(5,2340),(9,793)],[],[(0,3848),(5,23650)],[],[(0,14642),(5,20356)],[],[(0,4),(5,13)]],[[],[(0,14642),(5,20356)],[],[(0,4),(5,13)],[],[(0,14642),(5,20356)],[],[(0,4),(5,13)]],[[],[(0,3253),(5,4870)],[],[(0,10872),(5,34126)],[],[(0,3253),(5,4870)],[],[(0,10872),(5,34126)]],[[],[],[],[],[(2,0)],[],[],[]]]
def strictD5 : Sheet := [[[],[(4,402),(7,596)],[],[(4,402),(7,596)],[],[(4,402),(7,596)],[],[(4,402),(7,596)]],[[],[(4,402),(7,596)],[],[(4,402),(7,596)],[],[(4,402),(7,596)],[],[(4,402),(7,596)]],[[],[(4,16388),(7,23610)],[],[(4,16388),(7,23610)],[],[(4,16388),(7,23610)],[],[(4,16388),(7,23610)]],[[],[(0,5138),(7,26110)],[],[(3,0)],[],[(0,5138),(7,26110)],[],[(3,0)]],[[],[(0,16464),(4,84213),(7,179320)],[],[(0,6070),(7,22496),(11,1431)],[],[(0,16464),(4,84213),(7,179320)],[],[(0,14642),(7,55356)]],[[],[(0,3848),(7,23650)],[],[(3,0)],[],[(0,5138),(7,23610)],[],[(3,0)]],[[],[(0,16464),(4,84213),(7,179320)],[],[(0,14642),(7,55356)],[],[(0,16464),(4,84213),(7,179320)],[],[(0,14642),(7,55356)]],[[],[(0,5138),(7,23610)],[],[(3,0)],[],[(0,5138),(7,23610)],[],[(3,0)]],[[],[(0,16464),(4,84213),(7,179320)],[],[(0,14642),(7,55356)],[],[(0,16464),(4,84213),(7,179320)],[],[(0,14642),(7,55356)]],[[],[(0,5138),(7,23610)],[],[(3,0)],[],[(0,5138),(7,23610)],[],[(3,0)]],[[],[(0,16464),(4,84213),(7,179320)],[],[(0,14642),(7,55356)],[],[(0,16464),(4,84213),(7,179320)],[],[(0,14642),(7,55356)]],[[],[(0,5138),(7,23610)],[],[(3,0)],[],[(0,5138),(7,23610)],[],[]],[[],[],[],[(0,3253),(7,13620)],[],[],[],[(0,3253),(7,13620)]],[[],[(0,8650),(7,46348)],[],[(3,0)],[],[(0,8650),(7,46348)],[],[(3,0)]],[[],[],[],[(0,3253),(7,13620)],[],[],[],[(0,3253),(7,13620)]],[[],[(0,8650),(7,46348)],[],[(3,0)],[],[(0,8650),(7,46348)],[],[]],[[],[(3,30),(12,593)],[],[(3,30),(12,593)],[],[(3,30),(12,593)],[],[(3,30),(12,593)]],[[],[],[],[(3,0)],[],[],[],[]]]
def strictD6 : Sheet := [[[(2,103100),(5,70096),(9,74301)],[(0,42386),(5,58134),(6,11977)],[(2,10872),(9,22876)],[(0,290),(9,708)],[(2,103100),(5,70096),(9,74301)],[(0,44039),(5,132178),(6,98780)],[(2,10872),(9,22876)],[(0,958),(5,1290)]],[[(2,103100),(5,70096),(9,74301)],[(0,44039),(5,132178),(6,98780)],[(2,10872),(9,22876)],[(0,958),(5,1290)],[(2,103100),(5,70096),(9,74301)],[(0,44039),(5,132178),(6,98780)],[(2,10872),(9,22876)],[(0,958),(5,1290)]],[[(2,27858),(5,22094),(9,22545)],[(0,43405),(5,116464),(6,70128)],[(2,7618),(9,21130)],[(0,6378),(5,9245)],[(2,27858),(5,22094),(9,22545)],[(0,43405),(5,116464),(6,70128)],[(2,7618),(9,21130)],[(0,6378),(5,9245)]],[[],[],[(1,7132),(2,59093),(9,186272)],[],[(2,0)],[],[(2,0)],[]],[[],[(0,14642),(5,25356)],[],[(0,5372),(5,17626)],[],[(0,14642),(5,25356)],[],[(0,5372),(5,17626)]],[[(1,138),(14,34860)],[],[(1,138),(14,34860)],[],[(2,0)],[],[],[]]]
def strictD7 : Sheet := [[[(1,220902),(4,324764),(8,19331)],[],[(1,69960),(4,105038)],[(3,29695),(4,172466),(11,466586)],[(1,278476),(4,212809),(8,1331212)],[],[(1,62618),(4,179880)],[(4,5396),(11,15852)]],[[],[],[],[],[],[],[],[]],[[],[],[],[(3,0)],[],[],[],[(3,0)]],[[],[],[],[],[],[],[],[]],[[],[],[],[(3,0)],[],[],[],[]]]
def strictD8 : Sheet := [[[(1,224333),(5,1226830),(6,4310378),(13,6168455)],[],[(1,354887),(5,9870432),(6,37313603),(13,83908574)],[],[(1,47086),(6,263559),(13,279352)],[],[(1,238880),(6,2374759),(13,5556358)],[]],[[(1,4638),(6,24360)],[],[(1,4638),(6,24360)],[],[(2,0)],[],[(2,0)],[]],[[],[(0,308770),(5,428889),(6,67338)],[],[(0,709928),(5,618704),(9,746365)],[],[(0,486802),(5,1570905),(6,1159790)],[],[(0,28642),(5,40356)]],[[],[(0,159236),(5,136430),(9,174331)],[],[(0,9800),(9,67698)],[],[(0,130992),(5,179006)],[],[(0,1588),(5,4160)]],[[],[(0,486802),(5,1570905),(6,1159790)],[],[(0,28642),(5,40356)],[],[(0,486802),(5,1570905),(6,1159790)],[],[(0,28642),(5,40356)]],[[],[(0,130992),(5,179006)],[],[(0,1588),(5,4160)],[],[(0,130992),(5,179006)],[],[(0,1588),(5,4160)]],[[],[(0,245492),(5,199880),(9,299625)],[],[(0,17180),(9,180318)],[],[(0,118770),(5,156228)],[],[(0,3535),(5,9588)]],[[],[(0,118770),(5,156228)],[],[(0,3535),(5,9588)],[],[(0,118770),(5,156228)],[],[(0,3535),(5,9588)]],[[(5,912),(18,96586)],[],[(5,912),(18,96586)],[],[(5,912),(18,96586)],[],[(5,912),(18,96586)],[]],[[(5,912),(18,96586)],[],[(5,912),(18,96586)],[],[(5,912),(18,96586)],[],[(5,912),(18,96586)],[]],[[(1,158),(18,72340)],[],[(1,158),(18,72340)],[],[(2,0)],[],[(2,0)],[]],[[(1,158),(18,72340)],[],[(1,158),(18,72340)],[],[(2,0)],[],[],[]],[[],[(0,26031),(5,37092)],[],[(0,32300),(5,100198)],[],[(0,26031),(5,37092)],[],[(0,16872),(5,52126)]],[[],[],[],[],[],[],[],[]]]
def strictD9 : Sheet := [[[],[(3,463995),(4,2019408),(7,2081594)],[],[(0,16856),(4,535117),(7,813024)],[],[(3,463995),(4,2019408),(7,2081594)],[],[(4,28642),(7,40356)]],[[],[(0,16856),(4,535117),(7,813024)],[],[(0,16856),(4,535117),(7,813024)],[],[(4,28642),(7,40356)],[],[(4,28642),(7,40356)]],[[],[(3,463995),(4,2019408),(7,2081594)],[],[(4,28642),(7,40356)],[],[(3,463995),(4,2019408),(7,2081594)],[],[(4,28642),(7,40356)]],[[],[(4,28642),(7,40356)],[],[(4,28642),(7,40356)],[],[(4,28642),(7,40356)],[],[(4,28642),(7,40356)]],[[],[(0,193790),(4,1828647),(7,3207560)],[],[(0,130992),(7,479006)],[],[(0,193790),(4,1828647),(7,3207560)],[],[(0,130992),(7,479006)]],[[],[(0,44752),(7,165767),(11,86978)],[],[(3,0)],[],[(0,8646),(7,39602)],[],[(3,0)]],[[],[(0,193790),(4,1828647),(7,3207560)],[],[(0,130992),(7,479006)],[],[(0,193790),(4,1828647),(7,3207560)],[],[(0,130992),(7,479006)]],[[],[(0,8646),(7,39602)],[],[(3,0)],[],[(0,8646),(7,39602)],[],[(3,0)]],[[],[(3,463995),(4,2019408),(7,2081594)],[],[(4,28642),(7,40356)],[],[(3,463995),(4,2019408),(7,2081594)],[],[(4,28642),(7,40356)]],[[],[(4,28642),(7,40356)],[],[(4,28642),(7,40356)],[],[(4,28642),(7,40356)],[],[(4,28642),(7,40356)]],[[],[(3,463995),(4,2019408),(7,2081594)],[],[(4,28642),(7,40356)],[],[(3,463995),(4,2019408),(7,2081594)],[],[(4,28642),(7,40356)]],[[],[(4,28642),(7,40356)],[],[(4,28642),(7,40356)],[],[(4,28642),(7,40356)],[],[(4,28642),(7,40356)]],[[],[(0,193790),(4,1828647),(7,3207560)],[],[(0,130992),(7,479006)],[],[(0,193790),(4,1828647),(7,3207560)],[],[(0,130992),(7,479006)]],[[],[(0,8646),(7,39602)],[],[(3,0)],[],[(0,8646),(7,39602)],[],[(3,0)]],[[],[(0,193790),(4,1828647),(7,3207560)],[],[(0,130992),(7,479006)],[],[(0,193790),(4,1828647),(7,3207560)],[],[(0,130992),(7,479006)]],[[],[(0,8646),(7,39602)],[],[(3,0)],[],[(0,8646),(7,39602)],[],[]],[[],[(0,159344),(4,2936825),(11,10783828)],[],[(0,13490),(11,120258)],[],[(0,159344),(4,2936825),(11,10783828)],[],[(0,118770),(7,421228)]],[[],[(0,17180),(11,180318)],[],[(3,0)],[],[(0,8646),(7,36102)],[],[(3,0)]],[[],[(0,159344),(4,2936825),(11,10783828)],[],[(0,118770),(7,421228)],[],[(0,159344),(4,2936825),(11,10783828)],[],[(0,118770),(7,421228)]],[[],[(0,8646),(7,36102)],[],[(3,0)],[],[(0,8646),(7,36102)],[],[(3,0)]],[[],[(0,159344),(4,2936825),(11,10783828)],[],[(0,118770),(7,421228)],[],[(0,159344),(4,2936825),(11,10783828)],[],[(0,118770),(7,421228)]],[[],[(0,8646),(7,36102)],[],[(3,0)],[],[(0,8646),(7,36102)],[],[(3,0)]],[[],[(0,159344),(4,2936825),(11,10783828)],[],[(0,118770),(7,421228)],[],[(0,159344),(4,2936825),(11,10783828)],[],[(0,118770),(7,421228)]],[[],[(0,8646),(7,36102)],[],[(3,0)],[],[(0,8646),(7,36102)],[],[]],[[],[(0,75572),(4,967328),(11,5120847)],[],[(0,26031),(7,103342)],[],[(0,75572),(4,967328),(11,5120847)],[],[(0,26031),(7,103342)]],[[],[(0,71826),(7,353172)],[],[(3,0)],[],[(0,71826),(7,353172)],[],[(3,0)]],[[],[(0,75572),(4,967328),(11,5120847)],[],[(0,26031),(7,103342)],[],[(0,75572),(4,967328),(11,5120847)],[],[(0,26031),(7,103342)]],[[],[(0,71826),(7,353172)],[],[(3,0)],[],[(0,71826),(7,353172)],[],[]],[[],[],[],[],[],[],[],[]],[[],[(0,7262),(11,325236)],[],[(3,0)],[],[(0,7262),(11,325236)],[],[]],[[(1,60198),(4,297300)],[],[(1,60198),(4,297300)],[],[(4,0)],[],[],[]]]
def strictLayers : List Sheet := [strictD0,strictD1,strictD2,strictD3,strictD4,strictD5,strictD6,strictD7,strictD8,strictD9]

theorem strict_length : strictLayers.length=10 := by decide +kernel

theorem strict_check :
    forced segment3 (search 3492 10000 [initial 3492 10000] strictLayers)=true := by
  decide +kernel

theorem no_long {α : Type} [PartialOrder α] [Fintype α] (C : Labeling α)
    (hd : Bound 3 α) (h : Low 3492 10000 C.strip)
    (hn : 12 ≤ C.strip.length) (hh : Named C.strip) : False := by
  obtain ⟨b,he,hc⟩ := hh
  rw [he] at h hc
  have h₀ : Low 3492 10000 ([P]++b) := h
  have hs := h.initial ⟨b,rfl,hc⟩
  obtain ⟨r,hr⟩ := required_prefix h₀ hs rfl
    (os:=strictLayers) (by rw [strict_length];rw [he] at hn;simp at hn;omega)
    (by rw [strict_length];decide) strict_check
  have he' : C.strip=(P::segment3)++r := by rw [he,hr];rfl
  apply no_star C hd (i:=4) (j:=2)
  unfold Degree.Star
  refine ⟨by omega,?_⟩
  rw [he',List.take_append_of_le_length (show 4+2+3+1 ≤ (P::segment3).length by decide),
    List.take_append_of_le_length (show 4+2+1 ≤ (P::segment3).length by decide)]
  decide +kernel

theorem short {n : ℕ} (hl : 2 ≤ n) (hu : n≤11) (he : n≠3) (hk : n≠10) :
    barrier ≤ mu n := by
  interval_cases n <;> first | omega | norm_num [barrier,mu,smallEntry,Entry.value,
    E2,E4,E5,E6,E7,E8,E9,E11]

theorem atom {α : Type} [PartialOrder α] [Fintype α] (C : Labeling α)
    (hd : Bound 3 α) (hi : Indecomp C.strip) (he : Essential C.strip)
    (hb : balance C.strip < barrier) : C.strip=mark ∨ C.strip=reflect mark := by
  by_cases hk : C.strip.length=10
  · exact at_ten hk hi hb
  by_cases hu : C.strip.length≤11
  · exact (not_le_of_gt hb ((short he.1 hu he.2 hk).trans (mu_lower hi))).elim
  have hlo : Low 3492 10000 C.strip :=
    ⟨by decide,by decide,hi,by simpa [barrier] using hb⟩
  exact (exclude_low C hlo (n:=12) (by omega) (fun D => no_long D hd)).elim

theorem unique_indecomposable (A : Poset) (hw : WidthExactlyTwo A.carrier)
    (hne : ¬DirectPagoda A) (hd : Bound 3 A.carrier) (ha : ¬Separated A.carrier)
    (hb : delta A.carrier < barrier) :
    Fintype.card A.carrier=10 ∧ delta A.carrier=bottom ∧ Nonempty (A.carrier ≃o ten.carrier) := by
  obtain ⟨C⟩ := has_labeling hw.1
  obtain ⟨xs,hc⟩ := C.valid.components
  obtain ⟨x,hx,he⟩ := (C.nonpagoda_iff hc).mp (mt (direct_iff A hw.1).mpr hne)
  have h₂ := he.1.trans ((hc.length_le hx).trans_eq C.length)
  have hi := C.atomic.mpr ⟨h₂,ha⟩
  have hs : Components C.strip [C.strip] := by simp [Components,hi.atom]
  have he' : Essential C.strip := by
    obtain ⟨w,hm,hh⟩ := (C.nonpagoda_iff hs).mp (mt (direct_iff A hw.1).mpr hne)
    exact (List.mem_singleton.mp hm) ▸ hh
  rw [C.balance_eq] at hb
  have hw' := atom C hd hi he' hb
  have hIso : Nonempty (A.carrier ≃o ten.carrier) := by
    unfold ten
    rw [Labeling.iso_iff C (canonical mark mark_ind.valid) (realized_atom _ mark_ind).2,realized]
    exact hw'
  refine ⟨?_,?_,hIso⟩
  · rw [← C.length]
    rcases hw' with h|h
    · simp [h,mark]
    rw [h,reflect_length]
    exact show mark.length=10 by rfl
  rw [C.balance_eq]
  rcases hw' with h|h
  · rw [h];exact mark_score
  rw [h,balance_reflect mark_ind]
  exact mark_score

/-- Arbitrary ordinal sums with precisely three available block types.
The following characterization removes sums having no ten-point block. -/
inductive Built : Poset → Prop where
  | empty (A : Poset) (h : Fintype.card A.carrier=0) : Built A
  | add (A B C : Poset) (s : SumOrder A.carrier B.carrier C.carrier)
      (left : TinyOrder A ∨ Nonempty (A.carrier ≃o ten.carrier)) (right : Built B) : Built C

theorem of_parts {xs : List Word} (A : Poset) (C : Labeling A.carrier)
    (hc : Components C.strip xs)
    (ht : ∀ w ∈ xs, Essential w → w=mark ∨ w=reflect mark) : Built A := by
  induction xs generalizing A with
  | nil =>
    apply Built.empty
    rw [← C.length,← hc.1];rfl
  | cons x xs ih =>
    have hx := hc.2 x (by simp)
    have hxs : ∀ y ∈ xs, Atom y := fun y hy => hc.2 _ (List.mem_cons_of_mem _ hy)
    have hv := valid_flatten hxs
    have hs : Components (canonical _ hv).strip xs := ⟨(realized _ hv).symm,hxs⟩
    have hsum : C.strip=x++xs.flatten := by rw [←hc.1,List.flatten_cons]
    obtain ⟨s⟩ := C.sum_order hsum hx.1 hv
    refine Built.add (realize _ hx.1) (realize _ hv) A s ?_
      (ih _ (canonical _ hv) hs (fun y hy => ht y (List.mem_cons_of_mem _ hy)))
    by_cases he : Essential x
    · right
      unfold ten
      rw [Labeling.iso_iff (canonical x hx.1) (canonical mark mark_ind.valid)
        (realized_atom _ mark_ind).2,realized,realized]
      exact ht _ (by simp) he
    unfold Essential at he
    have hl := hx.2.1
    by_cases ht₁ : x.length=1
    · exact Or.inl (Or.inl ((realized_card _ _).trans ht₁))
    have ht₃ : x.length=3 := by omega
    exact Or.inl (Or.inr ⟨(realized_card _ _).trans ht₃,three_exception hx ht₃⟩)

theorem built_of_low (A : Poset) (hw : WidthExactlyTwo A.carrier)
    (hd : Bound 3 A.carrier) (hb : delta A.carrier < barrier) : Built A := by
  obtain ⟨C⟩ := has_labeling hw.1
  obtain ⟨xs,hc⟩ := C.valid.components
  apply of_parts A C hc
  intro x hx he
  have hi := (hc.2 _ hx).indecomp he.1
  have hle := hc.le hx
  rw [C.balance_eq] at hb
  obtain ⟨a,b,rfl⟩ := List.mem_iff_append.mp hx
  have hv := valid_flatten (xs:=a) (fun z hz => hc.2 _ (by simp [hz]))
  have hh : C.strip=a.flatten++x++b.flatten := by
    rw [←hc.1,List.flatten_append,List.flatten_cons,List.append_assoc]
  have hx' := Degree.restrict (C.segment hh hi.valid) (C.segment_rel hh hv hi.valid) hd
  have hA := atom (canonical x hi.valid) hx'
    (by rw [realized];exact hi) (by rw [realized];exact he)
    (by rw [realized];exact hle.trans_lt hb)
  rwa [realized] at hA

theorem piece {A : Poset} (h : TinyOrder A ∨ Nonempty (A.carrier ≃o ten.carrier)) :
    ∃ w : Word, ∃ ha : Atom w, balance w ≤ bottom ∧
      Nonempty ((realize w ha.1).carrier ≃o A.carrier) := by
  rcases h with h | iso
  · obtain ⟨w,ha,hl,he⟩ := tiny_represented h
    have hn : ¬Essential w := by unfold Essential;omega
    exact ⟨w,ha,(ha.small_value hn).trans (by norm_num [bottom]),he⟩
  obtain ⟨e⟩ := iso
  exact ⟨mark,mark_ind.atom,mark_score.le,⟨e.symm⟩⟩

theorem Built.represented {A : Poset} (h : Built A) :
    ∃ xs : List Word, ∃ hc : ∀ x ∈ xs, Atom x, (∀ x ∈ xs, balance x ≤ bottom) ∧
      Nonempty ((realize xs.flatten (valid_flatten hc)).carrier ≃o A.carrier) := by
  induction h with
  | empty A hh =>
    refine ⟨[],by simp,by simp,trivial_iso ?_ ?_⟩ <;> rw [realized_card] <;> simp [hh]
  | add A B C s ha _ ih =>
    obtain ⟨x,hx,ht,⟨e⟩⟩ := piece ha
    obtain ⟨xs,hxs,hs,⟨f⟩⟩ := ih
    have hc : ∀ y ∈ x::xs, Atom y := by
      intro y hy
      rcases List.mem_cons.mp hy with rfl|hy
      · exact hx
      exact hxs y hy
    refine ⟨x::xs,hc,?_,?_⟩
    · intro y hy
      rcases List.mem_cons.mp hy with rfl|hy
      · exact ht
      exact hs y hy
    have hv := hx.1.append (valid_flatten hxs)
    obtain ⟨t⟩ := (canonical _ hv).sum_order (realized _ hv) hx.1 (valid_flatten hxs)
    exact t.congr s e f

theorem Built.balance_upper {A : Poset} (h : Built A) (hp : ¬DirectPagoda A) :
    WidthExactlyTwo A.carrier ∧ delta A.carrier ≤ bottom := by
  obtain ⟨xs,hc,ht,⟨e⟩⟩ := h.represented
  let C := (canonical _ (valid_flatten hc)).relabel e
  have hs : Components C.strip xs := by
    unfold C
    rw [Labeling.strip_relabel,realized]
    exact ⟨rfl,hc⟩
  have hw := C.width_of_nonpagoda (mt (direct_iff A C.coloring.width).mpr hp)
  rw [C.balance_eq]
  exact ⟨hw,(hs.bound (by norm_num [bottom])).mpr ht⟩

section
open scoped Classical
variable {α β : Type} [PartialOrder α] [Fintype α] [PartialOrder β] [Fintype β]

theorem few_points (hc : Fintype.card α≤3) : Bound 3 α := by
  intro x
  exact le_trans (Fintype.card_le_of_injective (fun y : {z : α // Inc x z} => y.val)
    (fun _ _ h => Subtype.ext h)) hc

theorem bound_image (f : α → β) (hr : ∀ x y, f x ≤ f y ↔ x ≤ y) (h : Bound 3 α)
    (x : α) (hc : ∀ z : β, Inc (f x) z → ∃ y : α, f y=z) : Four.degree (f x) ≤ 3 := by
  let g : {y : α // Inc x y} → {z : β // Inc (f x) z} :=
    fun y => ⟨f y.val,fun he => y.property.1 ((hr _ _).mp he),
      fun he => y.property.2 ((hr _ _).mp he)⟩
  have hg : Function.Surjective g := by
    intro z
    obtain ⟨y,hy⟩ := hc z.val z.property
    have hi := z.property
    rw [←hy] at hi
    have hh : Inc x y := ⟨fun he => hi.1 ((hr _ _).mpr he),fun he => hi.2 ((hr _ _).mpr he)⟩
    exact ⟨⟨y,hh⟩,Subtype.ext hy⟩
  exact le_trans (Fintype.card_le_of_surjective g hg) (h x)
end

theorem sum_bound {A B C : Poset} (s : SumOrder A.carrier B.carrier C.carrier)
    (hl : Bound 3 A.carrier) (hr : Bound 3 B.carrier) : Bound 3 C.carrier := by
  intro x
  obtain ⟨k,rfl⟩ := s.e.surjective x
  cases k with
  | inl a =>
    apply bound_image (fun t => s.e (.inl t)) s.ll hl a
    intro z hz
    obtain ⟨k,rfl⟩ := s.e.surjective z
    cases k with
    | inl a' => exact ⟨a',rfl⟩
    | inr b => exact (hz.1 (s.lr a b).le).elim
  | inr b =>
    apply bound_image (fun t => s.e (.inr t)) s.rr hr b
    intro z hz
    obtain ⟨k,rfl⟩ := s.e.surjective z
    cases k with
    | inl a => exact (hz.2 (s.lr a b).le).elim
    | inr b' => exact ⟨b',rfl⟩

theorem Built.degree {A : Poset} (h : Built A) : Bound 3 A.carrier := by
  induction h with
  | empty A hh => exact few_points (by omega)
  | add A B C s left _ ih =>
    refine sum_bound (A:=A) (B:=B) (C:=C) s ?_ ih
    rcases left with tiny | iso
    · rcases tiny with h|⟨h,_⟩ <;> exact few_points (by omega)
    obtain ⟨e⟩ := iso
    exact Degree.restrict (fun x => e x) (fun _ _ => e.le_iff_le) ten_spec.2.2.2.2.1

/-- The whole interval below the barrier consists of a single balance value
once the exceptional ordinal sums have been excluded. -/
theorem isolated {z : ℝ} (hz : z ∈ Degree.scores 3) (hb : z < barrier) : z=bottom := by
  obtain ⟨A,hw,hp,hd,rfl⟩ := hz
  have hl := (built_of_low A hw hd hb).balance_upper hp
  exact le_antisymm hl.2 (minimum_three.2 ⟨A,hw,hp,hd,rfl⟩)

theorem isolated_set : Degree.scores 3 ∩ Set.Iio barrier = {bottom} := by
  ext z
  constructor
  · rintro ⟨hz,hh⟩
    exact isolated hz hh
  intro hz
  rw [Set.mem_singleton_iff.mp hz]
  exact ⟨minimum_three.1,gap⟩

/-- Among all finite orders, the degree-three minimizers are exactly the
nonexceptional ordinal sums of singletons, one-pair triples and the
ten-point order, with arbitrary repetitions in arbitrary positions. -/
theorem all_minimizers (A : Poset) :
    (WidthExactlyTwo A.carrier ∧ Bound 3 A.carrier ∧ delta A.carrier=bottom) ↔
    (Built A ∧ ¬DirectPagoda A) := by
  constructor
  · rintro ⟨hw,hd,hb⟩
    have hu : delta A.carrier < barrier := hb.trans_lt gap
    obtain ⟨C⟩ := has_labeling hw.1
    have hn : ¬Pagoda A.carrier := above_third C (by rw [hb];norm_num [bottom])
    exact ⟨built_of_low A hw hd hu,mt (direct_iff A hw.1).mp hn⟩
  rintro ⟨h,hp⟩
  obtain ⟨hw,hb⟩ := h.balance_upper hp
  exact ⟨hw,h.degree,le_antisymm hb (minimum_three.2 ⟨A,hw,hp,h.degree,rfl⟩)⟩

theorem ten_unique (A : Poset) (hw : WidthExactlyTwo A.carrier) (hd : Bound 3 A.carrier)
    (ha : ¬Separated A.carrier) :
    delta A.carrier=bottom ↔ Nonempty (A.carrier ≃o ten.carrier) := by
  constructor
  · intro hb
    have hp := ((all_minimizers A).mp ⟨hw,hd,hb⟩).2
    exact (unique_indecomposable A hw hp hd ha (hb.trans_lt gap)).2.2
  rintro ⟨e⟩
  unfold ten at e
  let C := (canonical mark mark_ind.valid).relabel e.symm
  have hs : C.strip=mark :=
    (Labeling.strip_relabel (canonical mark mark_ind.valid) e.symm).trans (realized mark mark_ind.valid)
  rw [C.balance_eq,hs]
  exact mark_score






end
end WidthTwo.Isolation
end

-- Check every theorem in this unit.
#print axioms WidthTwo.Isolation.gap
#print axioms WidthTwo.Isolation.endpoint
#print axioms WidthTwo.Isolation.unique_word
#print axioms WidthTwo.Isolation.member
#print axioms WidthTwo.Isolation.mark_ind
#print axioms WidthTwo.Isolation.mark_score
#print axioms WidthTwo.Isolation.ten_spec
#print axioms WidthTwo.Isolation.ten_checked
#print axioms WidthTwo.Isolation.ten_named
#print axioms WidthTwo.Isolation.at_ten
#print axioms WidthTwo.Isolation.strict_length
#print axioms WidthTwo.Isolation.strict_check
#print axioms WidthTwo.Isolation.no_long
#print axioms WidthTwo.Isolation.short
#print axioms WidthTwo.Isolation.atom
#print axioms WidthTwo.Isolation.unique_indecomposable
#print axioms WidthTwo.Isolation.of_parts
#print axioms WidthTwo.Isolation.built_of_low
#print axioms WidthTwo.Isolation.piece
#print axioms WidthTwo.Isolation.Built.represented
#print axioms WidthTwo.Isolation.Built.balance_upper
#print axioms WidthTwo.Isolation.few_points
#print axioms WidthTwo.Isolation.bound_image
#print axioms WidthTwo.Isolation.sum_bound
#print axioms WidthTwo.Isolation.Built.degree
#print axioms WidthTwo.Isolation.isolated
#print axioms WidthTwo.Isolation.isolated_set
#print axioms WidthTwo.Isolation.all_minimizers
#print axioms WidthTwo.Isolation.ten_unique
