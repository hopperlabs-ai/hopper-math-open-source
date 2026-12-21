import SurveyCoverInside
import SurveyCoverConformal

/-! Concentrate the unselected sites of a column at the full zero
word within its projected zero cell. This makes small residual tables
on adjacent cover histograms comparable. -/
namespace SurveyAffine.Bipartite.Three.Cover

variable {d : Mask} {u y : V} {m : Moment}

def Vacant (d : Mask) (u y : V) :=
  0 < y 0 → ∀ i, view d (obs (atom i))=view d (obs (atom 0)) → y i=u i ∨ i=0

theorem prefer (h : ProfileAt d u m) :
    ∃ z : V, Fits u z ∧ view d (obs z)=view d m ∧ Vacant d u z := by
  obtain ⟨y,hy,e⟩ := h
  suffices ∀ n : Nat, ∀ v : V, Fits u v → view d (obs v)=view d m → v 0<(n:Int) →
      ∃ z : V, Fits u z ∧ view d (obs z)=view d m ∧ Vacant d u z from
    this ((y 0).toNat+1) y hy e (by omega)
  intro n
  induction n with
  | zero =>
    intro v hv _ t
    have := hv 0
    omega
  | succ n ih =>
    intro v hv eq t
    by_cases ok : Vacant d u v
    · exact ⟨v,hv,eq,ok⟩
    have a : ∃ i, 0<v 0 ∧ view d (obs (atom i))=view d (obs (atom 0)) ∧ v i<u i ∧ i≠0 := by
      apply Classical.byContradiction
      intro bad
      apply ok
      intro pos i hi
      have := hv i
      by_cases k : i=0
      · exact Or.inr k
      have f : ¬v i<u i := fun lt => bad ⟨i,pos,hi,lt,k⟩
      exact Or.inl (by omega)
    obtain ⟨i,pos,hi,lt,ne⟩ := a
    let g : V := fun x => atom i x-atom 0 x
    have z : view d (obs g)=Opposites.zero := sub_view d _ _ hi.symm
    apply ih (fun x => v x+g x) _ ((add_view d v g z).symm.trans eq)
    · change v 0+g 0 < (n:Int)
      simp [g,atom,Ne.symm ne]
      omega
    · intro j
      have := hv j
      change 0 ≤ v j+g j ∧ v j+g j ≤ u j
      by_cases a : j=0
      · subst j; simp [g,atom,Ne.symm ne]; omega
      by_cases b : j=i
      · subst j; simp [g,atom,ne]; omega
      simp [g,atom,a,b]
      exact this

def incidents (m : Moment) := m.a+m.b+m.c
def weight (d : Mask) (u y : V) := incidents (view d (remaining u (obs y)))
def nonzero (u y : V) := total u-total y-(u 0-y 0)

private theorem missed (p : Vacant d u y) (pos : 0<y 0) :
    (d.a=false → y 1=u 1) ∧
    (d.b=false → y 2=u 2) ∧
    (d.a=false → d.b=false → y 3=u 3) ∧
    (d.c=false → y 4=u 4) ∧
    (d.a=false → d.c=false → y 5=u 5) ∧
    (d.b=false → d.c=false → y 6=u 6) ∧
    (d.a=false → d.b=false → d.c=false → y 7=u 7) := by
  refine ⟨fun a => ?_,fun b => ?_,fun a b => ?_,fun c => ?_,
    fun a c => ?_,fun b c => ?_,fun a b c => ?_⟩
  all_goals
    apply Or.resolve_right (p pos _ _) (by decide)
    simp +decide [view,obs,atom,total, *]

set_option maxHeartbeats 1200000 in
theorem incidence (h : Fits u y) (p : Vacant d u y) :
    weight d u y ≤ 3*nonzero u y ∧ (0<y 0 → nonzero u y ≤ weight d u y) ∧
    nonzero u y ≤ total u-u 0 ∧ 0 ≤ u 0-y 0 := by
  have h0 := h 0
  have h1 := h 1
  have h2 := h 2
  have h3 := h 3
  have h4 := h 4
  have h5 := h 5
  have h6 := h 6
  have h7 := h 7
  refine ⟨?_,fun pos => ?_,?_⟩
  · obtain ⟨a,b,c⟩ := d
    cases a <;> cases b <;> cases c <;>
      simp [weight,incidents,view,remaining,obs,nonzero,total] <;> omega
  · have m := missed p pos
    obtain ⟨a,b,c⟩ := d
    cases a <;> cases b <;> cases c <;>
      simp [weight,incidents,view,remaining,obs,nonzero,total] at m ⊢ <;> omega
  · simp only [nonzero,total]
    omega

theorem zero_gap {a b y z : V} (ha : Fits a y) (hb : Fits b z)
    (pa : Vacant d a y) (pb : Vacant d b z) (same : obs a=obs b)
    (e : view d (obs y)=view d (obs z)) (small : total a≤6)
    (near : (a 0-b 0).natAbs≤1) :
    ((a 0-y 0)-(b 0-z 0)).natAbs≤2 := by
  obtain ⟨u,v,w,x⟩ := incidence ha pa
  obtain ⟨u',v',w',x'⟩ := incidence hb pb
  have eq : weight d a y=weight d b z := congrArg incidents (view_rem same e)
  have m : total a=total b := congrArg Moment.n same
  have n : total y=total z := congrArg Moment.n e
  have ca := ha 0
  have cb := hb 0
  unfold nonzero at *
  by_cases k : 0<y 0
  · have := v k
    by_cases l : 0<z 0
    · have := v' l; omega
    · omega
  · by_cases l : 0<z 0
    · have := v' l; omega
    · omega

end SurveyAffine.Bipartite.Three.Cover

#print axioms SurveyAffine.Bipartite.Three.Cover.prefer
#print axioms SurveyAffine.Bipartite.Three.Cover.zero_gap
