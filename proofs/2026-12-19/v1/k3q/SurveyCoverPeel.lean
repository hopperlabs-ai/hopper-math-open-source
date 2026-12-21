import SurveyCoverResidual
import SurveyCoverRemoval
import SurveyThreeReady

/-! Peel common sites before coupling the two residuals and restore
them afterwards. The reported internal pairs need only be tested on
the original endpoints, since their changes cancel in common rows. -/
namespace SurveyAffine.Bipartite.Three.Cover
open WalkGeometry Realization Gap

variable {J : Type} {G : Graph J} {u v : V} {r : J → Moment} {x : X}

private theorem pull_back {d : Mask} {m l : Moment} {b : Bool}
    (e : view d (dropMoment m x b)=view d (dropMoment l x b)) : view d m=view d l := by
  cases b
  · exact e
  · rw [view_iff] at e ⊢
    simp only [dropMoment,ite_true] at e
    refine ⟨by omega,fun h => ?_,fun h => ?_,fun h => ?_⟩
    · have := e.2.1 h; omega
    · have := e.2.2.1 h; omega
    · have := e.2.2.2 h; omega

private theorem undo (x : X) (e : J → Bool) (ps : Table J) (j : J) :
    dropMoment (obs (col ((bits x,e)::ps) j)) x (e j)=obs (col ps j) := by
  cases h : e j
  · have c : col ((bits x,e)::ps) j=col ps j := by
      funext i
      simp [col_cons,h]
    rw [c]; rfl
  · rw [←BandProof.drop_obs]
    have c : dropV (col ((bits x,e)::ps) j) x=col ps j := by
      funext i
      by_cases k : i=x
      · subst i; simp [col_cons,h,dropV,atWord,read_bits]; omega
      · simp [col_cons,h,dropV,atWord,read_bits,k,Ne.symm k]
    rw [c]

theorem restored {ps : Table J} {e : J → Bool}
    (h : Displays G (dropV u x) (fun j => dropMoment (r j) x (e j)) ps) :
    Displays G u r ((bits x,e)::ps) := by
  constructor
  · funext i
    by_cases k : i=x
    · subst i; simp [hist_cons,h.1,dropV,atWord,read_bits]; omega
    · simp [hist_cons,h.1,dropV,atWord,read_bits,k,Ne.symm k]
  · intro j
    unfold readings
    apply pull_back (x:=x) (b:=e j)
    rw [undo]
    exact h.2 j

theorem restore {e : J → Bool}
    (h : Short G (dropV u x) (dropV v x) (fun j => dropMoment (r j) x (e j))) :
    Short G u v r := by
  obtain ⟨ps,qs,hp,hq,⟨a,b,c,s,t,l,k⟩,jump⟩ := h
  let p : Row J := (bits x,e)
  refine ⟨p::ps,p::qs,restored hp,restored hq,⟨a,b,p::c,s,t,?_,?_⟩,?_⟩
  · exact (l.cons p).trans List.perm_middle.symm
  · exact (k.cons p).trans List.perm_middle.symm
  · rw [blanks_cons,blanks_cons]; omega

private theorem drop_sum {u c a : V} (x : X) (h : ∀ i, u i=c i+a i) :
    ∀ i, dropV u x i=dropV c x i+a i := by
  intro i
  unfold dropV
  rw [h]
  omega

private theorem drops (c : V) (x : X) : total c=total (dropV c x)+1 := by
  have unit : ∀ y : X, total (atom y)=1 := by decide
  have eq : ∀ i, c i=dropV c x i+atom x i := by
    intro i
    unfold dropV atom
    omega
  exact (add_total eq).trans (by rw [unit])

theorem peel {a b c : V} (pair : UnitPair a b)
    (hu : Feas G u r) (hv : Feas G v r) (hc : Nonneg c)
    (eu : ∀ i, u i=c i+a i) (ev : ∀ i, v i=c i+b i) : Short G u v r := by
  suffices ∀ fuel : Nat, ∀ (s : J → Moment) (l k m : V),
      Feas G l s → Feas G k s → Nonneg m →
      (∀ i, l i=m i+a i) → (∀ i, k i=m i+b i) →
      total m<(fuel:Int) → Short G l k s from
    this ((total c).toNat+1) r u v c hu hv hc eu ev (by omega)
  intro fuel
  induction fuel with
  | zero =>
    intro s l k m _ _ hm _ _ bound
    have := BandProof.parity_data hm
    change 0 ≤ even m ∧ 0 ≤ odd m ∧ even m + odd m = total m at this
    omega
  | succ fuel ih =>
    intro s l k m hl hk hm el ek bound
    have same : obs l=obs k := by
      rw [combined el,combined ek,pair.same]
    have close := close_pair same el ek pair
    by_cases done : total l≤6
    · exact small hl hk same done (by have := close.single 0; omega)
    obtain ⟨w,hw,ok⟩ := ready hm el ek pair (by omega)
    have pos : 0<l w ∧ 0<k w := by
      have := pair.bits w
      rw [el,ek]
      omega
    obtain ⟨e,left,right⟩ := removal hl hk close pos.1 pos.2 ok
    apply restore (e:=e) (x:=w)
    apply ih _ _ _ _ left right (drop_nonneg hm hw) (drop_sum w el) (drop_sum w ek)
    have := drops m w
    omega

theorem large (hu : Feas G u r) (hv : Feas G v r) (e : Edge u v) (h : 6<total u) :
    Short G u v r := by
  rcases e with sm|⟨c,a,b,hc,eu,ev,pair⟩
  · omega
  · exact peel pair hu hv hc eu ev

end SurveyAffine.Bipartite.Three.Cover

#print axioms SurveyAffine.Bipartite.Three.Cover.restored
#print axioms SurveyAffine.Bipartite.Three.Cover.peel
#print axioms SurveyAffine.Bipartite.Three.Cover.large
