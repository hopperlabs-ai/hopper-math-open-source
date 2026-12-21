import SurveyCoverInside
import SurveyThreeDrop

/-! Remove the same full row at adjacent histograms. The transfer
uses only allowed tests. Neither assignment prescribes an unobserved
count, even temporarily, at the other endpoint. -/
namespace SurveyAffine.Bipartite.Three.Cover
open WalkGeometry BandProof

variable {d : Mask} {u v y : V} {m l : Moment} {x : X}

theorem ProfileAt.replace (h : ProfileAt d u m) (e : view d m=view d l) :
    ProfileAt d u l := by
  obtain ⟨y,hy,ey⟩ := h
  exact ⟨y,hy,ey.trans e⟩

theorem own_drop (h : Fits u y) (e : view d (obs y)=view d m)
    (b : Bool) (ok : available u y x b) : ProfileAt d (dropV u x) (dropMoment m x b) := by
  obtain ⟨w,hw,eq⟩ := can_drop h b ok
  exact ⟨w,hw,by rw [eq]; exact view_drop e x b⟩

theorem transfer_limit (h : Close u v) (hu : Fits u y) (two : 2 ≤ u x)
    (b : Bool) (same : y x = if b then u x else 0) (hv : Limits d v (obs y)) :
    Limits d (dropV v x) (dropMoment (obs y) x b) := by
  intro i j k ok
  let loss := cellCost i j k x - if b then demand i j k x else 0
  have nn : 0 ≤ loss := by
    have p : 0 ≤ cellCost i j k x := Int.le_max_left _ _
    have q : demand i j k x ≤ cellCost i j k x := Int.le_max_right _ _
    unfold loss; split <;> omega
  have margin : loss * 2 ≤ amount i j k u - need i j k (obs y) := by
    have s := slack hu i j k x
    rw [same] at s
    apply Int.le_trans (Int.mul_le_mul_of_nonneg_left two nn)
    unfold loss
    cases b <;> simpa [Int.sub_mul] using s
  have near' := near h i j k
  have old := hv i j k ok
  rw [amount_drop,need_drop]
  unfold loss at nn margin
  omega

theorem forced_drop (h : Close u v) (hu : Fits u y) (two : 2≤u x)
    (b : Bool) (same : y x = if b then u x else 0) (pv : ProfileAt d v (obs y))
    (nv : Nonneg v) (pos : 0<v x) (mv : Mixed (dropV v x)) :
    ProfileAt d (dropV v x) (dropMoment (obs y) x b) := by
  apply (pass_iff (nonneg_drop nv pos) (fun _ => mv)).mpr
  refine ⟨transfer_limit h hu two b same pv.pass.1,?_⟩
  have other_all : other u y x = if !b then u x else 0 := by
    unfold other
    rw [same]
    cases b <;> simp
  have eq : remaining v (obs y)=obs (other u y) := by
    rw [other_obs,remaining_eq h.same]
  rw [remaining_drop,eq]
  exact transfer_limit h (other_fits hu) two (!b) other_all (eq ▸ pv.pass.2)

theorem common (h : Close u v) (two : 2≤u x)
    (pu : ProfileAt d u m) (pv : ProfileAt d v m) (nv : Nonneg v) (pos : 0<v x)
    (mv : Mixed (dropV v x)) :
    ∃ b, ProfileAt d (dropV u x) (dropMoment m x b) ∧
      ProfileAt d (dropV v x) (dropMoment m x b) := by
  obtain ⟨y,hu,e⟩ := pu
  by_cases lo : y x=0
  · exact ⟨false,own_drop hu e false (x:=x) (show y x<u x by omega),
      (forced_drop h hu two false lo (pv.replace e.symm) nv pos mv).replace (view_drop e x false)⟩
  by_cases hi : y x=u x
  · exact ⟨true,own_drop hu e true (x:=x) (show 0<y x by omega),
      (forced_drop h hu two true hi (pv.replace e.symm) nv pos mv).replace (view_drop e x true)⟩
  obtain ⟨z,hz,f⟩ := pv
  have hyx := hu x
  have hzx := hz x
  by_cases hy : 0<z x
  · exact ⟨true,own_drop hu e true (x:=x) (show 0<y x by omega),own_drop hz f true hy⟩
  · exact ⟨false,own_drop hu e false (x:=x) (show y x<u x by omega),
      own_drop hz f false (x:=x) (show z x<v x by omega)⟩

theorem removal {J : Type} {G : Graph J} {r : J → Moment} (hu : Feas G u r)
    (hv : Feas G v r) (close : Close u v) (pu : 0<u x) (pv : 0<v x) (ready : ReadyAt u v x) :
    ∃ e : J → Bool, Feas G (dropV u x) (fun j => dropMoment (r j) x (e j)) ∧
      Feas G (dropV v x) (fun j => dropMoment (r j) x (e j)) := by
  have choice (j : J) :
      ∃ b, ProfileAt (G.sees j) (dropV u x) (dropMoment (r j) x b) ∧
        ProfileAt (G.sees j) (dropV v x) (dropMoment (r j) x b) := by
    rcases ready with ⟨two,mv⟩|⟨two,mu⟩
    · exact common close two (hu.2 j) (hv.2 j) hv.1 pv mv
    · obtain ⟨b,a,c⟩ := common (BandProof.reverse close) two (hv.2 j) (hu.2 j) hu.1 pu mu
      exact ⟨b,c,a⟩
  exact ⟨fun j => Classical.choose (choice j),
    ⟨nonneg_drop hu.1 pu,fun j => (Classical.choose_spec (choice j)).1⟩,
    ⟨nonneg_drop hv.1 pv,fun j => (Classical.choose_spec (choice j)).2⟩⟩

end SurveyAffine.Bipartite.Three.Cover

#print axioms SurveyAffine.Bipartite.Three.Cover.transfer_limit
#print axioms SurveyAffine.Bipartite.Three.Cover.removal
