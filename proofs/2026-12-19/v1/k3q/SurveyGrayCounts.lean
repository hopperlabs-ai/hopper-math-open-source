import SurveyGrayCode

/-!
The cross margins determine the cell sizes once the code's linear system is
rigid. This does not suppose that the competing list is already on the final
support. Negative changes are forbidden only where the source has zero mass.
-/
namespace SurveyAffine.Bipartite.Coding
open Sites Network
variable {I J U W : Type} {us vs : List (Dual I J)}

/-- A statistic of two *right* bits. This is not an edge observation. -/
def together (us : List (Dual I J)) (j k : J) :=
  sumOn us (fun u => hit (u.2 j) * hit (u.2 k))

theorem together_comm (us : List (Dual I J)) (j k : J) : together us j k = together us k j :=
  s_all _ (fun _ => Int.mul_comm _ _)

theorem aggregate [DecidableEq U] (l : List U) (nd : l.Nodup) (full : ∀ a, a ∈ l)
    (j : J) (name : U → J) (f : U → Int) (g : Dual I J → Int)
    (law : ∀ u ∈ us, ∃ a, (∀ i, u.2 (name i) = decide (i = a)) ∧ g u = f a) :
    sumOn l (fun i => together us j (name i) * f i) =
    sumOn us (fun u => hit (u.2 j) * g u) := by
  simp only [together,← s_mul]
  rw [s_swap]
  apply s_eq
  intro u hu
  obtain ⟨a,h,k⟩ := law u hu
  rw [select_only l nd full a]
  · simp [h,k]
  · intro b ne; simp [h,ne]

theorem along [DecidableEq U] (e : Edges us vs) (i₀ : I)
    (l : List U) (nd : l.Nodup) (full : ∀ a, a ∈ l)
    (j : J) (name : U → J) (color : W → I) (word : W → U → Bool)
    (law : ∀ u ∈ us, ∃ a, (∀ i, u.2 (name i) = decide (i = a)) ∧
      (∀ w, u.1 (color w) = word w a))
    (law' : ∀ u ∈ vs, ∃ a, (∀ i, u.2 (name i) = decide (i = a)) ∧
      (∀ w, u.1 (color w) = word w a)) :
    Vanish l word (fun i => together vs j (name i) - together us j (name i)) := by
  constructor
  · have tot (zs : List (Dual I J)) (z : ∀ u ∈ zs, ∃ a, (∀ i, u.2 (name i) = decide (i = a)) ∧
        (∀ w, u.1 (color w) = word w a)) :
        sumOn l (fun i => together zs j (name i)) = sumOn zs (fun u => hit (u.2 j)) := by
      have a := aggregate (us := zs) l nd full j name (fun _ => 1) (fun _ => 1) (by
        intro u hu
        obtain ⟨a,h,_⟩ := z u hu
        exact ⟨a,h,rfl⟩)
      simpa only [Int.mul_one] using a
    rw [s_sub,tot vs law',tot us law]
    exact Int.sub_eq_zero.mpr (Marker.marginal e i₀ j (fun _ b => hit b)).symm
  · intro w
    have part (zs : List (Dual I J)) (z : ∀ u ∈ zs, ∃ a, (∀ i, u.2 (name i) = decide (i = a)) ∧
        (∀ w, u.1 (color w) = word w a)) :
        sumOn l (fun i => together zs j (name i) * hit (word w i)) =
        sumOn zs (fun u => hit (u.2 j) * hit (u.1 (color w))) := by
      apply aggregate l nd full j name (fun i => hit (word w i)) (fun u => hit (u.1 (color w)))
      intro u hu
      obtain ⟨a,h,k⟩ := z u hu
      exact ⟨a,h,congrArg hit (k w)⟩
    have id (i) : (if word w i then together vs j (name i) - together us j (name i) else 0) =
        together vs j (name i) * hit (word w i) -
        together us j (name i) * hit (word w i) := by
      cases t : word w i <;> simp
    rw [s_all l id,s_sub,part vs law',part us law]
    exact Int.sub_eq_zero.mpr (Marker.marginal e (color w) j (fun a b => hit b * hit a)).symm

variable {R B K X Y : Type} {D : Network R B K} (C : Coding D X Y)
variable [DecidableEq R] [DecidableEq B]
variable {xs ys : List (Picture R B K X Y)} {p : R → B → Prop}

theorem outside (s : C.Valid p xs) (r : R) (b : B) (bad : ¬p r b) :
    together xs (.row r) (.col b) = 0 := by
  apply (s_eq _ (g := fun _ => 0) ?_).trans (s_zero _)
  intro u hu
  obtain ⟨i,j,t,rfl,a⟩ := s u hu
  by_cases ri : r = i
  · subst i
    have ne : b ≠ j := fun e => bad (e.symm ▸ a)
    simp [photo,ne]
  · simp [photo,ri]

theorem sizes (s : C.Valid D.admit xs) (e : Edges xs ys) (r : R) (b : B) :
    together ys (.row r) (.col b) = together xs (.row r) (.col b) := by
  have t := C.recover s e
  apply Int.sub_eq_zero.mp
  apply C.rigid (fun i j => together ys (.row i) (.col j) - together xs (.row i) (.col j))
  · intro i j bad
    rw [C.outside t i j bad,C.outside (C.coarse_source s) i j bad,Int.sub_self]
  · intro i j bad
    rw [C.outside s i j bad,Int.sub_zero]
    exact s_nonneg _ (fun _ _ => Int.mul_nonneg (hit_nonneg _) (hit_nonneg _))
  · intro i
    apply along e .tag D.cols D.colNd D.colAll (.row i) Right.col Left.color C.y
    · intro u hu; obtain ⟨r,b,z,rfl,_⟩ := s u hu; exact ⟨b,fun _ => rfl,fun _ => rfl⟩
    · intro u hu; obtain ⟨r,b,z,rfl,_⟩ := t u hu; exact ⟨b,fun _ => rfl,fun _ => rfl⟩
  · intro j
    have z := along e .tag D.rows D.rowNd D.rowAll (.col j) Right.row Left.gray C.x (by
      intro u hu; obtain ⟨r,b,z,rfl,_⟩ := s u hu; exact ⟨r,fun _ => rfl,fun _ => rfl⟩) (by
      intro u hu; obtain ⟨r,b,z,rfl,_⟩ := t u hu; exact ⟨r,fun _ => rfl,fun _ => rfl⟩)
    simp only [together_comm ys (.col j),together_comm xs (.col j)] at z
    exact z

end SurveyAffine.Bipartite.Coding

#print axioms SurveyAffine.Bipartite.Coding.along
#print axioms SurveyAffine.Bipartite.Coding.sizes
