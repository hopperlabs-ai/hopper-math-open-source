import SurveyGrayCounts

/-!
Translate between the full pair construction and the bipartite coding.
The forward direction uses only linear combinations of pair counts.
The reverse direction applies the recovered cell sizes and the tag margins
to the previously verified network flow theorem.
-/
namespace SurveyAffine.Bipartite.Coding
open Sites Network

variable {I J : Type} {xs ys : List (Site I)}

theorem pair_observation (h : Report xs ys) (i j : I) (a b : Bool) :
    sumOn xs (fun x => hit (x i == a) * hit (x j == b)) =
    sumOn ys (fun x => hit (x i == a) * hit (x j == b)) := by
  have single (i) : sumOn xs (fun x => hit (x i)) = sumOn ys (fun x => hit (x i)) := h.one i
  have both (i j) : sumOn xs (fun x => hit (x i) * hit (x j)) =
      sumOn ys (fun x => hit (x i) * hit (x j)) := h.two i j
  cases a <;> cases b <;>
    simp [Int.sub_mul,Int.mul_sub,s_sub,s_one,h.frame,single,both]

theorem coded_observation [DecidableEq J] (h : Report xs ys)
    (l : List J) (nd : l.Nodup) (full : ∀ j, j ∈ l)
    (pick : J → I) (code : J → Bool) (g : Site I → Bool) (j : I) (a b : Bool)
    (u : ∀ x ∈ xs, ∃ z, (∀ i, x (pick i) = decide (i = z)) ∧ g x = code z)
    (v : ∀ x ∈ ys, ∃ z, (∀ i, x (pick i) = decide (i = z)) ∧ g x = code z) :
    sumOn xs (fun x => hit (g x == a) * hit (x j == b)) =
    sumOn ys (fun x => hit (g x == a) * hit (x j == b)) := by
  have eq (zs : List (Site I))
      (e : ∀ x ∈ zs, ∃ z, (∀ i, x (pick i) = decide (i = z)) ∧ g x = code z) :
      sumOn zs (fun x => hit (g x == a) * hit (x j == b)) =
      sumOn l (fun i => hit (code i == a) *
        sumOn zs (fun x => hit (x (pick i) == true) * hit (x j == b))) := by
    simp only [← s_scale]
    rw [s_swap]
    apply s_eq
    intro x hx
    obtain ⟨z,t,k⟩ := e x hx
    rw [select_only l nd full z]
    · simp [k,t]
    · intro i ne; simp [t,ne]
  rw [eq xs u,eq ys v]
  exact s_all _ (fun i => congrArg (fun z => hit (code i == a) * z)
    (pair_observation h (pick i) j true b))

variable {R B K X Y : Type} {D : Network R B K} (C : Coding D X Y)

def index : Right R B → Name R B K
  | .row r => .row r
  | .col b => .col b
  | .tag => .tag

def pack (x : Flag R B K) : Picture R B K X Y :=
  (fun i => match i with
    | .gray a => D.rows.any (fun r => x (.row r) && C.x a r)
    | .color c => D.cols.any (fun b => x (.col b) && C.y c b)
    | .tag => x .tag
    | .key k => x (.key k),
   fun j => x (index j))

def project (u : Picture R B K X Y) : Flag R B K
  | .row r => u.2 (.row r)
  | .col b => u.2 (.col b)
  | .tag => u.1 .tag
  | .key k => u.1 (.key k)

@[simp] theorem project_pack (x : Flag R B K) : project (C.pack x) = x := by
  funext i; cases i <;> rfl

@[simp] theorem project_list (xs : List (Flag R B K)) : (xs.map C.pack).map project = xs := by
  simp [Function.comp_def]

variable [DecidableEq R] [DecidableEq B]

theorem pack_encode (r : R) (b : B) (t : Bool) :
    C.pack (D.encode r b t) = C.photo r b t := by
  refine Prod.ext ?_ ?_
  · funext i
    cases i with
    | gray a =>
      apply Bool.eq_iff_iff.mpr
      simp [pack,photo,encode,D.rowAll]
    | color c =>
      apply Bool.eq_iff_iff.mpr
      simp [pack,photo,encode,D.colAll]
    | tag => rfl
    | key k => rfl
  · funext j; cases j <;> rfl

theorem project_photo (r : R) (b : B) (t : Bool) :
    project (C.photo r b t) = D.encode r b t := by
  rw [← C.pack_encode,C.project_pack]

theorem encode_edges {xs ys : List (Flag R B K)}
    (s : D.Shaped xs) (t : D.Shaped ys) (h : Report xs ys) :
    Edges (xs.map C.pack) (ys.map C.pack) := by
  intro i j a b
  apply Int.ofNat_inj.mp
  rw [← hit_count,← hit_count,s_map,s_map]
  simp only [cell,hit_and]
  cases i with
  | gray p =>
    refine coded_observation h D.rows D.rowNd D.rowAll Name.row (C.x p)
      (fun x => (C.pack x).1 (.gray p)) (index j) a b ?_ ?_
    · intro x hx; obtain ⟨r,k,z,rfl⟩ := s x hx
      exact ⟨r,fun _ => rfl,by rw [C.pack_encode]; rfl⟩
    · intro x hx; obtain ⟨r,k,z,rfl⟩ := t x hx
      exact ⟨r,fun _ => rfl,by rw [C.pack_encode]; rfl⟩
  | color p =>
    refine coded_observation h D.cols D.colNd D.colAll Name.col (C.y p)
      (fun x => (C.pack x).1 (.color p)) (index j) a b ?_ ?_
    · intro x hx; obtain ⟨r,k,z,rfl⟩ := s x hx
      exact ⟨k,fun _ => rfl,by rw [C.pack_encode]; rfl⟩
    · intro x hx; obtain ⟨r,k,z,rfl⟩ := t x hx
      exact ⟨k,fun _ => rfl,by rw [C.pack_encode]; rfl⟩
  | tag => exact pair_observation h .tag (index j) a b
  | key k => exact pair_observation h (.key k) (index j) a b

variable {us vs : List (Picture R B K X Y)} {p : R → B → Prop}

theorem unpack (s : C.Valid p us) :
    D.Shaped (us.map project) ∧ (us.map project).map C.pack = us := by
  constructor
  · intro x hx
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hx
    obtain ⟨r,b,t,rfl,_⟩ := s u hu
    exact ⟨r,b,t,C.project_photo r b t⟩
  · rw [List.map_map]
    refine Eq.trans ?_ (List.map_id us)
    apply List.map_congr_left
    intro u hu
    obtain ⟨r,b,t,rfl,_⟩ := s u hu
    simp only [Function.comp_apply,C.project_photo,C.pack_encode,id]

omit [DecidableEq R] [DecidableEq B] in
theorem cell_count (us : List (Picture R B K X Y)) (r : R) (b : B) :
    mass (us.map project) r b true + mass (us.map project) r b false =
      together us (.row r) (.col b) := by
  rw [mass_total,s_map]; rfl

/-- A matching bipartite report forces all the needed changes. In particular
    the two missing families of same-side pair counts are consequences. -/
theorem decode_edges (r₀ : R) (s : C.Valid D.admit us) (e : Edges us vs) :
    Report (us.map project) (vs.map project) := by
  have a := (C.unpack s).1
  have b := (C.unpack (C.recover s e)).1
  let g (r : R) (b : B) := mass (vs.map project) r b true - mass (us.map project) r b true
  have c : Change (us.map project) (vs.map project) g := by
    refine ⟨fun _ _ => rfl,?_⟩
    intro r j
    have t := C.sizes s e r j
    rw [← cell_count,← cell_count] at t
    unfold g
    omega
  have zero (j : Right R B) (i : Left X Y K) (u : Name R B K)
      (f : ∀ z : Picture R B K X Y, project z u = z.1 i)
      (k : Name R B K) (q : ∀ z : Picture R B K X Y, project z k = z.2 j) :
      D.variation g (joint k u) = 0 := by
    rw [← c.evaluate a b,s_map,s_map]
    simp only [joint,coord,f,q]
    exact Int.sub_eq_zero.mpr (Marker.marginal e i j (fun l r => hit r * hit l)).symm
  have flow : D.Flow g := by
    refine ⟨?_,?_,?_⟩
    · intro r j bad
      have z := C.outside s r j bad
      have z' := (C.sizes s e r j).trans z
      rw [← cell_count] at z z'
      have := mass_nonneg (us.map project) r j true
      have := mass_nonneg (us.map project) r j false
      have := mass_nonneg (vs.map project) r j true
      have := mass_nonneg (vs.map project) r j false
      unfold g
      omega
    · intro r
      exact ⟨(D.row_tag g r).symm.trans (zero (.row r) .tag .tag (fun _ => rfl) _ (fun _ => rfl)),
        fun k => (D.row_key g r k).symm.trans
          (zero (.row r) (.key k) (.key k) (fun _ => rfl) _ (fun _ => rfl))⟩
    · intro j
      exact (D.col_tag g j).symm.trans
        (zero (.col j) .tag .tag (fun _ => rfl) _ (fun _ => rfl))
  exact flow.report r₀ a b c

end SurveyAffine.Bipartite.Coding

#print axioms SurveyAffine.Bipartite.Coding.encode_edges
#print axioms SurveyAffine.Bipartite.Coding.decode_edges
