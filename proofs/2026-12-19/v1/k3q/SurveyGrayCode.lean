import SurveyLift
import SurveyMarkers

/-!
Recovering a sparse array from complete bipartite data. On the left are a
row code, a column color, a tag and gated bits. On the right are row and
column indicators together with a second copy of the tag. The two indicator
families are never directly observed against one another.
-/
namespace SurveyAffine.Bipartite
open Sites

/-- The coarse mask may allow more cells than the actual network. A cell
    outside the mask can be excluded by one observed row bit. Within a row,
    matching colors can occur for at most one column of the mask. Rigidity
    is a statement about ordinary integer arrays, without any site model. -/
structure Coding {R B K : Type} (D : Network R B K) (X Y : Type) where
  x : X → R → Bool
  y : Y → B → Bool
  coarse : R → B → Prop
  injective : ∀ r s, (∀ i, x i r = x i s) → r = s
  exclude : ∀ r b, ¬coarse r b → ∃ i, ∀ s, D.admit s b → x i s ≠ x i r
  proper : ∀ r a b, coarse r a → coarse r b → (∀ j, y j a = y j b) → a = b
  rigid : ∀ g : R → B → Int,
    (∀ r b, ¬coarse r b → g r b = 0) →
    (∀ r b, ¬D.admit r b → 0 ≤ g r b) →
    (∀ r, Vanish D.cols y (g r)) →
    (∀ b, Vanish D.rows x (fun r => g r b)) →
    ∀ r b, g r b = 0

namespace Coding
variable {I J U : Type} {us vs : List (Dual I J)}

/-- Values absent from a single edge are absent at every competitor site. -/
theorem force (e : Edges us vs) (i : I) (j : J) (p : Bool → Bool → Prop)
    (a : ∀ u ∈ us, p (u.1 i) (u.2 j)) : ∀ v ∈ vs, p (v.1 i) (v.2 j) := by
  intro v hv
  apply Classical.byContradiction
  intro bad
  have z : us.countP (cell i j (v.1 i) (v.2 j)) = 0 := by
    apply List.countP_eq_zero.mpr
    intro u hu same
    simp [cell] at same
    exact bad (same.1 ▸ same.2 ▸ a u hu)
  rw [e] at z
  exact List.countP_eq_zero.mp z v hv (by simp [cell])

theorem only_one [DecidableEq U] (e : Edges us vs) (i₀ : I) (j₀ : J)
    (l : List U) (nd : l.Nodup) (all : ∀ i, i ∈ l) (pick : U → J)
    (source : ∀ u ∈ us, Hot pick u.2)
    (atMost : ∀ v ∈ vs, ∀ a b, v.2 (pick a) = true → v.2 (pick b) = true → a = b) :
    ∀ v ∈ vs, Hot pick v.2 := by
  have dich (v) (hv : v ∈ vs) : Hot pick v.2 ∨ load pick l v.2 = 0 := by
    by_cases a : ∃ j, v.2 (pick j) = true
    · obtain ⟨j,hj⟩ := a
      left
      refine ⟨j,fun b => ?_⟩
      apply Bool.eq_iff_iff.mpr
      rw [decide_eq_true_eq]
      exact ⟨fun k => atMost v hv b j k hj,fun h => h.symm ▸ hj⟩
    right
    have z (j) : v.2 (pick j) = false := Bool.eq_false_iff.mpr (fun b => a ⟨j,b⟩)
    simp [load,coord,z]
  have len : us.length = vs.length := by
    have eq := Marker.marginal e i₀ j₀ (fun _ _ => 1)
    rwa [s_one,s_one,Int.ofNat_inj] at eq
  have same : sumOn us (fun u => 1 - load pick l u.2) =
      sumOn vs (fun v => 1 - load pick l v.2) := by
    rw [s_sub,s_sub,s_one,s_one,len]
    unfold load
    rw [s_swap us l,s_swap vs l]
    congr 1
    exact s_all _ (fun j => Marker.marginal e i₀ (pick j) (fun _ b => hit b))
  have z : sumOn us (fun u => 1 - load pick l u.2) = 0 := by
    apply (s_eq _ (g := fun _ => 0) ?_).trans (s_zero _)
    intro u hu
    rw [(source u hu).load_one l nd all,Int.sub_self]
  rw [same] at z
  have nn (v) (hv : v ∈ vs) : 0 ≤ 1 - load pick l v.2 := by
    rcases dich v hv with a|a
    · rw [a.load_one l nd all]; decide
    · rw [a]; decide
  intro v hv
  rcases dich v hv with a|a
  · exact a
  · have := s_vanish vs nn z v hv
    omega

inductive Left (X Y K : Type)
  | gray (a : X)
  | color (b : Y)
  | tag
  | key (k : K)

inductive Right (R B : Type)
  | row (r : R)
  | col (b : B)
  | tag

abbrev Picture (R B K X Y : Type) := Dual (Left X Y K) (Right R B)
variable {R B K X Y : Type} {D : Network R B K} (C : Coding D X Y)

theorem coarse_of_admit {r : R} {b : B} (a : D.admit r b) : C.coarse r b := by
  apply Classical.byContradiction
  intro bad
  obtain ⟨i,t⟩ := C.exclude r b bad
  exact t r a rfl

variable [DecidableEq R] [DecidableEq B]
variable {xs ys : List (Picture R B K X Y)}

def photo (r : R) (b : B) (t : Bool) : Picture R B K X Y :=
  (fun i => match i with
    | .gray a => C.x a r
    | .color c => C.y c b
    | .tag => t
    | .key k => t && D.bit k b,
   fun j => match j with
    | .row a => decide (a = r)
    | .col c => decide (c = b)
    | .tag => t)

def Valid (p : R → B → Prop) (xs : List (Picture R B K X Y)) :=
  ∀ x ∈ xs, ∃ r b t, x = C.photo r b t ∧ p r b

theorem coarse_source (s : C.Valid D.admit xs) : C.Valid C.coarse xs := by
  intro x hx
  obtain ⟨r,b,t,h,a⟩ := s x hx
  exact ⟨r,b,t,h,C.coarse_of_admit a⟩

theorem row_bits (s : C.Valid D.admit xs) (e : Edges xs ys) (r : R) (a : X)
    (v) (hv : v ∈ ys) (hr : v.2 (.row r) = true) : v.1 (.gray a) = C.x a r := by
  have q := force e (.gray a) (.row r) (fun z w => w = true → z = C.x a r) (by
    intro u hu
    obtain ⟨i,b,t,rfl,_⟩ := s u hu
    simp only [photo,decide_eq_true_eq]
    rintro rfl; rfl)
  exact q v hv hr

theorem col_bits (s : C.Valid D.admit xs) (e : Edges xs ys) (b : B) (c : Y)
    (v) (hv : v ∈ ys) (hb : v.2 (.col b) = true) : v.1 (.color c) = C.y c b := by
  have q := force e (.color c) (.col b) (fun z w => w = true → z = C.y c b) (by
    intro u hu
    obtain ⟨r,j,t,rfl,_⟩ := s u hu
    simp only [photo,decide_eq_true_eq]
    rintro rfl; rfl)
  exact q v hv hb

theorem masked (s : C.Valid D.admit xs) (e : Edges xs ys) (r : R) (b : B)
    (v) (hv : v ∈ ys) (hr : v.2 (.row r) = true) (hb : v.2 (.col b) = true) :
    C.coarse r b := by
  apply Classical.byContradiction
  intro bad
  obtain ⟨a,no⟩ := C.exclude r b bad
  have q := force e (.gray a) (.col b) (fun z w => w = true → z ≠ C.x a r) (by
    intro u hu
    obtain ⟨i,j,t,rfl,h⟩ := s u hu
    simp only [photo,decide_eq_true_eq]
    rintro rfl; exact no i h)
  exact q v hv hb (C.row_bits s e r a v hv hr)

theorem tag_same (s : C.Valid D.admit xs) (e : Edges xs ys) :
    ∀ v ∈ ys, v.1 .tag = v.2 .tag := by
  refine force e .tag .tag (fun t u => t = u) ?_
  intro z hz
  obtain ⟨r,b,t,rfl,_⟩ := s z hz
  rfl

theorem key_bits (s : C.Valid D.admit xs) (e : Edges xs ys) (k : K) (b : B)
    (v) (hv : v ∈ ys) (hb : v.2 (.col b) = true) :
    v.1 (.key k) = (v.2 .tag && D.bit k b) := by
  cases a : D.bit k b with
  | false =>
    have off := force e (.key k) (.col b) (fun z w => w = true → z = false) (by
      intro u hu
      obtain ⟨i,j,t,rfl,_⟩ := s u hu
      simp only [photo,decide_eq_true_eq]
      rintro rfl; simp [a])
    exact (off v hv hb).trans (Bool.and_false _).symm
  | true =>
    have sub := force e (.key k) .tag (fun z w => z = true → w = true) (by
      intro u hu
      obtain ⟨i,j,t,rfl,_⟩ := s u hu
      simp [photo]
      grind)
    let diff (u : Picture R B K X Y) :=
      hit (u.1 .tag) * hit (u.2 (.col b)) - hit (u.1 (.key k)) * hit (u.2 (.col b))
    have eq : sumOn xs diff = sumOn ys diff := by
      unfold diff
      rw [s_sub,s_sub,Marker.joint_sum e,Marker.joint_sum e]
    have z : sumOn xs diff = 0 := by
      apply (s_eq _ (g := fun _ => 0) ?_).trans (s_zero _)
      intro u hu
      obtain ⟨i,j,t,rfl,_⟩ := s u hu
      by_cases bj : b = j
      · subst j; simp [diff,photo,a]
      · simp [diff,photo,bj]
    have nn (u) (hu : u ∈ ys) : 0 ≤ diff u := by
      have p := sub u hu
      have q := C.tag_same s e u hu
      cases x : u.2 (.col b) <;> cases y : u.1 (.key k) <;> cases t : u.2 .tag <;>
        simp [x,y,t,diff,q] at p ⊢
    have u := s_vanish ys nn (eq ▸ z) v hv
    have q := C.tag_same s e v hv
    cases y : v.1 (.key k) <;> cases t : v.2 .tag <;> simp [diff,y,t,hb,q] at u ⊢

/-- Right labels on any matching list first give a unique row. The row bits
    then enforce the mask. Proper colors give unique columns, and the copy
    of the tag is sufficient for all gates. -/
theorem recover (s : C.Valid D.admit xs) (e : Edges xs ys) : C.Valid C.coarse ys := by
  have rows := only_one e .tag .tag D.rows D.rowNd D.rowAll Right.row (by
    intro u hu
    obtain ⟨r,b,t,rfl,_⟩ := s u hu
    exact ⟨r,fun _ => rfl⟩) (by
    intro v hv i j hi hj
    exact C.injective i j (fun a =>
      (C.row_bits s e i a v hv hi).symm.trans (C.row_bits s e j a v hv hj)))
  have cols := only_one e .tag .tag D.cols D.colNd D.colAll Right.col (by
    intro u hu
    obtain ⟨r,b,t,rfl,_⟩ := s u hu
    exact ⟨b,fun _ => rfl⟩) (by
    intro v hv b c hb hc
    obtain ⟨r,hr⟩ := rows v hv
    have active : v.2 (.row r) = true := by simp [hr]
    exact C.proper r b c (C.masked s e r b v hv active hb)
      (C.masked s e r c v hv active hc) (fun i =>
        (C.col_bits s e b i v hv hb).symm.trans (C.col_bits s e c i v hv hc)))
  intro v hv
  obtain ⟨r,hr⟩ := rows v hv
  obtain ⟨b,hb⟩ := cols v hv
  have vr : v.2 (.row r) = true := by simp [hr]
  have vb : v.2 (.col b) = true := by simp [hb]
  refine ⟨r,b,v.2 .tag,Prod.ext ?_ ?_,C.masked s e r b v hv vr vb⟩
  · funext i
    cases i with
    | gray a => exact C.row_bits s e r a v hv vr
    | color c => exact C.col_bits s e b c v hv vb
    | tag => exact C.tag_same s e v hv
    | key k => exact C.key_bits s e k b v hv vb
  · funext j
    cases j with
    | row a => exact hr a
    | col c => exact hb c
    | tag => rfl

end Coding
end SurveyAffine.Bipartite

#print axioms SurveyAffine.Bipartite.Coding.masked
#print axioms SurveyAffine.Bipartite.Coding.key_bits
#print axioms SurveyAffine.Bipartite.Coding.recover
