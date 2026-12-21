import SurveyMarkers

/-!
An exposed set of binary words. The score is a sum of functions of single
cross edges, so its sum is fixed by the report. A zero total of nonnegative
scores restricts every individual site. No support constraint is imposed
on competing tables.
-/
namespace SurveyAffine.Bipartite
open Sites

variable {I J C : Type}

def Observed (f : Dual I J → Int) : Prop :=
  ∀ ⦃xs ys⦄, Edges xs ys → sumOn xs f = sumOn ys f

theorem Observed.edge (i : I) (j : J) (f : Bool → Bool → Int) :
    Observed (fun x => f (x.1 i) (x.2 j)) := by
  intro xs ys h
  exact Marker.marginal h i j f

theorem Observed.add {f g : Dual I J → Int} (a : Observed f) (b : Observed g) :
    Observed (fun x => f x + g x) := by
  intro xs ys h
  rw [s_add,s_add,a h,b h]

theorem Observed.sub {f g : Dual I J → Int} (a : Observed f) (b : Observed g) :
    Observed (fun x => f x - g x) := by
  intro xs ys h
  rw [s_sub,s_sub,a h,b h]

theorem Observed.scale {f : Dual I J → Int} (c : Int) (a : Observed f) :
    Observed (fun x => c * f x) := by
  intro xs ys h
  rw [s_scale,s_scale,a h]

theorem Observed.total {K : Type} (l : List K) (f : K → Dual I J → Int)
    (a : ∀ i, Observed (f i)) : Observed (fun x => sumOn l (fun i => f i x)) := by
  intro xs ys h
  rw [s_swap,s_swap ys]
  exact s_all _ (fun i => a i h)

structure Face (I J C : Type) where
  codes : List C
  distinct : codes.Nodup
  complete : ∀ c, c ∈ codes
  word : C → Dual I J
  key : Dual I J → C
  recover : ∀ c, key (word c) = c
  slack : Dual I J → Int
  recorded : Observed slack
  valid : ∀ x, 0 ≤ slack x
  tight : ∀ c, slack (word c) = 0
  identify : ∀ x, slack x = 0 → word (key x) = x

namespace Face
variable (F : Face I J C)

def table (n : C → Nat) := F.codes.flatMap (fun c => List.replicate (n c) (F.word c))

def mass (n : C → Nat) := (F.codes.map n).sum

theorem length (n : C → Nat) : (F.table n).length = F.mass n := by
  simp [table,mass,List.length_flatMap]

theorem measure (n : C → Nat) (f : Dual I J → Int) :
    sumOn (F.table n) f = sumOn F.codes (fun c => (n c : Int) * f (F.word c)) := by
  simp only [table,s_flat,s_rep]

theorem disjoint (a b : C → Nat) (no : ∀ c, a c = 0 ∨ b c = 0) :
    ∀ x ∈ F.table a, x ∉ F.table b := by
  intro x ha hb
  obtain ⟨c,_,p⟩ := List.mem_flatMap.mp ha
  obtain ⟨d,_,q⟩ := List.mem_flatMap.mp hb
  obtain ⟨i,rfl⟩ := List.mem_replicate.mp p
  obtain ⟨j,e⟩ := List.mem_replicate.mp q
  have t := congrArg F.key e
  rw [F.recover,F.recover] at t
  subst d
  exact (no c).elim i j

def Tight (xs : List (Dual I J)) : Prop := ∀ x ∈ xs, F.word (F.key x) = x

theorem support (n : C → Nat) {xs} (h : Edges (F.table n) xs) : F.Tight xs := by
  have z := (F.recorded h).symm
  rw [F.measure] at z
  simp only [F.tight,Int.mul_zero,s_zero] at z
  exact fun x hx => F.identify x (s_vanish xs (fun x _ => F.valid x) z x hx)

variable [DecidableEq C]

def counts (xs : List (Dual I J)) (c : C) :=
  sumOn xs (fun x => if c = F.key x then 1 else 0)

theorem positive (xs : List (Dual I J)) (c : C) : 0 ≤ F.counts xs c := by
  apply s_nonneg
  intro x _
  split <;> decide

theorem evaluate {xs} (s : F.Tight xs) (f : Dual I J → Int) :
    sumOn xs f = sumOn F.codes (fun c => F.counts xs c * f (F.word c)) := by
  simp only [counts,← s_mul]
  rw [s_swap]
  apply s_eq
  intro x hx
  have t := s_unique F.codes F.distinct F.complete (F.key x) (fun c => f (F.word c))
  rw [s x hx] at t
  refine t.symm.trans (s_all _ ?_)
  intro i
  by_cases e : i = F.key x <;> simp [e]

theorem recover_table {xs} (s : F.Tight xs) (a : C → Nat)
    (h : ∀ c, F.counts xs c = (a c : Int)) : xs.Perm (F.table a) := by
  classical
  apply List.perm_iff_count.mpr
  intro p
  have eq : sumOn xs (fun x => hit (x == p)) = sumOn (F.table a) (fun x => hit (x == p)) := by
    rw [F.evaluate s,F.measure]
    simp only [h]
  rw [hit_count,hit_count] at eq
  rw [List.count_eq_countP,List.count_eq_countP]
  exact Int.ofNat_inj.mp eq

/-- Every integer signed change preserving edge observations must be an
    integer multiple of the difference of the two specified histograms. -/
def Primitive (a b : C → Nat) : Prop :=
  ∀ g : C → Int, (∀ f, Observed f → sumOn F.codes (fun c => g c * f (F.word c)) = 0) →
    ∃ k : Int, ∀ c, g c = k * ((b c : Int) - (a c : Int))

theorem only (a b : C → Nat) (prim : F.Primitive a b)
    (lo : ∃ i, a i = 0 ∧ b i = 1) (hi : ∃ i, a i = 1 ∧ b i = 0)
    (xs : List (Dual I J)) (h : Edges (F.table a) xs) :
    xs.Perm (F.table a) ∨ xs.Perm (F.table b) := by
  have s := F.support a h
  obtain ⟨k,eq⟩ := prim (fun c => F.counts xs c - (a c : Int)) (by
    intro f e
    have y := e h
    rw [F.measure,F.evaluate s] at y
    simp only [Int.sub_mul,s_sub,y,Int.sub_self])
  obtain ⟨i,u,v⟩ := lo
  obtain ⟨j,p,q⟩ := hi
  have ei := eq i
  have ej := eq j
  simp only [u,v,p,q,Int.natCast_zero,Int.natCast_one,Int.sub_zero,Int.mul_one] at ei ej
  have t := F.positive xs i
  have r := F.positive xs j
  have alt : k = 0 ∨ k = 1 := by omega
  rcases alt with rfl|rfl
  · left
    apply F.recover_table s
    intro c
    exact Int.sub_eq_zero.mp (by simpa using eq c)
  · right
    apply F.recover_table s
    intro c
    have w := eq c
    rw [Int.one_mul] at w
    omega

end Face
end SurveyAffine.Bipartite

#print axioms SurveyAffine.Bipartite.Face.support
#print axioms SurveyAffine.Bipartite.Face.disjoint
#print axioms SurveyAffine.Bipartite.Face.only
