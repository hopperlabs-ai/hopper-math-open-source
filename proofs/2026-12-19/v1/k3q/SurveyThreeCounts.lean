import SurveyThree

/-!
Project an unrestricted binary table to its eight left-word counts and
to the counts of ones of each right bit within each left word. The full
four-cell edge observations are equivalent to the corresponding moments.
-/
namespace SurveyAffine.Bipartite.Three.Realization
open Sites

abbrev Row (J : Type) := Dual (Fin 3) J
abbrev Table (J : Type) := List (Row J)

def code (w : Site (Fin 3)) : X :=
  if w 2 then
    if w 1 then (if w 0 then 7 else 6) else (if w 0 then 5 else 4)
  else
    if w 1 then (if w 0 then 3 else 2) else (if w 0 then 1 else 0)

def bits (x : X) : Site (Fin 3) :=
  fun i => decide ((x.val / 2^i.val) % 2 = 1)

theorem read_bits : ∀ x, code (bits x) = x := by decide

theorem read_code (w : Site (Fin 3)) : bits (code w) = w := by
  funext i
  have eq : i = 0 ∨ i = 1 ∨ i = 2 := by omega
  rcases eq with rfl|rfl|rfl <;>
    cases a : w 0 <;> cases b : w 1 <;> cases c : w 2 <;>
    simp only [code,a,b,c] <;> decide

theorem vert_all : ∀ x, x ∈ vertices := by decide
theorem vert_nd : vertices.Nodup := by decide

variable {J : Type}

def atWord (x : X) (u : Row J) := hit (decide (code u.1 = x))

def tally (xs : Table J) (w : Row J → Int) : V :=
  fun x => sumOn xs (fun u => atWord x u * w u)

def hist (xs : Table J) := tally xs (fun _ => 1)
def col (xs : Table J) (j : J) := tally xs (fun u => hit (u.2 j))

@[simp] theorem hist_nil : hist ([] : Table J) = fun _ => 0 := rfl
@[simp] theorem col_nil (j : J) : col [] j = fun _ => 0 := rfl

theorem hist_cons (u : Row J) (xs : Table J) (x : X) :
    hist (u::xs) x = atWord x u + hist xs x := by simp [hist,tally]

theorem col_cons (u : Row J) (xs : Table J) (j : J) (x : X) :
    col (u::xs) j x = atWord x u * hit (u.2 j) + col xs j x := by simp [col,tally]

theorem hist_add (xs ys : Table J) (x : X) :
    hist (xs++ys) x = hist xs x + hist ys x := s_append _ _ _

theorem col_add (xs ys : Table J) (j : J) (x : X) :
    col (xs++ys) j x = col xs j x + col ys j x := s_append _ _ _

theorem nonneg (xs : Table J) : Nonneg (hist xs) := by
  intro x
  unfold hist tally
  exact s_nonneg _ (fun u _ => by simpa [atWord] using hit_nonneg (decide (code u.1 = x)))

theorem fits (xs : Table J) (j : J) : Fits (hist xs) (col xs j) := by
  intro x
  have a : 0 ≤ col xs j x := s_nonneg _ (fun _ _ => Int.mul_nonneg (hit_nonneg _) (hit_nonneg _))
  have b : 0 ≤ hist xs x - col xs j x := by
    unfold hist col tally
    rw [← s_sub]
    apply s_nonneg
    intro u _
    cases v : u.2 j <;> simp [v,atWord,hit_nonneg]
  omega

theorem compressed (xs : Table J) (w : Row J → Int) (f : X → Int) :
    sumOn vertices (fun x => f x * tally xs w x) =
    sumOn xs (fun u => f (code u.1) * w u) := by
  simp only [tally,← s_scale]
  rw [s_swap vertices xs]
  apply s_all
  intro u
  have e (x) : f x * (atWord x u * w u) =
      if x = code u.1 then f x * w u else 0 := by
    by_cases eq : x = code u.1 <;> simp [atWord,Ne.symm, *]
  rw [s_all _ e,s_unique vertices vert_nd vert_all]

theorem total_sum (y : V) : total y = sumOn vertices y := by
  simp [vertices,total,Int.add_assoc]

theorem total_tally (xs : Table J) (w : Row J → Int) : total (tally xs w) = sumOn xs w := by
  rw [total_sum]
  simpa only [Int.one_mul] using compressed xs w (fun _ => 1)

theorem total_hist (xs : Table J) : total (hist xs) = xs.length :=
  (total_tally _ _).trans (s_one _)

theorem total_col (xs : Table J) (j : J) : total (col xs j) =
    sumOn xs (fun u => hit (u.2 j)) := total_tally _ _

def axis (m : Moment) (i : Fin 3) := if i = 0 then m.a else if i = 1 then m.b else m.c

theorem axis_obs (y : V) (i : Fin 3) :
    axis (obs y) i = sumOn vertices (fun x => hit (bits x i) * y x) := by
  have eq : i = 0 ∨ i = 1 ∨ i = 2 := by omega
  rcases eq with rfl|rfl|rfl <;>
    simp +decide [axis,obs,vertices,bits,Int.add_assoc]

theorem axis_tally (xs : Table J) (w : Row J → Int) (i : Fin 3) :
    axis (obs (tally xs w)) i = sumOn xs (fun u => hit (u.1 i) * w u) := by
  rw [axis_obs,compressed xs w (fun x => hit (bits x i))]
  simp only [read_code]

theorem axis_hist (xs : Table J) (i : Fin 3) :
    axis (obs (hist xs)) i = sumOn xs (fun u => hit (u.1 i)) := by
  simpa only [hist,Int.mul_one] using axis_tally xs (fun _ => 1) i

theorem axis_col (xs : Table J) (j : J) (i : Fin 3) :
    axis (obs (col xs j)) i = sumOn xs (fun u => hit (u.1 i) * hit (u.2 j)) := axis_tally _ _ _

theorem by_axes (u v : V) (n : total u = total v) (a : ∀ i, axis (obs u) i = axis (obs v) i) :
    obs u = obs v := by
  have b := a 0
  have c := a 1
  have d := a 2
  simp [axis,obs] at b c d
  simp [obs,n,b,c,d]

variable {xs ys : Table J}

theorem marginal (e : Edges xs ys) (i : Fin 3) (j : J) (f : Bool → Bool → Int) :
    sumOn xs (fun x => f (x.1 i) (x.2 j)) =
    sumOn ys (fun x => f (x.1 i) (x.2 j)) := by
  have part (a b : Bool) : sumOn xs (fun x => hit (cell i j a b x)) =
      sumOn ys (fun x => hit (cell i j a b x)) := by rw [hit_count,hit_count,e]
  have split (x : Row J) : f (x.1 i) (x.2 j) =
      hit (cell i j false false x) * f false false +
      hit (cell i j false true x) * f false true +
      hit (cell i j true false x) * f true false +
      hit (cell i j true true x) * f true true := by
    cases a : x.1 i <;> cases b : x.2 j <;> simp [cell,a,b]
  simp only [split,s_add,s_mul,part]

theorem project (e : Edges xs ys) (j₀ : J) :
    obs (hist xs) = obs (hist ys) ∧ ∀ j, obs (col xs j) = obs (col ys j) := by
  constructor
  · apply by_axes
    · rw [total_hist,total_hist]
      simpa only [s_one] using marginal e 0 j₀ (fun _ _ => 1)
    · intro i
      rw [axis_hist,axis_hist]
      exact marginal e i j₀ (fun a _ => hit a)
  · intro j
    apply by_axes
    · rw [total_col,total_col]
      exact marginal e 0 j (fun _ b => hit b)
    · intro i
      rw [axis_col,axis_col]
      exact marginal e i j (fun a b => hit a * hit b)

theorem edges (h : obs (hist xs) = obs (hist ys))
    (k : ∀ j, obs (col xs j) = obs (col ys j)) : Edges xs ys := by
  have n : total (hist xs) = total (hist ys) := congrArg Moment.n h
  rw [total_hist,total_hist] at n
  have a (i) := congrArg (fun m => axis m i) h
  have b (j) : total (col xs j) = total (col ys j) := congrArg Moment.n (k j)
  have c (i j) := congrArg (fun m => axis m i) (k j)
  simp only [axis_hist,total_col,axis_col] at a b c
  intro i j s t
  apply Int.ofNat_inj.mp
  rw [← hit_count,← hit_count]
  cases s <;> cases t <;> simp [cell,Int.sub_mul,Int.mul_sub,s_sub,s_one,n,a,b,c]

theorem feasible (xs : Table J) : Feasible (hist xs) (fun j => obs (col xs j)) :=
  ⟨nonneg xs,fun j => ⟨_,fits xs j,rfl⟩⟩

end SurveyAffine.Bipartite.Three.Realization

#print axioms SurveyAffine.Bipartite.Three.Realization.project
#print axioms SurveyAffine.Bipartite.Three.Realization.edges
#print axioms SurveyAffine.Bipartite.Three.Realization.feasible
