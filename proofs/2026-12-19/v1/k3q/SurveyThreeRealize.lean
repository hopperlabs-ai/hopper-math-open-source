import SurveyThreeCounts

/-!
Every compatible family of integer columns is attained. The right bits
are assigned independently on the same finite set of slots at each word.
-/
namespace SurveyAffine.Bipartite.Three.Realization
open Sites

theorem threshold (n k : Nat) (h : k ≤ n) :
    sumOn (List.range n) (fun j => hit (decide (j < k))) = (k : Int) := by
  induction n with
  | zero => simp [show k = 0 by omega]
  | succ n ih =>
    by_cases le : k ≤ n
    · rw [List.range_succ,s_append,ih le]
      simp [Nat.not_lt.mpr le]
    · have a (j) (hj : j ∈ List.range (n+1)) : hit (decide (j < k)) = 1 := by
        have := List.mem_range.mp hj
        simp [show j < k by omega]
      rw [s_eq _ (g := fun _ => 1) a,s_one,List.length_range]
      omega

variable {J : Type}
def slot (y : J → V) (x : X) (i : Nat) : Row J :=
  (bits x,fun j => decide (i < (y j x).toNat))

def realize (u : V) (y : J → V) : Table J :=
  vertices.flatMap (fun x => (List.range (u x).toNat).map (slot y x))

theorem realize_hist {u : V} (nn : Nonneg u) (y : J → V) : hist (realize u y) = u := by
  funext x
  have a (z) : sumOn (List.range (u z).toNat) (fun i => atWord x (slot y z i) * 1) =
      if z = x then u z else 0 := by
    by_cases eq : z = x
    · simp [slot,atWord,read_bits,eq,s_one,Int.toNat_of_nonneg (nn x)]
    · simp [slot,atWord,read_bits,eq]
  unfold hist tally realize
  rw [s_flat]
  simp only [s_map]
  rw [s_all vertices a,s_unique vertices vert_nd vert_all]

theorem realize_col {u : V} {y : J → V} (j : J) (h : Fits u (y j)) :
    col (realize u y) j = y j := by
  funext x
  have a (z) : sumOn (List.range (u z).toNat)
      (fun i => atWord x (slot y z i) * hit ((slot y z i).2 j)) =
      if z = x then y j z else 0 := by
    by_cases eq : z = x
    · subst z
      obtain ⟨a,b⟩ := h x
      simpa [slot,atWord,read_bits,Int.toNat_of_nonneg a] using
        threshold (u x).toNat (y j x).toNat (by omega)
    · simp [slot,atWord,read_bits,eq]
  unfold col tally realize
  rw [s_flat]
  simp only [s_map]
  rw [s_all vertices a,s_unique vertices vert_nd vert_all]

theorem actual {u : V} {r : J → Moment} (h : Feasible u r) :
    ∃ xs : Table J, hist xs = u ∧ ∀ j, obs (col xs j) = r j := by
  let y : J → V := fun j => Classical.choose (h.2 j)
  have law (j) : Fits u (y j) ∧ obs (y j) = r j := Classical.choose_spec (h.2 j)
  exact ⟨realize u y,realize_hist h.1 y,fun j => (congrArg obs
    (realize_col (y := y) j (law j).1)).trans (law j).2⟩

end SurveyAffine.Bipartite.Three.Realization

#print axioms SurveyAffine.Bipartite.Three.Realization.actual
