import SurveyWidth
import SurveyGrayFibre

/-!
The two six-site tables below have the same four-variable report.
A and B are copied across the bipartition. These copy edges force every
competitor back into the four-variable description. All additional right
bits are forced to zero, so the obstruction applies for every q ≥ 3.
-/
namespace SurveyAffine.Bipartite.Three
namespace Six

open SurveyWidth Sites

def first : List Row :=
  [(true,true,true,true), (true,false,false,false), (true,false,false,false),
   (false,true,false,false), (false,false,true,false), (false,false,false,true)]

def second : List Row :=
  [(false,true,true,true), (false,false,false,false), (false,false,false,false),
   (true,true,false,false), (true,false,true,false), (true,false,false,true)]

def target : List Int := [6,3,2,2,2,1,1,1,1,1,1]

theorem first_report : rowReport first = target := by decide

/-- The common sizes and six intersections force one of two histograms.
The ten intermediate entries are the six exact pairs and four triples. -/
theorem only_histograms (h : Table) (v : h.Valid) (f : h.report = target) :
    h = tabulate first ∨ h = tabulate second := by
  have e : (tabulate first).report = h.report :=
    (tabulateCounts first).1.symm.trans (first_report.trans f.symm)
  obtain ⟨t,a,b,c,d,rfl⟩ := Table.complete e
  have one : tabulate first = ⟨0,1,2,1,1,1,0,0,0,0,0,0,0,0,0,0⟩ := rfl
  have two : tabulate second = ⟨2,0,0,0,0,0,1,1,1,0,0,0,1,0,0,0⟩ := rfl
  rw [one] at v ⊢
  rw [two]
  simp only [Table.Valid,Table.move,Table.loss,Table.mk.injEq] at v ⊢
  have split : t = 0 ∨ a = 1 ∨ b = 1 ∨ c = 1 ∨ d = 1 := by omega
  rcases split with h|h|h|h|h <;> omega

def entry (h : Table) : Row → Int
  | (false,false,false,false) => h.o
  | (false,false,false,true) => h.sD
  | (false,false,true,false) => h.sC
  | (false,false,true,true) => h.cd
  | (false,true,false,false) => h.sB
  | (false,true,false,true) => h.bd
  | (false,true,true,false) => h.bc
  | (false,true,true,true) => h.xA
  | (true,false,false,false) => h.sA
  | (true,false,false,true) => h.ad
  | (true,false,true,false) => h.ac
  | (true,false,true,true) => h.xB
  | (true,true,false,false) => h.ab
  | (true,true,false,true) => h.xC
  | (true,true,true,false) => h.xD
  | (true,true,true,true) => h.t

theorem count_entry (l : List Row) (x : Row) : (l.count x : Int) = entry (tabulate l) x := by
  obtain ⟨a,b,c,d⟩ := x
  cases a <;> cases b <;> cases c <;> cases d <;> rfl

theorem perm_of_hist {l m : List Row} (e : tabulate l = tabulate m) : l.Perm m := by
  apply List.perm_iff_count.mpr
  intro x
  apply Int.ofNat_inj.mp
  rw [count_entry,count_entry,e]

theorem only_rows (l : List Row) (e : rowReport l = target) :
    l.Perm first ∨ l.Perm second := by
  have f := (tabulateCounts l).1.symm.trans e
  exact (only_histograms _ (tabulateValid l) f).imp perm_of_hist perm_of_hist

def leftBit (i : Fin 3) (x : Row) : Bool :=
  match i.val with
  | 0 => x.1
  | 1 => x.2.1
  | _ => x.2.2.1

def rightBit (j : Nat) (x : Row) : Bool :=
  match j with
  | 0 => x.1
  | 1 => x.2.1
  | 2 => x.2.2.2
  | _ => false

abbrev Picture (q : Nat) := Dual (Fin 3) (Fin q)

def encode (q : Nat) (x : Row) : Picture q :=
  (fun i => leftBit i x, fun j => rightBit j.val x)

variable {q : Nat}

def copyA (h : 3 ≤ q) : Fin q := ⟨0,by omega⟩
def copyB (h : 3 ≤ q) : Fin q := ⟨1,by omega⟩
def lastD (h : 3 ≤ q) : Fin q := ⟨2,by omega⟩

def extract (h : 3 ≤ q) (z : Picture q) : Row :=
  (z.1 0,z.1 1,z.1 2,z.2 (lastD h))

theorem extract_encode (h : 3 ≤ q) (x : Row) : extract h (encode q x) = x := rfl

theorem right_extra (j : Nat) (hj : 3 ≤ j) (x : Row) : rightBit j x = false := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le hj
  rw [Nat.add_comm]
  rfl

theorem finite_edges : ∀ (i : Fin 3) (j : Fin 4) (a b : Bool),
    first.countP (fun x => (leftBit i x == a) && (rightBit j.val x == b)) =
    second.countP (fun x => (leftBit i x == a) && (rightBit j.val x == b)) := by decide

theorem edges (q : Nat) : Edges (first.map (encode q)) (second.map (encode q)) := by
  intro i j a b
  rw [List.countP_map,List.countP_map]
  by_cases h : j.val < 4
  · exact finite_edges i ⟨j.val,h⟩ a b
  · have e : rightBit j.val = rightBit 3 := by
      funext x
      exact right_extra j.val (by omega) x
    simp only [Function.comp_def,cell,encode,e]
    exact finite_edges i 3 a b

theorem preserved (h : 3 ≤ q) {l m : List Row}
    (e : Edges (l.map (encode q)) (m.map (encode q))) : rowReport l = rowReport m := by
  have frame := Marker.marginal e 0 (copyA h) (fun _ _ => 1)
  rw [s_one,s_one,List.length_map,List.length_map] at frame
  have marg (i : Fin 3) (j : Fin q) (g : Bool → Bool → Bool) :
      (l.countP (fun x => g (leftBit i x) (rightBit j.val x)) : Int) =
      (m.countP (fun x => g (leftBit i x) (rightBit j.val x)) : Int) := by
    have z := Marker.marginal e i j (fun a b => hit (g a b))
    rw [s_map,s_map] at z
    rw [←hit_count,←hit_count]
    exact z
  simp only [rowReport,List.cons.injEq,and_true]
  exact ⟨frame,marg 0 (copyA h) (fun a _ => a),marg 1 (copyA h) (fun b _ => b),
    marg 2 (copyA h) (fun c _ => c),marg 0 (lastD h) (fun _ d => d),
    marg 0 (copyB h) (fun a b => a && b),marg 2 (copyA h) (fun c a => a && c),
    marg 0 (lastD h) (fun a d => a && d),marg 2 (copyB h) (fun c b => b && c),
    marg 1 (lastD h) (fun b d => b && d),marg 2 (lastD h) (fun c d => c && d)⟩

/-- Copy edges determine the first two right bits; empty right margins
determine the padded coordinates. This applies to unrestricted competitors. -/
theorem decoded (h : 3 ≤ q) {zs : List (Picture q)} (e : Edges (first.map (encode q)) zs) :
    (zs.map (extract h)).map (encode q) = zs := by
  rw [List.map_map]
  refine Eq.trans ?_ (List.map_id zs)
  apply List.map_congr_left
  intro z hz
  change encode q (extract h z) = z
  refine Prod.ext ?_ ?_
  · funext i
    have cover : ∀ t : Fin 3, t = 0 ∨ t = 1 ∨ t = 2 := by decide
    rcases cover i with rfl|rfl|rfl <;> rfl
  · funext j
    have branch : j = copyA h ∨ j = copyB h ∨ j = lastD h ∨ 3 ≤ j.val := by
      simp only [Fin.ext_iff,copyA,copyB,lastD]
      omega
    rcases branch with rfl|rfl|rfl|high
    · exact Coding.force e 0 (copyA h) Eq (by
        intro u hu
        obtain ⟨x,_,rfl⟩ := List.mem_map.mp hu
        rfl) z hz
    · exact Coding.force e 1 (copyB h) Eq (by
        intro u hu
        obtain ⟨x,_,rfl⟩ := List.mem_map.mp hu
        rfl) z hz
    · rfl
    · change rightBit j.val (extract h z) = z.2 j
      rw [right_extra _ high]
      exact Coding.force e 0 j (fun _ b => false = b) (by
        intro u hu
        obtain ⟨x,_,rfl⟩ := List.mem_map.mp hu
        exact (right_extra _ high _).symm) z hz

theorem separated (h : 3 ≤ q) :
    ∀ x ∈ first.map (encode q), x ∉ second.map (encode q) := by
  intro x hx hy
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hx
  obtain ⟨b,hb,e⟩ := List.mem_map.mp hy
  have eq : b = a := by simpa only [extract_encode] using congrArg (extract h) e
  subst b
  simp [first,second] at ha hb
  grind

theorem only (h : 3 ≤ q) (zs : List (Picture q)) (e : Edges (first.map (encode q)) zs) :
    zs.Perm (first.map (encode q)) ∨ zs.Perm (second.map (encode q)) := by
  have back := decoded h e
  have ep : Edges (first.map (encode q)) ((zs.map (extract h)).map (encode q)) := by
    rw [back]; exact e
  rcases only_rows _ ((preserved h ep).symm.trans first_report) with p|p
  · left; simpa only [back] using p.map (encode q)
  · right; simpa only [back] using p.map (encode q)

theorem two (h : 3 ≤ q) :
    TwoTables (first.map (encode q)) (second.map (encode q)) 6 :=
  ⟨rfl,rfl,edges q,separated h,only h,
    fun d hd => Marker.obstruction (separated h) (only h) d hd⟩

theorem threshold (h : 3 ≤ q) (d : Nat) :
    Path d (first.map (encode q)) (second.map (encode q)) ↔ 6 ≤ d := by
  constructor
  · intro p
    by_cases hd : 6 ≤ d
    · exact hd
    · exact False.elim ((two h).2.2.2.2.2 d (by omega) p)
  · intro hd
    exact .step .stay ⟨edges q,first.map (encode q),second.map (encode q),[],hd,hd,
        by simp,by simp⟩

end Six

/-- An actual six-site fibre of K(3,q), for every q ≥ 3. -/
theorem six_fibre {q : Nat} (h : 3 ≤ q) :
    ∃ xs ys : List (Dual (Fin 3) (Fin q)),
      TwoTables xs ys 6 ∧ ∀ d, Path d xs ys ↔ 6 ≤ d :=
  ⟨_,_,Six.two h,Six.threshold h⟩

theorem lower {q : Nat} (h : 3 ≤ q) :
    ∃ xs ys : List (Dual (Fin 3) (Fin q)), Edges xs ys ∧ ¬ Path 5 xs ys := by
  obtain ⟨xs,ys,t,th⟩ := six_fibre h
  exact ⟨xs,ys,t.2.2.1,fun p => (by decide : ¬ 6 ≤ 5) ((th 5).mp p)⟩

end SurveyAffine.Bipartite.Three

#print axioms SurveyAffine.Bipartite.Three.Six.only_rows
#print axioms SurveyAffine.Bipartite.Three.Six.edges
#print axioms SurveyAffine.Bipartite.Three.Six.preserved
#print axioms SurveyAffine.Bipartite.Three.Six.decoded
#print axioms SurveyAffine.Bipartite.Three.Six.two
#print axioms SurveyAffine.Bipartite.Three.Six.threshold
#print axioms SurveyAffine.Bipartite.Three.six_fibre
#print axioms SurveyAffine.Bipartite.Three.lower
