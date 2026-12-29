import Knapsack.Prefix

/- A numeric, finite-prefix semantics of the online solver. Missing cells
   are none. No packing, optimum or retained set is passed to the update. -/
namespace UK.Cpp
noncomputable section
open Classical
abbrev Cells := Nat → Option (Int × Nat)
def idx (d : Cells) (s : Nat) := ((d s).getD (0,0)).2

-- A selected pair can be recognized by deleting its largest item.
def pairAt (f : Nat → Nat) : Adj := fun a b =>
  a ≠ b ∧ f (a+b) = max a b ∧ f (min a b) = min a b

def Scan (u : Nat) (f : Nat → Nat) (s w : Nat) :=
  let hot := marked (pairAt f) u s
  w ∈ loop f s ∨ (cnt f (ptr f s) ≤ 1 ∧
    ((s = f s ∧ w < s) ∨
      (s ≠ f s ∧ ∃ a xs, loop f s = xs ++ [a] ∧
        ((hot a ∧ hot w) ∨ (¬ hot a ∧ a+w ≤ s ∧ pairAt f a w)))))

def Row (J : Instance) (t : Nat) (v : Int) (i : Nat) :=
  ∃ x, Best J x ∧ wt J x = t ∧ val J x = v ∧ Greatest x i
def Good (J : Instance) (d : Cells) (t : Nat) :=
  ∀ v i, d t = some (v,i) ↔ Row J t v i
def Past (J : Instance) (d : Cells) (t : Nat) :=
  d 0 = some (0,0) ∧ ∀ s, 0 < s → s < t → Good J d s

variable {J : Instance} {d : Cells} {t s i j : Nat} {x y : Bag}

theorem gne (g : Greatest x i) : x ≠ empty := by
  intro e
  have := g.1; rw [e] at this
  exact Nat.lt_irrefl _ this

theorem Past.read (p : Past J d t) (b : Best J x) (g : Greatest x i) (lt : wt J x < t) :
    d (wt J x) = some (val J x,i) ∧ idx d (wt J x) = i := by
  have e := (p.2 _ (poswt b.1 (gne g)) lt _ _).mpr ⟨x,b,rfl,rfl,g⟩
  exact ⟨e,by simp [idx,e]⟩

theorem Past.single (p : Past J d t) (b : Best J (unit i)) (lt : i < t) :
    idx d i = i := by
  have u : Used (unit i) i := by simp [Used,unit]
  have e : wt J (unit i) = i := by simp [wt,mu,(b.1 i u).2.1]
  have g : Greatest (unit i) i := by
    refine ⟨u,?_⟩
    intro j hj
    by_cases eq : j = i
    · omega
    · simp [Used,unit,eq] at hj
  have := (p.read b g (by omega)).2
  rwa [e] at this

theorem Past.pair (p : Past J d t) (b : Best J (duo i j)) (lt : i+j < t) (ne : i ≠ j) :
    pairAt (idx d) i j := by
  have u : Used (duo i j) (min i j) := by
    unfold Used duo plus unit
    split <;> split <;> omega
  have g : Greatest (duo i j) (max i j) := by
    constructor
    · unfold Used duo plus unit; split <;> split <;> omega
    · intro k uk
      unfold Used duo plus unit at uk; split at uk <;> split at uk <;> omega
  have e : wt J (duo i j) = i+j := pair_mass b.1
  have v := (p.read b g (by omega)).2
  rw [e] at v
  exact ⟨ne,v,p.single (closure b (unit_sub u)) (by omega)⟩

theorem sq_last {f : Nat → Nat} (ok : Settled J f) (b : Best J x) (sq : Square x)
    (l : Least x j) : ∃ xs, loop f (wt J x) = xs ++ [j] := by
  have n : x ≠ empty := by
    intro e; have := l.1; rw [e] at this; exact Nat.lt_irrefl _ this
  have mem : j ∈ loop f (wt J x) :=
    (loop_iff ok b n j).mpr ⟨l.1,fun a => by have := sq a; omega,
       fun a _ => by have := sq a; have p : 0 < x j := l.1; omega⟩
  have ne : loop f (wt J x) ≠ [] := by intro e; simp [e] at mem
  have last := List.dropLast_concat_getLast ne
  have min' := least_of_last ok b n sq _ _ last.symm
  have eq := Nat.le_antisymm (min'.2 _ l.1) (l.2 _ min'.1)
  exact ⟨_,last.symm.trans (by rw [eq])⟩

theorem past_scan (p : Past J d t) (b : Best J x) (ne : x ≠ empty) (lt : wt J x < t)
    (h : Online J (marked (pairAt (idx d)) J.U) x i) :
    Scan J.U (idx d) (wt J x) i := by
  obtain ⟨f,ok,ag⟩ := complete_prefix (I:=J) (t:=wt J x) (f:=idx d)
    (by simp [idx,p.1]) (by
      intro y by' ny e
      obtain ⟨k,g⟩ := greatest_exists by'.1 ny
      rw [(p.read by' g (by omega)).2]; exact g)
  obtain ⟨lo,cm⟩ := loop_agree ag
  unfold Scan
  simp only [lo,cm]
  rcases h with z|r|⟨sq,j,l,act⟩
  · exact False.elim (ne z)
  · exact .inl ((loop_iff ok b ne _).mpr r)
  right
  refine ⟨(branch_square ok b ne).mpr sq,?_⟩
  have g := ok.2 x b ne
  rw [← ag _ (Nat.le_refl _)] at g
  rcases act with ⟨one,jlt⟩|⟨many,case'⟩
  · have e : wt J x = j := by rw [one]; simp [wt,mu,(b.1 j l.1).2.1]
    have le := g.2 _ l.1
    have le' := remove_mass b.1 g.1
    exact .inl ⟨by omega,by omega⟩
  · have diff : wt J x ≠ idx d (wt J x) := by
      intro e
      have m := remove_mass b.1 g.1
      have z := mass_zero (valid_sub b.1 (del_sub x _)) (by omega : wt J (del x (idx d (wt J x))) = 0)
      have one := singleton_of_last g.1 z
      have eq : j = idx d (wt J x) := by
        by_cases q : j = idx d (wt J x)
        · exact q
        have u := l.1
        rw [one] at u
        simp [Used,unit,q] at u
      exact many (by rwa [eq])
    obtain ⟨xs,last⟩ := sq_last ok b sq l
    refine .inr ⟨diff,j,xs,last,?_⟩
    rcases case' with z|⟨cold,early,best,neq⟩
    · exact .inl z
    · exact .inr ⟨cold,early,p.pair best (by omega) neq.symm⟩
end
end UK.Cpp
