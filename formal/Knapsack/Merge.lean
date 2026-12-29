import Knapsack.Forward
namespace UK.Cpp
noncomputable section
open Classical

-- During propagation the C++ pair comparison breaks a tie by larger
-- weight. At settlement the new singleton must win strictly on price.
def mergeCell (finish : Bool) (old new : Cell) : Cell :=
  match old, new with
  | none, b => b
  | a, none => a
  | some (v,i), some (u,j) =>
    if v < u ∨ (v = u ∧ finish = false ∧ i < j) then some (u,j) else some (v,i)

def Highest (t : Nat) (P : Int → Nat → Prop) (a : Cell) :=
  match a with
  | none => ∀ v i, ¬P v i
  | some (v,i) => P v i ∧ ∀ u j, P u j → Wins t v i u j

variable {t i j k : Nat} {v u z : Int} {P : Int → Nat → Prop} {a b : Cell}

theorem wins_trans (h : Wins t v i u j) (g : Wins t u j z k) : Wins t v i z k := by
  unfold Wins at *
  omega

theorem merge_highest (h : Highest t P a) (lt : ∀ v i, P v i → i < t)
    (finish : Bool) (guard : ∀ u j, b = some (u,j) → (finish = true ↔ j = t)) :
    Highest t (fun v i => P v i ∨ b = some (v,i)) (mergeCell finish a b) := by
  cases b with
  | none => cases a <;> simpa [mergeCell,Highest] using h
  | some y =>
    obtain ⟨u,j⟩ := y
    have flag := guard u j rfl
    cases a with
    | none =>
      refine ⟨.inr rfl,?_⟩
      rintro z k (p|e)
      · exact False.elim (h z k p)
      · cases e; unfold Wins; omega
    | some x =>
      obtain ⟨v,i⟩ := x
      obtain ⟨p,win⟩ := h
      have l := lt _ _ p
      rw [mergeCell]
      split
      · have better : Wins t u j v i := by unfold Wins; cases finish <;> simp_all <;> omega
        refine ⟨.inr rfl,?_⟩
        rintro z k (q|e)
        · exact wins_trans better (win _ _ q)
        · cases e; unfold Wins; omega
      · refine ⟨.inl p,?_⟩
        rintro z k (q|e)
        · exact win _ _ q
        · cases e; unfold Wins; cases finish <;> simp_all <;> omega

theorem highest_unique (h : Highest t P a) (g : Highest t P b) : a = b := by
  cases a <;> cases b <;> simp only [Highest] at h g
  · rfl
  · exact False.elim (h _ _ g.1)
  · exact False.elim (g _ _ h.1)
  · have e := h.2 _ _ g.1
    have f := g.2 _ _ h.1
    unfold Wins at e f
    simp only [Option.some.injEq,Prod.ext_iff]
    omega

theorem pass_highest {I : Instance} {T : Nat} {d : Cells} (h : Pass I T d)
    (pos : 0 < t) (le : t ≤ T) : Highest t (Candidate I d t) (d t) := by
  cases e : d t with
  | some y =>
    obtain ⟨v,i⟩ := y
    exact (h.2 t pos le v i).mp e
  | none =>
    intro v i c
    obtain ⟨zero,good⟩ := (pass_iff _ _ _).mp h
    have p : Past (reduced I) d t := ⟨zero,fun s sp lt => good _ sp (by omega)⟩
    have ex : ∃ x, Valid I x ∧ wt I x = t := by
      rcases p.realize c with ⟨a,_⟩|⟨x,b,m,_⟩
      · exact ⟨_,unit_valid a,by simp [wt,mu,a.2.1]⟩
      · exact ⟨x,valid_original b,m⟩
    exact (((numeric_correct I T).2 d h).2 _ pos le).1.mp e ex
end
end UK.Cpp
