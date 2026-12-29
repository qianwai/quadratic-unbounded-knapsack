import Knapsack.Bounds
namespace UK
noncomputable section
open Classical
abbrev Table := Bag → Prop

-- A live graph reads only pairs selected by the table at earlier times.
def seenGraph (table : Table) : Adj := fun i j => i ≠ j ∧ table (plus (unit i) (unit j))
def live (I : Instance) (table : Table) : Rule :=
  Using I (marked (seenGraph table) I.U) table

theorem seen_eq (I : Instance) : seenGraph (Best I) = graph I true := by
  funext i j
  apply propext
  constructor
  · rintro ⟨ne,b⟩
    refine ⟨b.1,⟨ne,?_⟩,fun _ => b⟩
    intro a c _ v e
    exact b.2 _ v (e.trans (pair_mass b.1).symm)
  · exact fun h => ⟨h.2.1.1,h.2.2 rfl⟩

theorem live_iff (I : Instance) (table : Table) :
    Recurrence I (live I table) table ↔ table = Best I := by
  constructor
  · intro run
    let m := marked (seenGraph table) I.U
    have cov : Covers I (Online I m) := online_cover I m (permanent _ _)
    have forward : ∀ t x, wt I x = t → Best I x → table x := by
      intro t
      induction t using Nat.strongRecOn with
      | ind t ih =>
        intro x eq bx
        apply (run x).mpr
        refine ⟨⟨bx.1,?_⟩, fun z hz => bx.2 z hz.1⟩
        have h := generated cov (table:=table) bx
          (fun y lt => ih _ (by omega) y rfl)
        rcases h.2 with e|⟨i,hi,prev,step⟩
        · exact .inl e
        refine .inr ⟨i,hi,prev,?_⟩
        rcases step with e|rep|⟨sq,j,lj,action⟩
        · exact .inl e
        · exact .inr (.inl rep)
        refine .inr (.inr ⟨sq,j,lj,?_⟩)
        rcases action with a|⟨multi,both|⟨cold,early,pair,ne⟩⟩
        · exact .inl a
        · exact .inr ⟨multi,.inl both⟩
        have massPair := pair_mass pair.1
        have pos := (bx.1 i hi).1
        have gap := remove_mass bx.1 hi
        exact .inr ⟨multi,.inr ⟨cold,early,ih _ (by omega : wt I (plus (unit j) (unit i)) < t)
          _ rfl pair,ne⟩⟩
    funext x
    apply propext
    refine ⟨?_,forward _ x rfl⟩
    intro hx
    have h := (run x).mp hx
    obtain ⟨z,bz,e⟩ := exists_best h.1.1
    by_cases same : x = z
    · exact same.symm ▸ bz
    rcases linear h.1.1 bz.1 same with a|a
    · exact False.elim (h.2 z ((run z).mp (forward _ z rfl bz)).1 e a)
    · exact False.elim (bz.2 x h.1.1 e.symm a)
  · intro e
    subst table
    exact (online_correct I _ (permanent _ _) _).mpr rfl

def Run (I : Instance) (online : Bool) (r : Nat) (table : Table) :=
  if online then Recurrence I (live I table) table
  else Recurrence I (strategy I false r) table

def input (I : Instance) (online : Bool) := if online then reduced I else I

theorem run_iff (I : Instance) (online : Bool) (r : Nat) (cut : Cut I.U r) (table : Table) :
    Run I online r table ↔ table = Best I := by
  cases online
  · exact static_correct I _ (rank_inj _ _) r cut.1 table
  · exact live_iff I table

def Answers (I : Instance) (table : Table) :=
  (∀ x, table x → Valid I x) ∧
  (∀ x y, table x → table y → wt I x = wt I y → x = y) ∧
  ∀ x, Valid I x → ∃ y, table y ∧ wt I y = wt I x ∧ val I x ≤ val I y

theorem answers (I : Instance) (online : Bool) : Answers I (Best (input I online)) := by
  cases online
  · change Answers I (Best I)
    refine ⟨fun _ h => h.1,fun _ _ a b e => unique a b e,?_⟩
    intro x v
    obtain ⟨y,b,e⟩ := exists_best v
    exact ⟨y,b,e,optimal b v e.symm⟩
  · change Answers I (Best (reduced I))
    refine ⟨fun _ h => valid_original h.1,fun _ _ a b e => unique a b e,?_⟩
    intro x v
    obtain ⟨z,vz,mz,sz⟩ := retention v
    obtain ⟨y,b,e⟩ := exists_best vz
    have o := optimal (I:=reduced I) b vz e.symm
    rw [val_reduced,val_reduced] at o
    exact ⟨y,b,e.trans mz,Int.le_trans sz o⟩

theorem input_U (I : Instance) (online : Bool) : (input I online).U = I.U := by
  cases online <;> rfl

-- No graph, optimum, threshold or cost certificate is supplied by the caller.
theorem both_algorithms (I : Instance) (hu : 0 < I.U) (online : Bool) (n T : Nat) :
    ∃ r, Cut I.U r ∧ (∃ table, Run (input I online) online r table) ∧
      ∀ table, Run (input I online) online r table →
        Answers I table ∧
        operations (input I online) online r n T table ≤ n + 507*(I.U*I.U) + 3*T := by
  obtain ⟨r,cut⟩ := cut_exists I.U
  have c : Cut (input I online).U r := by rw [input_U]; exact cut
  have pos : 0 < (input I online).U := by rw [input_U]; exact hu
  refine ⟨r,cut,⟨_,(run_iff _ _ _ c _).mpr rfl⟩,?_⟩
  intro table run
  have eq := (run_iff _ _ _ c _).mp run
  subst table
  refine ⟨answers I online,?_⟩
  have spec : Recurrence (input I online) (strategy (input I online) online r)
      (Best (input I online)) := by
    cases online
    · exact run
    · unfold Run live at run
      simp only [if_true,seen_eq] at run
      exact run
  have bound := (correct_and_quadratic _ _ n T r pos c _ spec).2
  rw [input_U] at bound
  exact bound
end
end UK
