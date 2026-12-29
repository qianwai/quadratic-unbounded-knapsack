import Knapsack.Main
namespace UK
noncomputable section

-- An unreachable target has no entry. For every reachable target the unique
-- entry dominates every valid packing of that weight, even before filtering.
def Exact (I : Instance) (table : Table) (t : Nat) : Prop :=
  ((∃ x, table x ∧ wt I x = t) ↔ ∃ x, Valid I x ∧ wt I x = t) ∧
  ∀ y, table y → wt I y = t → Valid I y ∧
    (∀ z, Valid I z → wt I z = t → val I z ≤ val I y) ∧
    (∀ z, table z → wt I z = t → z = y)

theorem exact_of_answers {I : Instance} {table : Table} (h : Answers I table)
    (t : Nat) : Exact I table t := by
  refine ⟨⟨?_,?_⟩,?_⟩
  · rintro ⟨x,hx,e⟩
    exact ⟨x,h.1 x hx,e⟩
  · rintro ⟨x,v,e⟩
    obtain ⟨y,hy,ey,_⟩ := h.2.2 x v
    exact ⟨y,hy,ey.trans e⟩
  · intro y hy ey
    refine ⟨h.1 y hy,?_,fun z hz ez => h.2.1 z y hz hy (ez.trans ey.symm)⟩
    intro z vz ez
    obtain ⟨a,ha,ea,le⟩ := h.2.2 z vz
    have same := h.2.1 a y ha hy (ea.trans (ez.trans ey.symm))
    rw [same] at le
    exact le

end
end UK
