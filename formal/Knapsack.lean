import Knapsack.Growth
import Knapsack.Witness
import Knapsack.Execute
import Knapsack.Suffix

/-! Final statement for the two pair algorithms. The space metric counts
logical slots in the compact layout, not the size of the proof objects. -/
namespace UK
noncomputable section

-- Value, largest weight and two jump/count fields per capacity.
-- Eight flat arrays of size U+1 cover weights, degree and graph metadata,
-- including the pair lookup by sum. Both endpoints of each edge are charged.
def slots (I : Instance) (online : Bool) (T : Nat) :=
  4*(T+1) + 8*(I.U+1) + total (degree (graph I online) I.U (2*I.U)) I.U

theorem space (I : Instance) (online : Bool) (T : Nat) :
    slots I online T ≤ 4*T + 12*I.U + 12 := by
  have := degree_sum (sparse_graph I online) I.U (2*I.U)
  unfold slots
  omega

theorem all_capacities (I : Instance) (hu : 0 < I.U) (online : Bool) (n T : Nat) :
    ∃ r, Cut I.U r ∧ (∃ table, Run (input I online) online r table) ∧
      ∀ table, Run (input I online) online r table →
        (∀ t, t ≤ T → Exact I table t) ∧
        operations (input I online) online r n T table ≤ n + 507*(I.U*I.U) + 3*T ∧
        slots (input I online) online T ≤ 4*T + 12*I.U + 12 := by
  obtain ⟨r,cut,ex,correct⟩ := both_algorithms I hu online n T
  refine ⟨r,cut,ex,?_⟩
  intro table run
  obtain ⟨ans,time⟩ := correct table run
  have mem := space (input I online) online T
  rw [input_U] at mem
  exact ⟨fun t _ => exact_of_answers ans t,time,mem⟩
end
end UK
