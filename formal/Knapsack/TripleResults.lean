import Knapsack.Online3
import Knapsack.Exact
namespace UK
noncomputable section
open Classical

def Solves (I : Instance) (run : Table → Prop) :=
  (∃ F, run F) ∧ (∀ F G, run F → run G → F = G) ∧ ∀ F, run F → ∀ t, Exact I F t

theorem solves_of_iff (I : Instance) (online : Bool) (run : Table → Prop)
    (spec : ∀ F, run F ↔ F = Best (input I online)) : Solves I run := by
  refine ⟨⟨_,(spec _).mpr rfl⟩,fun F G a b => ((spec F).mp a).trans ((spec G).mp b).symm,?_⟩
  intro F hf t
  rw [(spec F).mp hf]
  exact exact_of_answers (answers I online) t

theorem static_triples (I : Instance) (hu : 0 < I.U) (g : Adj) (hg : Essential I g)
    (r : Nat) (cut : 4*I.U < r^3) :
    Solves I (Recurrence I (Static3 I g r)) :=
  solves_of_iff I false _ (recurrence_iff (static3_cover hg hu cut))

theorem online_triples (I : Instance) :
    Solves I (fun F => Recurrence (reduced I) (Online3 (reduced I) F) F) :=
  solves_of_iff I true _ (online3_iff (reduced I))

-- For each concrete online table the singleton threshold is strict.
theorem triple_retention (I : Instance) (F : Table)
    (run : Recurrence (reduced I) (Online3 (reduced I) F) F) (w : Nat) :
    Keep I w ↔ ∀ y, Incoming (reduced I) (Online3 (reduced I) F) F y →
      wt I y = w → y ≠ unit w → val I y < I.price w := by
  rw [(online3_iff _ _).mp run]
  exact retention_test _ _ _ (fun _ b ne => online3_gen b ne (fun _ _ h => h))

-- Restrict the pair scan to the decoded graph rather than the full pair graph.
def fromEdges (I : Instance) (g : Adj) (r : Nat) : Rule := fun y i =>
  y = empty ∨ (Used y i ∧ (wt I y < I.U*(3*r) ∨ r ≤ y i)) ∨
  (wt I y < I.U*(3*r) ∧ Square y ∧
    ∃ j, Greatest y j ∧ g j i ∧ rank g I.U j < rank g I.U i)

theorem fromEdges_cover {I : Instance} {g : Adj} (hg : Essential I g)
    {r : Nat} (hr : 3*I.U < r*r) : Covers I (fromEdges I g r) := by
  intro x h ne
  obtain ⟨i,ui,step⟩ := static_cover I (rank g I.U) (rank_inj _ _) r hr x h ne
  refine ⟨i,ui,?_⟩
  rcases step with e|p|⟨s,q,j,hj,ed,lt⟩
  · exact .inl e
  · exact .inr (.inl p)
  · exact .inr (.inr ⟨s,q,j,hj,hg ed.1 (pair_best h (member_del hj.1) ui ed.1),lt⟩)

def CubeCut (u r : Nat) := 4*u < r^3 ∧ (r-1)^3 ≤ 4*u
theorem all_triples (I : Instance) (hu : 0 < I.U) :
    (∃ r, CubeCut I.U r ∧ Solves I (Recurrence I (Static3 I (graph I false) r))) ∧
    Solves I (fun F => Recurrence (reduced I) (Online3 (reduced I) F) F) := by
  obtain ⟨r,lo,hi⟩ := cube_cut I.U
  exact ⟨⟨r,⟨lo,hi⟩,static_triples I hu _ (static_essential I) _ lo⟩,online_triples I⟩

theorem one_convolution (I : Instance) (hu : 0 < I.U) :
    (∃ c, MaxPlus I c) ∧ ∀ c, MaxPlus I c →
      Sparse (decoded I c) ∧ Essential I (decoded I c) ∧
      (∃ r, Cut I.U r ∧ Solves I (Recurrence I (fromEdges I (decoded I c) r))) ∧
      (∃ r, CubeCut I.U r ∧ Solves I (Recurrence I (Static3 I (decoded I c) r))) := by
  refine ⟨maxPlus_exists _,?_⟩
  intro c hc
  have e := decoded_essential hc
  obtain ⟨r,cut⟩ := cut_exists I.U
  obtain ⟨k,lo,hi⟩ := cube_cut I.U
  exact ⟨decoded_sparse I c,e,⟨r,cut,solves_of_iff I false _
    (recurrence_iff (fromEdges_cover e cut.1))⟩,⟨k,⟨lo,hi⟩,static_triples I hu _ e _ lo⟩⟩

-- Low-to-high triangle enumeration performs at most 16 r U inner probes.
def triangleChecks (g : Adj) (u : Nat) :=
  total (fun i => outCount g u i * outCount g u i) u

theorem triangle_work {g : Adj} {u r : Nat} (sp : Sparse g) (cut : Cut u r) :
    triangleChecks g u ≤ 16*r*u := by
  let d := degree g u (2*u)
  have cap : triangleChecks g u ≤ total (fun i => d i * (4*r)) u := by
    apply total_boundwise
    intro i _ le
    have o : outCount g u i ≤ d i := cnt_mono (fun _ _ _ h => h.1)
    exact Nat.mul_le_mul o (scan_bound (oriented_ok sp u i le) cut)
  have prod : ∀ n, total (fun i => d i * (4*r)) n = total d n * (4*r) := by
    intro n
    induction n with
    | zero => simp [total]
    | succ n ih => rw [total,ih,total,Nat.add_mul]
  rw [prod] at cap
  apply Nat.le_trans cap
  have deg : total d u ≤ 4*u := by have := degree_sum sp u (2*u); unfold d; omega
  apply Nat.le_trans (Nat.mul_le_mul_right _ deg)
  rw [show 16 = 4*4 from rfl]
  exact Nat.le_of_eq (by ac_rfl)
end
end UK
