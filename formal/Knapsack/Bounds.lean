import Knapsack.Marks
namespace UK
noncomputable section
open Classical

-- Encode (degree, weight) in one natural. Odd ranks are reserved for
-- indices outside the instance, so the order is globally injective.
def rank (g : Adj) (u i : Nat) :=
  if i ≤ u then 2 * (degree g u (2*u) i * (u+1) + i) else 2*i+1

theorem block_order {a b i j u : Nat} (h : a < b) (hi : i ≤ u) :
    a*(u+1)+i < b*(u+1)+j := by
  have m := Nat.mul_le_mul_right (u+1) (show a+1 ≤ b by omega)
  rw [Nat.succ_mul] at m
  omega

theorem rank_inj (g : Adj) (u i j : Nat) (e : rank g u i = rank g u j) : i = j := by
  unfold rank at e
  split at e <;> split at e
  · rename_i hi hj
    rcases Nat.lt_trichotomy (degree g u (2*u) i) (degree g u (2*u) j) with lt|eq|gt
    · have := block_order (j:=j) lt hi; omega
    · rw [eq] at e; omega
    · have := block_order (j:=i) gt hj; omega
  all_goals omega

def outCount (g : Adj) (u i : Nat) := count u
  (fun j => (g i j ∧ i+j ≤ 2*u) ∧ rank g u i < rank g u j)

theorem oriented_ok {g : Adj} (sp : Sparse g) (u i : Nat) (hi : i ≤ u) :
    GraphScan u (outCount g u i) := by
  let d := degree g u (2*u)
  have a : outCount g u i ≤ d i := cnt_mono (fun _ _ _ h => h.1)
  have b : outCount g u i * d i ≤ total d u := by
    apply cnt_scale
    intro j _ hj h
    have e := h.2
    simp only [rank,if_pos hi,if_pos hj] at e
    apply Nat.le_of_not_gt
    intro bad
    have := block_order (j:=i) bad hj
    unfold d at *
    omega
  have hi' : total d u ≤ 2*(2*u) := degree_sum sp u _
  exact GraphScan.oriented a (by omega)

-- Attempts per run are counted by distinct weights, not by the number of
-- copies. The online filter enumerates precisely the eligible suffix maxima.
def trials (I : Instance) (online : Bool) (r : Nat) (x : Bag) : Bag := fun w =>
  bit (if online then Repeat x w else Used x w ∧ (wt I x < I.U*(3*r) ∨ r ≤ x w))

theorem trials_ok (I : Instance) (online : Bool) (r : Nat) (x : Bag) :
    RepeatScan I x r (trials I online r x) := by
  constructor
  · intro i; unfold trials bit; split <;> split <;> omega
  · intro i
    unfold trials bit
    split <;> split
    · rename_i p; exact p.1
    · omega
    · rename_i p; exact p.1
    · omega
  · intro i h
    unfold Used trials bit at h
    split at h <;> split at h
    · exact .inr (by assumption)
    · omega
    · rename_i p; exact .inl p.2
    · omega

def graphCost (I : Instance) (online : Bool) (x : Bag) : Nat :=
  if Square x then
    if online then
      if h : ∃ j, Least x j ∧ del x j ≠ empty then
        onlineScan (graph I true) I.U (wt I x) h.choose
      else 0
    else if h : ∃ j, Greatest x j then
      outCount (graph I false) I.U h.choose
    else 0
  else 0

theorem graph_ok (I : Instance) (online : Bool) (x : Bag) (v : Valid I x) :
    GraphScan I.U (graphCost I online x) ∧ (0 < graphCost I online x → Square x) := by
  unfold graphCost
  split
  · rename_i sq
    refine ⟨?_,fun _ => sq⟩
    split
    · split
      · exact online_scan_ok (sparse_graph _ _) _ _ _
      · exact .skip
    · split
      · rename_i h
        exact oriented_ok (sparse_graph _ _) _ _ (v _ h.choose_spec.1).2.1
      · exact .skip
  · exact ⟨.skip,by omega⟩

def charges (I : Instance) (online : Bool) (r : Nat) (table : Bag → Prop) : Bag :=
  fun t => if h : ∃ x, table x ∧ wt I x = t then
    total (trials I online r h.choose) I.U + graphCost I online h.choose
    else 0

-- One per pair in the triangular enumeration, allowing even missing items.
def pairChecks (u : Nat) := total (fun i => i-1) u

theorem pair_bound (u : Nat) : pairChecks u ≤ u*u := by
  unfold pairChecks
  induction u with
  | zero => simp [total]
  | succ u ih =>
    rw [total,Nat.succ_mul,Nat.mul_succ]
    omega

def operations (I : Instance) (online : Bool) (r n T : Nat) (table : Bag → Prop) :=
  work n I.U T (pairChecks I.U) (charges I online r table)

def strategy (I : Instance) (online : Bool) (r : Nat) : Rule :=
  if online then Online I (marked (graph I true) I.U)
  else Static I (rank (graph I false) I.U) r

theorem correct_and_quadratic (I : Instance) (online : Bool) (n T r : Nat)
    (pos : 0 < I.U) (cut : Cut I.U r) (table : Bag → Prop)
    (run : Recurrence I (strategy I online r) table) :
    table = Best I ∧ operations I online r n T table ≤ n + 507*(I.U*I.U) + 3*T := by
  have h : Covers I (strategy I online r) := by
    unfold strategy
    split
    · exact online_cover _ _ (permanent _ _)
    · exact static_cover _ _ (rank_inj _ _) _ cut.1
  have e := (recurrence_iff h table).mp run
  refine ⟨e,quadratic pos cut _ _ _ _ (pair_bound _) ?_⟩
  subst table
  intro t _ _
  unfold charges
  split
  · rename_i h
    have b := h.choose_spec
    have g := graph_ok I online _ b.1.1
    exact .run b.1 b.2 (trials_ok _ _ _ _) g.1 g.2
  · exact .idle
end
end UK
