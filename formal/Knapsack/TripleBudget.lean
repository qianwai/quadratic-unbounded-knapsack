import Knapsack.Scan3
namespace UK
noncomputable section
open Classical

-- The two windows account for early repeats and square-free extensions.
theorem window (n k w : Nat) :
    total (fun i => if i ≤ k then w else 0) n = w * min n k := by
  induction n with
  | zero => simp [total]
  | succ n ih =>
    rw [total,ih]
    by_cases h : n+1 ≤ k
    · rw [if_pos h,Nat.min_eq_left h,Nat.min_eq_left (by omega : n ≤ k),Nat.mul_succ]
    · rw [if_neg h,Nat.min_eq_right (by omega : k ≤ n+1),Nat.min_eq_right (by omega : k ≤ n)]
      omega

def charges3 (I : Instance) (g : Adj) (online : Bool) (r : Nat) (F : Table) (t : Nat) :=
  if h : ∃ x, F x ∧ wt I x = t then
    repeat3 I online r h.choose + extra3 I g online r h.choose
  else 0

theorem triple_scans {I : Instance} {g : Adj} {r : Nat} {F : Table}
    (hg : Essential I g) (hu : 0 < I.U) (hr : 4*I.U < r^3) (best : ∀ x, F x → Best I x)
    (online : Bool) (T : Nat) :
    total (charges3 I g online r F) T ≤
      3*T + logs3 I.U r * min T (horizon3 I.U r) +
      allowance I.U r * min T (I.U * logs3 I.U r) := by
  have c : total (fun i => if i ≤ T then 3 else 0) T = 3*T := by rw [window,Nat.min_self]
  rw [← c,← window,← window,← total_plus,← total_plus]
  apply total_boundwise
  intro t _ le
  simp only [plus,if_pos le]
  unfold charges3
  split
  · rename_i h
    obtain ⟨mem,eq⟩ := h.choose_spec
    have a := repeat3_bound (best _ mem) hu hr online
    have b := extra3_bound hg (best _ mem) hu hr online
    rw [eq] at a b
    apply Nat.add_le_add _ b
    split at a
    · rw [if_pos (by omega : t ≤ horizon3 I.U r)]
      exact a
    · omega
  · omega

-- Smaller-endpoint probes when the online solver processes a two-item cell.
def probes (g : Adj) (u : Nat) := grid u fun i j =>
  if g i j then min (degree g u (i+j) i) (degree g u (i+j) j) else 0

theorem probe_work {g : Adj} {u r : Nat} (sp : Sparse g) (sq : 4*u < r*r) :
    probes g u ≤ 8*u*r := by
  let d := degree g u (2*u)
  let hi := fun j => r < d j
  have sum : total d u ≤ 4*u := by have := degree_sum sp u (2*u); unfold d; omega
  have small : count u hi ≤ r := by
    have le : count u hi * r ≤ total d u := cnt_scale fun _ _ _ h => Nat.le_of_lt h
    exact Nat.le_of_not_gt fun gt => by
      have := Nat.mul_le_mul_right r (Nat.le_of_lt gt)
      omega
  let base := fun i j => bit (g i j ∧ i+j ≤ 2*u) * r
  let extra := fun i j => bit (hi j) * d i
  have upper : probes g u ≤ grid u base + grid u extra := by
    rw [← grid_add]
    apply grid_mono
    intro i j _ a _ b
    have le : i+j ≤ 2*u := by omega
    have m : degree g u (i+j) i ≤ d i := degree_mono le
    have n : degree g u (i+j) j ≤ d j := degree_mono le
    unfold base extra bit hi
    split
    · rename_i e
      rw [if_pos ⟨e,le⟩]
      split <;> simp only [Nat.one_mul,Nat.zero_mul] <;> omega
    · omega
  have e : grid u base = total d u * r := by
    unfold grid base
    simp only [scale_total]
    rfl
  have f : grid u extra = total d u * count u hi := by
    have row : ∀ i, total (extra i) u = d i * count u hi := by
      intro i
      unfold extra
      rw [scale_total,Nat.mul_comm]
      rfl
    unfold grid
    simp only [row,scale_total]
  rw [e,f] at upper
  have a := Nat.mul_le_mul sum small
  have b := Nat.mul_le_mul_right r sum
  rw [show 8*u*r = 4*u*r + 4*u*r by rw [← Nat.add_mul,← Nat.add_mul]]
  omega
end
end UK
