import Knapsack.Retention
namespace UK

/-! Unit-cost accounting for scans. A charge is one attempted extension,
including a failed capacity check. The scan records carry local degree and
incidence invariants, not bounds on the running time. -/

def Cut (u r : Nat) := 3*u < r*r ∧ (r-1)*(r-1) ≤ 3*u
theorem cut_exists (u : Nat) : ∃ r, Cut u r := by
  let p := fun r : Nat => 3*u < r*r
  have hp : p (3*u+1) := Nat.lt_of_lt_of_le (Nat.lt_succ_self _)
    (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))
  obtain ⟨r,hr,minimal⟩ := finite_max (fun a b : Nat => b < a)
    (fun a b => Nat.lt_trans b a) Nat.lt_irrefl id p _ hp (3*u+2)
  have small : r ≤ 3*u+1 := Nat.le_of_not_gt (minimal _ (Nat.lt_succ_self _) hp)
  change 3*u < r*r at hr
  have nz : r ≠ 0 := by intro e; subst r; simp at hr
  exact ⟨r,hr,Nat.le_of_not_gt (fun h => minimal (r-1) (by omega) h (by simp; omega))⟩

theorem cut_upper {u r : Nat} (pos : 0 < u) (cut : Cut u r) : r*r ≤ 12*u := by
  rcases r with _|k
  · simp
  have h : k*k ≤ 3*u := cut.2
  by_cases e : k = 0
  · subst k; omega
  have := Nat.le_mul_of_pos_left k (by omega : 0 < k)
  simp only [Nat.succ_mul,Nat.mul_succ]
  omega

-- A newly marked vertex has accumulated d incident entries at capacity s.
-- The global prefix contains at most s edges and hence 2s entries.
inductive Marks : Nat → Nat → Prop
  | nil : Marks 0 0
  | add {k p d s} : Marks k p → 0 < d → p+d ≤ 2*s → s ≤ d*d →
      Marks (k+1) (p+d)

theorem marked_square {k p : Nat} (h : Marks k p) : k*k ≤ 8*p := by
  induction h with
  | nil => simp
  | @add k p d s prev pos st mark ih =>
    have small : k < 4*d := by
      apply Nat.lt_of_not_ge
      intro big
      have e := Nat.mul_le_mul big big
      rw [Nat.mul_mul_mul_comm 4 d 4 d] at e
      omega
    simp only [Nat.add_mul,Nat.mul_add,Nat.one_mul,Nat.mul_one]
    omega

-- At a static vertex, k outgoing neighbors all have degree at least d.
-- In an online scan an unmarked list was short at its last insertion.
inductive GraphScan (u : Nat) : Nat → Prop
  | skip : GraphScan u 0
  | oriented {k d} : k ≤ d → k*d ≤ 4*u → GraphScan u k
  | unmarked {k s} : k*k < s → s ≤ 2*u → GraphScan u k
  | marked {k p} : Marks k p → p ≤ 4*u → GraphScan u k

theorem scan_bound {u k r : Nat} (h : GraphScan u k) (cut : Cut u r) : k ≤ 4*r := by
  have sq : k*k ≤ 32*u := by
    cases h with
    | skip => simp
    | oriented a b => have := Nat.mul_le_mul_left k a; omega
    | unmarked a b => omega
    | marked a b => have := marked_square a; omega
  apply Nat.le_of_not_gt
  intro gt
  have e := Nat.mul_le_mul (Nat.le_of_lt gt) (Nat.le_of_lt gt)
  rw [Nat.mul_mul_mul_comm 4 r 4 r] at e
  have := cut.1
  omega

theorem total_mono {x y : Bag} (s : Sub x y) (n : Nat) :
    total x n ≤ total y n := by
  induction n with
  | zero => exact Nat.le_refl _
  | succ n ih => exact Nat.add_le_add ih (s _)

theorem support_size {I : Instance} {x : Bag} (b : Best I x)
    {r : Nat} (cut : Cut I.U r) : total (cap x 1) I.U < 3*r := by
  have nz : 0 < r := by
    cases r with
    | zero => have := cut.1; simp at this
    | succ _ => omega
  have sub : Sub (cap x 1) (cap x r) := by
    intro i; unfold cap; omega
  exact Nat.lt_of_le_of_lt (total_mono sub _) (capped b r 3 (gap3 _ _ cut.1))

-- An attempted repeat occurs at most once per weight. Static scans take
-- all present weights early and only frequent ones late. Online scans use
-- the suffix-maximum filter regardless of the cutoff.
structure RepeatScan (I : Instance) (x : Bag) (r : Nat) (tries : Bag) : Prop where
  once : Square tries
  present : Sub tries x
  filter : ∀ i, Used tries i →
    (wt I x < I.U*(3*r) ∨ r ≤ x i) ∨ Repeat x i

inductive StateCost (I : Instance) (r t : Nat) : Nat → Prop
  | idle : StateCost I r t 0
  | run {x tries k} : Best I x → wt I x = t → RepeatScan I x r tries →
      GraphScan I.U k → (0 < k → Square x) →
      StateCost I r t (total tries I.U + k)

def cutoff (u r : Nat) := u*(3*(r+1))

theorem state_bound {I : Instance} {r t c : Nat} (hu : 0 < I.U) (cut : Cut I.U r)
    (h : StateCost I r t c) :
    c ≤ 2 + if t < cutoff I.U r then 7*r else 0 := by
  cases h with
  | idle => omega
  | @run x tries k b eq rep scan only =>
    split
    · have sub : Sub tries (cap x 1) := by
        intro i
        exact Nat.le_min.mpr ⟨rep.present i,rep.once i⟩
      have a := total_mono sub I.U
      have d := support_size b cut
      have e := scan_bound scan cut
      omega
    · rename_i ge
      unfold cutoff at ge
      have g := cut.1
      have step : r ≤ r+1 := by omega
      have larger := Nat.mul_le_mul step step
      have cut' : I.U*(3*r) ≤ wt I x :=
        Nat.le_trans (Nat.mul_le_mul_left I.U (Nat.mul_le_mul_left 3 step)) (by omega)
      obtain ⟨j,hj⟩ := late b (r+1) (by omega) hu (by omega)
      have z : k = 0 := Nat.eq_zero_of_not_pos (fun pos => by have := only pos j; omega)
      have sub : Sub tries (hot x r) := by
        intro i
        have := rep.once i
        by_cases p : 0 < tries i
        · have large : r ≤ x i := by
            rcases rep.filter i p with (lt|hi)|a
            · omega
            · exact hi
            · have := a.2.1 j; omega
          simp only [hot,if_pos large]
          exact this
        · omega
      have a := total_mono sub I.U
      have d := two_frequent b r g
      omega

-- Prefix summation over capacities 1,...,T. State 0 and singleton
-- initialization are accounted for separately.
theorem sum_bound {I : Instance} {r : Nat} (hu : 0 < I.U) (cut : Cut I.U r)
    (c : Bag) (T : Nat) (h : ∀ t, 0 < t → t ≤ T → StateCost I r t (c t)) :
    total c T ≤ 2*T + 7*r * min T (cutoff I.U r) := by
  induction T with
  | zero => simp [total]
  | succ t ih =>
    have a := ih (fun i p le => h i p (by omega))
    have b := state_bound hu cut (h (t+1) (by omega) (by omega))
    rw [total]
    by_cases lt : t < cutoff I.U r
    · rw [Nat.min_eq_left (by omega : t+1 ≤ cutoff I.U r), Nat.mul_succ (7*r)]
      rw [Nat.min_eq_left (by omega : t ≤ cutoff I.U r)] at a
      split at b <;> omega
    · rw [Nat.min_eq_right (by omega : cutoff I.U r ≤ t+1)]
      rw [Nat.min_eq_right (by omega : cutoff I.U r ≤ t)] at a
      split at b <;> omega

theorem early_bound {u r : Nat} (hu : 0 < u) (cut : Cut u r) :
    7*r * cutoff u r ≤ 504*(u*u) := by
  have hr := cut_upper hu cut
  have nz : 0 < r := by
    cases r with
    | zero => have := cut.1; simp at this
    | succ _ => omega
  have le := Nat.le_mul_of_pos_left r nz
  have step : r*(r+1) ≤ 24*u := by rw [Nat.mul_succ]; omega
  have eq : 7*r * cutoff u r = 21*(u*(r*(r+1))) := by
    unfold cutoff
    change _ = (7*3)*(u*(r*(r+1)))
    ac_rfl
  rw [eq]
  have e := Nat.mul_le_mul_left u step
  rw [Nat.mul_left_comm u 24] at e
  omega

-- One charge per input, capacity, weight, pair inspection or scan.
def work (n u T pairs : Nat) (c : Bag) := n + (T+1) + u + pairs + total c T

theorem quadratic {I : Instance} {r : Nat} (hu : 0 < I.U) (cut : Cut I.U r)
    (n T pairs : Nat) (c : Bag) (p : pairs ≤ I.U*I.U)
    (h : ∀ t, 0 < t → t ≤ T → StateCost I r t (c t)) :
    work n I.U T pairs c ≤ n + 507*(I.U*I.U) + 3*T := by
  have a := sum_bound hu cut c T h
  have b := Nat.mul_le_mul_left (7*r) (Nat.min_le_right T (cutoff I.U r))
  have d := early_bound hu cut
  have := Nat.le_mul_of_pos_left I.U hu
  unfold work
  omega
end UK
