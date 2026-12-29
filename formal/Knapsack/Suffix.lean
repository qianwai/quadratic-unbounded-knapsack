import Knapsack.Main
namespace UK

-- Largest index attaining the maximum positive count, with sentinel 0.
def top (x : Bag) : Nat → Nat
  | 0 => 0
  | n+1 =>
    let j := top x n
    if 0 < x (n+1) ∧ x j ≤ x (n+1) then n+1 else j

theorem top_le (x : Bag) (n : Nat) : top x n ≤ n := by
  induction n with
  | zero => exact Nat.le_refl _
  | succ n ih => simp only [top]; split <;> omega

theorem top_spec (x : Bag) (n i : Nat) (le : i ≤ n) (p : Used x i) :
    x i ≤ x (top x n) ∧ (x i = x (top x n) → i ≤ top x n) := by
  induction n with
  | zero =>
    have e : i = 0 := by omega
    simp [e,top]
  | succ n ih =>
    simp only [top]
    by_cases e : i = n+1
    · subst i
      unfold Used at p
      split <;> omega
    have := ih (by omega)
    split <;> omega

-- Following a top pointer skips every run down to and including j.
-- Stopping below the threshold cuts off the rest of the chain.
def walk (x : Bag) (limit n : Nat) : List Nat :=
  let j := top x n
  if h : 0 < j ∧ max 1 limit ≤ x j then
    j :: walk x limit (j-1)
  else []
termination_by n
decreasing_by
  have := top_le x n
  unfold j at *
  omega

theorem walk_spec (x : Bag) (z : x 0 = 0) (limit n i : Nat) :
    i ∈ walk x limit n ↔
      0 < i ∧ i ≤ n ∧ max 1 limit ≤ x i ∧ (∀ j, j < i → x j ≤ x i) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    have le := top_le x n
    have dom : ∀ j, j ≤ n → x j ≤ x (top x n) := by
      intro j hj
      by_cases e : 0 < x j
      · exact (top_spec x n j hj e).1
      · omega
    rw [walk]
    split
    · rename_i h
      rw [List.mem_cons,ih _ (by omega)]
      constructor
      · rintro (eq|⟨p,a,b,c⟩)
        · subst i
          exact ⟨h.1,le,h.2,fun j hj => dom j (by omega)⟩
        · exact ⟨p,by omega,b,c⟩
      · rintro ⟨p,a,b,c⟩
        have mx : i ≤ top x n := by
          apply Nat.le_of_not_gt
          intro gt
          have e := c _ gt
          have val := dom i a
          have pos : Used x i := by unfold Used; omega
          exact (Nat.not_le_of_lt gt) ((top_spec x n i a pos).2 (by omega))
        by_cases eq : i = top x n
        · exact .inl eq
        · exact .inr ⟨p,by omega,b,c⟩
    · rename_i h
      simp only [List.not_mem_nil,false_iff]
      rintro ⟨p,a,b,c⟩
      have e := dom i a
      by_cases eq : top x n = 0
      · rw [eq,z] at e
        omega
      · omega

theorem walk_nodup (x : Bag) (z : x 0 = 0) (limit n : Nat) :
    (walk x limit n).Nodup := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    rw [walk]
    have le := top_le x n
    split
    · rw [List.nodup_cons,walk_spec x z]
      exact ⟨by omega,ih _ (by omega)⟩
    · exact List.nodup_nil

theorem loop_exact {I : Instance} {x : Bag} (v : Valid I x) (w : Nat) :
    w ∈ walk x (max 1 (x (top x I.U)-1)) I.U ↔ Repeat x w := by
  have z : x 0 = 0 := by have := v 0; omega
  rw [walk_spec x z]
  constructor
  · rintro ⟨p,le,hi,suf⟩
    refine ⟨by unfold Used; omega,?_,suf⟩
    intro i
    by_cases ui : 0 < x i
    · have := (top_spec x I.U i (v i ui).2.1 ui).1; omega
    · omega
  · rintro ⟨p,mx,suf⟩
    have a := v w p
    have b := mx (top x I.U)
    unfold Used at p
    exact ⟨a.1,a.2.1,by omega,suf⟩
end UK
