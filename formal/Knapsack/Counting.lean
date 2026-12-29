import Knapsack.Core
namespace UK

-- Deleting the image of the last index reduces both finite intervals by one.
theorem pigeon {m n : Nat} (f : Nat → Nat)
    (bound : ∀ i, i < m → f i < n)
    (inj : ∀ i j, i < m → j < m → f i = f j → i = j) : m ≤ n := by
  induction m generalizing n f with
  | zero => omega
  | succ m ih =>
    have hm := bound m (by omega)
    let g := fun i => if f i < f m then f i else f i - 1
    have ne : ∀ i, i < m → f i ≠ f m :=
      fun i hi e => (Nat.ne_of_lt hi) (inj i m (by omega) (by omega) e)
    have h : m ≤ n-1 := by
      apply ih g
      · intro i hi
        have hne := ne i hi
        have := bound i (by omega)
        unfold g
        split <;> omega
      · intro i j hi hj he
        apply inj i j (by omega) (by omega)
        have h₁ := ne i hi
        have h₂ := ne j hj
        unfold g at he
        split at he <;> split at he <;> omega
    omega

def ways (x : Bag) : Nat → Nat
  | 0 => 1
  | n+1 => ways x n * (x (n+1)+1)

def decode (x : Bag) : Nat → Nat → Bag
  | 0, _ => fun _ => 0
  | n+1, k => fun i => if i = n+1 then k % (x (n+1)+1)
                       else decode x n (k / (x (n+1)+1)) i

theorem dec_sub (x : Bag) (n k : Nat) : Sub (decode x n k) x := by
  intro i
  induction n generalizing k with
  | zero => exact Nat.zero_le _
  | succ n ih =>
    simp only [decode]
    split
    · subst i
      exact Nat.le_of_lt_succ (Nat.mod_lt _ (by omega))
    · exact ih _

theorem dec_inj (x : Bag) (n k l : Nat) (a : k < ways x n) (b : l < ways x n)
    (h : ∀ i, i ≤ n → decode x n k i = decode x n l i) : k = l := by
  induction n generalizing k l with
  | zero => simp only [ways] at a b; omega
  | succ n ih =>
    let d := x (n+1)+1
    have hd : 0 < d := Nat.succ_pos _
    have r : k % d = l % d := by
      simpa [decode,d] using h (n+1) (by omega)
    have q : k / d = l / d := by
      apply ih _ _ ((Nat.div_lt_iff_lt_mul hd).mpr a) ((Nat.div_lt_iff_lt_mul hd).mpr b)
      intro i hi
      have e : i ≠ n+1 := by omega
      simpa only [decode,if_neg e,d] using h i (by omega)
    have u := Nat.mod_add_div k d
    rw [r,q,Nat.mod_add_div] at u
    exact u.symm

theorem mono_mass {x y : Bag} (h : Sub x y) (n : Nat) : mass x n ≤ mass y n := by
  induction n with
  | zero => exact Nat.le_refl _
  | succ n ih => exact Nat.add_le_add ih (Nat.mul_le_mul_left _ (h _))

theorem product_bound {I : Instance} {x : Bag} (b : Best I x) (n : Nat) :
    ways x n ≤ wt I x + 1 := by
  apply pigeon (fun k => wt I (decode x n k))
  · intro k _
    exact Nat.lt_succ_of_le (mono_mass (dec_sub x n k) _)
  · intro i j hi hj eq
    have e := distinct_sums b (dec_sub x n i) (dec_sub x n j) eq
    exact dec_inj x n i j hi hj (fun w _ => congrFun e w)

def total (x : Bag) : Nat → Nat
  | 0 => 0
  | n+1 => total x n + x (n+1)

def cap (x : Bag) (r : Nat) : Bag := fun i => min (x i) r

theorem total_bound (x : Bag) (n : Nat) : mass x n ≤ n * total x n := by
  induction n with
  | zero => simp [mass]
  | succ n ih =>
    rw [mass,total,Nat.mul_add]
    exact Nat.add_le_add_right (Nat.le_trans ih (Nat.mul_le_mul_right _ (by omega))) _

theorem support_pow (x : Bag) (n : Nat) :
    2 ^ total (cap x 1) n ≤ ways x n := by
  induction n with
  | zero => simp [total,ways]
  | succ n ih =>
    rw [total,ways,Nat.pow_add]
    apply Nat.mul_le_mul ih
    unfold cap
    by_cases e : x (n+1) = 0
    · simp [e]
    · rw [Nat.min_eq_right (by omega)]
      omega
end UK
