import Knapsack.Counting
namespace UK

-- Moving mass to one coordinate can only decrease the product.
theorem concentrate (r c a : Nat) (ac : a ≤ c) (cr : c ≤ r) :
    (r+1)*(a+1) ≤ (r+a-c+1)*(c+1) := by
  obtain ⟨u,hu⟩ := Nat.exists_eq_add_of_le ac
  obtain ⟨v,hv⟩ := Nat.exists_eq_add_of_le cr
  subst r
  subst c
  rw [show a+u+v+a-(a+u) = v+a by omega]
  simp only [Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one, Nat.mul_comm v a, Nat.mul_comm u a]
  omega

theorem minimum_product (x : Bag) (r : Nat) (lim : ∀ i, x i ≤ r)
    (n k a : Nat) (h : k*r + a ≤ total x n) :
    (r+1)^k * (a+1) ≤ ways x n := by
  induction n generalizing k a with
  | zero =>
    simp only [total] at h
    have ha : a = 0 := by omega
    by_cases hr : r = 0
    · simp [hr,ha,ways]
    · have hk : k = 0 := by
        have := Nat.le_mul_of_pos_right k (show 0 < r by omega)
        omega
      simp [hk,ha,ways]
  | succ n ih =>
    rw [ways]
    rw [total] at h
    by_cases small : x (n+1) ≤ a
    · have lower := ih k (a-x (n+1)) (by omega)
      apply Nat.le_trans _ (Nat.mul_le_mul_right (x (n+1)+1) lower)
      rw [Nat.mul_assoc]
      apply Nat.mul_le_mul_left
      simp only [Nat.mul_add, Nat.add_mul, Nat.one_mul, Nat.mul_one]
      omega
    · cases k with
      | zero =>
        simp only [Nat.pow_zero, Nat.one_mul]
        have lo := ih 0 0 (by simp)
        simp only [Nat.pow_zero,Nat.one_mul] at lo
        exact Nat.le_trans (by omega : a+1 ≤ x (n+1)+1)
          (Nat.le_mul_of_pos_left _ lo)
      | succ k =>
        rw [Nat.succ_mul] at h
        have lower := ih k (r+a-x (n+1)) (by have := lim (n+1); omega)
        apply Nat.le_trans _ (Nat.mul_le_mul_right (x (n+1)+1) lower)
        rw [Nat.pow_succ,Nat.mul_assoc,Nat.mul_assoc]
        exact Nat.mul_le_mul_left _ (concentrate _ _ _ (by omega) (lim _))

theorem select_count (x : Bag) (n m : Nat) (h : m ≤ total x n) :
    ∃ y, Sub y x ∧ total y n = m := by
  induction n generalizing m with
  | zero =>
    exact ⟨x,fun _ => Nat.le_refl _,by simp [total] at *; omega⟩
  | succ n ih =>
    rw [total] at h
    obtain ⟨y,sub,eq⟩ := ih (m - x (n+1)) (by omega)
    let z := fun j => if j = n+1 then min m (x j) else y j
    have aux : ∀ j, j ≤ n → total z j = total y j := by
      intro j
      induction j with
      | zero => intro; rfl
      | succ j ih =>
        intro hj
        have ne : j+1 ≠ n+1 := by omega
        rw [total,total,ih (by omega)]
        simp [z,ne]
    refine ⟨z, ?_, ?_⟩
    · intro i
      unfold z
      split
      · exact Nat.min_le_right _ _
      · exact sub _
    · rw [total,aux n (by omega),eq]
      simp only [z,if_pos rfl]
      omega

def hot (x : Bag) (r : Nat) : Bag := fun i => if r ≤ x i then 1 else 0

theorem charge (x : Bag) (r n : Nat) :
    total (hot x r) n * r ≤ total (cap x r) n := by
  induction n with
  | zero => simp [total]
  | succ n ih =>
    rw [total,total,Nat.add_mul]
    apply Nat.add_le_add ih
    unfold cap hot
    split <;> simp only [Nat.one_mul,Nat.zero_mul] <;> omega

variable {I : Instance} {x : Bag}

theorem capped (b : Best I x) (r k : Nat)
    (gap : I.U * (k*r) + 1 < (r+1)^k) :
    total (cap x r) I.U < k*r := by
  apply Nat.lt_of_not_ge
  intro h
  obtain ⟨y,sy,eq⟩ := select_count _ _ _ h
  have byx := closure b (y:=y) (fun i => Nat.le_trans (sy i) (Nat.min_le_left _ _))
  have lo := minimum_product y r (fun i => Nat.le_trans (sy i) (Nat.min_le_right _ _))
    I.U k 0 (by omega)
  simp only [Nat.mul_one] at lo
  have hi := product_bound byx I.U
  unfold wt at hi
  have bound := total_bound y I.U
  rw [eq] at bound
  omega

theorem gap3 (u r : Nat) (h : 3*u < r*r) : u * (3*r) + 1 < (r+1)^3 := by
  have pos : 0 < r := by cases r <;> simp_all
  have e := Nat.mul_lt_mul_of_pos_right h pos
  rw [Nat.mul_left_comm u 3, ← Nat.mul_assoc 3 u]
  simp only [Nat.pow_succ,Nat.pow_zero,Nat.one_mul,Nat.add_mul,Nat.mul_add,Nat.mul_one]
  omega

theorem two_frequent (b : Best I x) (r : Nat) (h : 3*I.U < r*r) :
    total (hot x r) I.U ≤ 2 := by
  have below := capped b r 3 (gap3 _ _ h)
  have low := charge x r I.U
  apply Classical.byContradiction
  intro bad
  have := Nat.mul_le_mul_right r (show 3 ≤ total (hot x r) I.U by omega)
  omega

theorem late (b : Best I x) (r : Nat) (h : 3*I.U < r*r)
    (positive : 0 < I.U) (large : I.U*(3*r) ≤ wt I x) : ∃ i, r < x i := by
  apply Classical.byContradiction
  intro bad
  have eq : cap x r = x := by
    funext i
    exact Nat.min_eq_left (Nat.le_of_not_gt fun hx => bad ⟨i,hx⟩)
  have c := capped b r 3 (gap3 _ _ h)
  rw [eq] at c
  have e := Nat.mul_le_mul_left I.U (Nat.le_of_lt c)
  have m := total_bound x I.U
  unfold wt at large
  have := Nat.mul_lt_mul_of_pos_left c positive
  omega

end UK
