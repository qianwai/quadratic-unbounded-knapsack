import Knapsack.Main
namespace UK

theorem support_log {I : Instance} {x : Bag} (b : Best I x) :
    total (cap x 1) I.U ≤ (wt I x + 1).log2 :=
  (Nat.le_log2 (Nat.succ_ne_zero _)).mpr
    (Nat.le_trans (support_pow x I.U) (product_bound b I.U))

-- Take the first k copies in ascending weight order.
def first (x : Bag) (k : Nat) : Bag := fun i => min (x i) (k - total x (i-1))

theorem first_len (x : Bag) (k n : Nat) : total (first x k) n = min (total x n) k := by
  induction n with
  | zero => simp [total]
  | succ n ih =>
    rw [total,ih,total]
    simp only [first,Nat.add_sub_cancel]
    omega

theorem first_sub (x : Bag) (k : Nat) : Sub (first x k) x := fun _ => Nat.min_le_left _ _

theorem mass_zero {I : Instance} {x : Bag} (v : Valid I x) (m : wt I x = 0) :
    x = empty := by
  apply Classical.byContradiction
  intro ne
  obtain ⟨i,u⟩ := exists_used ne
  have := remove_mass v u
  have := (v i u).1
  omega

theorem divisible_part {I : Instance} {x : Bag} (v : Valid I x)
    (b : Nat) (pos : 0 < b) (size : (b-1)*I.U < wt I x) :
    ∃ y k, Sub y x ∧ wt I y = b*k ∧ 0 < k := by
  have large : b ≤ total x I.U := by
    apply Nat.le_of_not_gt
    intro h
    have le := Nat.mul_le_mul_left I.U (show total x I.U ≤ b-1 by omega)
    rw [Nat.mul_comm I.U (b-1)] at le
    have := total_bound x I.U
    unfold wt at size; omega
  let f := fun i => wt I (first x i) % b
  have dup : ∃ i j, i < j ∧ j ≤ b ∧ f i = f j := by
    apply Classical.byContradiction
    intro nodup
    have bad : b+1 ≤ b := by
      apply pigeon f (fun i _ => Nat.mod_lt _ pos)
      intro i j hi hj eq
      rcases Nat.lt_trichotomy i j with lt|e|gt
      · exact False.elim (nodup ⟨i,j,lt,by omega,eq⟩)
      · exact e
      · exact False.elim (nodup ⟨j,i,gt,by omega,eq.symm⟩)
    omega
  obtain ⟨i,j,hij,hj,same⟩ := dup
  have sub : Sub (first x i) (first x j) := by
    intro a; unfold first; omega
  let y := minus (first x j) (first x i)
  have sy : Sub y x := fun a => Nat.le_trans (Nat.sub_le _ _) (first_sub x j a)
  have rest : plus (first x i) y = first x j := sub_restore sub
  have nonzero : wt I y ≠ 0 := by
    intro zero
    rw [mass_zero (valid_sub v sy) zero] at rest
    have eq : first x i = first x j := by
      rw [← rest]
      funext a; simp [plus,empty]
    have len := congrArg (fun z => total z I.U) eq
    simp only [first_len] at len
    omega
  have e : wt I (first x j) = wt I (first x i) + wt I y := by
    have t := mass_add (first x i) y I.U
    rw [rest] at t
    exact t
  let k := wt I (first x j) / b - wt I (first x i) / b
  have part : wt I y = b*k := by
    unfold k
    rw [Nat.mul_sub]
    have p := Nat.mod_add_div (wt I (first x i)) b
    have q := Nat.mod_add_div (wt I (first x j)) b
    unfold f at same
    omega
  exact ⟨y,k,sy,part,by
    apply Nat.pos_of_ne_zero
    intro hz
    rw [hz,Nat.mul_zero] at part
    contradiction⟩

def Density (I : Instance) (b : Nat) :=
  ∀ i, 0 < i → i ≤ I.U → I.allowed i →
    (b:Int) * I.price i ≤ (i:Int) * I.price b

theorem density_sum {I : Instance} {b : Nat} {y : Bag} (best : Density I b)
    (v : Valid I y) (n : Nat) :
    (b:Int) * score I y n ≤ (mass y n : Int) * I.price b := by
  induction n with
  | zero => simp [score,mass]
  | succ n ih =>
    rw [score,mass,Int.mul_add,Int.natCast_add,Int.add_mul]
    apply Int.add_le_add ih
    by_cases e : y (n+1) = 0
    · simp [e]
    have hv := v (n+1) (by omega)
    have le := Int.mul_le_mul_of_nonneg_right (best _ hv.1 hv.2.1 hv.2.2)
      (show (0:Int) ≤ (y (n+1):Int) by omega)
    rw [Int.natCast_mul,← Int.mul_assoc,Int.mul_right_comm ((n+1:Nat):Int)]
    exact le

theorem copies {I : Instance} {b : Nat} (lo : 0 < b) (hi : b ≤ I.U)
    (ok : I.allowed b) (k : Nat) :
    ∃ z, Valid I z ∧ wt I z = b*k ∧ val I z = (k:Int)*I.price b := by
  induction k with
  | zero =>
    have a : ∀ n, score I empty n = 0 := by
      intro n; induction n <;> simp_all [score,empty]
    exact ⟨empty,fun _ e => False.elim (Nat.lt_irrefl 0 e),
      by simp [wt,empty_mass],by simp [val,a]⟩
  | succ n ih =>
    obtain ⟨z,v,e,a⟩ := ih
    have vb : Valid I (unit b) := by
      intro j h
      by_cases eq : j = b
      · subst j; exact ⟨lo,hi,ok⟩
      · simp [unit,eq] at h
    refine ⟨plus z (unit b),valid_add v vb,?_,?_⟩
    · unfold wt at *
      rw [mass_add,e,mu,if_pos hi,Nat.mul_succ]
    · unfold val at *
      rw [score_add,a,su _ _ _ lo,if_pos hi,Int.natCast_succ,Int.add_mul,Int.one_mul]

-- Every optimal packing above the cutoff can give up b units of weight
-- at a loss of at most price b. Adding one b gives the reverse inequality.
theorem periodic {I : Instance} {b : Nat} {x : Bag} (lo : 0 < b)
    (hi : b ≤ I.U) (ok : I.allowed b) (best : Density I b) (bx : Best I x)
    (size : (b-1)*I.U < wt I x) :
    ∃ z, Best I z ∧ wt I x = wt I z + b ∧ val I x = val I z + I.price b := by
  obtain ⟨y,k,sy,my,pos⟩ := divisible_part bx.1 b lo size
  have pay : val I y ≤ (k:Int)*I.price b := by
    have d : (b:Int)*val I y ≤ (wt I y:Int)*I.price b := density_sum best (valid_sub bx.1 sy) _
    rw [my,Int.natCast_mul,Int.mul_assoc] at d
    exact Int.le_of_mul_le_mul_left d (by omega)
  let a := minus x y
  have va : Valid I a := valid_sub bx.1 (fun _ => Nat.sub_le _ _)
  have rest : plus y a = x := sub_restore sy
  have ma := mass_add y a I.U
  have sa := score_add I y a I.U
  rw [rest] at ma sa
  obtain ⟨z,vz,mz,sz⟩ := copies lo hi ok (k-1)
  obtain ⟨q,bq,mq⟩ := exists_best (valid_add va vz)
  have ge := optimal bq (valid_add va vz) mq.symm
  have eq : wt I x = wt I q + b := by
    unfold wt at *
    rw [mass_add,mz,Nat.mul_sub,Nat.mul_one] at mq
    have := Nat.le_mul_of_pos_right b pos
    omega
  have lower : val I x ≤ val I q + I.price b := by
    unfold val at *
    rw [score_add,sz,show ((k-1:Nat):Int) = (k:Int)-1 by omega,Int.sub_mul,Int.one_mul] at ge
    omega
  obtain ⟨w,vw,mw,sw⟩ := copies lo hi ok 1
  have e : wt I (plus q w) = wt I x := by
    unfold wt at *
    rw [mass_add,mw,Nat.mul_one,eq]
  have upper := optimal bx (valid_add bq.1 vw) e
  unfold val at *
  rw [score_add,sw,Int.natCast_one,Int.one_mul] at upper
  exact ⟨q,bq,eq,by omega⟩
end UK
