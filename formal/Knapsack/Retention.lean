import Knapsack.DP
namespace UK
def Keep (I : Instance) (w : Nat) : Prop :=
  ∀ z, Valid I z → wt I z = w → (∀ j, Used z j → j < w) → val I z < I.price w

def reduced (I : Instance) : Instance :=
  {I with allowed := fun i => I.allowed i ∧ Keep I i}

variable {I : Instance} {x : Bag}

theorem val_reduced (I : Instance) (x : Bag) : val (reduced I) x = val I x := by
  have aux : ∀ n, score (reduced I) x n = score I x n := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih => rw [score,score,ih]; rfl
  exact aux _

theorem valid_original (v : Valid (reduced I) x) : Valid I x :=
  fun i hi => ⟨(v i hi).1,(v i hi).2.1,(v i hi).2.2.1⟩

def Replacement (I : Instance) (i : Nat) :=
  ∃ z, Valid (reduced I) z ∧ wt I z = i ∧ I.price i ≤ val I z

theorem substitute_all (v : Valid I x) (h : ∀ i, Used x i → Replacement I i) :
    ∃ z, Valid (reduced I) z ∧ wt I z = wt I x ∧ val I x ≤ val I z := by
  generalize eq : wt I x = n
  induction n using Nat.strongRecOn generalizing x with
  | ind n ih =>
    by_cases e : x = empty
    · subst x
      exact ⟨empty,fun i hi => False.elim (Nat.lt_irrefl 0 hi),eq,Int.le_refl _⟩
    obtain ⟨i,ui⟩ := exists_used e
    have lt := (v i ui).1
    have m := remove_mass v ui
    obtain ⟨a,va,ma,sa⟩ := h i ui
    obtain ⟨b,vb,mb,sb⟩ := ih (wt I (del x i)) (by omega)
      (valid_sub v (del_sub x i))
      (fun j u => h j (Nat.lt_of_lt_of_le u (del_sub x i j))) rfl
    refine ⟨plus a b,valid_add va vb,?_,?_⟩
    · unfold wt at *
      rw [mass_add]
      omega
    · rw [remove_value v ui]
      unfold val at *
      rw [score_add]
      omega

theorem replace_weight (I : Instance) (i : Nat) (lo : 0 < i)
    (hi : i ≤ I.U) (ok : I.allowed i) : Replacement I i := by
  induction i using Nat.strongRecOn with
  | ind i ih =>
    by_cases k : Keep I i
    · refine ⟨unit i,?_,?_,?_⟩
      · intro j hj
        by_cases e : j = i
        · subst j; exact ⟨lo,hi,ok,k⟩
        · simp [unit,e] at hj
      · simp [wt,mu,hi]
      · simp [val,su I I.U i lo,hi]
    · apply Classical.byContradiction
      intro bad
      apply k
      intro y vy my smaller
      apply Int.lt_of_not_ge
      intro ge
      obtain ⟨z,vz,mz,sz⟩ := substitute_all vy (fun j uj =>
        ih j (smaller j uj) (vy j uj).1 (vy j uj).2.1 (vy j uj).2.2)
      exact bad ⟨z,vz,mz.trans my,Int.le_trans ge sz⟩

theorem retention (v : Valid I x) :
    ∃ z, Valid (reduced I) z ∧ wt I z = wt I x ∧ val I x ≤ val I z :=
  substitute_all v (fun i hi =>
    replace_weight I i (v i hi).1 (v i hi).2.1 (v i hi).2.2)

theorem lighter {w : Nat} (v : Valid I x) (e : wt I x = w) (ne : x ≠ unit w) :
    ∀ j, Used x j → j < w := by
  intro j hj
  have eq := remove_mass v hj
  by_cases he : del x j = empty
  · have hh : wt I (del x j) = 0 := by rw [he]; exact empty_mass _
    have same : j = w := by omega
    subst j
    have h := restore hj
    rw [he] at h
    exact False.elim (ne (h.symm.trans (by funext i; simp [plus,empty])))
  obtain ⟨a,ha⟩ := exists_used he
  have vr := valid_sub v (del_sub x j)
  have := remove_mass vr ha
  have pos := (vr a ha).1
  omega

-- Before reading the singleton at capacity w, the other candidates come
-- from smaller capacities. The test is strict, including on ties.
theorem retention_test (I : Instance) (w : Nat) (step : Rule)
    (hc : Covers (reduced I) step) :
    Keep I w ↔ ∀ y, Incoming (reduced I) step (Best (reduced I)) y →
      wt I y = w → y ≠ unit w → val I y < I.price w := by
  constructor
  · intro h y cand eq ne
    exact h y (valid_original cand.1) eq (lighter (valid_original cand.1) eq ne)
  intro test z vz ez hz
  by_cases k : Keep I w
  · exact k z vz ez hz
  obtain ⟨a,va,ma,sa⟩ := retention vz
  obtain ⟨y,b,eq⟩ := exists_best va
  have e : wt I y = w := eq.trans (ma.trans ez)
  have ne : y ≠ unit w := by
    intro same
    subst y
    exact k (b.1 w (by simp [unit])).2.2.2
  have t := test y (generated hc b (fun _ _ h => h)) e ne
  have o := optimal (I := reduced I) b va eq.symm
  rw [val_reduced,val_reduced] at o
  omega

theorem online_optimal (I : Instance) (m : Mark) (pm : Permanent m)
    (table : Bag → Prop) (run : Recurrence (reduced I) (Online (reduced I) m) table)
    (x : Bag) (v : Valid I x) :
    ∃ y, table y ∧ Valid I y ∧ wt I y = wt I x ∧
      ∀ z, Valid I z → wt I z = wt I x → val I z ≤ val I y := by
  rw [(online_correct _ _ pm _).mp run]
  obtain ⟨a,va,ma,_⟩ := retention v
  obtain ⟨y,b,eq⟩ := exists_best va
  have e : wt I y = wt I x := eq.trans ma
  refine ⟨y,b,valid_original b.1,e,?_⟩
  intro z vz mz
  obtain ⟨c,vc,mc,sc⟩ := retention vz
  have o := optimal (I := reduced I) b vc (mc.trans (mz.trans e.symm))
  rw [val_reduced,val_reduced] at o
  exact Int.le_trans sc o
end UK
