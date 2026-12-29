import Knapsack.Optimum
namespace UK
variable {I : Instance} {x : Bag} {w : Nat}

def Square (x : Bag) := ∀ j, x j ≤ 1
def Least (x : Bag) (a : Nat) := Used x a ∧ ∀ j, Used x j → a ≤ j
def Greatest (x : Bag) (a : Nat) := Used x a ∧ ∀ j, Used x j → j ≤ a

theorem extremum (v : Valid I x) (ne : x ≠ empty) (R : Nat → Nat → Prop)
    (tr : ∀ {i j k}, R i j → R j k → R i k) (irr : ∀ i, ¬ R i i) :
    ∃ w, Used x w ∧ ∀ j, Used x j → ¬ R w j := by
  obtain ⟨i,hi⟩ := exists_used ne
  obtain ⟨w,hw,b⟩ := finite_max R tr irr id (Used x) i hi (I.U+1)
  exact ⟨w,hw,fun j hj => b j (Nat.lt_succ_of_le (v j hj).2.1) hj⟩

theorem least_exists (v : Valid I x) (ne : x ≠ empty) : ∃ w, Least x w := by
  obtain ⟨w,hw,h⟩ := extremum v ne (fun i j => j < i)
    (fun a b => Nat.lt_trans b a) Nat.lt_irrefl
  exact ⟨w,hw,fun j hj => Nat.le_of_not_gt (h j hj)⟩

theorem greatest_exists (v : Valid I x) (ne : x ≠ empty) : ∃ w, Greatest x w := by
  obtain ⟨w,hw,h⟩ := extremum v ne (fun i j => i < j) Nat.lt_trans Nat.lt_irrefl
  exact ⟨w,hw,fun j hj => Nat.le_of_not_gt (h j hj)⟩

theorem del_once (q : Square x) (i : Nat) : del x i i = 0 := by
  simp [del,minus,unit,Nat.sub_eq_zero_of_le (q i)]

theorem after_ne (q : Square x) {i j : Nat} (u : Used (del x i) j) : j ≠ i := by
  intro e
  subst j
  unfold Used at u
  rw [del_once q] at u
  omega

theorem square_sub (q : Square x) {y : Bag} (s : Sub y x) : Square y :=
  fun i => Nat.le_trans (s i) (q i)

theorem pair_best (b : Best I x) {i j : Nat} (hi : Used x i) (hj : Used x j)
    (ne : i ≠ j) : Best I (plus (unit i) (unit j)) := by
  apply closure b
  intro k
  unfold plus unit
  unfold Used at hi hj
  split <;> split <;> subst_vars <;> omega

theorem pair_time (v : Valid I x) {i j : Nat} (hi : Used x i) (hj : Used x j) :
    wt I (plus (unit i) (unit j)) = i+j := by
  unfold wt
  rw [mass_add,mu,mu,if_pos (v i hi).2.1,if_pos (v j hj).2.1]

-- Static graph stores only pairs winning among distinct pairs at their sum.
def Edge (I : Instance) (i j : Nat) :=
  i ≠ j ∧ ∀ a b, a ≠ b → Valid I (plus (unit a) (unit b)) →
    wt I (plus (unit a) (unit b)) = i+j →
    ¬ Improves I (plus (unit i) (unit j)) (plus (unit a) (unit b))

theorem adjacency (b : Best I x) {i j : Nat} (hi : Used x i) (hj : Used x j)
    (ne : i ≠ j) : Edge I i j := by
  refine ⟨ne,fun a c _ v e => ?_⟩
  exact (pair_best b hi hj ne).2 _ v (e.trans (pair_time b.1 hi hj).symm)

abbrev Rule := Bag → Nat → Prop
def Static (I : Instance) (rank : Nat → Nat) (r : Nat) : Rule := fun y i =>
  y = empty ∨
  (Used y i ∧ (wt I y < I.U*(3*r) ∨ r ≤ y i)) ∨
  (wt I y < I.U*(3*r) ∧ Square y ∧
    ∃ j, Greatest y j ∧ Edge I j i ∧ rank j < rank i)

def Covers (I : Instance) (step : Rule) : Prop :=
  ∀ x, Best I x → x ≠ empty → ∃ i, Used x i ∧ step (del x i) i

theorem below (b : Best I x) (q : Square x) {r : Nat}
    (hu : 0 < I.U) (hr : 3*I.U < r*r) : wt I x < I.U*(3*r) := by
  apply Nat.lt_of_not_ge
  intro h
  obtain ⟨i,hi⟩ := late b r hr hu h
  have := q i
  have : r ≠ 0 := by intro e; subst r; simp at hr
  omega

theorem static_cover (I : Instance) (rank : Nat → Nat)
    (inj : ∀ i j, rank i = rank j → i = j)
    (r : Nat) (hr : 3*I.U < r*r) : Covers I (Static I rank r) := by
  intro x b ne
  obtain ⟨k,hk⟩ := exists_used ne
  have hu := Nat.lt_of_lt_of_le (b.1 k hk).1 (b.1 k hk).2.1
  by_cases large : I.U*(3*r) ≤ wt I x
  · obtain ⟨i,hi⟩ := late b r hr hu large
    have rp : r ≠ 0 := by intro e; subst r; simp at hr
    have de : del x i i = x i - 1 := by simp [del,minus,unit]
    exact ⟨i,by unfold Used; omega,.inr (.inl ⟨by unfold Used; omega,.inr (by omega)⟩)⟩
  by_cases q : Square x
  · obtain ⟨i,hi,top⟩ := extremum b.1 ne (fun i j => rank i < rank j)
      Nat.lt_trans (fun i => Nat.lt_irrefl _)
    refine ⟨i,hi,?_⟩
    by_cases e : del x i = empty
    · exact .inl e
    obtain ⟨j,hj⟩ := greatest_exists (valid_sub b.1 (del_sub x i)) e
    have hji := after_ne q hj.1
    have uj : Used x j := Nat.lt_of_lt_of_le hj.1 (del_sub x i j)
    have h1 := top j uj
    have h2 : rank j ≠ rank i := fun eq => hji (inj j i eq)
    have lt := remove_mass b.1 hi
    exact .inr (.inr ⟨by omega,square_sub q (del_sub x i),j,hj,
      adjacency b uj hi hji,by omega⟩)
  · have h : ∃ i, 1 < x i := by
      apply Classical.byContradiction
      intro h
      exact q (fun i => Nat.le_of_not_gt (fun a => h ⟨i,a⟩))
    obtain ⟨i,hi⟩ := h
    have ui : Used x i := by unfold Used; omega
    have lt := remove_mass b.1 ui
    exact ⟨i,ui,.inr (.inl ⟨by simp [Used,del,minus,unit]; omega,.inl (by omega)⟩)⟩

-- For the online graph, marks can be made at any time but cannot be undone.
abbrev Mark := Nat → Nat → Prop
def Permanent (m : Mark) := ∀ s t i, s ≤ t → m s i → m t i
def Repeat (y : Bag) (i : Nat) :=
  Used y i ∧ (∀ j, y j ≤ y i + 1) ∧ (∀ j, j < i → y j ≤ y i)
def Using (I : Instance) (m : Mark) (seen : Bag → Prop) : Rule := fun y i =>
  y = empty ∨ Repeat y i ∨
  (Square y ∧ ∃ j, Least y j ∧
    ((y = unit j ∧ i < j) ∨
      (del y j ≠ empty ∧
        ((m (wt I y) j ∧ m (wt I y) i) ∨
         (¬m (wt I y) j ∧ j+i ≤ wt I y ∧ seen (plus (unit j) (unit i)) ∧ i ≠ j)))))

abbrev Online (I : Instance) (m : Mark) := Using I m (Best I)

theorem repeated (v : Valid I x) (ne : x ≠ empty) (q : ¬ Square x) :
    ∃ i, Used x i ∧ Repeat (del x i) i := by
  let R := fun i j => x i < x j ∨ (x i = x j ∧ j < i)
  obtain ⟨i,hi,top⟩ := extremum v ne R
    (by unfold R; intros; omega) (by unfold R; intros; omega)
  have mx : ∀ j, x j ≤ x i := by
    intro j
    have := top j
    unfold R Used at *
    omega
  have two : 1 < x i := Nat.lt_of_not_ge (fun h => q fun j => Nat.le_trans (mx j) h)
  have e : del x i i = x i - 1 := by simp [del,minus,unit]
  refine ⟨i,hi,by unfold Used; omega,?_,?_⟩
  · intro j
    have := Nat.le_trans (del_sub x i j) (mx j)
    omega
  · intro j hj
    have t := top j
    have := del_sub x i j
    unfold R Used at t
    omega
end UK
