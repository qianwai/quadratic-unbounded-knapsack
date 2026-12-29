import Knapsack.Frequency
namespace UK

variable {I : Instance} {x y z : Bag}
def empty : Bag := fun _ => 0
def del (x : Bag) (w : Nat) := minus x (unit w)
def Used (x : Bag) (i : Nat) := 0 < x i

theorem mu (n i : Nat) : mass (unit i) n = if i ≤ n then i else 0 := by
  induction n with
  | zero => cases i <;> simp [mass]
  | succ n ih =>
    rw [mass,ih]
    unfold unit
    split <;> split <;> split <;> simp_all <;> omega

theorem su (I : Instance) (n i : Nat) (pos : 0 < i) :
    score I (unit i) n = if i ≤ n then I.price i else 0 := by
  induction n with
  | zero => simp [score, Nat.not_le_of_gt pos]
  | succ n ih =>
    rw [score,ih]
    unfold unit
    by_cases e : n+1 = i
    · subst i
      simp [Nat.not_succ_le_self]
    · rw [if_neg e]
      have : (i ≤ n+1) = (i ≤ n) := propext (by omega)
      simp [this]

theorem empty_mass (n : Nat) : mass empty n = 0 := by
  induction n <;> simp_all [mass,empty]

theorem unit_sub {i : Nat} (h : Used x i) : Sub (unit i) x := by
  intro j
  unfold unit
  split
  · subst j; exact h
  · omega

theorem restore {i : Nat} (h : Used x i) : plus (unit i) (del x i) = x :=
  sub_restore (unit_sub h)

theorem del_sub (x : Bag) (i : Nat) : Sub (del x i) x :=
  fun _ => Nat.sub_le _ _

theorem remove_mass (v : Valid I x) {i : Nat} (h : Used x i) :
    wt I x = i + wt I (del x i) := by
  have e := mass_add (unit i) (del x i) I.U
  rw [restore h,mu, if_pos (v i h).2.1] at e
  exact e

theorem remove_value (v : Valid I x) {i : Nat} (h : Used x i) :
    val I x = I.price i + val I (del x i) := by
  have e := score_add I (unit i) (del x i) I.U
  rw [restore h,su _ _ _ (v i h).1, if_pos (v i h).2.1] at e
  exact e

theorem used_del {i j : Nat} (h : Used x i) (ne : i ≠ j) : Used (del x j) i := by
  simpa [del,minus,unit,ne,Used] using h

theorem exists_used (h : x ≠ empty) : ∃ i, Used x i := by
  apply Classical.byContradiction
  intro hn
  apply h
  funext i
  exact Nat.eq_zero_of_not_pos (fun e => hn ⟨i,e⟩)

theorem improve_trans (a : Improves I x y) (b : Improves I y z) : Improves I x z := by
  rcases a with a|⟨a,i,hi,h⟩ <;> rcases b with b|⟨b,j,hj,g⟩
  · exact .inl (by omega)
  · exact .inl (by omega)
  · exact .inl (by omega)
  · right
    refine ⟨a.trans b, max i j, ?_, fun k hk => (h k (by omega)).trans (g k (by omega))⟩
    rcases Nat.lt_trichotomy i j with e|e|e
    · rw [Nat.max_eq_right (by omega),h j e]; exact hj
    · subst j; rw [Nat.max_self]; omega
    · rw [Nat.max_eq_left (by omega),← g i e]; exact hi

theorem linear (a : Valid I x) (b : Valid I y) (ne : x ≠ y) :
    Improves I x y ∨ Improves I y x := by
  rcases Int.lt_trichotomy (val I x) (val I y) with p|p|p
  · exact .inl (.inl p)
  · have high : ∀ j, I.U < j → x j = y j := by
      intro j hj
      have := a j
      have := b j
      omega
    rcases lex_total I.U high with e|e|e
    · contradiction
    · exact .inl (.inr ⟨p,e⟩)
    · exact .inr (.inr ⟨p.symm,e⟩)
  · exact .inr (.inl p)

theorem no_self (x : Bag) : ¬ Improves I x x := by
  rintro (h|⟨_,i,h,_⟩) <;> omega

-- Maximization over a finite code interval. No assumption of an optimal oracle.
theorem finite_max {α : Type} (R : α → α → Prop)
    (trans : ∀ {a b c}, R a b → R b c → R a c)
    (irrefl : ∀ x, ¬ R x x) (f : Nat → α) (p : α → Prop)
    (base : α) (hp : p base) (n : Nat) :
    ∃ x, p x ∧ ∀ i, i < n → p (f i) → ¬ R x (f i) := by
  induction n with
  | zero => exact ⟨base,hp,by intros; omega⟩
  | succ n ih =>
    obtain ⟨x,hx,b⟩ := ih
    by_cases step : p (f n) ∧ R x (f n)
    · refine ⟨f n,step.1,?_⟩
      intro i hi pi bad
      by_cases e : i = n
      · subst i; exact irrefl _ bad
      · exact b i (by omega) pi (trans step.2 bad)
    · refine ⟨x,hx,?_⟩
      intro i hi pi bad
      by_cases e : i = n
      · subst i; exact step ⟨pi,bad⟩
      · exact b i (by omega) pi bad

theorem mass_ge (x : Bag) (n i : Nat) (hi : i ≤ n) :
    i * x i ≤ mass x n := by
  induction n with
  | zero => have : i = 0 := by omega
            simp [this]
  | succ n ih =>
    rw [mass]
    by_cases e : i = n+1
    · subst i; omega
    · have := ih (by omega); omega

theorem decode_all (x : Bag) (n t : Nat) (h : ∀ i, x i ≤ t) (h0 : x 0 = 0) :
    ∃ k, k < ways (fun _ => t) n ∧ ∀ i, i ≤ n → decode (fun _ => t) n k i = x i := by
  induction n with
  | zero =>
    refine ⟨0, by simp [ways], ?_⟩
    intro i hi
    have : i = 0 := by omega
    simp [this,decode,h0]
  | succ n ih =>
    obtain ⟨k,hk,e⟩ := ih
    have lo := h (n+1)
    let d := t+1
    let j := x (n+1)+d*k
    have q : j / d = k := by
      unfold j
      rw [Nat.add_mul_div_left _ _ (by unfold d; omega), Nat.div_eq_of_lt (by unfold d; omega),Nat.zero_add]
    have m := Nat.mod_add_div j d
    rw [q] at m
    refine ⟨j, ?_, ?_⟩
    · rw [ways]
      apply (Nat.div_lt_iff_lt_mul (show 0 < d by unfold d; omega)).mp
      rw [q]; exact hk
    · intro i hi
      simp only [decode]
      split
      · subst i
        change j % d = _
        exact Nat.add_right_cancel m
      · exact (congrArg (fun l => decode (fun _ => t) n l i) q).trans (e i (by omega))

theorem exists_best (v : Valid I x) : ∃ y, Best I y ∧ wt I y = wt I x := by
  let t := wt I x
  let p := fun y => Valid I y ∧ wt I y = t
  let c : Bag := fun _ => t
  obtain ⟨y,⟨vy,hy⟩,b⟩ := finite_max (Improves I) improve_trans no_self
    (decode c I.U) p x ⟨v,rfl⟩ (ways c I.U)
  refine ⟨y,⟨vy,?_⟩,hy⟩
  intro z vz hz
  have h : ∀ i, z i ≤ t := by
    intro i
    by_cases pos : 0 < z i
    · obtain ⟨lo,hi,_⟩ := vz i pos
      have m : i * z i ≤ wt I z := mass_ge _ _ _ hi
      have := Nat.le_mul_of_pos_left (z i) lo
      omega
    · omega
  obtain ⟨k,hk,eq⟩ := decode_all z I.U t h (by have := vz 0; omega)
  have full : decode c I.U k = z := by
    funext i
    by_cases le : i ≤ I.U
    · exact eq i le
    · have : ∀ n l, n < i → decode c n l i = 0 := by
        intro n
        induction n with
        | zero => intros; rfl
        | succ n ih =>
          intro l hlt
          simp only [decode,if_neg (show i ≠ n+1 by omega)]
          exact ih _ (by omega)
      rw [this I.U k (by omega)]
      have := vz i
      omega
  have hb := b k hk
  rw [full] at hb
  exact hb ⟨vz,hz.trans hy⟩
end UK
