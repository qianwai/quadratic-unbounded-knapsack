import Std

/-! Exact packings. A missing item is excluded by a predicate, never by a numeric
sentinel. The tie order looks at the heaviest differing coordinate first. -/
namespace UK
abbrev Bag := Nat → Nat
structure Instance where
  U : Nat
  allowed : Nat → Prop
  price : Nat → Int

def Valid (I : Instance) (x : Bag) : Prop :=
  ∀ i, x i > 0 → 0 < i ∧ i ≤ I.U ∧ I.allowed i
def Sub (x y : Bag) := ∀ i, x i ≤ y i
def plus (x y : Bag) : Bag := fun i => x i + y i
def minus (x y : Bag) : Bag := fun i => x i - y i
def unit (i : Nat) : Bag := fun j => if j = i then 1 else 0
def mass (x : Bag) : Nat → Nat
  | 0 => 0
  | n+1 => mass x n + (n+1) * x (n+1)
def score (I : Instance) (x : Bag) : Nat → Int
  | 0 => 0
  | n+1 => score I x n + I.price (n+1) * (x (n+1) : Int)
def wt (I : Instance) (x : Bag) := mass x I.U
def val (I : Instance) (x : Bag) := score I x I.U
def Lex (x y : Bag) := ∃ i, x i < y i ∧ ∀ j, i < j → x j = y j
def Improves (I : Instance) (x y : Bag) :=
  val I x < val I y ∨ (val I x = val I y ∧ Lex x y)
def Best (I : Instance) (x : Bag) := Valid I x ∧
  ∀ y, Valid I y → wt I y = wt I x → ¬ Improves I x y

variable {I : Instance} {x y z : Bag}

theorem mass_add (x y : Bag) (n : Nat) :
    mass (plus x y) n = mass x n + mass y n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [mass, ih, plus, Nat.mul_add]
    omega

theorem score_add (I : Instance) (x y : Bag) (n : Nat) :
    score I (plus x y) n = score I x n + score I y n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [score, ih, plus, Int.natCast_add, Int.mul_add]
    omega

theorem valid_sub (v : Valid I x) (h : Sub y x) : Valid I y :=
  fun i hi => v i (Nat.lt_of_lt_of_le hi (h i))

theorem valid_add (a : Valid I x) (b : Valid I y) : Valid I (plus x y) := by
  intro i hi
  unfold plus at hi
  by_cases h : 0 < x i
  · exact a i h
  · exact b i (by omega)

theorem sub_restore (h : Sub y x) : plus y (minus x y) = x := by
  funext i
  exact Nat.add_sub_of_le (h i)

theorem improve_add (h : Improves I x y) (z : Bag) :
    Improves I (plus x z) (plus y z) := by
  unfold Improves val at *
  rw [score_add, score_add]
  rcases h with h | ⟨h,i,hi,hj⟩
  · exact Or.inl (by omega)
  · exact Or.inr ⟨by omega, i, Nat.add_lt_add_right hi _, fun j jh => by
      simp only [plus,hj j jh]⟩

theorem closure (b : Best I x) (h : Sub y x) : Best I y := by
  refine ⟨valid_sub b.1 h, ?_⟩
  intro z vz eq better
  have vr : Valid I (minus x y) := valid_sub b.1 (fun _ => Nat.sub_le _ _)
  have same : wt I (plus z (minus x y)) = wt I (plus y (minus x y)) := by
    unfold wt at *
    rw [mass_add, mass_add, eq]
  rw [sub_restore h] at same
  have imp := improve_add better (minus x y)
  rw [sub_restore h] at imp
  exact b.2 _ (valid_add vz vr) same imp

theorem lex_total (n : Nat) (h : ∀ j, n < j → x j = y j) :
    x = y ∨ Lex x y ∨ Lex y x := by
  induction n with
  | zero =>
    rcases Nat.lt_trichotomy (x 0) (y 0) with a|a|a
    · exact .inr (.inl ⟨0,a,h⟩)
    · exact .inl (funext fun j => by cases j with
      | zero => exact a
      | succ k => exact h _ (by omega))
    · exact .inr (.inr ⟨0,a,fun j p => (h j p).symm⟩)
  | succ n ih =>
    rcases Nat.lt_trichotomy (x (n+1)) (y (n+1)) with a|a|a
    · exact .inr (.inl ⟨_,a,h⟩)
    · apply ih
      intro j hj
      by_cases e : j = n+1
      · exact e.symm ▸ a
      · exact h j (by omega)
    · exact .inr (.inr ⟨_,a,fun j p => (h j p).symm⟩)

theorem optimal (b : Best I x) (v : Valid I y) (h : wt I y = wt I x) :
    val I y ≤ val I x := by
  exact Int.le_of_not_gt (fun gt => b.2 y v h (.inl gt))

theorem unique (a : Best I x) (b : Best I y) (h : wt I x = wt I y) : x = y := by
  have eq := Int.le_antisymm (optimal b a.1 h) (optimal a b.1 h.symm)
  have high : ∀ j, I.U < j → x j = y j := by
    intro j hj
    have hx := a.1 j
    have hy := b.1 j
    omega
  rcases lex_total I.U high with e|e|e
  · exact e
  · exact False.elim (a.2 _ b.1 h.symm (.inr ⟨eq,e⟩))
  · exact False.elim (b.2 _ a.1 h (.inr ⟨eq.symm,e⟩))

theorem distinct_sums (b : Best I x) (p : Sub y x) (q : Sub z x)
    (h : wt I y = wt I z) : y = z :=
  unique (closure b p) (closure b q) h

end UK
