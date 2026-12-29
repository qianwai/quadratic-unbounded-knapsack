import Knapsack.Triples
import Knapsack.Period
/- Functional equations for the cnt/top arrays in adaptive.hpp.
   f s is the second field of the settled cell. Values at off-path
   indices are immaterial. Guards used for termination are proved on-path. -/
namespace UK.Cpp

def cnt (f : Nat → Nat) (s : Nat) : Nat :=
  if s = 0 then 0
  else if h : 0 < f s ∧ f (s-f s) = f s then cnt f (s-f s) + 1 else 1
termination_by s
decreasing_by omega

def jump (f : Nat → Nat) (s : Nat) := s - f s * cnt f s

def ptr (f : Nat → Nat) (s : Nat) : Nat :=
  if _h : jump f s < s then
    let j := ptr f (jump f s)
    if cnt f j ≤ cnt f s then s else j
  else 0
termination_by s

def visit (f : Nat → Nat) (limit s : Nat) : List Nat :=
  let x := ptr f s
  if _h : 0 < x ∧ limit ≤ cnt f x ∧ jump f x < s then
    f x :: visit f limit (jump f x)
  else []
termination_by s
decreasing_by exact _h.2.2

variable {I : Instance} {x y : Bag} {i j : Nat} {f : Nat → Nat}

def Settled (I : Instance) (f : Nat → Nat) :=
  f 0 = 0 ∧ ∀ x, Best I x → x ≠ empty → Greatest x (f (wt I x))

theorem has_settled (I : Instance) : ∃ f, Settled I f := by
  classical
  let p := fun t x => Best I x ∧ x ≠ empty ∧ wt I x = t
  let f := fun t => if h : ∃ x, p t x then
    (greatest_exists h.choose_spec.1.1 h.choose_spec.2.1).choose else 0
  refine ⟨f,?_,?_⟩
  · have none : ¬ ∃ x, p 0 x := by
      rintro ⟨x,b,n,m⟩
      exact n (mass_zero b.1 m)
    simp [f,none]
  · intro x b ne
    have h : ∃ z, p (wt I x) z := ⟨x,b,ne,rfl⟩
    have eq := unique h.choose_spec.1 b h.choose_spec.2.2
    simp only [f,dif_pos h]
    have g := (greatest_exists h.choose_spec.1.1 h.choose_spec.2.1).choose_spec
    exact Eq.mp (congrArg (fun y => Greatest y _) eq) g

theorem poswt (v : Valid I x) (ne : x ≠ empty) : 0 < wt I x :=
  Nat.pos_of_ne_zero fun z => ne (mass_zero v z)

theorem greatest_eq (a : Greatest x i) (b : Greatest x j) : i = j :=
  Nat.le_antisymm (b.2 i a.1) (a.2 j b.1)

theorem cnt_eq (ok : Settled I f) (b : Best I x) (g : Greatest x i) :
    cnt f (wt I x) = x i := by
  generalize e : wt I x = s
  induction s using Nat.strongRecOn generalizing x with
  | ind s ih =>
    have n : x ≠ empty := fun z => by have u := g.1; rw [z] at u; exact Nat.lt_irrefl _ u
    have p := poswt b.1 n
    have eq := greatest_eq (ok.2 x b n) g
    have ip := (b.1 i g.1).1
    have m := remove_mass b.1 g.1
    have sub : s-i = wt I (del x i) := by omega
    have subb := closure b (del_sub x i)
    have count : del x i i = x i - 1 := by simp [del,minus,unit]
    have u : 0 < x i := g.1
    rw [cnt,if_neg (by omega),← e,eq,e,sub]
    by_cases used : Used (del x i) i
    · have g' : Greatest (del x i) i := ⟨used,fun j hj => g.2 j (member_del hj)⟩
      have ne : del x i ≠ empty := by intro z; rw [z] at used; exact Nat.lt_irrefl _ used
      have gi := greatest_eq (ok.2 _ subb ne) g'
      rw [dif_pos ⟨ip,gi⟩,ih _ (by omega) subb g' rfl]
      omega
    · have no : f (wt I (del x i)) ≠ i := by
        intro he
        by_cases z : del x i = empty
        · rw [z,show wt I empty = 0 from empty_mass _,ok.1] at he; omega
        · have u' := (ok.2 _ subb z).1
          rw [he] at u'
          exact used u'
      rw [dif_neg (fun h => no h.2)]
      unfold Used at used
      omega

def rest (x : Bag) (i : Nat) : Bag := fun j => if j=i then 0 else x j
theorem rest_sub (x : Bag) (i : Nat) : Sub (rest x i) x := by
  intro j; simp [rest]; split <;> omega

theorem peeled (v : Valid I x) (g : Greatest x i) :
    wt I x = wt I (rest x i) + i*x i := by
  have aux : ∀ n, mass x n = mass (rest x i) n + if i ≤ n then i*x i else 0 := by
    intro n
    induction n with
    | zero => simp [mass]; split <;> simp_all
    | succ n ih =>
      rw [mass,mass,ih]
      by_cases e : n+1 = i
      · subst i; simp [rest,Nat.not_succ_le_self]
      · simp only [rest,if_neg e]
        split <;> split <;> omega
  simpa [wt,(v _ g.1).2.1] using aux I.U

theorem smaller (g : Greatest x i) (u : Used (rest x i) j) : j < i := by
  have le := g.2 j (Nat.lt_of_lt_of_le u (rest_sub x i j))
  exact Nat.lt_of_le_of_ne le (fun eq => by subst j; simp [rest,Used] at u)

theorem jump_eq (ok : Settled I f) (b : Best I x) (g : Greatest x i) :
    f (wt I x) = i ∧ jump f (wt I x) = wt I (rest x i) ∧
    wt I (rest x i) < wt I x := by
  have n : x ≠ empty := fun z => by have u := g.1; rw [z] at u; exact Nat.lt_irrefl _ u
  have eq := greatest_eq (ok.2 x b n) g
  have m := peeled b.1 g
  have pos := Nat.mul_pos (b.1 i g.1).1 g.1
  refine ⟨eq,?_,by omega⟩
  unfold jump
  rw [eq,cnt_eq ok b g]
  omega
end UK.Cpp
