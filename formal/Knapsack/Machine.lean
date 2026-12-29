import Knapsack.Numeric
namespace UK.Cpp
noncomputable section

variable {I J : Instance} {d : Cells} {s w i t T : Nat} {v : Int}

theorem Past.extend (p : Past J d t) (lt : s < t) :
    ∃ f, Settled J f ∧ Agree (idx d) f s := by
  apply complete_prefix (by simp [idx,p.1])
  intro y b ne e
  obtain ⟨k,g⟩ := greatest_exists b.1 ne
  rw [(p.read b g (by omega)).2]
  exact g

-- Every reachable positive row gives a valid block subtraction, including
-- rows reached by following top. The empty row is the stopping sentinel.
theorem Past.block (p : Past J d t) (sp : 0 < s) (lt : s < t) (cell : d s = some (v,i)) :
    0 < i ∧ i ≤ s ∧ 0 < cnt (idx d) s ∧ cnt (idx d) s ≤ s ∧
    i * cnt (idx d) s ≤ s ∧ jump (idx d) s < s ∧ ptr (idx d) s ≤ s := by
  obtain ⟨x,b,m,_,g⟩ := (p.2 s sp lt _ _).mp cell
  obtain ⟨f,ok,ag⟩ := p.extend lt
  have pos := (b.1 _ g.1).1
  have used : 0 < x i := g.1
  have a := peeled b.1 g
  have mul := Nat.mul_pos pos used
  have lo : x i ≤ i * x i := Nat.le_mul_of_pos_left _ pos
  have le : i ≤ i * x i := Nat.le_mul_of_pos_right _ used
  rw [cnt_agree ag,jump_agree ag,← m,cnt_eq ok b g,(jump_eq ok b g).2.1]
  exact ⟨pos,by omega,used,by omega,by omega,by omega,ptr_le _ _⟩

def Finite (v : Int) := -(2^61 : Int) < v ∧ v < (2^61 : Int)
def Representable (I : Instance) (T : Nat) := ∀ x, Valid I x → wt I x ≤ T → Finite (val I x)

-- Includes losing proposals, which also have to be representable.
theorem candidate_range (safe : Representable I T) (pass : Pass I T d)
    (le : t ≤ T) (c : Candidate I d t v i) : Finite v := by
  obtain ⟨z,h⟩ := (pass_iff I T d).mp pass
  have p : Past (reduced I) d t := ⟨z,fun s sp lt => h s sp (by omega)⟩
  rcases p.realize c with ⟨a,e,_⟩|⟨x,b,m,k,_⟩
  · have r := safe _ (unit_valid a) (by simpa [wt,mu,a.2.1] using le)
    rwa [val,su _ _ _ a.1,if_pos a.2.1,← e] at r
  · rw [val_reduced] at k
    rw [← k]
    exact safe x (valid_original b) (Nat.le_trans (Nat.le_of_eq m) le)

theorem index_range (cap : T ≤ 1000000000) (le : s ≤ T) (ew : w ≤ T) :
    s+w < 2147483648 ∧ 2*s+1 < 2147483648 ∧ T+1 < 2147483648 ∧
    w*w < 9223372036854775808 := by
  have h := Nat.mul_le_mul (Nat.le_trans ew cap) (Nat.le_trans ew cap)
  omega
end
end UK.Cpp
