import Knapsack.Main

/- One max-plus convolution on signed values. Both arrays are masked:
   an absent index contributes no summand, including index zero. -/
namespace UK
noncomputable section
open Classical

abbrev duo (i j : Nat) := plus (unit i) (unit j)
def Available (I : Instance) (i : Nat) := 0 < i ∧ i ≤ I.U ∧ I.allowed i
def Essential (I : Instance) (g : Adj) := ∀ ⦃i j⦄, i ≠ j → Best I (duo i j) → g i j
def base (I : Instance) : Int := I.U + (1:Int)
def leftKey (I : Instance) (i : Nat) := base I * I.price i + i
def rightKey (I : Instance) (j : Nat) := base I * I.price j
def key (I : Instance) (i j : Nat) := leftKey I i + rightKey I j
def Fits (I : Instance) (s i j : Nat) := Available I i ∧ Available I j ∧ i+j=s

-- Specification of a single output vector, including empty diagonals.
def MaxPlus (I : Instance) (c : Nat → Option Int) :=
  ∀ s, (c s = none ∧ ¬ ∃ i j, Fits I s i j) ∨
    ∃ i j, Fits I s i j ∧ c s = some (key I i j) ∧
      ∀ a b, Fits I s a b → key I a b ≤ key I i j

theorem maxPlus_exists (I : Instance) : ∃ c, MaxPlus I c := by
  suffices h : ∀ s, ∃ z : Option Int, (z = none ∧ ¬ ∃ i j, Fits I s i j) ∨
      ∃ i j, Fits I s i j ∧ z = some (key I i j) ∧
        ∀ a b, Fits I s a b → key I a b ≤ key I i j from Classical.axiomOfChoice h
  intro s
  by_cases ex : ∃ i j, Fits I s i j
  · obtain ⟨i,j,hi,hj,e⟩ := ex
    let f := fun i => key I i (s-i)
    obtain ⟨a,ha,mx⟩ := finite_max (fun i j => f i < f j) Int.lt_trans
      (fun i => Int.lt_irrefl _) id (fun i => Fits I s i (s-i)) i
      ⟨hi,by rwa [show s-i=j by omega],by omega⟩ (s+1)
    refine ⟨_, .inr ⟨a,s-a,ha,rfl,?_⟩⟩
    intro b d hb
    have bd := hb.2.2
    rw [← show s-b=d by omega] at hb ⊢
    exact Int.le_of_not_gt (mx b (by omega) hb)
  · exact ⟨none,.inl ⟨rfl,ex⟩⟩

variable {I : Instance} {i j a b s : Nat} {c : Nat → Option Int}
theorem duo_valid (h : Available I i) (k : Available I j) : Valid I (duo i j) := by
  apply valid_add <;> intro w hw <;> unfold unit at hw <;>
    split at hw <;> first | omega | (subst w; assumption)

theorem duo_fits (h : Valid I (duo i j)) : Fits I (i+j) i j :=
  ⟨h i (by simp [Used,duo,plus,unit]; omega), h j (by simp [Used,duo,plus,unit]), rfl⟩

theorem key_eq (h : Available I i) (k : Available I j) :
    key I i j = (i:Int) + base I * val I (duo i j) := by
  unfold key leftKey rightKey val duo
  rw [score_add,su _ _ _ h.1,su _ _ _ k.1,if_pos h.2.1,if_pos k.2.1,Int.mul_add]
  omega

def witness (I : Instance) (v : Int) := (v % base I).toNat
theorem recover (h : Available I i) (k : Available I j) :
    witness I (key I i j) = i := by
  have le := h.2.1
  unfold witness
  rw [key_eq h k,Int.add_mul_emod_self_left,
    Int.emod_eq_of_lt (by omega) (by unfold base; omega)]
  omega

-- If a packing is optimal among ALL packings, its heavier endpoint
-- beats every competing pair (even a diagonal) at the same sum.
theorem key_dominates (best : Best I (duo i j)) (order : j ≤ i)
    (ab : Fits I (i+j) a b) : key I a b ≤ key I i j := by
  obtain ⟨hi,hj,_⟩ := duo_fits best.1
  have v := duo_valid ab.1 ab.2.1
  have eq := (pair_mass v).trans (ab.2.2.trans (pair_mass best.1).symm)
  have le := optimal best v eq
  rw [key_eq hi hj,key_eq ab.1 ab.2.1]
  by_cases lt : val I (duo a b) < val I (duo i j)
  · have p := Int.mul_le_mul_of_nonneg_left
      (show val I (duo a b)+1 ≤ val I (duo i j) by omega)
      (show 0 ≤ base I by unfold base; omega)
    rw [Int.mul_add, Int.mul_one] at p
    have q : (a:Int) < base I := by have := ab.1.2.1; unfold base; omega
    omega
  · have e : val I (duo a b) = val I (duo i j) := by omega
    rw [e]
    have ai : a ≤ i := by
      apply Nat.le_of_not_gt
      intro gt
      have sum := ab.2.2
      apply best.2 _ v eq
      right
      refine ⟨e.symm,a,?_,?_⟩
      · simp [duo,plus,unit,show a ≠ i by omega,show a ≠ j by omega]; omega
      · intro w hw
        simp [duo,plus,unit,show w ≠ a by omega,show w ≠ b by omega,
          show w ≠ i by omega,show w ≠ j by omega]
    omega

def decoded (I : Instance) (c : Nat → Option Int) : Adj := fun i j =>
  i ≠ j ∧ ∃ v, c (i+j) = some v ∧ witness I v = max i j

theorem decoded_ordered (hc : MaxPlus I c) (best : Best I (duo i j)) (lt : j < i) :
    decoded I c i j := by
  have h := duo_fits best.1
  rcases hc (i+j) with h0|⟨a,b,ab,e,m⟩
  · exact False.elim (h0.2 ⟨i,j,h⟩)
  have eq := Int.le_antisymm (key_dominates best (by omega) ab) (m i j h)
  exact ⟨by omega,_,e,by rw [eq,recover h.1 h.2.1,Nat.max_eq_left (by omega)]⟩

theorem decoded_essential (hc : MaxPlus I c) : Essential I (decoded I c) := by
  intro i j ne best
  rcases Nat.lt_or_gt_of_ne ne with l|l
  · have swap : duo i j = duo j i := funext fun _ => Nat.add_comm _ _
    rw [swap] at best
    obtain ⟨_,v,e,r⟩ := decoded_ordered hc best l
    exact ⟨ne,v,by rwa [Nat.add_comm],by omega⟩
  · exact decoded_ordered hc best l

theorem decoded_sparse (I : Instance) (c : Nat → Option Int) : Sparse (decoded I c) := by
  rintro a b i j ⟨_,v,e,r⟩ ⟨_,z,f,t⟩ eq
  rw [eq,f] at e
  cases e
  omega

theorem static_essential (I : Instance) : Essential I (graph I false) := by
  intro i j ne h
  refine ⟨h.1,⟨ne,?_⟩,by simp⟩
  intro a b _ v e
  exact h.2 _ v (e.trans (pair_mass h.1).symm)
end
end UK
