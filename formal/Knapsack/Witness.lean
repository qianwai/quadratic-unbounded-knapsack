import Knapsack.Convolution
namespace UK
noncomputable section
variable {I : Instance} {s i j a b : Nat} {c : Nat → Option Int} {v : Int}

theorem fits_swap (h : Fits I s i j) : Fits I s j i := ⟨h.2.1,h.1,by have := h.2.2; omega⟩

theorem pair_key (I : Instance) (i j : Nat) :
    key I i j = base I * (I.price i + I.price j) + i := by
  unfold key leftKey rightKey
  rw [Int.mul_add]; omega

-- This statement is about all finite convolution outputs, even at sums
-- where the best packing of unrestricted cardinality uses more than two items.
theorem max_witness (hc : MaxPlus I c) (finite : c s = some v) :
    let i := witness I v
    let j := s-i
    Fits I s i j ∧ j ≤ i ∧ v = base I * (I.price i + I.price j) + i ∧
      ∀ a b, Fits I s a b →
        I.price a + I.price b < I.price i + I.price j ∨
          (I.price a + I.price b = I.price i + I.price j ∧ max a b ≤ i) := by
  rcases hc s with ⟨h,_⟩|⟨i,j,h,e,m⟩
  · simp [finite] at h
  have k := Option.some.inj (finite.symm.trans e)
  have z := h.2.2
  simp only [k,recover h.1 h.2.1,show s-i=j by omega]
  have swap := m j i (fits_swap h)
  rw [pair_key,pair_key,Int.add_comm (I.price j) (I.price i)] at swap
  refine ⟨h,by omega,pair_key _ _ _,?_⟩
  intro a b r
  have l := m a b r
  have n := m b a (fits_swap r)
  rw [pair_key,pair_key] at l n
  rw [Int.add_comm (I.price b) (I.price a)] at n
  by_cases eq : I.price a + I.price b = I.price i + I.price j
  · rw [eq] at l n
    exact .inr ⟨eq,by omega⟩
  left
  apply Int.lt_of_not_ge
  intro ge
  have inc := Int.mul_le_mul_of_nonneg_left
    (show I.price i + I.price j + 1 ≤ I.price a + I.price b by omega)
    (show 0 ≤ base I by unfold base; omega)
  rw [Int.mul_add,Int.mul_one] at inc
  have ub : (i : Int) < base I := by have := h.1.2.1; unfold base; omega
  omega

theorem decoded_fits (hc : MaxPlus I c) (edge : decoded I c i j) :
    Available I i ∧ Available I j := by
  obtain ⟨_,v,finite,e⟩ := edge
  have h := (max_witness hc finite).1
  rw [e] at h
  rcases Nat.le_total i j with lo|lo
  · rw [Nat.max_eq_right lo,show i+j-j=i by omega] at h
    exact ⟨h.2.1,h.1⟩
  · rw [Nat.max_eq_left lo,show i+j-i=j by omega] at h
    exact ⟨h.1,h.2.1⟩
end
end UK
