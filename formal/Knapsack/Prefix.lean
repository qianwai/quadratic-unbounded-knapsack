import Knapsack.Visits
namespace UK.Cpp
variable {I : Instance} {f g : Nat → Nat} {t : Nat}
def Agree (f g : Nat → Nat) (s : Nat) := ∀ j, j ≤ s → f j = g j

theorem ptr_le (f : Nat → Nat) (s : Nat) : ptr f s ≤ s := by
  induction s using Nat.strongRecOn with
  | ind s ih =>
    rw [ptr]; split
    · rename_i h
      have := ih _ h
      simp only; split <;> omega
    · omega

theorem cnt_agree (h : Agree f g t) : cnt f t = cnt g t := by
  induction t using Nat.strongRecOn with
  | ind t ih =>
    conv => lhs; rw [cnt]
    conv => rhs; rw [cnt]
    rw [h _ (Nat.le_refl _),h _ (Nat.sub_le _ _)]
    split
    · rfl
    · split
      · congr 1
        apply ih _ (by omega)
        exact fun j hj => h j (by omega)
      · rfl

theorem jump_agree (h : Agree f g t) : jump f t = jump g t := by
  unfold jump; rw [cnt_agree h,h _ (Nat.le_refl _)]

theorem ptr_agree (h : Agree f g t) : ptr f t = ptr g t := by
  induction t using Nat.strongRecOn with
  | ind t ih =>
    conv => lhs; rw [ptr]
    conv => rhs; rw [ptr]
    rw [jump_agree h]
    split
    · rename_i a
      have p := ih _ a (fun j hj => h j (by omega))
      have le := ptr_le g (jump g t)
      have b : Agree f g (ptr g (jump g t)) := fun j hj => h j (by omega)
      simp only [p,cnt_agree h,cnt_agree b]
    · rfl

theorem visit_agree (h : Agree f g t) (n : Nat) :
    visit f n t = visit g n t := by
  induction t using Nat.strongRecOn with
  | ind t ih =>
    have a := ptr_le g t
    have p : Agree f g (ptr g t) := fun j hj => h j (by omega)
    conv => lhs; rw [visit]
    conv => rhs; rw [visit]
    rw [ptr_agree h]
    simp only [cnt_agree p,jump_agree p,h _ a]
    split
    · congr 1
      apply ih _ (by omega)
      exact fun j hj => h j (by omega)
    · rfl

theorem loop_agree (h : Agree f g t) : loop f t = loop g t ∧
    cnt f (ptr f t) = cnt g (ptr g t) := by
  have p : Agree f g (ptr g t) := fun j hj => h j (Nat.le_trans hj (ptr_le _ _))
  unfold loop
  rw [ptr_agree h,cnt_agree p,visit_agree h]
  exact ⟨rfl,rfl⟩

-- Any correctly settled prefix can be extended for use in the pointer lemmas.
theorem complete_prefix (z : f 0 = 0)
    (h : ∀ x, Best I x → x ≠ empty → wt I x ≤ t → Greatest x (f (wt I x))) :
    ∃ g, Settled I g ∧ Agree f g t := by
  obtain ⟨p,ok⟩ := has_settled I
  refine ⟨fun s => if s ≤ t then f s else p s,⟨by simp [z],?_⟩,?_⟩
  · intro x b ne
    simp only
    split
    · exact h x b ne (by assumption)
    · exact ok.2 x b ne
  · intro j le; exact (if_pos le).symm
end UK.Cpp
