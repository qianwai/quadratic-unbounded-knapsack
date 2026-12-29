import Knapsack.TripleLoad
namespace UK
noncomputable section
open Classical

theorem grid_split (u : Nat) (p q : Adj) :
    gridCount u p ≤ gridCount u q + gridCount u (fun i j => p i j ∧ ¬ q i j) := by
  unfold gridCount
  rw [← grid_add]
  exact grid_mono fun i j _ _ _ _ => by unfold bit; split <;> split <;> split <;> simp_all

theorem count_split (u : Nat) (p q : Nat → Prop) :
    count u p ≤ count u q + count u (fun i => p i ∧ ¬ q i) := by
  unfold count
  rw [← total_plus]
  apply total_boundwise
  intro i _ _
  simp only [plus,bit]
  split <;> split <;> split <;> simp_all

variable {F : Table} {I : Instance} {u a b t r : Nat}

theorem promoted_mono (h : promoted F u t a b) {s : Nat} (le : t ≤ s) :
    promoted F u s a b := by
  obtain ⟨k,p,e,f⟩ := h
  exact ⟨k,p,by omega,f⟩

theorem hits_le {k s : Nat} (h : k^3 < s) (n : Nat) (e : s ≤ n^3) : k+1 ≤ n := by
  apply Nat.le_of_not_gt
  intro z
  have := Nat.pow_le_pow_left (show n ≤ k by omega) 3
  omega

-- Split first crossings at floor(r/2)^3. Every new list consumes
-- more than r/2 entries. Count ordered pairs throughout.
theorem promotion_bound (uniq : UniqueSum (winning3 F)) (u r : Nat) :
    gridCount u (promoted F u (r^3)) ≤ 24*(r*r) := by
  induction r using Nat.strongRecOn with
  | ind r ih =>
    by_cases z : r = 0
    · subst r
      have e : (fun i j => bit (promoted F u (0^3) i j)) = fun _ => empty := by
        funext i j
        have no : ¬ promoted F u (0^3) i j := by
          rintro ⟨s,p,le,_⟩; simp at le; omega
        exact if_neg no
      unfold gridCount grid; rw [e]; simp [total_empty,show (fun _ : Nat => 0) = empty from rfl]
    let k := r/2
    have small : k < r := by unfold k; omega
    have k2 : k+k ≤ r := by unfold k; omega
    have sq := Nat.mul_le_mul k2 k2
    simp only [Nat.add_mul,Nat.mul_add] at sq
    let new := fun a b => promoted F u (r^3) a b ∧ ¬ promoted F u (k^3) a b
    have pay : gridCount u new * (k+1) ≤ 9*(r^3) := by
      apply Nat.le_trans _ (triple_load uniq u (r^3))
      apply grid_charge
      rintro a b _ _ _ _ ⟨⟨s,p,hi,e⟩,cold⟩
      have after : k^3 < s := Nat.lt_of_not_ge fun h => cold ⟨s,p,h,e⟩
      apply Nat.le_trans (hits_le after _ e)
      apply cnt_mono
      rintro c _ _ ⟨ab,ac,bc,le,w⟩
      exact ⟨⟨ab,ac,bc,w⟩,by omega⟩
    have newb : gridCount u new ≤ 18*(r*r) := by
      apply Nat.le_of_mul_le_mul_right _ (by omega : 0 < r)
      have bound := Nat.mul_le_mul_left (gridCount u new)
        (show r ≤ (k+1)+(k+1) by unfold k; omega)
      rw [Nat.mul_add] at bound
      rw [show r^3 = r*r*r by simp [Nat.pow_succ]] at pay
      rw [Nat.mul_assoc]
      omega
    exact Nat.le_trans (grid_split _ _ (promoted F u (k^3)))
      (Nat.le_trans (Nat.add_le_add (ih _ small) newb) (by omega))

theorem marked3_bound (uniq : UniqueSum (winning3 F)) (u r : Nat) :
    count u (hot3 F u (r^3)) ≤ 96*r := by
  induction r using Nat.strongRecOn with
  | ind r ih =>
    by_cases z : r = 0
    · subst r
      have e : (fun i => bit (hot3 F u (0^3) i)) = empty := by
        funext i
        have no : ¬ hot3 F u (0^3) i := by rintro ⟨s,p,le,_⟩; simp at le; omega
        exact if_neg no
      rw [count,e,total_empty]; omega
    let k := r/2
    have small : k < r := by unfold k; omega
    let new := fun i => hot3 F u (r^3) i ∧ ¬ hot3 F u (k^3) i
    have pay : count u new * (k+1) ≤ 24*(r*r) := by
      apply Nat.le_trans _ (promotion_bound uniq u r)
      apply cnt_scale (g:=fun i => count u (promoted F u (r^3) i))
      rintro i _ _ ⟨⟨s,p,hi,e⟩,cold⟩
      have after : k^3 < s := Nat.lt_of_not_ge fun h => cold ⟨s,p,h,e⟩
      exact Nat.le_trans (hits_le after _ e) (cnt_mono (fun _ _ _ h => promoted_mono h hi))
    have newb : count u new ≤ 48*r := by
      apply Nat.le_of_mul_le_mul_right _ (by omega : 0 < r)
      have bound := Nat.mul_le_mul_left (count u new)
        (show r ≤ (k+1)+(k+1) by unfold k; omega)
      rw [Nat.mul_add] at bound
      rw [Nat.mul_assoc]
      omega
    exact Nat.le_trans (count_split _ _ (hot3 F u (k^3)))
      (Nat.le_trans (Nat.add_le_add (ih _ small) newb) (by unfold k at *; omega))

theorem static_heavy_count (I : Instance) (g : Adj) (cut : 4*I.U < r^3) :
    gridCount I.U (heavy I g r) ≤ 9*(r*r) := by
  have rp : 0 < r := by cases r <;> simp_all
  have p : gridCount I.U (heavy I g r) * r ≤ 9*(3*I.U) := by
    apply Nat.le_trans _ (triple_load (win_sum I g) I.U (3*I.U))
    apply grid_charge
    intro i j _ a _ b h
    apply Nat.le_trans (Nat.le_of_lt h.2)
    exact cnt_mono (fun _ _ c w => ⟨w,by omega⟩)
  apply Nat.le_of_mul_le_mul_right _ rp
  rw [Nat.mul_assoc,← show r^3 = r*r*r by simp [Nat.pow_succ]]
  omega

theorem static_heavy_scan (I : Instance) (g : Adj) (cut : 4*I.U < r^3)
    (i : Nat) (hi : i ≤ I.U) :
    outCount (heavy I g r) I.U i ≤ 3*r := by
  let a := heavy I g r
  let d := degree a I.U (2*I.U)
  let k := outCount a I.U i
  have small : k ≤ d i := cnt_mono (fun _ _ _ h => h.1)
  have pay : k * d i ≤ total d I.U := by
    apply cnt_scale
    intro j _ hj h
    have e := h.2
    simp only [rank,if_pos hi,if_pos hj] at e
    apply Nat.le_of_not_gt
    intro bad
    have := block_order (j:=i) bad hj
    unfold d at *
    omega
  have all : total d I.U ≤ gridCount I.U a := grid_mono (fun _ _ _ _ _ _ => bit_mono And.left)
  have sq := Nat.le_trans (Nat.mul_le_mul_left k small)
    (Nat.le_trans pay (Nat.le_trans all (static_heavy_count I g cut)))
  change k ≤ 3*r
  apply Nat.le_of_not_gt
  intro l
  have gt := Nat.mul_lt_mul_of_lt_of_lt l l
  rw [Nat.mul_mul_mul_comm 3 r 3 r] at gt
  omega
end
end UK
