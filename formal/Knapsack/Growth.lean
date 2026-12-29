import Knapsack.TripleBudget
namespace UK
noncomputable section
variable {u r q : Nat}

theorem lg_est (a : Nat) : (a+1)*(a+1) ≤ 3*2^a := by
  induction a with
  | zero => decide
  | succ a ih =>
    by_cases small : a ≤ 1
    · have : a = 0 ∨ a = 1 := by omega
      rcases this with e|e <;> subst a <;> decide
    have sq := Nat.mul_le_mul (by omega : 2 ≤ a) (by omega : 2 ≤ a)
    simp only [Nat.succ_mul,Nat.mul_succ,Nat.pow_succ] at *
    omega

theorem cube_upper (hu : 0 < u) (c : CubeCut u r) : r^3 ≤ 32*u := by
  have low : 2 ≤ r := by
    apply Nat.le_of_not_gt
    intro h
    have := Nat.pow_le_pow_left (by omega : r ≤ 1) 3
    have := c.1
    omega
  have le := Nat.pow_le_pow_left (by omega : r ≤ 2*(r-1)) 3
  rw [Nat.mul_pow] at le
  have := c.2; omega

theorem logs3_sq (cut : 4*u < r^3) : logs3 u r * logs3 u r ≤ 108*r := by
  have rp : 0 < r := by cases r <;> simp_all
  let a := r.log2
  have l : 2^a ≤ r := Nat.log2_self_le (by omega)
  have h : r < 2^(a+1) := Nat.lt_of_not_ge fun e =>
    Nat.not_succ_le_self a ((Nat.le_log2 (by omega : r ≠ 0)).mpr e)
  have m : horizon3 u r + 1 ≤ 2 * r^4 := by
    have v := Nat.mul_lt_mul_of_pos_right cut (Nat.succ_pos r)
    change 4*u*(r+1) < r^3*(r+1) at v
    have w := Nat.mul_le_mul_left (r^3) (by omega : r+1 ≤ r*2)
    unfold horizon3
    rw [← Nat.mul_assoc,Nat.mul_comm u 4,Nat.pow_succ]
    rw [← Nat.mul_assoc] at w
    omega
  have b : horizon3 u r + 1 < 2^(4*(a+1)+1) := by
    rw [Nat.pow_succ,Nat.mul_comm 4, Nat.pow_mul]
    have x := Nat.pow_lt_pow_left h (by decide : 4 ≠ 0)
    omega
  have len : logs3 u r ≤ 6*(a+1) := by
    have k : 2^(logs3 u r) ≤ horizon3 u r+1 := Nat.log2_self_le (by omega)
    have : logs3 u r < 4*(a+1)+1 := Nat.lt_of_not_ge fun ge =>
      Nat.not_le_of_gt b (Nat.le_trans (Nat.pow_le_pow_right (by decide) ge) k)
    omega
  have e := Nat.mul_le_mul len len
  rw [Nat.mul_mul_mul_comm] at e
  have := lg_est a
  omega

theorem root_product (hu : 0 < u) (c : CubeCut u r) (s : Cut u q) :
    r * logs3 u r ≤ 36 * q := by
  have b := Nat.mul_le_mul_left (r*r) (logs3_sq c.1)
  have e : r*r*(108*r) = 108*r^3 := by
    simp only [Nat.pow_succ,Nat.pow_zero,Nat.one_mul]; ac_rfl
  rw [e] at b
  have a := cube_upper hu c
  have l := s.1
  apply Nat.le_of_not_gt
  intro gt
  have d := Nat.mul_lt_mul_of_lt_of_lt gt gt
  rw [Nat.mul_mul_mul_comm 36 q,Nat.mul_mul_mul_comm r (logs3 u r)] at d
  omega
theorem window_bound (hu : 0 < u) (c : CubeCut u r) (s : Cut u q) :
    logs3 u r * horizon3 u r + allowance u r * (u * logs3 u r) ≤ 7632 * u * q := by
  have rp : 0 < r := by have := c.1; cases r <;> simp_all
  have b : allowance u r ≤ 204*r := by unfold allowance; have := logs3_sq c.1; omega
  have h : horizon3 u r ≤ u*(8*r) := Nat.mul_le_mul_left u (by omega)
  have d := Nat.mul_le_mul_left u (root_product hu c s)
  apply Nat.le_trans (Nat.add_le_add (Nat.mul_le_mul_left _ h) (Nat.mul_le_mul_right _ b))
  rw [show logs3 u r * (u * (8*r)) = 8 * (u * (r * logs3 u r)) by ac_rfl,
    show 204*r*(u*logs3 u r) = 204 * (u * (r * logs3 u r)) by ac_rfl,
    show 7632*u*q = 212*(u*(36*q)) by
      rw [show 7632 = 212*36 from rfl]; ac_rfl]
  omega

-- Pair preparation is a separate input cost: enumeration, one external
-- convolution, or the online singleton list. Charge directed incidences.
def tripleWork (I : Instance) (g : Adj) (online : Bool) (r n prep T : Nat) (F : Table) :=
  n + prep + (T+1) + I.U + total (degree g I.U (2*I.U)) I.U +
  (if online then probes g I.U else triangleChecks g I.U) +
  grid I.U (load3 (if online then winning3 F else
    fun i j k => Winner I g (triple i j k)) I.U (3*I.U)) +
  total (charges3 I g online r F) T

theorem triple_work {I : Instance} {g : Adj} (sp : Sparse g) (hg : Essential I g)
    (hu : 0 < I.U) (c : CubeCut I.U r) (s : Cut I.U q)
    (online : Bool) (n prep T : Nat) :
    tripleWork I g online r n prep T (Best I) ≤
      n + prep + 4*T + 1 + 7680*I.U*q := by
  have a := triple_scans (F:=Best I) hg hu c.1 (fun _ h => h) online T
  have bound := window_bound hu c s
  have w := Nat.mul_le_mul_left (logs3 I.U r) (Nat.min_le_right T (horizon3 I.U r))
  have z := Nat.mul_le_mul_left (allowance I.U r) (Nat.min_le_right T (I.U * logs3 I.U r))
  have b := degree_sum sp I.U (2*I.U)
  have k := s.1
  have qp : 0 < q := by cases q <;> simp_all
  have u := Nat.le_mul_of_pos_right I.U qp
  have e : 7680*I.U*q = 7680*(I.U*q) := Nat.mul_assoc _ _ _
  rw [Nat.mul_assoc 7632] at bound
  unfold tripleWork
  cases online
  · simp only [Bool.false_eq_true,if_false]
    have tri := triangle_work sp s
    rw [Nat.mul_assoc,Nat.mul_comm q] at tri
    have load := triple_load (win_sum I g) I.U (3*I.U)
    omega
  · simp only [if_true]
    have along := probe_work (u:=I.U) (r:=2*q) sp (by rw [Nat.mul_mul_mul_comm]; omega)
    rw [show 8*I.U*(2*q) = 16*(I.U*q) by rw [show 16=8*2 from rfl]; ac_rfl] at along
    have load := triple_load (best_sum I) I.U (3*I.U)
    omega
theorem convolution_work (I : Instance) (hu : 0 < I.U) {C : Nat → Option Int}
    (hc : MaxPlus I C) (n cost T : Nat) :
    ∃ r q, CubeCut I.U r ∧ Cut I.U q ∧ q*q ≤ 12*I.U ∧
      Solves I (Recurrence I (Static3 I (decoded I C) r)) ∧
      tripleWork I (decoded I C) false r n cost T (Best I) ≤
        n + cost + 4*T + 1 + 7680*I.U*q := by
  obtain ⟨r,lo,hi⟩ := cube_cut I.U
  obtain ⟨q,s⟩ := cut_exists I.U
  have hg := decoded_essential hc
  exact ⟨r,q,⟨lo,hi⟩,s,cut_upper hu s,static_triples I hu _ hg _ lo,
    triple_work (decoded_sparse _ _) hg hu ⟨lo,hi⟩ s false n cost T⟩

theorem online_work (I : Instance) (hu : 0 < I.U) (n prep T : Nat) :
    ∃ r q, CubeCut I.U r ∧ Cut I.U q ∧ q*q ≤ 12*I.U ∧
      ∀ F, Recurrence (reduced I) (Online3 (reduced I) F) F →
        tripleWork (reduced I) (seenGraph F) true r n prep T F ≤
          n + prep + 4*T + 1 + 7680*I.U*q := by
  obtain ⟨r,lo,hi⟩ := cube_cut I.U
  obtain ⟨q,s⟩ := cut_exists I.U
  refine ⟨r,q,⟨lo,hi⟩,s,cut_upper hu s,?_⟩
  intro F run
  rw [(online3_iff _ _).mp run,seen_eq]
  have hg : Essential (reduced I) (graph (reduced I) true) :=
    fun _ _ ne b => ⟨b.1,(static_essential _ ne b).2.1,fun _ => b⟩
  exact triple_work (sparse_graph _ _) hg hu ⟨lo,hi⟩ s true n prep T
end
end UK
