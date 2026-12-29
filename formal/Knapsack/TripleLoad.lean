import Knapsack.TripleResults
namespace UK
noncomputable section
open Classical

def grid (u : Nat) (a : Nat → Nat → Nat) := total (fun i => total (a i) u) u
def gridCount (u : Nat) (p : Adj) := grid u (fun i j => bit (p i j))
theorem grid_mono {u : Nat} {a b : Nat → Nat → Nat}
    (h : ∀ i j, 0 < i → i ≤ u → 0 < j → j ≤ u → a i j ≤ b i j) :
    grid u a ≤ grid u b := total_boundwise _ _ fun i lo hi =>
  total_boundwise _ _ fun j l r => h i j lo hi l r

theorem grid_add (u : Nat) (a b : Nat → Nat → Nat) :
    grid u (fun i j => a i j + b i j) = grid u a + grid u b := by
  unfold grid
  have h : ∀ i, total (fun j => a i j + b i j) u = total (a i) u + total (b i) u :=
    fun i => total_plus (a i) (b i) u
  simp only [h]
  exact total_plus _ _ _

theorem scale_total (x : Bag) (u k : Nat) : total (fun i => x i * k) u = total x u * k := by
  induction u with
  | zero => simp [total]
  | succ n ih => rw [total,ih,total,Nat.add_mul]

theorem grid_charge {u k : Nat} {p : Adj} {a : Nat → Nat → Nat}
    (h : ∀ i j, 0 < i → i ≤ u → 0 < j → j ≤ u → p i j → k ≤ a i j) :
    gridCount u p * k ≤ grid u a := by
  unfold gridCount grid
  rw [← scale_total]
  apply total_boundwise
  intro i lo hi
  exact cnt_scale (p:=p i) (fun j l r => h i j lo hi l r)

abbrev Trip := Nat → Nat → Nat → Prop
def UniqueSum (w : Trip) := ∀ a b c i j k, w a b c → w i j k →
  a+b+c = i+j+k → triple a b c = triple i j k

def load3 (w : Trip) (u t a b : Nat) :=
  count u (fun c => w a b c ∧ a+b+c ≤ t)

theorem triple_support {a b c i j k : Nat} (e : triple a b c = triple i j k) :
    (i = a ∨ i = b ∨ i = c) ∧ (j = a ∨ j = b ∨ j = c) := by
  constructor
  · have h := congrFun e i
    unfold triple duo plus unit at h
    split at h <;> split at h <;> split at h <;> simp_all <;> omega
  · have h := congrFun e j
    unfold triple duo plus unit at h
    split at h <;> split at h <;> split at h <;> simp_all <;> omega

theorem load_step (w : Trip) (u t i j : Nat) :
    load3 w u (t+1) i j ≤ load3 w u t i j +
      bit (∃ k, w i j k ∧ i+j+k=t+1) := by
  let z := fun k => bit (w i j k ∧ i+j+k ≤ t)
  by_cases h : ∃ k, w i j k ∧ i+j+k=t+1
  · rw [bit,if_pos h]
    obtain ⟨k,_,e⟩ := h
    apply Nat.le_trans (m:=total (plus z (unit k)) u)
    · apply total_boundwise
      intro l _ _
      by_cases eq : l = k
      · subst l; unfold plus bit; simp [unit]; split <;> omega
      simp only [plus,z,unit,if_neg eq,Nat.add_zero]
      exact bit_mono fun a => ⟨a.1,by have := a.2; omega⟩
    · rw [total_plus]
      exact Nat.add_le_add_left (sum_unit_upper u k) _
  · rw [bit,if_neg h,Nat.add_zero]
    apply cnt_mono
    intro k _ _ a
    have ne : i+j+k ≠ t+1 := fun e => h ⟨k,a.1,e⟩
    exact ⟨a.1,by have := a.2; omega⟩

theorem layer9 {w : Trip} (uniq : UniqueSum w) (u t : Nat) :
    gridCount u (fun i j => ∃ k, w i j k ∧ i+j+k=t) ≤ 9 := by
  let p := fun i => ∃ j k, w i j k ∧ i+j+k=t
  suffices small : count u p ≤ 3 ∧
      ∀ i, count u (fun j => ∃ k, w i j k ∧ i+j+k=t) ≤ 3 by
    apply Nat.le_trans (m:=total (fun i => bit (p i) * 3) u)
    · apply total_boundwise
      intro i _ _
      by_cases pi : p i
      · simp only [bit,if_pos pi,Nat.one_mul]
        exact small.2 i
      · have z : count u (fun j => ∃ k, w i j k ∧ i+j+k=t) ≤ total empty u := by
          apply total_boundwise
          intro j _ _
          have no : ¬ ∃ k, w i j k ∧ i+j+k=t := fun h => pi ⟨j,h⟩
          simp [bit,no,empty]
        rw [total_empty] at z
        exact Nat.le_trans z (Nat.zero_le _)
    · rw [scale_total]
      exact Nat.mul_le_mul_right 3 small.1
  obtain ⟨g,le,cover⟩ : ∃ g : Bag, total g u ≤ 3 ∧
      ∀ i j k, w i j k → i+j+k=t → 1 ≤ g i ∧ 1 ≤ g j := by
    by_cases ex : ∃ a b c, w a b c ∧ a+b+c=t
    · obtain ⟨a,b,c,h,s⟩ := ex
      refine ⟨plus (unit a) (plus (unit b) (unit c)),?_,?_⟩
      · rw [total_plus,total_plus]
        have ha := sum_unit_upper u a
        have hb := sum_unit_upper u b
        have hc := sum_unit_upper u c
        omega
      · intro i j k v e
        have z := triple_support (uniq a b c i j k h v (s.trans e.symm))
        constructor <;> unfold plus unit <;> split <;> split <;> split <;> omega
    exact ⟨empty,by simp [total_empty],fun i j k h e => False.elim (ex ⟨i,j,k,h,e⟩)⟩
  constructor
  · apply Nat.le_trans _ le
    apply total_boundwise
    intro i _ _
    unfold bit
    split
    · rename_i h; obtain ⟨j,k,v,e⟩ := h; exact (cover i j k v e).1
    · omega
  · intro i
    apply Nat.le_trans _ le
    apply total_boundwise
    intro j _ _
    unfold bit
    split
    · rename_i h; obtain ⟨k,v,e⟩ := h; exact (cover i j k v e).2
    · omega

theorem triple_load {w : Trip} (h : UniqueSum w) (u t : Nat) :
    grid u (load3 w u t) ≤ 9*t := by
  induction t with
  | zero =>
    apply Nat.le_trans (m:=total empty u)
    · apply total_boundwise
      intro i hi _
      have e : load3 w u 0 i = empty := by
        funext j
        unfold load3 count
        have no : ∀ k, ¬ (w i j k ∧ i+j+k ≤ 0) := fun _ => by omega
        simp only [bit,if_neg (no _)]
        exact total_empty u
      rw [e,total_empty]
      exact Nat.le_refl _
    · simp [total_empty]
  | succ t ih =>
    let f := fun i j => bit (∃ k, w i j k ∧ i+j+k=t+1)
    apply Nat.le_trans (m:=grid u (fun i j => load3 w u t i j + f i j))
    · exact grid_mono fun i j _ _ _ _ => load_step _ _ _ _ _
    rw [grid_add,Nat.mul_succ]
    exact Nat.add_le_add ih (layer9 h u (t+1))

theorem win_sum (I : Instance) (g : Adj) : UniqueSum (fun i j k => Winner I g (triple i j k)) := by
  intro a b c i j k h v e
  exact win_unique h v ((triple_mass h.1.1).trans (e.trans (triple_mass v.1.1).symm))

def winning3 (F : Table) : Trip := fun a b c => a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ F (triple a b c)
theorem best_sum (I : Instance) : UniqueSum (winning3 (Best I)) := by
  rintro a b c i j k ⟨_,_,_,h⟩ ⟨_,_,_,v⟩ e
  exact unique h v ((triple_mass h.1).trans (e.trans (triple_mass v.1).symm))
end
end UK
