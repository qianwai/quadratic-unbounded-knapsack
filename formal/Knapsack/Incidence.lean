import Knapsack.Cost
namespace UK
noncomputable section
open Classical

def bit (p : Prop) : Nat := if p then 1 else 0
def count (u : Nat) (p : Nat → Prop) := total (fun i => bit (p i)) u

theorem total_boundwise {n : Nat} (a b : Bag) (le : ∀ i, 0 < i → i ≤ n → a i ≤ b i) :
    total a n ≤ total b n := by
  induction n with
  | zero => exact Nat.le_refl _
  | succ n ih =>
    exact Nat.add_le_add (ih (fun i hi l => le i hi (by omega))) (le _ (by omega) (by omega))

theorem total_plus (x y : Bag) (u : Nat) :
    total (plus x y) u = total x u + total y u := by
  induction u with
  | zero => rfl
  | succ n ih => simp only [total,ih,plus]; omega

theorem total_one (u i : Nat) : total (unit i) u = if 0 < i ∧ i ≤ u then 1 else 0 := by
  induction u with
  | zero => simp [total]; split <;> omega
  | succ n ih =>
    rw [total,ih]; unfold unit
    split <;> split <;> split <;> omega

theorem sum_unit_upper (u i : Nat) : total (unit i) u ≤ 1 := by
  rw [total_one]; split <;> omega

theorem total_empty (n : Nat) : total empty n = 0 := by
  induction n <;> simp_all [total,empty]

theorem bit_mono {p q : Prop} (h : p → q) : bit p ≤ bit q := by
  unfold bit
  split <;> split <;> simp_all

theorem cnt_mono {p q : Nat → Prop} {u : Nat} (h : ∀ i, 0 < i → i ≤ u → p i → q i) :
    count u p ≤ count u q :=
  total_boundwise _ _ (fun i lo hi => bit_mono (h i lo hi))

theorem cnt_scale {p : Nat → Prop} {u d : Nat} {g : Bag}
    (h : ∀ i, 0 < i → i ≤ u → p i → d ≤ g i) :
    count u p * d ≤ total g u := by
  induction u with
  | zero => simp [count,total]
  | succ n ih =>
    have a := ih (fun i hi le => h i hi (by omega))
    unfold count at *
    rw [total, Nat.add_mul,total]
    apply Nat.add_le_add a
    unfold bit
    split
    · simpa using h (n+1) (by omega) (by omega) (by assumption)
    · simp

theorem pair_eq {a b i j : Nat} (h : plus (unit i) (unit j) = plus (unit a) (unit b)) :
    i = a ∨ i = b := by
  by_cases e : i = a
  · exact .inl e
  by_cases f : i = b
  · exact .inr f
  have := congrFun h i
  simp [plus,unit,e,f] at this

abbrev Adj := Nat → Nat → Prop
def Sparse (g : Adj) := ∀ a b i j, g a b → g i j → a+b=i+j → i=a ∨ i=b
def graph (I : Instance) (online : Bool) : Adj := fun i j =>
  Valid I (plus (unit i) (unit j)) ∧ Edge I i j ∧
    (online = true → Best I (plus (unit i) (unit j)))

theorem pair_mass {I : Instance} {i j : Nat} (h : Valid I (plus (unit i) (unit j))) :
    wt I (plus (unit i) (unit j)) = i+j :=
  pair_time h (by simp [Used,plus,unit]; omega) (by simp [Used,plus,unit])

theorem sparse_graph (I : Instance) (online : Bool) : Sparse (graph I online) := by
  intro a b i j hab hij e
  apply pair_eq (j:=j)
  apply Classical.byContradiction
  intro ne
  rcases linear hij.1 hab.1 ne with u|u
  · exact hij.2.1.2 a b hab.2.1.1 hab.1 ((pair_mass hab.1).trans e) u
  · exact hab.2.1.2 i j hij.2.1.1 hij.1 ((pair_mass hij.1).trans e.symm) u

def degree (g : Adj) (u s i : Nat) := count u (fun j => g i j ∧ i+j ≤ s)

theorem degree_mono {g : Adj} {u s t i : Nat} (h : s ≤ t) :
    degree g u s i ≤ degree g u t i :=
  cnt_mono (fun _ _ _ f => ⟨f.1,Nat.le_trans f.2 h⟩)

theorem degree_sum {g : Adj} (hg : Sparse g) (u s : Nat) :
    total (degree g u s) u ≤ 2*s := by
  induction s with
  | zero =>
    have hi : total (degree g u 0) u ≤ total empty u := by
      apply total_boundwise
      intro i lo _
      have e : degree g u 0 i ≤ total empty u := by
        apply total_boundwise
        intro j _ _
        simp [bit,empty,show ¬i+j ≤ 0 by omega]
      rw [total_empty] at e
      exact e
    rw [total_empty] at hi
    exact hi
  | succ s ih =>
    have endpoints : ∃ a b, ∀ i j, g i j → i+j=s+1 → i=a ∨ i=b := by
      by_cases h : ∃ a b, g a b ∧ a+b=s+1
      · obtain ⟨a,b,edge,e⟩ := h
        exact ⟨a,b,fun i j p q => hg a b i j edge p (e.trans q.symm)⟩
      exact ⟨0,0,fun i j p q => False.elim (h ⟨i,j,p,q⟩)⟩
    obtain ⟨a,b,ends⟩ := endpoints
    let bump := plus (unit a) (unit b)
    have aux : total (degree g u (s+1)) u ≤ total (plus (degree g u s) bump) u := by
      apply total_boundwise
      intro i _ _
      change degree g u (s+1) i ≤ degree g u s i + bump i
      by_cases h : ∃ j, g i j ∧ i+j=s+1
      · obtain ⟨j,e,q⟩ := h
        have step : degree g u (s+1) i ≤
            total (plus (fun k => bit (g i k ∧ i+k ≤ s)) (unit j)) u := by
          apply total_boundwise
          intro k _ _
          simp only [plus,unit,bit]
          by_cases ek : g i k
          · simp only [ek,true_and]; split <;> split <;> split <;> omega
          · simp [ek]
        rw [total_plus] at step
        have ge : 1 ≤ bump i := by
          unfold bump plus unit
          rcases ends i j e q with w|w <;> simp [w]
        exact Nat.le_trans step (Nat.add_le_add (Nat.le_refl _) (Nat.le_trans (sum_unit_upper u j) ge))
      · exact Nat.le_trans (cnt_mono (q:=fun j => g i j ∧ i+j ≤ s)
          (p:=fun j => g i j ∧ i+j ≤ s+1) (u:=u) (by
            intro j _ _ hj
            have ne : i+j ≠ s+1 := fun e => h ⟨j,hj.1,e⟩
            exact ⟨hj.1,by omega⟩)) (Nat.le_add_right _ _)
    unfold bump at aux
    rw [total_plus,total_plus] at aux
    have := sum_unit_upper u a
    have := sum_unit_upper u b
    omega
end
end UK
