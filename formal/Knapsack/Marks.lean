import Knapsack.Incidence
namespace UK
noncomputable section
open Classical

def Hit (g : Adj) (u s i : Nat) :=
  0 < s ∧ s ≤ degree g u s i * degree g u s i

-- A first threshold crossing must occur at an insertion, since the degree
-- is constant between insertions while the threshold increases.
def marked (g : Adj) (u : Nat) : Mark := fun t i =>
  ∃ s, s ≤ min t (2*u) ∧ Hit g u s i

theorem permanent (g : Adj) (u : Nat) : Permanent (marked g u) := by
  rintro s t i st ⟨k,hk,e⟩
  exact ⟨k,by omega,e⟩

def selected (p : Nat → Prop) (d : Bag) : Bag := fun i => if p i then d i else 0
def erase (p : Nat → Prop) (i : Nat) := fun j => p j ∧ j ≠ i

theorem remove_selected {p : Nat → Prop} {i u : Nat} (lo : 0 < i) (hi : i ≤ u)
    (hp : p i) (d : Bag) :
    total (selected p d) u = total (selected (erase p i) d) u + d i := by
  let a := fun j => if j = i then d i else 0
  have sum : total a u = if i ≤ u then d i else 0 := by
    clear hi
    induction u with
    | zero => simp [total,Nat.not_le_of_gt lo]
    | succ n ih =>
      rw [total,ih]
      unfold a
      split <;> split <;> split <;> omega
  have e : selected p d = plus (selected (erase p i) d) a := by
    funext j
    by_cases eq : j = i
    · subst j; simp [selected,erase,plus,a,hp]
    · simp [selected,erase,plus,a,eq]
  rw [e,total_plus,sum,if_pos hi]

theorem selected_le {p : Nat → Prop} {d e : Bag} (le : Sub d e) (u : Nat) :
    total (selected p d) u ≤ total (selected p e) u := by
  apply total_mono
  intro i
  simp only [selected]
  split
  · exact le i
  · omega

theorem selected_all (p : Nat → Prop) (d : Bag) (u : Nat) :
    total (selected p d) u ≤ total d u := by
  apply total_mono
  intro i
  unfold selected; split <;> omega

theorem mark_account {g : Adj} (sp : Sparse g) (u t : Nat) (p : Nat → Prop)
    (valid : ∀ i, 0 < i → i ≤ u → p i → ∃ s, s ≤ t ∧ Hit g u s i) :
    ∃ a, Marks (count u p) a ∧ a ≤ total (selected p (degree g u t)) u := by
  generalize e : count u p = n
  induction n using Nat.strongRecOn generalizing t p with
  | ind n ih =>
    by_cases none : ¬ ∃ i, 0 < i ∧ i ≤ u ∧ p i
    · have h : count u p ≤ total empty u := by
        apply total_boundwise
        intro i lo hi
        have no : ¬p i := fun he => none ⟨i,lo,hi,he⟩
        simp [bit,no,empty]
      rw [total_empty] at h
      rw [show n = 0 by omega]
      exact ⟨0,Marks.nil,Nat.zero_le _⟩
    obtain ⟨j,jlo,jhi,jp⟩ := Classical.byContradiction (fun h => none h)
    obtain ⟨s,st,sj⟩ := valid j jlo jhi jp
    let P := fun l => l ≤ t ∧ ∃ i, 0 < i ∧ i ≤ u ∧ p i ∧ Hit g u l i
    obtain ⟨l,⟨lt,i,lo,hi,pi,hit⟩,mx⟩ :=
      finite_max (fun a b : Nat => a < b) Nat.lt_trans Nat.lt_irrefl id P s
        ⟨st,j,jlo,jhi,jp,sj⟩ (t+1)
    have peel : count u p = count u (erase p i) + 1 := by
      exact remove_selected lo hi pi (fun _ => 1)
    have earlier : ∀ k, 0 < k → k ≤ u → erase p i k → ∃ a, a ≤ l ∧ Hit g u a k := by
      intro k kl kh kp
      obtain ⟨a,atime,ha⟩ := valid k kl kh kp.1
      exact ⟨a,Nat.le_of_not_gt (mx a (by omega) ⟨atime,k,kl,kh,kp.1,ha⟩),ha⟩
    obtain ⟨a,ha,le⟩ := ih (count u (erase p i)) (by omega) l _ earlier rfl
    have h1 := remove_selected lo hi pi (degree g u l)
    have h2 := selected_all p (degree g u l) u
    have h3 := degree_sum sp u l
    have h4 := selected_le (p:=p) (d:=degree g u l) (e:=degree g u t)
      (fun _ => degree_mono lt) u
    have pos : 0 < degree g u l i := by
      have := hit.1
      have h := hit.2
      by_cases eq : degree g u l i = 0
      · rw [eq] at h; omega
      · omega
    rw [← e,peel]
    exact ⟨a+degree g u l i,Marks.add ha pos (by omega : a+degree g u l i ≤ 2*l)
      hit.2,by omega⟩

def onlineScan (g : Adj) (u t i : Nat) :=
  if marked g u t i then count u (marked g u t) else degree g u (min t (2*u)) i

theorem online_scan_ok {g : Adj} (sp : Sparse g) (u t i : Nat) :
    GraphScan u (onlineScan g u t i) := by
  unfold onlineScan
  split
  · obtain ⟨a,h,le⟩ := mark_account sp u (min t (2*u)) (marked g u t) (fun _ _ _ h => h)
    have := selected_all (marked g u t) (degree g u (min t (2*u))) u
    have := degree_sum sp u (min t (2*u))
    exact GraphScan.marked h (by omega)
  · rename_i cold
    by_cases pos : 0 < min t (2*u)
    · exact GraphScan.unmarked (s:=min t (2*u)) (Nat.lt_of_not_ge
        (fun e => cold ⟨_,Nat.le_refl _,pos,e⟩)) (by omega)
    · have e : degree g u (min t (2*u)) i ≤ total empty u := by
        apply total_boundwise
        intro j lo hi
        simp [empty,bit, show ¬ i+j ≤ min t (2*u) by omega]
      rw [total_empty] at e
      rw [Nat.eq_zero_of_le_zero e]
      exact .skip
end
end UK
