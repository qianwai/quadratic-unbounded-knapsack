import Knapsack.Pointers

namespace UK.Cpp
variable {I : Instance} {x y : Bag} {f : Nat → Nat} {k : Nat}

-- The pointer is a capacity of a whole suffix, not just a weight.
structure Peak (x y : Bag) (k : Nat) : Prop where
  head : Greatest y k
  low : ∀ j, j ≤ k → y j = x j
  dom : ∀ j, x j ≤ x k
  tie : ∀ j, x j = x k → j ≤ k

theorem Peak.pos (p : Peak x y k) : Used x k := by
  have u := p.head.1
  unfold Used at *
  rwa [p.low _ (Nat.le_refl _)] at u

theorem picked (ok : Settled I f) (b : Best I x) (ne : x ≠ empty) :
    ∃ y k, Best I y ∧ Peak x y k ∧ ptr f (wt I x) = wt I y ∧ wt I y ≤ wt I x := by
  generalize eq : wt I x = s
  induction s using Nat.strongRecOn generalizing x with
  | ind s ih =>
    obtain ⟨i,g⟩ := greatest_exists b.1 ne
    obtain ⟨_,j,lt⟩ := jump_eq ok b g
    have ci := cnt_eq ok b g
    have br := closure b (rest_sub x i)
    have hi := g.1
    unfold Used at hi
    rw [← eq,ptr,dif_pos (by omega),j,ci]
    by_cases z : rest x i = empty
    · have zero : wt I (rest x i) = 0 := by rw [z]; exact empty_mass _
      simp only [zero,show ptr f 0 = 0 by rw [ptr,dif_neg (by omega)],
        show cnt f 0 = 0 by rw [cnt,if_pos rfl],Nat.zero_le,if_true]
      refine ⟨x,i,b,⟨g,fun _ _ => rfl,?_,?_⟩,rfl,Nat.le_refl _⟩
      · intro j
        by_cases e : j = i
        · subst j; omega
        have := congrFun z j
        simp [rest,e,empty] at this
        omega
      · intro j e; exact g.2 j (by unfold Used; omega)
    obtain ⟨y,k,by',peak,p,l⟩ := ih _ (by omega) br z rfl
    have ki := smaller g peak.pos
    have cy := cnt_eq ok by' peak.head
    rw [peak.low _ (Nat.le_refl _)] at cy
    have ke : rest x i k = x k := if_neg (by omega : k ≠ i)
    simp only [p,cy,ke]
    have dom : ∀ j, j ≠ i → x j ≤ x k := by
      intro a e
      have d := peak.dom a
      rwa [ke,show rest x i a = x a from if_neg e] at d
    split
    · refine ⟨x,i,b,⟨g,fun _ _ => rfl,?_,?_⟩,rfl,Nat.le_refl _⟩
      · intro a
        by_cases e : a = i
        · subst a; omega
        · have := dom a e; omega
      · intro a e; exact g.2 a (by unfold Used; omega)
    · refine ⟨y,k,by',⟨peak.head,?_,?_,?_⟩,rfl,by omega⟩
      · intro a le; rw [peak.low a le]; exact if_neg (by omega : a ≠ i)
      · intro a
        by_cases e : a = i
        · subst a; omega
        exact dom a e
      · intro a e
        apply peak.tie
        rw [ke,show rest x i a = x a from if_neg (by intro eq; subst a; omega)]
        exact e

def Eligible (x : Bag) (limit i : Nat) :=
  Used x i ∧ limit ≤ x i ∧ ∀ j, j < i → x j ≤ x i

theorem eligible_split (p : Peak x y k) (l w : Nat) (h : l ≤ x k) :
    Eligible x l w ↔ w = k ∨ Eligible (rest y k) l w := by
  have e : ∀ j, j < k → rest y k j = x j :=
    fun j lt => (show rest y k j = y j from if_neg (by omega : j ≠ k)).trans
      (p.low j (by omega))
  constructor
  · rintro ⟨u,b,d⟩
    have wk : w ≤ k := by
      apply Nat.le_of_not_gt
      intro gt
      have := d _ gt
      exact Nat.not_le_of_lt gt (p.tie _ (Nat.le_antisymm (p.dom _) this))
    by_cases eq : w = k
    · exact .inl eq
    right
    unfold Eligible Used
    rw [e w (by omega)]
    exact ⟨u,b,fun j lt => by rw [e j (by omega)]; exact d _ lt⟩
  · rintro (eq|⟨u,b,d⟩)
    · subst w; exact ⟨p.pos,h,fun j _ => p.dom j⟩
    have lt := smaller p.head u
    unfold Used at u
    rw [e w lt] at u b d
    exact ⟨u,b,fun j jw => by have := d j jw; rwa [e _ (by omega)] at this⟩

theorem visits_exact (ok : Settled I f) (b : Best I x) (limit w : Nat) :
    w ∈ visit f limit (wt I x) ↔ Eligible x limit w := by
  generalize eq : wt I x = s
  induction s using Nat.strongRecOn generalizing x with
  | ind s ih =>
    by_cases z : x = empty
    · subst x
      have e : s = 0 := eq.symm.trans (empty_mass _)
      rw [e,visit]
      simp [Eligible,Used,empty]
    obtain ⟨y,k,by',pk,p,le⟩ := picked ok b z
    obtain ⟨fk,j,lt⟩ := jump_eq ok by' pk.head
    have cy := cnt_eq ok by' pk.head
    rw [pk.low _ (Nat.le_refl _)] at cy
    have pos : 0 < wt I y := by omega
    rw [← eq,visit]
    simp only [p,fk,j,cy]
    by_cases a : limit ≤ x k
    · rw [dif_pos ⟨pos,a,by omega⟩,List.mem_cons,
        ih _ (by omega) (closure by' (rest_sub y k)) rfl,eligible_split pk limit w a]
    · rw [dif_neg (by omega)]
      simp only [List.not_mem_nil,false_iff]
      exact fun e => a (Nat.le_trans e.2.1 (pk.dom _))

def loop (f : Nat → Nat) (s : Nat) := visit f (cnt f (ptr f s) - 1) s

theorem loop_iff (ok : Settled I f) (b : Best I x) (ne : x ≠ empty) (w : Nat) :
    w ∈ loop f (wt I x) ↔ Repeat x w := by
  obtain ⟨y,k,by',pk,p,_⟩ := picked ok b ne
  rw [loop,visits_exact ok b,p,cnt_eq ok by' pk.head,pk.low _ (Nat.le_refl _)]
  exact ⟨fun h => ⟨h.1,fun j => by have := pk.dom j; have := h.2.1; omega,h.2.2⟩,
    fun h => ⟨h.1,by have := h.2.1 k; omega,h.2.2⟩⟩

theorem branch_square (ok : Settled I f) (b : Best I x) (ne : x ≠ empty) :
    cnt f (ptr f (wt I x)) ≤ 1 ↔ Square x := by
  obtain ⟨y,k,by',pk,p,_⟩ := picked ok b ne
  rw [p,cnt_eq ok by' pk.head,pk.low _ (Nat.le_refl _)]
  exact ⟨fun a j => Nat.le_trans (pk.dom _) a,fun a => a k⟩
theorem descending (ok : Settled I f) (b : Best I x) (limit : Nat) :
    (visit f limit (wt I x)).Pairwise (fun i j => j < i) := by
  generalize eq : wt I x = s
  induction s using Nat.strongRecOn generalizing x with
  | ind s ih =>
    by_cases z : x = empty
    · subst x
      have e : s = 0 := eq.symm.trans (empty_mass _)
      rw [e,visit]; simp
    obtain ⟨y,k,by',pk,p,le⟩ := picked ok b z
    obtain ⟨fk,j,lt⟩ := jump_eq ok by' pk.head
    rw [← eq,visit]
    simp only [p,fk,j]
    split
    · have r := closure by' (rest_sub y k)
      rw [List.pairwise_cons]
      exact ⟨fun w mem => smaller pk.head ((visits_exact ok r limit w).mp mem).1,
        ih _ (by omega) r rfl⟩
    · exact .nil

theorem least_of_last (ok : Settled I f) (b : Best I x) (ne : x ≠ empty)
    (sq : Square x) (xs : List Nat) (w : Nat) (last : loop f (wt I x) = xs ++ [w]) :
    Least x w := by
  have mem : ∀ j, j ∈ xs ++ [w] ↔ Used x j := by
    intro j
    rw [← last,loop_iff ok b ne]
    exact ⟨fun h => h.1,fun h => ⟨h,fun i => by have := sq i; omega,
      fun i _ => by have := sq i; unfold Used at h; omega⟩⟩
  have dec : (loop f (wt I x)).Pairwise (fun i j => j < i) := descending ok b _
  rw [last,List.pairwise_append] at dec
  refine ⟨(mem _).mp (by simp),?_⟩
  intro j uj
  have u := (mem j).mpr uj
  simp only [List.mem_append,List.mem_singleton] at u
  rcases u with a|a
  · exact Nat.le_of_lt (dec.2.2 _ a w (by simp))
  · omega
end UK.Cpp
