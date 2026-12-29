import Knapsack.Cells
namespace UK.Cpp
noncomputable section

-- A push reads a positive earlier cell. The retained-item guard models
-- membership in items, the run chain or an adjacency/marked list.
def Candidate (I : Instance) (d : Cells) (t : Nat) (v : Int) (i : Nat) :=
  (Available I t ∧ v = I.price t ∧ i = t) ∨
  ∃ s w u j, 0 < s ∧ 0 < w ∧ w ≤ s ∧ s+w=t ∧ idx d w = w ∧
    d s = some (u,j) ∧ Scan I.U (idx d) s w ∧ v = u + I.price w ∧ i = max j w

-- The incoming lexicographic max is computed before the strict
-- singleton test. On equal value every nonsingleton beats the singleton.
def Wins (t : Nat) (v : Int) (i : Nat) (u : Int) (j : Nat) :=
  u < v ∨ (u = v ∧ (j = t ∨ (i ≠ t ∧ j ≤ i)))

def Final (I : Instance) (d : Cells) (t : Nat) (v : Int) (i : Nat) :=
  Candidate I d t v i ∧ ∀ u j, Candidate I d t u j → Wins t v i u j

variable {I J : Instance} {d : Cells} {t s i w j : Nat} {x y : Bag} {v u : Int}

theorem unit_valid (a : Available J w) : Valid J (unit w) := by
  intro k hk
  by_cases e : k=w
  · subst k; exact a
  · simp [unit,e] at hk

theorem greatest_add (g : Greatest y j) (w : Nat) :
    Greatest (plus (unit w) y) (max j w) := by
  constructor
  · have pos : 0 < y j := g.1
    rcases Nat.le_total j w with a|a
    · simp [Used,plus,unit,Nat.max_eq_right a]; omega
    · rw [Nat.max_eq_left a]
      unfold Used plus; omega
  · intro k hk
    by_cases e : k = w
    · omega
    simp [Used,plus,unit,e] at hk
    have := g.2 k hk
    omega

theorem at_single (v : Valid J x) (m : wt J x = t) (g : Greatest x t) :
    x = unit t := by
  have := remove_mass v g.1
  exact singleton_of_last g.1 (mass_zero (valid_sub v (del_sub x t)) (by omega))

theorem Past.retained (p : Past J d t) (pos : 0 < w) (lt : w < t) (eq : idx d w = w) :
    Available J w := by
  unfold idx at eq
  cases e : d w with
  | none => simp [e] at eq; omega
  | some a =>
    obtain ⟨v,i⟩ := a
    simp [e] at eq
    subst i
    obtain ⟨x,b,_,_,g⟩ := (p.2 w pos lt v w).mp e
    exact b.1 w g.1

theorem Past.realize (p : Past (reduced I) d t) (c : Candidate I d t v i) :
    (Available I t ∧ v = I.price t ∧ i = t) ∨
    ∃ z, Valid (reduced I) z ∧ wt (reduced I) z = t ∧ val (reduced I) z = v ∧
      Greatest z i ∧ i < t := by
  rcases c with a|⟨s,w,u,j,sp,wp,ws,add,f,e,_,ev,ei⟩
  · exact .inl a
  have keep := p.retained wp (by omega) f
  obtain ⟨y,b,m,r,g⟩ := (p.2 s sp (by omega) u j).mp e
  have l := remove_mass b.1 g.1
  subst i
  refine .inr ⟨plus (unit w) y,valid_add (unit_valid keep) b.1,?_,?_,greatest_add g w,by omega⟩
  · unfold wt at *
    rw [mass_add,mu,if_pos keep.2.1]
    omega
  · unfold val at *
    rw [score_add,su _ _ _ wp,if_pos keep.2.1,r]
    change I.price w + u = v
    omega

theorem Past.generate (p : Past (reduced I) d t) (row : Row (reduced I) t v i) :
    Candidate I d t v i := by
  obtain ⟨x,b,m,r,g⟩ := row
  have cover := online_cover (reduced I) (marked (pairAt (idx d)) I.U) (permanent _ _)
  obtain ⟨w,uw,h⟩ := cover x b (gne g)
  have a := b.1 w uw
  have a' : Available I w := valid_original b.1 w uw
  have mass := remove_mass b.1 uw
  have score := remove_value b.1 uw
  by_cases z : del x w = empty
  · have e := singleton_of_last uw z
    rw [z,show wt (reduced I) empty = 0 from empty_mass _] at mass
    have tw : t = w := by omega
    rw [tw]
    have gi := g.1
    rw [e] at gi
    have eq : i = w := by
      by_cases eq : i = w
      · exact eq
      · simp [Used,unit,eq] at gi
    rw [e,val,su _ _ _ a.1,if_pos a.2.1] at r
    exact .inl ⟨a',r.symm,eq⟩
  have by' := closure b (del_sub x w)
  have pos := poswt by'.1 z
  have wp := a.1
  obtain ⟨j,gj⟩ := greatest_exists by'.1 z
  have f := p.single (closure b (unit_sub uw)) (by omega : w < t)
  have read := (p.read by' gj (by omega)).1
  have allowed := past_scan p by' z (by omega) h
  have ge : w ≤ wt (reduced I) (del x w) := by
    rcases h with e|rep|⟨sq,k,l,act⟩
    · contradiction
    · have := remove_mass by'.1 rep.1; omega
    · rcases act with ⟨e,wk⟩|⟨_,both|cold⟩
      · have := remove_mass by'.1 l.1; omega
      · obtain ⟨s,le,sp,ds⟩ := both.2
        apply Nat.le_of_not_gt
        intro bad
        have deg : degree (pairAt (idx d)) I.U s w ≤ total empty I.U := by
          apply total_boundwise
          intro k _ _
          simp [bit,show ¬ w+k ≤ s by omega,empty]
        rw [total_empty] at deg
        have zero := Nat.eq_zero_of_le_zero deg
        change s ≤ degree (pairAt (idx d)) I.U s w * degree (pairAt (idx d)) I.U s w at ds
        rw [zero] at ds
        omega
      · have := cold.2.1; omega
  refine .inr ⟨_,w,_,j,pos,wp,ge,by omega,f,read,allowed,?_,?_⟩
  · rw [← r,score]; exact Int.add_comm _ _
  · apply greatest_eq g
    have k := greatest_add gj w
    rwa [restore uw] at k
end
end UK.Cpp
