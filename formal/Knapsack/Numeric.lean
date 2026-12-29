import Knapsack.Push
namespace UK.Cpp
noncomputable section
open Classical

variable {I J : Instance} {d : Cells} {t i j T : Nat} {x : Bag} {v u : Int}

theorem row_exists (p : 0 < t) (h : Valid J x) (e : wt J x = t) :
    ∃ v i, Row J t v i := by
  obtain ⟨y,b,m⟩ := exists_best h
  have n : y ≠ empty := by
    intro z
    rw [z,show wt J empty = 0 from empty_mass _] at m
    omega
  obtain ⟨i,g⟩ := greatest_exists b.1 n
  exact ⟨_,i,y,b,m.trans e,rfl,g⟩

theorem Row.unique (r : Row J t v i) (r' : Row J t u j) : v = u ∧ i = j := by
  obtain ⟨x,b,m,s,g⟩ := r
  obtain ⟨y,c,n,f,h⟩ := r'
  have e := UK.unique b c (m.trans n.symm)
  subst y
  exact ⟨s.symm.trans f,greatest_eq g h⟩

theorem Row.best (r : Row (reduced I) t v i) :
    ∀ z, Valid I z → wt I z = t → val I z ≤ v := by
  obtain ⟨x,b,m,s,g⟩ := r
  intro z h e
  obtain ⟨y,c,n,a⟩ := retention h
  have eq : wt (reduced I) y = wt (reduced I) x := n.trans (e.trans m.symm)
  rw [← s]
  have h' := optimal b c eq
  rw [val_reduced I y] at h'
  exact Int.le_trans a h'

theorem Past.wins (p : Past (reduced I) d t) (r : Row (reduced I) t v i) :
    Final I d t v i := by
  refine ⟨p.generate r,?_⟩
  intro u j c
  rcases p.realize c with ⟨a,e,eq⟩|⟨y,h,m,k,f,lt⟩
  · have z := r.best _ (unit_valid a) (by simp [wt,mu,a.2.1])
    rw [val,su _ _ _ a.1,if_pos a.2.1] at z
    unfold Wins; omega
  obtain ⟨x,b,n,s,g⟩ := r
  have e := m.trans n.symm
  have le := optimal b h e
  by_cases l : u < v
  · exact .inl l
  have eq : u = v := by omega
  refine .inr ⟨eq,.inr ⟨?_,?_⟩⟩
  · intro it
    subst i
    have a := at_single b.1 n g
    have singleton := (b.1 t g.1).2.2.2
    have ne : y ≠ unit t := by
      intro he
      have z := f.1
      rw [he] at z
      simp [Used,unit,show j ≠ t by omega] at z
    have smaller := lighter (valid_original h) m ne
    have strict := singleton y (valid_original h) m smaller
    have pos := (b.1 t g.1).1
    have bound := (b.1 t g.1).2.1
    rw [a,val,su _ _ _ pos,if_pos bound] at s
    change I.price t = v at s
    rw [val_reduced] at k
    omega
  · apply Nat.le_of_not_gt
    intro gt
    have := compact b h e g f (.inr ⟨by omega,by omega⟩)
    omega

theorem final_iff (p : Past (reduced I) d t) (pos : 0 < t) :
    Final I d t v i ↔ Row (reduced I) t v i := by
  refine ⟨?_,p.wins⟩
  intro h
  have ex : ∃ u j, Row (reduced I) t u j := by
    rcases p.realize h.1 with ⟨a,_,_⟩|⟨y,c,m,_⟩
    · obtain ⟨z,hz,mz,_⟩ := replace_weight I t a.1 a.2.1 a.2.2
      exact row_exists pos hz mz
    · exact row_exists pos c m
  obtain ⟨u,j,r⟩ := ex
  have hy := p.wins r
  have a := hy.2 _ _ h.1
  have b := h.2 _ _ hy.1
  unfold Wins at a b
  rw [show v = u by omega,show i = j by omega]
  exact r

-- Finite table equations. Forward in-place pushes are grouped by target.
def Pass (I : Instance) (T : Nat) (d : Cells) :=
  d 0 = some (0,0) ∧ ∀ t, 0 < t → t ≤ T → ∀ v i, d t = some (v,i) ↔ Final I d t v i

theorem pass_iff (I : Instance) (T : Nat) (d : Cells) :
    Pass I T d ↔ d 0 = some (0,0) ∧ ∀ t, 0 < t → t ≤ T → Good (reduced I) d t := by
  constructor
  · rintro ⟨z,h⟩
    refine ⟨z,?_⟩
    intro t
    induction t using Nat.strongRecOn with
    | ind t ih =>
      intro pos le v i
      have p : Past (reduced I) d t := ⟨z,fun s a l => ih s l a (by omega)⟩
      exact (h t pos le v i).trans (final_iff p pos)
  · rintro ⟨z,h⟩
    refine ⟨z,?_⟩
    intro t pos le v i
    have p : Past (reduced I) d t := ⟨z,fun s a l => h s a (by omega)⟩
    exact (h t pos le v i).trans (final_iff p pos).symm

theorem pass_exists (I : Instance) (T : Nat) : ∃ d, Pass I T d := by
  let r := fun t (p : Int × Nat) => Row (reduced I) t p.1 p.2
  let d : Cells := fun t => if t = 0 then some (0,0)
    else if h : ∃ p, r t p then some h.choose else none
  refine ⟨d,(pass_iff I T d).mpr ⟨by simp [d],?_⟩⟩
  intro t pos _ v i
  simp only [d,if_neg (Nat.ne_of_gt pos)]
  split
  · rename_i h
    have e : Row (reduced I) t h.choose.1 h.choose.2 := h.choose_spec
    constructor
    · intro he
      have hp := Option.some.inj he
      rw [hp] at e
      exact e
    · intro h'
      have a := e.unique h'
      exact congrArg some (Prod.ext a.1 a.2)
  · rename_i h
    exact ⟨by simp,fun z => False.elim (h ⟨(v,i),z⟩)⟩

def Output (I : Instance) (T : Nat) (d : Cells) :=
  d 0 = some (0,0) ∧ ∀ t, 0 < t → t ≤ T →
    (d t = none ↔ ¬ ∃ x, Valid I x ∧ wt I x = t) ∧
    ∀ v i, d t = some (v,i) →
      (∀ z, Valid I z → wt I z = t → val I z ≤ v) ∧
      (∃ x, Valid I x ∧ wt I x = t ∧ val I x = v) ∧
      Available I i ∧ i ≤ t ∧ ∃ u j, d (t-i) = some (u,j) ∧ v = I.price i + u

theorem numeric_correct (I : Instance) (T : Nat) :
    (∃ d, Pass I T d) ∧ ∀ d, Pass I T d → Output I T d := by
  refine ⟨pass_exists I T,?_⟩
  intro d run
  obtain ⟨zero,h⟩ := (pass_iff _ _ _).mp run
  refine ⟨zero,?_⟩
  intro t pos le
  have rt := h t pos le
  constructor
  · constructor
    · rintro miss ⟨x,v,m⟩
      obtain ⟨y,w,e,_⟩ := retention v
      obtain ⟨u,j,row⟩ := row_exists pos w (e.trans m)
      have some := (rt _ _).mpr row
      simp [miss] at some
    · intro no
      cases eq : d t with
      | none => rfl
      | some z =>
        obtain ⟨v,i⟩ := z
        obtain ⟨x,b,m,_⟩ := (rt v i).mp eq
        exact False.elim (no ⟨x,valid_original b.1,m⟩)
  intro v i e
  have row := (rt _ _).mp e
  refine ⟨row.best,?_⟩
  obtain ⟨x,b,m,s,g⟩ := row
  have a := valid_original b.1
  have ip := (a i g.1).1
  have mass := remove_mass b.1 g.1
  have score := remove_value b.1 g.1
  refine ⟨⟨x,a,m,(val_reduced I x).symm.trans s⟩,a i g.1,by omega,?_⟩
  have eq : t-i = wt (reduced I) (del x i) := by omega
  rw [eq,← s,score]
  by_cases z : del x i = empty
  · rw [z,show wt (reduced I) empty = 0 from empty_mass _]
    refine ⟨0,0,zero,?_⟩
    have aux : ∀ k, UK.score (reduced I) empty k = 0 := by
      intro k; induction k <;> simp_all only [UK.score,empty,Int.natCast_zero,Int.mul_zero,Int.add_zero]
    rw [val,aux]; rfl
  · have c := closure b (del_sub x i)
    obtain ⟨j,gj⟩ := greatest_exists c.1 z
    exact ⟨_,j,(h _ (poswt c.1 z) (by omega) _ _).mpr ⟨_,c,rfl,rfl,gj⟩,rfl⟩
end
end UK.Cpp
