import Knapsack.Triples

/- Online triple registration. The table can be arbitrary: coverage uses
   only canonical entries at strictly smaller weights. -/
namespace UK
noncomputable section
open Classical

def FirstTwo (x : Bag) (a b : Nat) :=
  Least x a ∧ Used x b ∧ a < b ∧ ∀ j, Used x j → j ≠ a → b ≤ j

def registered (F : Table) (s a b c : Nat) :=
  a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ a+b+c ≤ s ∧ F (triple a b c)

-- Degree is counted up to the first crossing. Freezing a list cannot
-- change the time of its first crossing.
def promoted (F : Table) (u t a b : Nat) :=
  ∃ s, 0 < s ∧ s ≤ t ∧ s ≤ (count u (registered F s a b))^3

def hot3 (F : Table) (u : Nat) : Mark := fun t a =>
  ∃ s, 0 < s ∧ s ≤ t ∧ s ≤ (count u (fun b => promoted F u s a b))^3

theorem hot3_permanent (F : Table) (u : Nat) : Permanent (hot3 F u) := by
  rintro s t i st ⟨p,h,e,k⟩
  exact ⟨p,h,by omega,k⟩

def probe (I : Instance) (F : Table) (s a b : Nat) :=
  if degree (seenGraph F) I.U s a < degree (seenGraph F) I.U s b then a else b

def scan3 (F : Table) (u s a b w : Nat) :=
  if promoted F u s a b then
    if hot3 F u s a then hot3 F u s w
    else promoted F u s a w
  else registered F s a b w

def Online3 (I : Instance) (F : Table) : Rule := fun y i =>
  y = empty ∨ Repeat y i ∨
  (Square y ∧ ((∃ j, y = unit j ∧ i < j) ∨
    ∃ a b, FirstTwo y a b ∧
      ((total y I.U = 2 ∧
        let j := probe I F (wt I y) a b
        j+i ≤ wt I y ∧ seenGraph F j i) ∨
       (3 ≤ total y I.U ∧ scan3 F I.U (wt I y) a b i))))

variable {I : Instance} {x : Bag} {F : Table} {a b c : Nat}

theorem front_skip (u : Used x a) (v : Used x b) (l : a < b)
    (low : ∀ j, Used x j → j ≠ a → j ≠ c → b ≤ j)
    (ac : a ≠ c) (bc : b ≠ c) (q : Square x) : FirstTwo (del x c) a b := by
  have bound : ∀ j, Used (del x c) j → j ≠ a → b ≤ j :=
    fun j tj ne => low _ (member_del tj) ne (after_ne q tj)
  refine ⟨⟨used_del u ac,?_⟩,used_del v bc,l,bound⟩
  intro j tj
  by_cases e : j = a
  · omega
  · have := bound _ tj e; omega

theorem triple_mass (h : Valid I (triple a b c)) :
    wt I (triple a b c) = a+b+c := by
  have v : Valid I (duo a b) := valid_sub h (fun _ => Nat.le_add_right _ _)
  have p := pair_mass v
  have le := (h c (by simp [triple,duo,plus,unit])).2.1
  unfold wt at *
  rw [triple,mass_add,mu,if_pos le,p]

def Earlier (I : Instance) (F : Table) (x : Bag) :=
  ∀ y, wt I y < wt I x → Best I y → F y

theorem prior_three (h : Best I x) (past : Earlier I F x)
    (ua : Used x a) (ub : Used x b) (uc : Used x c)
    (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c)
    {s : Nat} (lo : a+b+c ≤ s) (hi : s < wt I x) : registered F s a b c := by
  have z := closure h (triple_sub ua ub uc ab ac bc)
  exact ⟨ab,ac,bc,lo,past _ (by rw [triple_mass z.1]; omega) z⟩

theorem scan3_cases {u s₁ s₂ s₃ : Nat}
    (t : s₃ ≤ s₂) (t' : s₂ ≤ s₁)
    (r1 : registered F s₁ b c a)
    (r2 : registered F s₂ a c b)
    (r3 : registered F s₃ a b c) :
    scan3 F u s₁ b c a ∨ scan3 F u s₂ a c b ∨ scan3 F u s₃ a b c := by
  unfold scan3
  by_cases h3 : promoted F u s₃ a b
  · obtain ⟨s,p,e,k⟩ := h3
    have ab : promoted F u s₂ a b := ⟨s,p,by omega,k⟩
    have ba : promoted F u s₁ b a := by
      refine ⟨s,p,by omega,?_⟩
      have eq : registered F s a b = registered F s b a := by
        funext i
        have swap : triple a b i = triple b a i := by
          funext j; simp only [triple,duo,plus]; omega
        unfold registered
        rw [swap,Nat.add_comm a b]
        apply propext
        constructor
        · rintro ⟨e,g,h,r,v⟩; exact ⟨e.symm,h,g,r,v⟩
        · rintro ⟨e,g,h,r,v⟩; exact ⟨e.symm,h,g,r,v⟩
      rwa [← eq]
    by_cases h1 : promoted F u s₁ b c
    · rw [if_pos h1]
      by_cases hb : hot3 F u s₁ b
      · rw [if_pos hb]
        by_cases ha : hot3 F u s₁ a
        · exact .inl ha
        have cold : ¬ hot3 F u s₂ a := fun z => ha (hot3_permanent F u _ _ _ t' z)
        right; left
        split
        · exact ab
        · exact r2
      · exact .inl (by rwa [if_neg hb])
    · exact .inl (by rwa [if_neg h1])
  · exact .inr (.inr (by rwa [if_neg h3]))

theorem online3_gen (h : Best I x) (ne : x ≠ empty) (past : Earlier I F x) :
    ∃ i, Used x i ∧ Online3 I F (del x i) i := by
  by_cases q : Square x
  case neg =>
    obtain ⟨i,hi,r⟩ := repeated h.1 ne q
    exact ⟨i,hi,.inr (.inl r)⟩
  obtain ⟨a,ua,la⟩ := least_exists h.1 ne
  by_cases z : del x a = empty
  · exact ⟨a,ua,.inl z⟩
  have va := valid_sub h.1 (del_sub x a)
  have qa := square_sub q (del_sub x a)
  obtain ⟨b,ub',lb⟩ := least_exists va z
  have ub := member_del ub'
  have ab := Nat.lt_of_le_of_ne (la b ub) (Ne.symm (after_ne q ub'))
  by_cases z' : del (del x a) b = empty
  · exact ⟨a,ua,.inr (.inr ⟨qa,.inl ⟨b,singleton_of_last ub' z',ab⟩⟩)⟩
  have vab := valid_sub va (del_sub (del x a) b)
  obtain ⟨c,uc',lc⟩ := least_exists vab z'
  have uc := member_del (member_del uc')
  have bc := Nat.lt_of_le_of_ne (lb c (member_del uc')) (Ne.symm (after_ne qa uc'))
  have f1 : FirstTwo (del x a) b c :=
    front_skip ub uc bc (fun j hj jb ja => lc j (used_del (used_del hj ja) jb))
      (by omega) (by omega) q
  have f2 : FirstTwo (del x b) a c :=
    front_skip ua uc (by omega) (fun j hj ja jb => lc j (used_del (used_del hj ja) jb))
      (by omega) (by omega) q
  have f3 : FirstTwo (del x c) a b :=
    front_skip ua ub ab (fun j hj ja _ => lb j (used_del hj ja)) (by omega) (by omega) q
  have ma := remove_mass h.1 ua
  have mb := remove_mass h.1 ub
  have mc := remove_mass h.1 uc
  have mb' := remove_mass va ub'
  have mc' := remove_mass vab uc'
  have pa := (h.1 a ua).1
  have n1 := del_len h.1 ua
  have n2 := del_len h.1 ub
  have n3 := del_len h.1 uc
  have n4 := del_len va ub'
  have n5 := del_len vab uc'
  by_cases three : del (del (del x a) b) c = empty
  · rw [three,total_empty] at n5
    refine ⟨a,ua,.inr (.inr ⟨qa,.inr ⟨b,c,f1,.inl ⟨by omega,?_⟩⟩⟩)⟩
    have prev : ∀ j, Used x j → a < j → j+a ≤ wt I (del x a) → seenGraph F j a := by
      intro j uj aj s
      have pair := pair_best h uj ua (by omega)
      exact ⟨by omega,past _ (by rw [pair_mass pair.1]; omega) pair⟩
    simp only [probe]
    split
    · exact ⟨by omega,prev _ ub ab (by omega)⟩
    · exact ⟨by omega,prev _ uc (by omega) (by omega)⟩
  obtain ⟨d,ud⟩ := exists_used three
  have md := remove_mass (valid_sub vab (del_sub _ _)) ud
  have cd := lc d (member_del ud)
  have nd := nonzero_len (valid_sub vab (del_sub _ _)) three
  have r1 := prior_three h past ub uc ua (by omega) (by omega) (by omega)
    (s:=wt I (del x a)) (by omega) (by omega)
  have r2 := prior_three h past ua uc ub (by omega) (by omega) (by omega)
    (s:=wt I (del x b)) (by omega) (by omega)
  have r3 := prior_three h past ua ub uc (by omega) (by omega) (by omega)
    (s:=wt I (del x c)) (by omega) (by omega)
  rcases scan3_cases (u:=I.U) (by omega) (by omega) r1 r2 r3 with w|w|w
  · exact ⟨a,ua,.inr (.inr ⟨qa,.inr ⟨b,c,f1,.inr ⟨by omega,w⟩⟩⟩)⟩
  · exact ⟨b,ub,.inr (.inr ⟨square_sub q (del_sub x b),.inr ⟨a,c,f2,.inr ⟨by omega,w⟩⟩⟩)⟩
  · exact ⟨c,uc,.inr (.inr ⟨square_sub q (del_sub x c),.inr ⟨a,b,f3,.inr ⟨by omega,w⟩⟩⟩)⟩

theorem online3_iff (I : Instance) (F : Table) :
    Recurrence I (Online3 I F) F ↔ F = Best I := by
  have gen : ∀ x, Best I x → Earlier I F x → Incoming I (Online3 I F) F x := by
    intro x h earlier
    refine ⟨h.1,?_⟩
    by_cases e : x = empty
    · exact .inl e
    obtain ⟨i,u,scan⟩ := online3_gen h e earlier
    have mass := remove_mass h.1 u
    have := (h.1 i u).1
    exact .inr ⟨i,u,earlier _ (by omega) (closure h (del_sub _ _)),scan⟩
  constructor
  · intro run
    have all : ∀ t x, wt I x = t → Best I x → F x := by
      intro t
      induction t using Nat.strongRecOn with
      | ind t ih =>
        intro x e h
        apply (run x).mpr
        exact ⟨gen x h (fun y l => ih _ (by omega) y rfl),fun z hz => h.2 z hz.1⟩
    funext x
    apply propext
    refine ⟨?_,all _ _ rfl⟩
    intro hx
    have h := (run x).mp hx
    obtain ⟨z,bz,e⟩ := exists_best h.1.1
    by_cases eq : x = z
    · exact eq.symm ▸ bz
    rcases linear h.1.1 bz.1 eq with u|u
    · exact False.elim (h.2 z ((run z).mp (all _ z rfl bz)).1 e u)
    · exact False.elim (bz.2 _ h.1.1 e.symm u)
  · intro eq
    subst F
    apply (recurrence_iff (I:=I) (step:=Online3 I (Best I)) ?_ _).mpr rfl
    exact fun _ b ne => online3_gen b ne (fun _ _ v => v)
end
end UK
