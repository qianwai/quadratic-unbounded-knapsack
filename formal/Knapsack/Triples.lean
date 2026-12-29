import Knapsack.Convolution
/- Static triangles, including those found by one masked convolution.
   Work with ordered edge endpoints so a choice of light edge can be arbitrary. -/
namespace UK
noncomputable section
open Classical
variable {I : Instance} {x y : Bag} {a b c i j r : Nat} {g : Adj}

def triple (a b c : Nat) := plus (duo a b) (unit c)
theorem triple_sub (ha : Used x a) (hb : Used x b) (hc : Used x c)
    (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) : Sub (triple a b c) x := by
  intro w
  unfold triple duo plus unit
  unfold Used at *
  split <;> split <;> split <;> subst_vars <;> omega

theorem member_del (h : Used (del x a) b) : Used x b :=
  Nat.lt_of_lt_of_le h (del_sub _ _ _)

theorem del_len (v : Valid I x) (u : Used x i) :
    total x I.U = total (del x i) I.U + 1 := by
  have e := total_plus (unit i) (del x i) I.U
  rw [restore u,total_one,if_pos ⟨(v i u).1,(v i u).2.1⟩] at e
  omega

theorem nonzero_len (v : Valid I x) (h : x ≠ empty) : 0 < total x I.U := by
  obtain ⟨i,u⟩ := exists_used h
  have := del_len v u
  omega

theorem len_nonzero (h : 0 < total x i) : x ≠ empty := by
  intro e
  rw [e,total_empty] at h
  omega

theorem singleton_of_last (u : Used x i) (h : del x i = empty) : x = unit i := by
  have z := restore u
  rw [h] at z
  rw [← z]
  funext w; simp [plus,empty]

theorem cube_cut (u : Nat) : ∃ r, 4*u < r^3 ∧ (r-1)^3 ≤ 4*u := by
  have pos : 4*u < (4*u+1)^3 := by
    rw [Nat.pow_succ]
    exact Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_mul_of_pos_left _ (Nat.pow_pos (Nat.succ_pos _)))
  obtain ⟨r,p,m⟩ := finite_max (fun a b : Nat => b < a) (fun a b => Nat.lt_trans b a)
    Nat.lt_irrefl id (fun i => 4*u < i^3) _ pos (4*u+2)
  have hi : r ≤ 4*u+1 := Nat.le_of_not_gt (m _ (Nat.lt_succ_self _) pos)
  have nz : r ≠ 0 := by intro e; subst r; simp at p
  exact ⟨r,p,Nat.le_of_not_gt (fun t => m (r-1) (by omega) t (by simp; omega))⟩

theorem gap4 (u r : Nat) (h : 4*u < r^3) : u*(4*r)+1 < (r+1)^4 := by
  have p : 0 < r := by cases r <;> simp_all
  have e := Nat.mul_lt_mul_of_pos_right h p
  rw [Nat.mul_left_comm u 4, ← Nat.mul_assoc 4 u]
  simp only [Nat.pow_succ,Nat.pow_zero,Nat.one_mul,Nat.add_mul,Nat.mul_add,Nat.mul_one] at *
  omega

theorem three_frequent (h : Best I x) (cut : 4*I.U < r^3) :
    total (hot x r) I.U ≤ 3 := by
  have k := capped h r 4 (gap4 _ _ cut)
  have ch := charge x r I.U
  exact Nat.le_of_not_gt fun p => Nat.not_le_of_lt k
    (Nat.le_trans (Nat.mul_le_mul_right r p) ch)

theorem late_four (h : Best I x) (cut : 4*I.U < r^3)
    (hu : 0 < I.U) (s : I.U*(4*r) ≤ wt I x) : ∃ i, r < x i := by
  apply Classical.byContradiction
  intro bad
  have eq : cap x r = x := funext fun j => Nat.min_eq_left
    (Nat.le_of_not_gt fun e => bad ⟨j,e⟩)
  have t := capped h r 4 (gap4 _ _ cut)
  rw [eq] at t
  exact Nat.not_le_of_lt (Nat.mul_lt_mul_of_pos_left t hu) (Nat.le_trans s (total_bound _ _))

def Triangle (I : Instance) (g : Adj) (z : Bag) :=
  Valid I z ∧ ∃ a b c, z = triple a b c ∧ a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ g a b ∧ g a c ∧ g b c
def Winner (I : Instance) (g : Adj) (z : Bag) :=
  Triangle I g z ∧ ∀ y, Triangle I g y → wt I y = wt I z → ¬ Improves I z y

theorem win_unique (hx : Winner I g x) (hy : Winner I g y)
    (eq : wt I x = wt I y) : x = y := by
  apply Classical.byContradiction
  intro ne
  rcases linear hx.1.1 hy.1.1 ne with p|p
  · exact hx.2 _ hy.1 eq.symm p
  · exact hy.2 _ hx.1 eq p

theorem win_triple (hg : Essential I g) (h : Best I x)
    (ha : Used x a) (hb : Used x b) (hc : Used x c)
    (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) : Winner I g (triple a b c) := by
  have t := closure h (triple_sub ha hb hc ab ac bc)
  exact ⟨⟨t.1,a,b,c,rfl,ab,ac,bc,hg ab (pair_best h ha hb ab),
    hg ac (pair_best h ha hc ac),hg bc (pair_best h hb hc bc)⟩,fun y hy => t.2 y hy.1⟩

def heavy (I : Instance) (g : Adj) (r : Nat) : Adj := fun a b =>
  g a b ∧ r < count I.U (fun c => Winner I g (triple a b c))
def Light (I : Instance) (g : Adj) (r : Nat) (x : Bag) (p : Nat × Nat) :=
  Used x p.1 ∧ Used x p.2 ∧ p.1 ≠ p.2 ∧ ¬ heavy I g r p.1 p.2

def extend3 (I : Instance) (g : Adj) (r : Nat) (y : Bag) (i : Nat) : Prop :=
  if h : ∃ p, Light I g r y p then
    Winner I g (triple h.choose.1 h.choose.2 i)
  else ∃ j, Greatest y j ∧ heavy I g r j i ∧
    rank (heavy I g r) I.U j < rank (heavy I g r) I.U i

def Static3 (I : Instance) (g : Adj) (r : Nat) : Rule := fun y i =>
  y = empty ∨ (Used y i ∧ (wt I y < I.U*(4*r) ∨ r ≤ y i)) ∨
  (wt I y < I.U*(4*r) ∧ Square y ∧
    ((total y I.U = 1 ∧ ∃ j, Greatest y j ∧ g j i ∧ rank g I.U j < rank g I.U i) ∨
     (2 ≤ total y I.U ∧ extend3 I g r y i)))

theorem static3_cover (hg : Essential I g) (hu : 0 < I.U) (cut : 4*I.U < r^3) :
    Covers I (Static3 I g r) := by
  intro x h ne
  have rp : 0 < r := by cases r <;> simp_all
  by_cases big : I.U*(4*r) ≤ wt I x
  · obtain ⟨i,hi⟩ := late_four h cut hu big
    exact ⟨i,by unfold Used; omega,.inr (.inl
      ⟨by simp [Used,del,minus,unit]; omega,.inr (by simp [del,minus,unit]; omega)⟩)⟩
  by_cases q : Square x
  · by_cases l : 3 ≤ total x I.U ∧ ∃ p, Light I g r x p
    · obtain ⟨size,⟨a,b⟩,ua,ub,ab,light⟩ := l
      change Used x a at ua
      change Used x b at ub
      change a ≠ b at ab
      have va := valid_sub h.1 (del_sub x a)
      have e1 := del_len h.1 ua
      have e2 := del_len va (used_del ub ab.symm)
      obtain ⟨i,ui⟩ := exists_used (len_nonzero (i:=I.U) (x:=del (del x a) b) (by omega))
      have ia := after_ne q (member_del ui)
      have ib := after_ne (square_sub q (del_sub x a)) ui
      have u := member_del (member_del ui)
      have len := del_len h.1 u
      have mass := remove_mass h.1 u
      refine ⟨i,u,.inr (.inr ⟨by omega,square_sub q (del_sub x i),.inr ⟨by omega,?_⟩⟩)⟩
      have ex : ∃ p, Light I g r (del x i) p :=
        ⟨(a,b),used_del ua ia.symm,used_del ub ib.symm,ab,light⟩
      rw [extend3,dif_pos ex]
      obtain ⟨uj,uk,jk,_⟩ := ex.choose_spec
      exact win_triple hg h (member_del uj) (member_del uk) u jk (after_ne q uj) (after_ne q uk)
    · let e := if total x I.U ≤ 2 then g else heavy I g r
      obtain ⟨i,ui,mx⟩ := extremum h.1 ne (fun i j => rank e I.U i < rank e I.U j)
        Nat.lt_trans (fun _ => Nat.lt_irrefl _)
      refine ⟨i,ui,?_⟩
      by_cases z : del x i = empty
      · exact .inl z
      have v := valid_sub h.1 (del_sub x i)
      obtain ⟨j,hj⟩ := greatest_exists v z
      have ji := after_ne q hj.1
      have uj := member_del hj.1
      have upper := mx j uj
      have diff : rank e I.U j ≠ rank e I.U i := fun eq => ji (rank_inj _ _ _ _ eq)
      have lt : rank e I.U j < rank e I.U i := by omega
      have len := del_len h.1 ui
      have pos := nonzero_len v z
      have mass := remove_mass h.1 ui
      refine .inr (.inr ⟨by omega,square_sub q (del_sub x i),?_⟩)
      by_cases small : total x I.U ≤ 2
      · simp only [e,if_pos small] at lt
        exact .inl ⟨by omega,j,hj,hg ji (pair_best h uj ui ji),lt⟩
      · simp only [e,if_neg small] at lt
        have no := fun (p : Nat × Nat) (a : Light I g r x p) => l ⟨by omega,p,a⟩
        have no' : ¬ ∃ p, Light I g r (del x i) p := by
          rintro ⟨p,a,b,c⟩
          exact no p ⟨member_del a,member_del b,c⟩
        refine .inr ⟨by omega,?_⟩
        rw [extend3,dif_neg no']
        exact ⟨j,hj,Classical.byContradiction (fun bad => no (j,i) ⟨uj,ui,ji,bad⟩),lt⟩
  · obtain ⟨i,hi,p⟩ := repeated h.1 ne q
    have := remove_mass h.1 hi
    exact ⟨i,hi,.inr (.inl ⟨p.1,.inl (by omega)⟩)⟩
end
end UK
