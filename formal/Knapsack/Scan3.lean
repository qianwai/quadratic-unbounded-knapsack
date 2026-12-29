import Knapsack.Heavy
import Knapsack.Period
namespace UK
noncomputable section
open Classical

variable {I : Instance} {F : Table} {a b t u s r : Nat}

-- Registrations stop by 3u, even if the table is much longer.
theorem reg_cap (u t a b c : Nat) (hc : c ≤ u) (ha : a ≤ u) (hb : b ≤ u)
    (F : Table) (h : registered F t a b c) : registered F (min t (3*u)) a b c :=
  ⟨h.1,h.2.1,h.2.2.1,by have := h.2.2.2.1; omega,h.2.2.2.2⟩

theorem promoted_cap (hu : 0 < u) (ha : a ≤ u) (hb : b ≤ u)
    (h : promoted F u t a b) : promoted F u (min t (3*u)) a b := by
  obtain ⟨s,sp,st,hit⟩ := h
  have le := cnt_mono (p:=registered F s a b) (q:=registered F (min s (3*u)) a b)
    (u:=u) (fun c _ lc => reg_cap u s a b c lc ha hb F)
  exact ⟨min s (3*u),by omega,by omega,Nat.le_trans (by omega : min s (3*u) ≤ s)
    (Nat.le_trans hit (Nat.pow_le_pow_left le _))⟩

theorem hot3_cap (hu : 0 < u) (ha : a ≤ u) (h : hot3 F u t a) :
    hot3 F u (min t (3*u)) a := by
  obtain ⟨s,sp,st,hit⟩ := h
  have le := cnt_mono (p:=promoted F u s a) (q:=promoted F u (min s (3*u)) a)
    (u:=u) (fun _ _ lb => promoted_cap hu ha lb)
  exact ⟨min s (3*u),by omega,by omega,Nat.le_trans (by omega : min s (3*u) ≤ s)
    (Nat.le_trans hit (Nat.pow_le_pow_left le _))⟩

def scanLength (F : Table) (u t a b : Nat) :=
  if promoted F u t a b then
    if hot3 F u t a then count u (hot3 F u t)
    else count u (promoted F u t a)
  else count u (registered F t a b)

theorem scan3_bound (h : UniqueSum (winning3 F)) (hu : 0 < u)
    (hr : 4*u < r^3) (ht : 0 < t) (ha : a ≤ u) (hb : b ≤ u) :
    scanLength F u t a b ≤ 96*r := by
  let z := min t (3*u)
  have zp : 0 < z := by unfold z; omega
  have zt : z ≤ t := Nat.min_le_left _ _
  have zr : z ≤ r^3 := by unfold z; omega
  unfold scanLength
  split
  · split
    · apply Nat.le_trans _ (marked3_bound h u r)
      exact cnt_mono fun _ _ le e => hot3_permanent F u _ _ _ zr (hot3_cap hu le e)
    · rename_i cold
      have lt : (count u (promoted F u z a))^3 < z :=
        Nat.lt_of_not_ge (fun ge => cold ⟨z,zp,zt,ge⟩)
      have k := hits_le (Nat.lt_of_lt_of_le lt zr) r (Nat.le_refl _)
      have m : count u (promoted F u t a) ≤ count u (promoted F u z a) :=
        cnt_mono fun _ _ le e => promoted_cap hu ha le e
      omega
  · rename_i light
    have lt : (count u (registered F z a b))^3 < z :=
      Nat.lt_of_not_ge (fun ge => light ⟨z,zp,zt,ge⟩)
    have k := hits_le (Nat.lt_of_lt_of_le lt zr) r (Nat.le_refl _)
    have m : count u (registered F t a b) ≤ count u (registered F z a b) :=
      cnt_mono fun c _ le => reg_cap u t a b c le ha hb F
    omega

-- A single formula for both repeat scans. The static variant tries every
-- present weight below its own cutoff, then only frequent weights.
def tries3 (I : Instance) (online : Bool) (r : Nat) (x : Bag) (i : Nat) :=
  if online then Repeat x i else Used x i ∧ (wt I x < I.U*(4*r) ∨ r ≤ x i)

def repeat3 (I : Instance) (online : Bool) (r : Nat) (x : Bag) := count I.U
  (tries3 I online r x)

def horizon3 (u r : Nat) := u*(4*(r+1))
def logs3 (u r : Nat) := (horizon3 u r + 1).log2

theorem repeat3_bound {x : Bag} (b : Best I x) (hu : 0 < I.U)
    (hr : 4*I.U < r^3) (online : Bool) :
    repeat3 I online r x ≤ 3 + if wt I x < horizon3 I.U r then logs3 I.U r else 0 := by
  split
  · rename_i low
    have le : repeat3 I online r x ≤ total (cap x 1) I.U := by
      apply total_boundwise
      intro i _ _
      unfold bit cap
      split
      · rename_i h
        unfold tries3 at h
        split at h <;> have p : 0 < x i := h.1 <;> omega
      · omega
    have lg := support_log b
    have e : (wt I x + 1).log2 ≤ logs3 I.U r :=
      (Nat.le_log2 (Nat.succ_ne_zero _)).mpr
        (Nat.le_trans (Nat.log2_self_le (Nat.succ_ne_zero _)) (by omega))
    omega
  · rename_i late'
    have hr' := Nat.lt_of_lt_of_le hr (Nat.pow_le_pow_left (Nat.le_succ r) 3)
    obtain ⟨j,high⟩ := late_four b hr' hu (Nat.le_of_not_gt late')
    have ge : I.U*(4*r) ≤ wt I x := Nat.le_trans
      (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left 4 (Nat.le_succ _))) (Nat.le_of_not_gt late')
    apply Nat.le_trans _ (show total (hot x r) I.U ≤ 3+0 from three_frequent b hr)
    apply total_boundwise
    intro i _ _
    unfold bit
    split
    · rename_i h
      have k : r ≤ x i := by
        unfold tries3 at h
        split at h
        · have := h.2.1 j; omega
        · have := h.2; omega
      simp [hot,k]
    · omega

theorem square3_horizon {x : Bag} (b : Best I x) (q : Square x)
    (hu : 0 < I.U) (hr : 4*I.U < r^3) :
    total x I.U ≤ logs3 I.U r ∧ wt I x ≤ I.U * logs3 I.U r := by
  have low : wt I x < horizon3 I.U r := by
    apply Nat.lt_of_not_ge
    intro ge
    obtain ⟨j,h⟩ := late_four b
      (Nat.lt_of_lt_of_le hr (Nat.pow_le_pow_left (Nat.le_succ r) 3)) hu ge
    have := q j; omega
  have lg := support_log b
  have eq : cap x 1 = x := funext fun j => Nat.min_eq_left (q j)
  rw [eq] at lg
  have le := Nat.le_trans lg ((Nat.le_log2 (show horizon3 I.U r+1 ≠ 0 by omega)).mpr
    (Nat.le_trans (Nat.log2_self_le (Nat.succ_ne_zero _)) (by omega)))
  exact ⟨le,Nat.le_trans (total_bound _ _) (Nat.mul_le_mul_left _ le)⟩

-- Extra extension-list work after singles and pairs have been handled.
def extra3 (I : Instance) (g : Adj) (online : Bool) (r : Nat) (x : Bag) :=
  if Square x then
    if online then
      if h : ∃ p : Nat × Nat, FirstTwo x p.1 p.2 ∧ 3 ≤ total x I.U then
        scanLength (Best I) I.U (wt I x) h.choose.1 h.choose.2
      else 0
    else if h : ∃ j, Greatest x j ∧ 2 ≤ total x I.U then
      total x I.U * total x I.U +
        if p : ∃ e, Light I g r x e then
          count I.U (fun w => Winner I g (triple p.choose.1 p.choose.2 w))
        else outCount (heavy I g r) I.U h.choose
    else 0
  else 0

def allowance (u r : Nat) := logs3 u r * logs3 u r + 96*r

theorem extra3_bound {x : Bag} {g : Adj} (hg : Essential I g) (b : Best I x)
    (hu : 0 < I.U) (hr : 4*I.U < r^3) (online : Bool) :
    extra3 I g online r x ≤
      if wt I x ≤ I.U * logs3 I.U r then allowance I.U r else 0 := by
  unfold extra3
  split
  · rename_i q
    obtain ⟨le,early⟩ := square3_horizon b q hu hr
    rw [if_pos early]
    unfold allowance
    split
    · split
      · rename_i h
        obtain ⟨⟨l,v,_⟩,_⟩ := h.choose_spec
        have pos := (b.1 _ l.1).1
        have m := remove_mass b.1 l.1
        have a := scan3_bound (best_sum I) hu hr
          (show 0 < wt I x by omega) (b.1 _ l.1).2.1 (b.1 _ v).2.1
        exact Nat.le_trans a (Nat.le_add_left _ _)
      · omega
    · split
      · rename_i h
        apply Nat.add_le_add (Nat.mul_le_mul le le)
        split
        · rename_i p
          obtain ⟨a,c,n,lt⟩ := p.choose_spec
          have e := hg n (pair_best b a c n)
          have small := Nat.le_of_not_gt (fun gt => lt ⟨e,gt⟩)
          omega
        · have a := static_heavy_scan I g hr _ (b.1 _ h.choose_spec.1.1).2.1
          omega
      · omega
  · exact Nat.zero_le _
end
end UK
