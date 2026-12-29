import Knapsack.Graph
namespace UK

theorem online_cover (I : Instance) (m : Mark) (pm : Permanent m) :
    Covers I (Online I m) := by
  intro x b ne
  by_cases q : Square x
  · obtain ⟨a,ha,la⟩ := least_exists b.1 ne
    have va := valid_sub b.1 (del_sub x a)
    by_cases ea : del x a = empty
    · exact ⟨a,ha,.inl ea⟩
    obtain ⟨j,hj,lj⟩ := least_exists va ea
    have uj : Used x j := Nat.lt_of_lt_of_le hj (del_sub x a j)
    have aj : a < j := Nat.lt_of_le_of_ne (la j uj) (Ne.symm (after_ne q hj))
    have sq := square_sub q (del_sub x a)
    have e1 := remove_mass b.1 ha
    have e2 := remove_mass b.1 uj
    have e3 := remove_mass va hj
    have l1 : Least (del x a) j := ⟨hj,lj⟩
    by_cases few : del (del x a) j = empty
    · have one := restore hj
      rw [few] at one
      have h : del x a = unit j := by
        rw [← one]
        funext i
        simp [plus,empty]
      exact ⟨a,ha,.inr (.inr ⟨sq,j,l1,.inl ⟨h,aj⟩⟩)⟩
    have commute : del (del x j) a = del (del x a) j := by
      funext i
      unfold del minus
      omega
    obtain ⟨c,hc⟩ := exists_used few
    have uc : Used (del x a) c := Nat.lt_of_lt_of_le hc (del_sub _ _ _)
    have jc := lj c uc
    have e4 := remove_mass (valid_sub va (del_sub _ _)) hc
    have s1 : j+a ≤ wt I (del x a) := by omega
    have s2 : a+j ≤ wt I (del x j) := by omega
    have order : wt I (del x j) ≤ wt I (del x a) := by omega
    by_cases mj : m (wt I (del x a)) j
    · by_cases ma : m (wt I (del x a)) a
      · exact ⟨a,ha,.inr (.inr ⟨sq,j,l1,.inr ⟨few,.inl ⟨mj,ma⟩⟩⟩)⟩
      · have un : ¬ m (wt I (del x j)) a := fun p => ma (pm _ _ _ order p)
        have l2 : Least (del x j) a :=
          ⟨used_del ha (Nat.ne_of_lt aj),fun i hi =>
            la i (Nat.lt_of_lt_of_le hi (del_sub _ _ _))⟩
        exact ⟨j,uj,.inr (.inr ⟨square_sub q (del_sub x j),a,l2,
          .inr ⟨fun e => few (commute.symm.trans e),.inr ⟨un,s2,
          pair_best b ha uj (Nat.ne_of_lt aj),Nat.ne_of_gt aj⟩⟩⟩)⟩
    · exact ⟨a,ha,.inr (.inr ⟨sq,j,l1,.inr ⟨few,.inr ⟨mj,s1,
        pair_best b uj ha (Nat.ne_of_gt aj),Nat.ne_of_lt aj⟩⟩⟩)⟩
  · obtain ⟨i,hi,r⟩ := repeated b.1 ne q
    exact ⟨i,hi,.inr (.inl r)⟩

-- A mathematical forward table stores exactly the undominated incoming
-- packings. Its dependency on earlier states is strictly decreasing in mass.
def Incoming (I : Instance) (step : Rule) (table : Bag → Prop) (x : Bag) :=
  Valid I x ∧ (x = empty ∨ ∃ i, Used x i ∧ table (del x i) ∧ step (del x i) i)

def Recurrence (I : Instance) (step : Rule) (table : Bag → Prop) :=
  ∀ x, table x ↔ Incoming I step table x ∧
    ∀ z, Incoming I step table z → wt I z = wt I x → ¬ Improves I x z

theorem generated {I : Instance} {step : Rule} (hc : Covers I step)
    {table : Bag → Prop} {x : Bag} (b : Best I x)
    (ih : ∀ y, wt I y < wt I x → Best I y → table y) : Incoming I step table x := by
  refine ⟨b.1,?_⟩
  by_cases e : x = empty
  · exact .inl e
  obtain ⟨i,hi,s⟩ := hc x b e
  have := remove_mass b.1 hi
  have pos := (b.1 i hi).1
  exact .inr ⟨i,hi,ih _ (by omega) (closure b (del_sub x i)),s⟩

theorem recurrence_iff {I : Instance} {step : Rule} (hc : Covers I step)
    (table : Bag → Prop) : Recurrence I step table ↔ table = Best I := by
  constructor
  · intro recu
    have forward : ∀ n x, wt I x = n → Best I x → table x := by
      intro n
      induction n using Nat.strongRecOn with
      | ind n ih =>
        intro x eq b
        apply (recu x).mpr
        refine ⟨generated hc b ?_,fun z hz => b.2 z hz.1⟩
        intro y lt
        exact ih _ (by omega) y rfl
    funext x
    apply propext
    refine ⟨?_,forward _ x rfl⟩
    intro hx
    have info := (recu x).mp hx
    obtain ⟨z,bz,eq⟩ := exists_best info.1.1
    have tz := forward _ z rfl bz
    by_cases e : x = z
    · exact e.symm ▸ bz
    rcases linear info.1.1 bz.1 e with lt|gt
    · exact False.elim (info.2 z ((recu z).mp tz).1 eq lt)
    · exact False.elim (bz.2 _ info.1.1 eq.symm gt)
  · intro e
    subst table
    intro x
    constructor
    · intro b
      exact ⟨generated hc b (fun _ _ h => h),fun z hz => b.2 z hz.1⟩
    · intro h
      obtain ⟨z,bz,eq⟩ := exists_best h.1.1
      by_cases e : x = z
      · exact e.symm ▸ bz
      rcases linear h.1.1 bz.1 e with lt|gt
      · exact False.elim (h.2 z (generated hc bz (fun _ _ a => a)) eq lt)
      · exact False.elim (bz.2 _ h.1.1 eq.symm gt)

theorem static_correct (I : Instance) (rank : Nat → Nat)
    (inj : ∀ i j, rank i = rank j → i = j) (r : Nat) (hr : 3*I.U < r*r)
    (table : Bag → Prop) :
    Recurrence I (Static I rank r) table ↔ table = Best I :=
  recurrence_iff (static_cover I rank inj r hr) table

theorem online_correct (I : Instance) (m : Mark) (pm : Permanent m)
    (table : Bag → Prop) :
    Recurrence I (Online I m) table ↔ table = Best I :=
  recurrence_iff (online_cover I m pm) table

-- A tie on the value and largest weight is sufficient for reconstruction.
theorem compact {I : Instance} {x y : Bag} {i j : Nat} (b : Best I x)
    (v : Valid I y) (e : wt I y = wt I x) (gi : Greatest x i) (gj : Greatest y j)
    (wins : val I x < val I y ∨ (val I x = val I y ∧ i ≤ j)) :
    val I x = val I y ∧ i = j ∧ Best I (del x j) ∧
    val I x = I.price j + val I (del x j) := by
  have opt := optimal b v e
  rcases wins with lt | ⟨eq,le⟩
  · omega
  have same : i = j := by
    apply Classical.byContradiction
    intro ne
    apply b.2 y v e
    refine .inr ⟨eq,j,?_,?_⟩
    · have hx := gi.2 j
      have hy := gj.1
      unfold Used at hx hy
      omega
    · intro k hk
      have hx := gi.2 k
      have hy := gj.2 k
      unfold Used at hx hy
      omega
  subst j
  exact ⟨eq,rfl,closure b (del_sub x i),remove_value b.1 gi.1⟩
end UK
