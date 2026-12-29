import Knapsack.Merge
namespace UK.Cpp
noncomputable section
open Classical

-- A forward pass over numeric cells. The logical graph and pointer
-- functions read the settled prefix. Each source can contribute only one
-- value to each future target, even when two lists contain the same weight.
def start : Cells := fun t => if t = 0 then some (0,0) else none

def settle (I : Instance) (s : Nat) (a : Cells) : Cells := fun t =>
  if t = s then mergeCell true (a s) (single I s) else a t

def advance (I : Instance) (T s : Nat) (a : Cells) : Cells :=
  let b := settle I s a
  fun t => if s < t ∧ t ≤ T then mergeCell false (a t) (offer I b s t) else b t

def runUntil (I : Instance) (T : Nat) : Nat → Cells
  | 0 => start
  | s+1 => advance I T (s+1) (runUntil I T s)

def solve (I : Instance) (T : Nat) := runUntil I T T

variable {I : Instance} {T s t : Nat} {d a : Cells}

def Invariant (I : Instance) (T s : Nat) (a d : Cells) :=
  (∀ j, j ≤ s → a j = d j) ∧
    ∀ j, s < j → j ≤ T → Highest j (Pending I d s j) (a j)

theorem Pass.past (h : Pass I T d) (le : t ≤ T) : Past (reduced I) d t := by
  obtain ⟨z,g⟩ := (pass_iff _ _ _).mp h
  exact ⟨z,fun _ sp lt => g _ sp (by omega)⟩

theorem settle_prefix (h : Pass I T d) (inv : Invariant I T s a d) (le : s+1 ≤ T) :
    ∀ i, i ≤ s+1 → settle I (s+1) a i = d i := by
  intro i l
  unfold settle
  split
  · subst i
    have p := h.past le
    have b := pass_highest h (by omega) le
    have eq : Candidate I d (s+1) =
        fun v j => Pending I d s (s+1) v j ∨ single I (s+1) = some (v,j) :=
      funext fun _ => funext fun _ => propext (candidates p rfl)
    rw [eq] at b
    refine highest_unique (merge_highest (inv.2 _ (by omega) le)
      (fun _ _ => pending_lt p) true ?_) b
    intro u j e
    unfold single at e
    split at e
    · cases e; simp
    · contradiction
  · exact inv.1 i (by omega)

theorem forward_invariant (h : Pass I T d) (le : s ≤ T) :
    Invariant I T s (runUntil I T s) d := by
  induction s with
  | zero =>
    constructor
    · intro i hi
      rw [show i=0 by omega,h.1]; rfl
    · intro j pos _
      simp only [runUntil,start,if_neg (by omega : j ≠ 0),Highest]
      rintro v i ⟨k,kp,kl,_⟩
      omega
  | succ s ih =>
    have inv := ih (by omega)
    have pref := settle_prefix h inv le
    rw [runUntil]
    constructor
    · intro i l
      simp only [advance,if_neg (by omega : ¬(s+1 < i ∧ i ≤ T))]
      exact pref _ l
    · intro j gt cap
      simp only [advance,if_pos (And.intro gt cap),offer_agree I pref]
      have eq : Pending I d (s+1) j =
          fun v i => Pending I d s j v i ∨ offer I d (s+1) j = some (v,i) := by
        funext v i
        apply propext
        constructor
        · rintro ⟨k,kp,kl,c⟩
          by_cases e : k = s+1
          · subst k; exact .inr c
          · exact .inl ⟨k,kp,by omega,c⟩
        · rintro (⟨k,kp,kl,c⟩|c)
          · exact ⟨k,kp,by omega,c⟩
          · exact ⟨s+1,by omega,by omega,c⟩
      rw [eq]
      have p := h.past cap
      refine merge_highest (inv.2 _ (by omega) cap) (fun _ _ => pending_lt p) false ?_
      intro u i e
      have lt := pending_lt (k:=s+1) (i:=i) (v:=u) p ⟨s+1,by omega,by omega,e⟩
      simp [Nat.ne_of_lt lt]

theorem forward_pass (I : Instance) (T : Nat) : Pass I T (solve I T) := by
  obtain ⟨d,h⟩ := pass_exists I T
  have e : ∀ i, i ≤ T → solve I T i = d i := (forward_invariant h (Nat.le_refl T)).1
  apply (pass_iff _ _ _).mpr
  obtain ⟨z,g⟩ := (pass_iff _ _ _).mp h
  refine ⟨(e _ (Nat.zero_le _)).trans z,?_⟩
  intro i pos le v j
  rw [e _ le]
  exact g i pos le v j

theorem forward_correct (I : Instance) (T : Nat) : Output I T (solve I T) :=
  (numeric_correct I T).2 _ (forward_pass I T)
end
end UK.Cpp
