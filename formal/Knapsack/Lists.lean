import Knapsack.Machine
namespace UK.Cpp
noncomputable section
open Classical

variable {J : Instance} {d : Cells} {s w a t i : Nat} {v : Int}

-- Only the singleton branch restricts the scan to the items list.
def Reads (u : Nat) (f : Nat → Nat) (s w : Nat) :=
  let hot := marked (pairAt f) u s
  w ∈ loop f s ∨ (cnt f (ptr f s) ≤ 1 ∧
    ((s = f s ∧ w < s ∧ f w = w) ∨
      (s ≠ f s ∧ ∃ a xs, loop f s = xs ++ [a] ∧
        ((hot a ∧ hot w) ∨ (¬ hot a ∧ a+w ≤ s ∧ pairAt f a w)))))

theorem reads_iff {f : Nat → Nat} {u : Nat} (eq : f w = w) :
    Reads u f s w ↔ Scan u f s w := by simp [Reads,Scan,eq]

theorem Past.endpoint (p : Past J d t) (wp : 0 < w) (lt : a+w < t)
    (e : pairAt (idx d) a w) : idx d w = w := by
  by_cases low : w ≤ a
  · simpa only [Nat.min_eq_right low] using e.2.2
  have fw : idx d (a+w) = w := by simpa only [Nat.max_eq_right (by omega : a ≤ w)] using e.2.1
  unfold idx at fw
  cases z : d (a+w) with
  | none => simp [z] at fw; omega
  | some q =>
    obtain ⟨u,k⟩ := q
    simp [z] at fw
    subst k
    obtain ⟨x,b,_,_,g⟩ := (p.2 _ (by omega) lt u w).mp z
    exact p.single (closure b (unit_sub g.1)) (by omega)

theorem marked_edge {g : Adj} {u : Nat} (h : marked g u s w) :
    ∃ a, w+a ≤ s ∧ g w a := by
  obtain ⟨k,le,pos,hit⟩ := h
  apply Classical.byContradiction
  intro no
  have deg : degree g u k w ≤ total empty u := by
    apply total_boundwise
    intro a _ _
    have n : ¬ (g w a ∧ w+a ≤ k) := fun e => no ⟨a,by omega,e.1⟩
    simp [empty,bit,n]
  rw [total_empty] at deg
  rw [Nat.eq_zero_of_le_zero deg] at hit
  omega

theorem Past.reads_safe (p : Past J d t) (sp : 0 < s) (lt : s < t) (cell : d s = some (v,i))
    (wp : 0 < w) (read : Reads J.U (idx d) s w) : w ≤ s ∧ idx d w = w := by
  rcases read with r|⟨_,⟨_,ws,eq⟩|⟨_,a,xs,_,⟨_,hot⟩|⟨_,le,e⟩⟩⟩
  · obtain ⟨x,b,m,_,g⟩ := (p.2 s sp lt v i).mp cell
    obtain ⟨f,ok,ag⟩ := p.extend lt
    rw [(loop_agree ag).1,← m] at r
    have u := ((loop_iff ok b (gne g) w).mp r).1
    have e := remove_mass b.1 u
    exact ⟨by omega,p.single (closure b (unit_sub u)) (by omega)⟩
  · exact ⟨by omega,eq⟩
  · obtain ⟨k,le,e⟩ := marked_edge hot
    have a : pairAt (idx d) k w := by
      unfold pairAt; rw [Nat.add_comm,Nat.max_comm,Nat.min_comm]
      exact ⟨Ne.symm e.1,e.2⟩
    exact ⟨by omega,p.endpoint wp (by omega) a⟩
  · exact ⟨by omega,p.endpoint wp (by omega) e⟩
end
end UK.Cpp
