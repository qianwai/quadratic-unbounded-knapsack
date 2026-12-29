import Knapsack.Lists
namespace UK.Cpp
noncomputable section
open Classical

variable {I : Instance} {d a : Cells} {s t w u : Nat} {f g : Nat → Nat}

theorem pair_agree (h : Agree f g s) {i j : Nat} (le : i+j ≤ s) :
    pairAt f i j ↔ pairAt g i j := by
  unfold pairAt
  rw [h _ le,h _ (by omega : min i j ≤ s)]

theorem mark_agree (h : Agree f g s) (u i : Nat) :
    marked (pairAt f) u s i ↔ marked (pairAt g) u s i := by
  suffices k : ∀ (a b : Nat → Nat), Agree a b s → marked (pairAt a) u s i →
      marked (pairAt b) u s i from ⟨k _ _ h,k _ _ fun _ l => (h _ l).symm⟩
  rintro a b e ⟨j,le,p,hit⟩
  have m : degree (pairAt a) u j i ≤ degree (pairAt b) u j i :=
    cnt_mono fun _ _ _ r => ⟨(pair_agree e (by omega)).mp r.1,r.2⟩
  exact ⟨j,le,p,Nat.le_trans hit (Nat.mul_le_mul m m)⟩

theorem reads_agree (h : Agree f g s) : Reads u f s w ↔ Reads u g s w := by
  suffices k : ∀ (a b : Nat → Nat), Agree a b s → Reads u a s w → Reads u b s w from
    ⟨k _ _ h,k _ _ fun _ l => (h _ l).symm⟩
  intro a b e r
  obtain ⟨lo,ct⟩ := loop_agree e
  unfold Reads at *
  simp only [lo,ct,e _ (Nat.le_refl _),mark_agree e] at r
  rcases r with l|⟨m,⟨z,le,v⟩|⟨z,i,xs,last,hot|⟨cold,le,adj⟩⟩⟩
  · exact .inl l
  · exact .inr ⟨m,.inl ⟨z,le,(e w (by omega)).symm.trans v⟩⟩
  · exact .inr ⟨m,.inr ⟨z,i,xs,last,.inl hot⟩⟩
  · exact .inr ⟨m,.inr ⟨z,i,xs,last,.inr ⟨cold,le,(pair_agree e le).mp adj⟩⟩⟩

abbrev Cell := Option (Int × Nat)
def single (I : Instance) (s : Nat) : Cell :=
  if Available I s then some (I.price s,s) else none

-- All push lists read the prefix ending at the newly settled cell.
def offer (I : Instance) (d : Cells) (s t : Nat) : Cell := do
  let (v,i) ← d s
  let w := t-s
  if s < t ∧ Reads I.U (idx d) s w then some (v+I.price w, max i w) else none

theorem offer_agree (I : Instance) (h : ∀ i, i ≤ s → a i = d i) :
    offer I a s t = offer I d s t := by
  have k : Agree (idx a) (idx d) s := fun i le => by simp [idx,h i le]
  simp only [offer,h s (Nat.le_refl _),reads_agree k]

def Pending (I : Instance) (d : Cells) (k t : Nat) (v : Int) (i : Nat) :=
  ∃ s, 0 < s ∧ s ≤ k ∧ offer I d s t = some (v,i)

theorem pending_lt {i k : Nat} {v : Int} (p : Past (reduced I) d t)
    (h : Pending I d k t v i) : i < t := by
  obtain ⟨s,sp,_,o⟩ := h
  unfold offer at o
  cases eq : d s with
  | none => simp [eq] at o
  | some z =>
    obtain ⟨u,j⟩ := z
    simp only [eq,Option.bind_eq_bind,Option.bind_some] at o
    split at o
    · rename_i r
      have b := p.block sp r.1 eq
      have e := congrArg Prod.snd (Option.some.inj o)
      simp only at e
      omega
    · contradiction

theorem candidates {k i : Nat} {v : Int} (p : Past (reduced I) d t) (next : t = k+1) :
    Candidate I d t v i ↔ Pending I d k t v i ∨ single I t = some (v,i) := by
  have l : single I t = some (v,i) ↔ Available I t ∧ v = I.price t ∧ i = t := by
    unfold single; split <;> simp_all [eq_comm]
  rw [l,or_comm]
  apply or_congr_right
  constructor
  · rintro ⟨s,w,u,j,sp,wp,_,add,eq,cell,scan,e,h⟩
    have read := (reads_iff eq).mpr scan
    exact ⟨s,sp,by omega,by simp [offer,cell,show t-s=w by omega,show s < t by omega,read,e,h]⟩
  · rintro ⟨s,sp,le,o⟩
    cases eq : d s with
    | none => simp [offer,eq] at o
    | some z =>
      obtain ⟨u,j⟩ := z
      simp only [offer,eq,Option.bind_eq_bind,Option.bind_some] at o
      split at o
      · rename_i r
        obtain ⟨ws,wf⟩ := p.reads_safe sp r.1 eq (by omega : 0 < t-s) r.2
        have eo := Prod.mk.inj (Option.some.inj o)
        exact ⟨s,t-s,u,j,sp,by omega,ws,by omega,wf,eq,(reads_iff wf).mp r.2,eo.1.symm,eo.2.symm⟩
      · contradiction
end
end UK.Cpp
