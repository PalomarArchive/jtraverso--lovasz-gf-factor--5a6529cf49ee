/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import Mathlib
public import FFactorLib.FFactor

/-!
# Parity of Tutte's deficiency

For every graph, `∑_S f − ∑_T f + ∑_T deg_{G−S} − q(S, T) ≡ ∑_V f (mod 2)`.
-/

@[expose] public section

open Finset SimpleGraph Classical

namespace GFFactor

theorem cast_card_filter_odd {ι : Type*} (s : Finset ι) (a : ι → ℕ) :
    ((#{i ∈ s | Odd (a i)} : ℕ) : ZMod 2) = ∑ i ∈ s, (a i : ZMod 2) := by
  rw [card_filter, Nat.cast_sum]
  refine sum_congr rfl fun i _ => ?_
  split_ifs with h
  · simp [(ZMod.natCast_eq_one_iff_odd).2 h]
  · simp [(ZMod.natCast_eq_zero_iff_even).2 (Nat.not_odd_iff_even.1 h)]

variable {X : Type*} [Fintype X] [DecidableEq X]

theorem cast_oddCount (Γ : SimpleGraph X) (F : X → ℕ) (S T : Finset X) :
    ((FFactor.oddCount Γ F S T : ℕ) : ZMod 2) =
      ∑ w ∈ univ.filter (fun w => w ∉ S ∧ w ∉ T), ((F w + #{t ∈ T | Γ.Adj w t} : ℕ) : ZMod 2) := by
  unfold FFactor.oddCount
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype, cast_card_filter_odd, ← Nat.cast_sum,
    ← Nat.cast_sum]
  congr 1
  have h1 := Finset.sum_fiberwise (univ : Finset ↥(((S ∪ T : Finset X) : Set X)ᶜ))
    ((Γ.induce ((S ∪ T : Finset X) : Set X)ᶜ).connectedComponentMk)
    (fun w => F w + #{t ∈ T | Γ.Adj w t})
  calc _ = ∑ i : ↥(((S ∪ T : Finset X) : Set X)ᶜ), (F i + #{t ∈ T | Γ.Adj i t}) := by
        convert h1
    _ = _ := (Finset.sum_subtype (univ.filter fun w => w ∉ S ∧ w ∉ T)
        (p := fun w => w ∈ ((S ∪ T : Finset X) : Set X)ᶜ) (fun x => by simp)
        (fun w => F w + #{t ∈ T | Γ.Adj w t})).symm

theorem even_deficiency (Γ : SimpleGraph X) (F : X → ℕ) (S T : Finset X) (hST : Disjoint S T) :
    Even (∑ v ∈ S, F v + ∑ v ∈ T, F v + ∑ v ∈ T, #{u ∈ Γ.neighborFinset v | u ∉ S} +
      FFactor.oddCount Γ F S T + ∑ v, F v) := by
  set R := univ.filter (fun w => w ∉ S ∧ w ∉ T) with hR
  have hB : ∀ t ∈ T, #{u ∈ Γ.neighborFinset t | u ∉ S} =
      #{u ∈ T | Γ.Adj t u} + #{u ∈ R | Γ.Adj t u} := by
    intro t _
    rw [← card_union_of_disjoint]
    · congr 1
      ext u
      simp only [mem_filter, mem_neighborFinset, mem_union, hR, mem_univ, true_and]
      constructor
      · rintro ⟨h1, h2⟩
        by_cases hu : u ∈ T
        · exact Or.inl ⟨hu, h1⟩
        · exact Or.inr ⟨⟨h2, hu⟩, h1⟩
      · rintro (⟨h1, h2⟩ | ⟨⟨h1, _⟩, h2⟩)
        · exact ⟨h2, Finset.disjoint_right.1 hST h1⟩
        · exact ⟨h2, h1⟩
    · rw [Finset.disjoint_left]
      intro u h1 h2
      simp only [mem_filter, hR, mem_univ, true_and] at h1 h2
      exact h2.1.2 h1.1
  have hC : ∑ t ∈ T, #{u ∈ R | Γ.Adj t u} = ∑ w ∈ R, #{t ∈ T | Γ.Adj w t} := by
    have := Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (s := T) (t := R)
      (r := fun t u => Γ.Adj t u)
    simp only [bipartiteAbove, bipartiteBelow] at this
    rw [this]
    refine sum_congr rfl fun w _ => ?_
    congr 1
    ext t
    simp [Γ.adj_comm]
  have hD : ∑ v, F v = ∑ v ∈ S, F v + ∑ v ∈ T, F v + ∑ v ∈ R, F v := by
    have e : (univ : Finset X) = (S ∪ T) ∪ R := by
      ext v; simp only [mem_univ, mem_union, hR, mem_filter, true_and]; tauto
    have d : Disjoint (S ∪ T) R := by
      rw [Finset.disjoint_left]
      intro v hv hv'
      simp only [hR, mem_filter, mem_univ, true_and] at hv'
      simp only [mem_union] at hv
      tauto
    rw [e, sum_union d, sum_union hST]
  have hE : Even (∑ w ∈ T, #{u ∈ T | Γ.Adj w u}) := by
    convert FFactor.even_sum_card_adj Γ T
  rw [← ZMod.natCast_eq_zero_iff_even] at hE ⊢
  have h2 : ∀ x : ZMod 2, x + x = 0 := by decide
  rw [sum_congr rfl hB, sum_add_distrib, hC, hD]
  push_cast
  rw [cast_oddCount, ← hR]
  push_cast
  rw [sum_add_distrib]
  push_cast at hE
  rw [hE]
  linear_combination h2 (∑ v ∈ S, (F v : ZMod 2)) + h2 (∑ v ∈ T, (F v : ZMod 2)) +
    h2 (∑ v ∈ R, (F v : ZMod 2)) + h2 (∑ w ∈ R, ((#{t ∈ T | Γ.Adj w t} : ℕ) : ZMod 2))

end GFFactor
