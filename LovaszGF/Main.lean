/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import Mathlib
public import FFactorLib.FFactor
public import LovaszGF.Parity
public import LovaszGF.Comp

/-!
# Lovász's (g,f)-factor theorem

Reduction to Tutte's f-factor theorem `FFactor.tutte_f_factor` (PALOMAR-2026-10-18-000005)
through the slack gadget. The deficiency of the gadget at `(S*, T*)` is even and at least the
Lovász deficiency at the `V`-parts minus one (`deficiency_ge`).
-/

@[expose] public section

open Finset SimpleGraph Classical

namespace GFFactor

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {g f : V → ℕ}

/-! ### Sums over the gadget -/

theorem sum_gw (A : Finset (GW g f)) (F : GW g f → ℤ) :
    ∑ x ∈ A, F x = ∑ v ∈ vpart A, F (.inl v) +
      ∑ o ∈ univ.filter (fun o => (.inr o : GW g f) ∈ A), F (.inr o) := by
  have h1 : ∀ B : Finset (GW g f), ∑ x ∈ B, F x = ∑ x, if x ∈ B then F x else 0 := fun B => by
    rw [← sum_filter]; congr 1; ext; simp
  rw [h1, Fintype.sum_sum_type, vpart, sum_filter, sum_filter]

omit [DecidableEq V] in
theorem sum_option_filter (P : Option (Slack g f) → Prop) [DecidablePred P]
    (F : Option (Slack g f) → ℤ) :
    ∑ o ∈ univ.filter P, F o = (if P none then F none else 0) +
      ∑ y ∈ univ.filter (fun y => P (some y)), F (some y) := by
  rw [sum_filter, sum_filter, Fintype.sum_option]

theorem card_nbr_eq {X : Type*} [Fintype X] [DecidableEq X] (Γ : SimpleGraph X) (x : X)
    (A : Finset X) : #{u ∈ Γ.neighborFinset x | u ∉ A} = #{u | Γ.Adj x u ∧ u ∉ A} := by
  congr 1; ext; simp

theorem card_nbr_inl (Ss : Finset (GW g f)) (t : V) :
    #{u ∈ (gadget G g f).neighborFinset (.inl t) | u ∉ Ss} =
      #{u ∈ G.neighborFinset t | u ∉ vpart Ss} +
        #{i : Fin (f t - g t) | (.inr (some ⟨t, i⟩) : GW g f) ∉ Ss} := by
  rw [card_nbr_eq, FFactor.card_filter_sum_type, card_nbr_eq]
  congr 1
  · congr 1; ext; simp
  · rw [FFactor.card_filter_congr' _
      (fun o => ∃ i, o = some ⟨t, i⟩ ∧ (.inr (some ⟨t, i⟩) : GW g f) ∉ Ss)
      (fun o => by
        rw [adj_inl_inr_iff]
        constructor
        · rintro ⟨⟨i, rfl⟩, h⟩; exact ⟨i, rfl, h⟩
        · rintro ⟨i, rfl, h⟩; exact ⟨⟨i, rfl⟩, h⟩), card_owner]

/-- Indicator that the owner of a slack vertex is outside `S`. -/
def ownerOut (Ss : Finset (GW g f)) : Option (Slack g f) → ℤ
  | none => 0
  | some y => if y.1 ∈ vpart Ss then 0 else 1

theorem card_nbr_inr {Ss Ts : Finset (GW g f)} (hST : Disjoint Ss Ts) {o : Option (Slack g f)}
    (ho : (.inr o : GW g f) ∈ Ts) :
    (#{o' : Option (Slack g f) | (.inr o' : GW g f) ∉ Ss ∧ (.inr o' : GW g f) ∉ Ts} : ℤ) +
        #{o' : Option (Slack g f) | (.inr o' : GW g f) ∈ Ts} - 1 + ownerOut Ss o ≤
      #{u ∈ (gadget G g f).neighborFinset (.inr o) | u ∉ Ss} := by
  rw [card_nbr_eq, FFactor.card_filter_sum_type]
  have hoS : (.inr o : GW g f) ∉ Ss := fun h => Finset.disjoint_left.1 hST h ho
  have h1 : #{o' : Option (Slack g f) | (.inr o' : GW g f) ∉ Ss} =
      #{o' : Option (Slack g f) | (.inr o' : GW g f) ∉ Ss ∧ (.inr o' : GW g f) ∉ Ts} +
        #{o' : Option (Slack g f) | (.inr o' : GW g f) ∈ Ts} := by
    rw [← card_filter_add_card_filter_not (s := univ.filter fun o' : Option (Slack g f) =>
      (.inr o' : GW g f) ∉ Ss) (fun o' => (.inr o' : GW g f) ∉ Ts), filter_filter, filter_filter]
    congr 1
    congr 1
    ext o'
    simp only [mem_filter, mem_univ, true_and, not_not]
    exact ⟨fun h => h.2, fun h => ⟨fun h' => Finset.disjoint_left.1 hST h' h, h⟩⟩
  have h2 : #{o' : Option (Slack g f) | (.inr o' : GW g f) ∉ Ss} =
      #{o' | (gadget G g f).Adj (.inr o) (.inr o') ∧ (.inr o' : GW g f) ∉ Ss} + 1 := by
    rw [← card_filter_add_card_filter_not (s := univ.filter fun o' : Option (Slack g f) =>
      (.inr o' : GW g f) ∉ Ss) (fun o' => o' = o), filter_filter, filter_filter, add_comm]
    congr 1
    · congr 1
      ext o'
      simp only [mem_filter, mem_univ, true_and, gadget_inr_inr, ne_eq]
      constructor
      · rintro ⟨h1, h2⟩; exact ⟨fun h => h2 h.symm, h1⟩
      · rintro ⟨h1, h2⟩; exact ⟨h2, fun h => h1 h.symm⟩
    · rw [card_eq_one]
      refine ⟨o, ?_⟩
      ext x
      simp only [mem_filter, mem_univ, true_and, mem_singleton]
      constructor
      · exact fun h => h.2
      · rintro rfl; exact ⟨hoS, rfl⟩
  have h3 : ownerOut Ss o ≤
      (#{b | (gadget G g f).Adj (.inr o) (.inl b) ∧ (.inl b : GW g f) ∉ Ss} : ℤ) := by
    rcases o with _ | y
    · simp [ownerOut]
    · simp only [ownerOut]
      split_ifs with hy
      · positivity
      · have : 0 < #{b | (gadget G g f).Adj (.inr (some y)) (.inl b) ∧ (.inl b : GW g f) ∉ Ss} :=
          card_pos.2 ⟨y.1, by simpa using hy⟩
        omega
  push_cast
  omega

theorem sum_ite_zero_one {α : Type*} (s : Finset α) (p : α → Prop) [DecidablePred p] :
    ∑ x ∈ s, (if p x then (0 : ℤ) else 1) = #{x ∈ s | ¬ p x} := by
  rw [card_filter]
  push_cast
  refine sum_congr rfl fun x _ => ?_
  split_ifs <;> simp_all

omit [DecidableEq V] in
theorem sum_fs_univ (hgf : ∀ v, g v ≤ f v) : Even (∑ x, fs g f x) := by
  have h : ∑ x, fs g f x = ∑ v, f v + (∑ v, g v) % 2 + ∑ v, (f v - g v) := by
    rw [Fintype.sum_sum_type, Fintype.sum_option]
    simp only [fs_inl, fs_none, fs_some, sum_const, card_univ, smul_eq_mul, mul_one,
      Fintype.card_sigma, Fintype.card_fin]
    ring
  rw [h, sum_tsub_distrib _ (fun v _ => hgf v)]
  have := sum_le_sum (s := univ) (fun v _ => hgf v)
  exact ⟨(∑ v, f v + (∑ v, g v) % 2 + (∑ v, f v - ∑ v, g v)) / 2, by omega⟩

theorem int_ineq (a r : ℕ) (I : ℤ) (h1 : I ≤ 1) (h2 : I ≤ r) :
    -1 ≤ (a : ℤ) * (r + a - 1) - a - I := by
  rcases a with _ | _ | a
  · push_cast; linarith
  · push_cast; linarith
  · have ha : (0 : ℤ) ≤ a := by positivity
    have hr : (0 : ℤ) ≤ r := by positivity
    push_cast
    nlinarith [mul_nonneg ha hr, mul_nonneg ha ha]

/-- The Lovász deficiency. -/
noncomputable def lovaszRHS (G : SimpleGraph V) (g f : V → ℕ) (S T : Finset V) : ℤ :=
  ∑ v ∈ S, (f v : ℤ) + ∑ v ∈ T, ((#{u ∈ G.neighborFinset v | u ∉ S} : ℤ) - g v)

/-- The Tutte deficiency of the gadget, without the odd components. -/
noncomputable def tutteRHS (Ss Ts : Finset (GW g f)) : ℤ :=
  ∑ v ∈ Ss, (fs g f v : ℤ) - ∑ v ∈ Ts, (fs g f v : ℤ) +
    ∑ v ∈ Ts, (#{u ∈ (gadget G g f).neighborFinset v | u ∉ Ss} : ℤ)

/-- Main counting inequality. -/
theorem tutteRHS_ge (hgf : ∀ v, g v ≤ f v) {Ss Ts : Finset (GW g f)} (hST : Disjoint Ss Ts) :
    lovaszRHS G g f (vpart Ss) (vpart Ts) - 1 +
        #{y : Slack g f | (.inr (some y) : GW g f) ∈ Ss ∪ Ts ∧ y.1 ∉ vpart Ss ∪ vpart Ts} +
        (if ∃ o : Option (Slack g f), (.inr o : GW g f) ∉ Ss ∪ Ts then 1 else 0) ≤
      tutteRHS (G := G) Ss Ts := by
  obtain ⟨p, hp_def⟩ : ∃ p : ℕ, p = (∑ v, g v) % 2 := ⟨_, rfl⟩
  obtain ⟨a, ha_def⟩ : ∃ a : ℕ, a = #{o' : Option (Slack g f) | (.inr o' : GW g f) ∈ Ts} :=
    ⟨_, rfl⟩
  obtain ⟨r, hr_def⟩ : ∃ r : ℕ,
      r = #{o' : Option (Slack g f) | (.inr o' : GW g f) ∉ Ss ∧ (.inr o' : GW g f) ∉ Ts} :=
    ⟨_, rfl⟩
  obtain ⟨SY, hSY_def⟩ : ∃ SY : Finset (Slack g f),
      SY = univ.filter (fun y => (.inr (some y) : GW g f) ∈ Ss) := ⟨_, rfl⟩
  obtain ⟨TY, hTY_def⟩ : ∃ TY : Finset (Slack g f),
      TY = univ.filter (fun y => (.inr (some y) : GW g f) ∈ Ts) := ⟨_, rfl⟩
  have hp : p ≤ 1 := by rw [hp_def]; exact Nat.le_of_lt_succ (Nat.mod_lt _ (by norm_num))
  -- sums of `fs`
  have hFS : ∑ v ∈ Ss, (fs g f v : ℤ) = ∑ v ∈ vpart Ss, (f v : ℤ) +
      (if (.inr none : GW g f) ∈ Ss then (p : ℤ) else 0) + #SY := by
    rw [sum_gw, sum_option_filter, hp_def, hSY_def]
    simp only [fs_inl, fs_none, fs_some, Nat.cast_one, sum_const, nsmul_eq_mul, mul_one,
      add_assoc]
  have hFT : ∑ v ∈ Ts, (fs g f v : ℤ) = ∑ v ∈ vpart Ts, (f v : ℤ) +
      (if (.inr none : GW g f) ∈ Ts then (p : ℤ) else 0) + #TY := by
    rw [sum_gw, sum_option_filter, hp_def, hTY_def]
    simp only [fs_inl, fs_none, fs_some, Nat.cast_one, sum_const, nsmul_eq_mul, mul_one,
      add_assoc]
  have ha : (a : ℤ) = (if (.inr none : GW g f) ∈ Ts then 1 else 0) + #TY := by
    rw [ha_def, hTY_def, card_filter_option]
    split_ifs <;> simp
  -- degrees of `T`-vertices
  have hDT1 : ∑ v ∈ vpart Ts, (#{u ∈ (gadget G g f).neighborFinset (.inl v) | u ∉ Ss} : ℤ) =
      ∑ t ∈ vpart Ts, ((#{u ∈ G.neighborFinset t | u ∉ vpart Ss} : ℤ) - g t) +
        ∑ t ∈ vpart Ts, (f t : ℤ) -
        ∑ t ∈ vpart Ts, (#{i : Fin (f t - g t) | (.inr (some ⟨t, i⟩) : GW g f) ∈ Ss} : ℤ) := by
    rw [← sum_add_distrib, ← sum_sub_distrib]
    refine sum_congr rfl fun t _ => ?_
    rw [card_nbr_inl]
    have h := card_filter_add_card_filter_not (s := (univ : Finset (Fin (f t - g t))))
      (fun i => (.inr (some ⟨t, i⟩) : GW g f) ∈ Ss)
    rw [card_univ, Fintype.card_fin] at h
    have := hgf t
    push_cast
    omega
  have hDT2 : (a : ℤ) * (r + a - 1) + #{y ∈ TY | y.1 ∉ vpart Ss} ≤
      ∑ o ∈ univ.filter (fun o => (.inr o : GW g f) ∈ Ts),
        (#{u ∈ (gadget G g f).neighborFinset (.inr o) | u ∉ Ss} : ℤ) := by
    have e1 : ∑ o ∈ univ.filter (fun o => (.inr o : GW g f) ∈ Ts),
        ((r : ℤ) + a - 1 + ownerOut Ss o) =
        ∑ o ∈ univ.filter (fun o => (.inr o : GW g f) ∈ Ts), ((r : ℤ) + a - 1) +
        ∑ o ∈ univ.filter (fun o => (.inr o : GW g f) ∈ Ts), ownerOut Ss o := sum_add_distrib
    have e2 : ∑ o ∈ univ.filter (fun o => (.inr o : GW g f) ∈ Ts), ((r : ℤ) + a - 1) =
        a * (r + a - 1) := by
      rw [sum_const, nsmul_eq_mul, ha_def]
    have e3 : ∑ o ∈ univ.filter (fun o => (.inr o : GW g f) ∈ Ts), ownerOut Ss o =
        #{y ∈ TY | y.1 ∉ vpart Ss} := by
      rw [sum_option_filter, hTY_def]
      simp only [ownerOut, ite_self, zero_add]
      exact sum_ite_zero_one _ _
    have e4 := sum_le_sum (s := univ.filter (fun o => (.inr o : GW g f) ∈ Ts))
      (fun o ho => card_nbr_inr (G := G) hST (o := o) (by simpa using ho))
    rw [← hr_def, ← ha_def] at e4
    linarith
  -- slack vertices of `S*` owned by `T`
  have hSY : (#SY : ℤ) = #{y ∈ SY | y.1 ∉ vpart Ts} +
      ∑ t ∈ vpart Ts, (#{i : Fin (f t - g t) | (.inr (some ⟨t, i⟩) : GW g f) ∈ Ss} : ℤ) := by
    have h := card_filter_add_card_filter_not (s := SY) (fun y => y.1 ∉ vpart Ts)
    have h2 : #{y ∈ SY | ¬ y.1 ∉ vpart Ts} =
        ∑ t ∈ vpart Ts, #{i : Fin (f t - g t) | (.inr (some ⟨t, i⟩) : GW g f) ∈ Ss} := by
      rw [hSY_def, filter_filter, card_filter_slack,
        ← sum_filter_add_sum_filter_not univ (· ∈ vpart Ts)]
      rw [sum_eq_zero (s := univ.filter fun v => v ∉ vpart Ts)]
      · rw [add_zero]
        refine sum_congr (by ext; simp) fun t ht => ?_
        congr 1; ext i; simp [ht]
      · intro v hv
        simp only [mem_filter, mem_univ, true_and] at hv
        rw [card_eq_zero, filter_eq_empty_iff]
        intro i _ hi
        exact hi.2 (by simpa using hv)
    have h2' : ∑ t ∈ vpart Ts, (#{i : Fin (f t - g t) | (.inr (some ⟨t, i⟩) : GW g f) ∈ Ss} : ℤ) =
        ((#{y ∈ SY | ¬ y.1 ∉ vpart Ts} : ℕ) : ℤ) := by
      rw [h2, Nat.cast_sum]
    rw [h2', ← h]
    push_cast
    ring
  have hN : (#{y : Slack g f | (.inr (some y) : GW g f) ∈ Ss ∪ Ts ∧
      y.1 ∉ vpart Ss ∪ vpart Ts} : ℤ) ≤
        #{y ∈ SY | y.1 ∉ vpart Ts} + #{y ∈ TY | y.1 ∉ vpart Ss} := by
    have : #{y : Slack g f | (.inr (some y) : GW g f) ∈ Ss ∪ Ts ∧ y.1 ∉ vpart Ss ∪ vpart Ts} ≤
        #{y ∈ SY | y.1 ∉ vpart Ts} + #{y ∈ TY | y.1 ∉ vpart Ss} := by
      refine le_trans (card_le_card ?_) (card_union_le _ _)
      intro y hy
      rw [hSY_def, hTY_def]
      simp only [mem_filter, mem_univ, true_and, mem_union, not_or] at hy ⊢
      rcases hy.1 with h | h
      · exact Or.inl ⟨h, hy.2.2⟩
      · exact Or.inr ⟨h, hy.2.1⟩
    exact_mod_cast this
  have hI : (if ∃ o : Option (Slack g f), (.inr o : GW g f) ∉ Ss ∪ Ts then (1 : ℤ) else 0) ≤ r := by
    split_ifs with h
    · obtain ⟨o, ho⟩ := h
      have : 0 < r := by
        rw [hr_def]; exact card_pos.2 ⟨o, by simpa using ho⟩
      omega
    · positivity
  have hIle :
      (if ∃ o : Option (Slack g f), (.inr o : GW g f) ∉ Ss ∪ Ts then (1 : ℤ) else 0) ≤ 1 := by
    split_ifs <;> norm_num
  have key := int_ineq a r _ hIle hI
  have hzS : (0 : ℤ) ≤ if (.inr none : GW g f) ∈ Ss then (p : ℤ) else 0 := by
    split_ifs <;> positivity
  have hzT : (if (.inr none : GW g f) ∈ Ts then (p : ℤ) else 0) ≤
      if (.inr none : GW g f) ∈ Ts then 1 else 0 := by
    split_ifs <;> omega
  unfold tutteRHS lovaszRHS
  rw [hFS, hFT, sum_gw (A := Ts), hDT1]
  linarith

/-- The deficiency of the gadget is at least the Lovász deficiency minus one. -/
theorem deficiency_ge (hgf : ∀ v, g v ≤ f v) {Ss Ts : Finset (GW g f)} (hST : Disjoint Ss Ts) :
    lovaszRHS G g f (vpart Ss) (vpart Ts) - hCount G g f (vpart Ss) (vpart Ts) - 1 ≤
      tutteRHS (G := G) Ss Ts - FFactor.oddCount (gadget G g f) (fs g f) Ss Ts := by
  have h1 := tutteRHS_ge (G := G) hgf hST
  have h2 := oddCount_le (G := G) (Ss := Ss) (Ts := Ts) hgf
  have : ((if ∃ o : Option (Slack g f), (.inr o : GW g f) ∉ Ss ∪ Ts then 1 else 0 : ℕ) : ℤ) =
      if ∃ o : Option (Slack g f), (.inr o : GW g f) ∉ Ss ∪ Ts then 1 else 0 := by
    split_ifs <;> rfl
  have h2' : (FFactor.oddCount (gadget G g f) (fs g f) Ss Ts : ℤ) ≤
      hCount G g f (vpart Ss) (vpart Ts) +
      #{y : Slack g f | (.inr (some y) : GW g f) ∈ Ss ∪ Ts ∧ y.1 ∉ vpart Ss ∪ vpart Ts} +
      (if ∃ o : Option (Slack g f), (.inr o : GW g f) ∉ Ss ∪ Ts then 1 else 0) := by
    rw [← this]; exact_mod_cast h2
  linarith

/-- The Tutte deficiency of the gadget is even. -/
theorem deficiency_even (hgf : ∀ v, g v ≤ f v) {Ss Ts : Finset (GW g f)} (hST : Disjoint Ss Ts) :
    ∃ k : ℤ, tutteRHS (G := G) Ss Ts - FFactor.oddCount (gadget G g f) (fs g f) Ss Ts = 2 * k := by
  obtain ⟨m, hm⟩ := even_deficiency (gadget G g f) (fs g f) Ss Ts hST
  obtain ⟨n, hn⟩ := sum_fs_univ hgf
  unfold tutteRHS
  refine ⟨m - n - ∑ v ∈ Ts, (fs g f v : ℤ) - FFactor.oddCount (gadget G g f) (fs g f) Ss Ts, ?_⟩
  have hm' := congrArg (fun k : ℕ => (k : ℤ)) hm
  have hn' := congrArg (fun k : ℕ => (k : ℤ)) hn
  push_cast at hm' hn'
  linarith

/-- **Sufficiency.** -/
theorem exists_gf_of_lovasz (hgf : ∀ v, g v ≤ f v)
    (h : ∀ S T : Finset V, Disjoint S T → (hCount G g f S T : ℤ) ≤ lovaszRHS G g f S T) :
    ∃ H : SimpleGraph V, H ≤ G ∧ ∀ v, g v ≤ #{u | H.Adj v u} ∧ #{u | H.Adj v u} ≤ f v := by
  obtain ⟨Hs, _, hHs, hdeg⟩ := (FFactor.tutte_f_factor (gadget G g f) (fs g f)).2 (by
    intro Ss Ts hST
    have hST' : Disjoint (vpart Ss) (vpart Ts) := by
      rw [Finset.disjoint_left]
      intro a h1 h2
      simp only [mem_vpart] at h1 h2
      exact Finset.disjoint_left.1 hST h1 h2
    have h1 := h _ _ hST'
    have h2 := deficiency_ge (G := G) hgf hST
    obtain ⟨k, hk⟩ := deficiency_even (G := G) hgf hST
    unfold tutteRHS at h2 hk
    have : (0 : ℤ) ≤ 2 * k := by omega
    linarith)
  exact exists_gf_of_factor Hs hHs (fun x => (degree_eq_card Hs x).symm.trans (hdeg x)) hgf

/-- **Necessity.** -/
theorem lovasz_of_exists_gf (H : SimpleGraph V) (hHG : H ≤ G)
    (hdeg : ∀ v, g v ≤ #{u | H.Adj v u} ∧ #{u | H.Adj v u} ≤ f v) (hgf : ∀ v, g v ≤ f v)
    (S T : Finset V) (hST : Disjoint S T) :
    (hCount G g f S T : ℤ) ≤ lovaszRHS G g f S T := by
  obtain ⟨Hs, hHs, hdegs⟩ := exists_factor_of_gf H hHG hdeg
  obtain ⟨e, he⟩ : ∃ e : V ↪ GW g f, ⇑e = Sum.inl := ⟨⟨Sum.inl, Sum.inl_injective⟩, rfl⟩
  have hvS : vpart (S.map e) = S := by ext; simp [he]
  have hvT : vpart (T.map e) = T := by ext; simp [he]
  have hST' : Disjoint (S.map e) (T.map e) := (disjoint_map e).2 hST
  have ht := (FFactor.tutte_f_factor (gadget G g f) (fs g f)).1
    ⟨Hs, inferInstance, hHs, fun x => (degree_eq_card Hs x).trans (hdegs x)⟩ _ _ hST'
  have ht' : (FFactor.oddCount (gadget G g f) (fs g f) (S.map e) (T.map e) : ℤ) ≤
      tutteRHS (G := G) (S.map e) (T.map e) := ht
  have hT : tutteRHS (G := G) (S.map e) (T.map e) = lovaszRHS G g f S T := by
    unfold tutteRHS lovaszRHS
    rw [sum_map, sum_map, sum_map]
    simp only [he, fs_inl]
    have h0 : ∀ t ∈ T, (#{u ∈ (gadget G g f).neighborFinset (e t) | u ∉ S.map e} : ℤ) =
        #{u ∈ G.neighborFinset t | u ∉ S} + ((f t : ℤ) - g t) := by
      intro t _
      rw [show e t = Sum.inl t from congrFun he t, card_nbr_inl, hvS, filter_true_of_mem
        (p := fun i : Fin (f t - g t) => (.inr (some ⟨t, i⟩) : GW g f) ∉ S.map e)
        (fun i _ => by simp [he]), card_univ, Fintype.card_fin, Nat.cast_add,
        Nat.cast_sub (hgf t)]
    rw [sum_congr rfl h0]
    simp only [sum_add_distrib, sum_sub_distrib]
    ring
  have hq := hCount_le_oddCount (G := G) (Ss := S.map e) (Ts := T.map e)
  rw [hvS, hvT] at hq
  rw [hT] at ht'
  have hq' : (hCount G g f S T : ℤ) ≤
      FFactor.oddCount (gadget G g f) (fs g f) (S.map e) (T.map e) :=
    by exact_mod_cast hq
  linarith

theorem lovaszRHS_eq [DecidableRel G.Adj] (S T : Finset V) :
    lovaszRHS G g f S T = ∑ v ∈ S, (f v : ℤ) +
      ∑ v ∈ T, ((#{u ∈ G.neighborFinset v | u ∉ S} : ℤ) - g v) := by
  unfold lovaszRHS
  congr 1
  refine sum_congr rfl fun v _ => ?_
  congr 1
  congr 1
  congr 1
  ext u
  simp

/-- **Lovász's (g,f)-factor theorem** (library form). -/
theorem lovasz_gf_factor (G : SimpleGraph V) [DecidableRel G.Adj] (g f : V → ℕ)
    (hgf : ∀ v, g v ≤ f v) :
    (∃ H : SimpleGraph V, ∃ _ : DecidableRel H.Adj, H ≤ G ∧
        ∀ v, g v ≤ H.degree v ∧ H.degree v ≤ f v) ↔
      ∀ S T : Finset V, Disjoint S T →
        (hCount G g f S T : ℤ) ≤ ∑ v ∈ S, (f v : ℤ) +
          ∑ v ∈ T, ((#{u ∈ G.neighborFinset v | u ∉ S} : ℤ) - g v) := by
  constructor
  · rintro ⟨H, _, hHG, hdeg⟩ S T hST
    rw [← lovaszRHS_eq (G := G) (g := g) (f := f)]
    exact lovasz_of_exists_gf H hHG (fun v => by rw [← degree_eq_card H v]; exact hdeg v) hgf
      S T hST
  · intro h
    obtain ⟨H, hHG, hdeg⟩ := exists_gf_of_lovasz hgf (fun S T hST => by
      rw [lovaszRHS_eq (G := G) (g := g) (f := f)]; exact h S T hST)
    exact ⟨H, inferInstance, hHG, fun v => by rw [degree_eq_card H v]; exact hdeg v⟩

/-- For `g < f` there are no tight components. -/
theorem hCount_eq_zero_of_lt (hgf : ∀ v, g v < f v) (S T : Finset V) : hCount G g f S T = 0 := by
  unfold hCount
  rw [Nat.card_eq_zero]
  left
  constructor
  rintro ⟨c, hc, -⟩
  induction c using ConnectedComponent.ind with | h w => ?_
  exact (hgf w).ne (hc w rfl)

/-- **Heinrich–Hell–Kirkpatrick–Liu** (library form). -/
theorem gf_factor_of_lt (G : SimpleGraph V) [DecidableRel G.Adj] (g f : V → ℕ)
    (hgf : ∀ v, g v < f v) :
    (∃ H : SimpleGraph V, ∃ _ : DecidableRel H.Adj, H ≤ G ∧
        ∀ v, g v ≤ H.degree v ∧ H.degree v ≤ f v) ↔
      ∀ S T : Finset V, Disjoint S T →
        0 ≤ ∑ v ∈ S, (f v : ℤ) + ∑ v ∈ T, ((#{u ∈ G.neighborFinset v | u ∉ S} : ℤ) - g v) := by
  rw [lovasz_gf_factor G g f (fun v => (hgf v).le)]
  simp only [hCount_eq_zero_of_lt (G := G) hgf, Nat.cast_zero]

/-- Sanity check: for `g = f`, `h(S, T)` is Tutte's `q(S, T)`. -/
theorem hCount_self (G : SimpleGraph V) (f : V → ℕ) (S T : Finset V) :
    hCount G f f S T = FFactor.oddCount G f S T := by
  unfold hCount FFactor.oddCount
  simp

end GFFactor
