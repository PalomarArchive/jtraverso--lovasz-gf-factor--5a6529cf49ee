/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import Mathlib
public import FFactorLib.FFactorCount
public import LovaszGF.Gadget

/-!
# (g,f)-factors of `G` and `fs`-factors of the gadget

* `exists_gf_of_factor`: an `fs`-factor of the gadget restricts to a (g,f)-factor of `G`.
* `exists_factor_of_gf`: a (g,f)-factor of `G` extends to an `fs`-factor of the gadget; the unused
  slack vertices (and `none` when `∑ g` is odd) are matched inside the clique.
-/

@[expose] public section

open Finset SimpleGraph Classical

namespace GFFactor

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {g f : V → ℕ}

theorem degree_eq_card {X : Type*} [Fintype X] (H : SimpleGraph X) (v : X)
    [Fintype (H.neighborSet v)] : H.degree v = #{u | H.Adj v u} := by
  rw [← card_neighborFinset_eq_degree]
  congr 1
  ext u
  simp

theorem card_filter_option {α : Type*} [Fintype α] (P : Option α → Prop) [DecidablePred P] :
    #{o | P o} = (if P none then 1 else 0) + #{a | P (some a)} := by
  simp only [card_filter, Fintype.sum_option]

omit [DecidableEq V] in
theorem card_filter_slack (P : Slack g f → Prop) [DecidablePred P] :
    #{y | P y} = ∑ v, #{i : Fin (f v - g v) | P ⟨v, i⟩} := by
  simp only [card_filter, Fintype.sum_sigma]

/-- Slack vertices of `a`, filtered by a predicate on the index. -/
theorem card_owner (a : V) (P : Fin (f a - g a) → Prop) [DecidablePred P] :
    #{o : Option (Slack g f) | ∃ i, o = some ⟨a, i⟩ ∧ P i} = #{i | P i} := by
  symm
  apply card_bij (fun i _ => (some ⟨a, i⟩ : Option (Slack g f)))
  · intro i hi
    simp only [mem_filter, mem_univ, true_and] at hi ⊢
    exact ⟨i, rfl, hi⟩
  · intro i _ j _ h
    simpa using h
  · intro o ho
    simp only [mem_filter, mem_univ, true_and] at ho
    obtain ⟨i, rfl, hi⟩ := ho
    exact ⟨i, by simpa using hi, rfl⟩

theorem card_fin_lt (n k : ℕ) : #{i : Fin n | i.val < k} = min k n := by
  have : (univ.filter fun i : Fin n => i.val < k).map Fin.valEmbedding = range (min k n) := by
    ext x
    simp only [mem_map, mem_filter, mem_univ, true_and, Fin.valEmbedding_apply, mem_range]
    constructor
    · rintro ⟨i, hi, rfl⟩; have := i.isLt; omega
    · intro hx; exact ⟨⟨x, by omega⟩, (show x < k by omega), rfl⟩
  rw [← card_map, this, card_range]

theorem card_fin_ge (n k : ℕ) : #{i : Fin n | k ≤ i.val} = n - k := by
  have h := card_filter_add_card_filter_not (s := (univ : Finset (Fin n))) (fun i => i.val < k)
  rw [card_univ, Fintype.card_fin, card_fin_lt] at h
  have : #{i : Fin n | k ≤ i.val} = #{i : Fin n | ¬ i.val < k} :=
    FFactor.card_filter_congr' _ _ (fun i => by omega)
  omega

omit [Fintype V] [DecidableEq V] in
theorem adj_inl_inr_iff {a : V} {o : Option (Slack g f)} :
    (gadget G g f).Adj (.inl a) (.inr o) ↔ ∃ i, o = some ⟨a, i⟩ := by
  rcases o with _ | ⟨v, i⟩
  · simp
  · simp only [gadget_inl_some, Option.some.injEq]
    constructor
    · rintro rfl; exact ⟨i, rfl⟩
    · rintro ⟨j, hj⟩; exact (Sigma.mk.inj_iff.1 hj).1

theorem card_adj_inl_inr (a : V) :
    #{o : Option (Slack g f) | (gadget G g f).Adj (.inl a) (.inr o)} = f a - g a := by
  rw [FFactor.card_filter_congr' _ (fun o => ∃ i, o = some ⟨a, i⟩ ∧ True)
    (fun o => by rw [adj_inl_inr_iff]; simp), card_owner]
  simp

/-- An `fs`-factor of the gadget restricts to a (g,f)-factor of `G`. -/
theorem exists_gf_of_factor (Hs : SimpleGraph (GW g f)) (hHs : Hs ≤ gadget G g f)
    (hdeg : ∀ x, #{u | Hs.Adj x u} = fs g f x) (hgf : ∀ v, g v ≤ f v) :
    ∃ H : SimpleGraph V, H ≤ G ∧ ∀ v, g v ≤ #{u | H.Adj v u} ∧ #{u | H.Adj v u} ≤ f v := by
  refine ⟨Hs.comap Sum.inl, fun a b h => hHs h, fun v => ?_⟩
  have h1 : #{a | Hs.Adj (.inl v) (.inl a)} + #{o | Hs.Adj (.inl v) (.inr o)} = f v := by
    have := hdeg (.inl v)
    rw [FFactor.card_filter_sum_type, fs_inl] at this
    exact this
  have h2 : #{o | Hs.Adj (.inl v) (.inr o)} ≤
      #{o : Option (Slack g f) | (gadget G g f).Adj (.inl v) (.inr o)} := by
    apply card_le_card
    intro o ho
    simp only [mem_filter, mem_univ, true_and] at ho ⊢
    exact hHs ho
  rw [card_adj_inl_inr] at h2
  show g v ≤ #{a | Hs.Adj (.inl v) (.inl a)} ∧ #{a | Hs.Adj (.inl v) (.inl a)} ≤ f v
  have := hgf v
  omega

section Extend

variable (H : SimpleGraph V)

/-- The slack vertices left unused by a (g,f)-factor with degrees `d`. -/
def unused (d : V → ℕ) : Option (Slack g f) → Prop
  | none => (∑ v, g v) % 2 = 1
  | some y => f y.1 - d y.1 ≤ y.2.val

/-- Adjacency of the extension of a (g,f)-factor to the gadget. -/
def extAdj (d : V → ℕ) (M : Option (Slack g f) → Option (Slack g f) → Prop) :
    GW g f → GW g f → Prop
  | .inl a, .inl b => H.Adj a b
  | .inl a, .inr (some y) => y.1 = a ∧ y.2.val < f a - d a
  | .inr (some y), .inl a => y.1 = a ∧ y.2.val < f a - d a
  | .inl _, .inr none => False
  | .inr none, .inl _ => False
  | .inr x, .inr y => M x y

theorem matching_card {X : Type*} [Fintype X] {Γ : SimpleGraph X} {M : Γ.Subgraph}
    (hM : M.IsMatching) (x : X) : #{y | M.Adj x y} = if x ∈ M.verts then 1 else 0 := by
  split_ifs with hx
  · obtain ⟨w, hw, hu⟩ := hM hx
    rw [card_eq_one]
    refine ⟨w, ?_⟩
    ext y
    simp only [mem_filter, mem_univ, true_and, mem_singleton]
    exact ⟨hu y, fun h => by rw [h]; exact hw⟩
  · rw [card_eq_zero, filter_eq_empty_iff]
    intro y _ h
    exact hx (M.edge_vert h)

/-- A (g,f)-factor of `G` extends to an `fs`-factor of the gadget. -/
theorem exists_factor_of_gf (hHG : H ≤ G)
    (hdeg : ∀ v, g v ≤ #{u | H.Adj v u} ∧ #{u | H.Adj v u} ≤ f v) :
    ∃ Hs : SimpleGraph (GW g f), Hs ≤ gadget G g f ∧ ∀ x, #{u | Hs.Adj x u} = fs g f x := by
  set d : V → ℕ := fun v => #{u | H.Adj v u} with hd
  have hdeg' : ∀ v, g v ≤ d v ∧ d v ≤ f v := hdeg
  -- the unused vertices form an even set
  have hcardU : #{o | unused (g := g) (f := f) d o} =
      (∑ v, g v) % 2 + ∑ v, (d v - g v) := by
    rw [card_filter_option, card_filter_slack]
    congr 1
    · split_ifs with h
      · have h' : (∑ v, g v) % 2 = 1 := h
        omega
      · have h' : ¬ (∑ v, g v) % 2 = 1 := h
        omega
    · refine sum_congr rfl fun v _ => ?_
      rw [FFactor.card_filter_congr'
        (fun i : Fin (f v - g v) => unused (g := g) (f := f) d (some ⟨v, i⟩))
        (fun i : Fin (f v - g v) => f v - d v ≤ i.val) (fun i => Iff.rfl), card_fin_ge]
      have := hdeg' v
      omega
  have hsumd : Even (∑ v, d v) := by
    have := H.sum_degrees_eq_twice_card_edges
    rw [show ∑ v, d v = ∑ v, H.degree v from sum_congr rfl fun v _ => (degree_eq_card H v).symm,
      this]
    exact even_two_mul _
  have hsub : ∑ v, (d v - g v) = ∑ v, d v - ∑ v, g v :=
    sum_tsub_distrib _ (fun v _ => (hdeg' v).1)
  have hle : ∑ v, g v ≤ ∑ v, d v := sum_le_sum fun v _ => (hdeg' v).1
  have heven : Even ({o | unused (g := g) (f := f) d o} : Set (Option (Slack g f))).ncard := by
    rw [Set.ncard_eq_toFinset_card', Set.toFinset_ofPred, hcardU, hsub]
    obtain ⟨k, hk⟩ := hsumd
    exact ⟨((∑ v, g v) % 2 + (∑ v, d v - ∑ v, g v)) / 2, by omega⟩
  have hclique : (⊤ : SimpleGraph (Option (Slack g f))).IsClique
      {o | unused (g := g) (f := f) d o} := fun x _ y _ h => h
  obtain ⟨M, hMv, hM⟩ := (hclique.even_iff_exists_isMatching (Set.toFinite _)).1 heven
  -- the extension
  let Hs : SimpleGraph (GW g f) :=
    { Adj := extAdj H d M.Adj
      symm := ⟨by
        rintro (a | _ | y) (b | _ | y') h <;> simp_all [extAdj, H.adj_comm, M.adj_comm]⟩
      loopless := ⟨by
        rintro (a | _ | y) h
        · exact H.loopless.irrefl a h
        · exact (M.adj_sub h) rfl
        · exact (M.adj_sub h) rfl⟩ }
  refine ⟨Hs, ?_, ?_⟩
  · rintro (a | _ | y) (b | _ | y') h <;>
      first
      | exact hHG h
      | exact (h : False).elim
      | exact h.1
      | exact M.adj_sub h
  · have hMc := matching_card hM
    rw [hMv] at hMc
    rintro (a | _ | ⟨v, i⟩)
    · rw [FFactor.card_filter_sum_type]
      have h1 : #{b | Hs.Adj (.inl a) (.inl b)} = d a := rfl
      have h2 : #{o | Hs.Adj (.inl a) (.inr o)} = f a - d a := by
        rw [FFactor.card_filter_congr' _ (fun o => ∃ i, o = some ⟨a, i⟩ ∧ i.val < f a - d a)
          (fun o => by
            rcases o with _ | ⟨w, j⟩
            · simp [Hs, extAdj]
            · simp only [Hs, extAdj, Option.some.injEq]
              constructor
              · rintro ⟨rfl, h⟩; exact ⟨j, rfl, h⟩
              · rintro ⟨k, hk, h⟩
                obtain ⟨rfl, hk'⟩ := Sigma.mk.inj_iff.1 hk
                rw [eq_of_heq hk']; exact ⟨rfl, h⟩),
          card_owner, card_fin_lt]
        have := hdeg' a
        omega
      rw [h1, h2, fs_inl]
      have := hdeg' a
      omega
    · rw [FFactor.card_filter_sum_type, fs_none]
      have h1 : #{b | Hs.Adj (.inr none) (.inl b)} = 0 := by
        rw [card_eq_zero, filter_eq_empty_iff]; intro b _ h; exact h
      have h2 : #{o | Hs.Adj (.inr none) (.inr o)} = #{o | M.Adj none o} := rfl
      rw [h1, h2, hMc]
      by_cases hu : unused (g := g) (f := f) d none
      · rw [ite_eq_left (show none ∈ {o | unused (g := g) (f := f) d o} from hu)]
        have : (∑ v, g v) % 2 = 1 := hu
        omega
      · rw [ite_eq_right (show none ∉ {o | unused (g := g) (f := f) d o} from hu)]
        have : ¬ (∑ v, g v) % 2 = 1 := hu
        omega
    · rw [FFactor.card_filter_sum_type, fs_some]
      have h1 : #{b | Hs.Adj (.inr (some ⟨v, i⟩)) (.inl b)} =
          if i.val < f v - d v then 1 else 0 := by
        have hA : ∀ b, Hs.Adj (.inr (some ⟨v, i⟩)) (.inl b) ↔ v = b ∧ i.val < f b - d b :=
          fun b => Iff.rfl
        split_ifs with h
        · rw [card_eq_one]; refine ⟨v, ?_⟩; ext b
          simp only [mem_filter, mem_univ, true_and, mem_singleton, hA]
          constructor
          · rintro ⟨rfl, _⟩; rfl
          · rintro rfl; exact ⟨rfl, h⟩
        · rw [card_eq_zero, eq_empty_iff_forall_notMem]
          intro b hb
          simp only [mem_filter, mem_univ, true_and, hA] at hb
          obtain ⟨rfl, h'⟩ := hb
          exact h h'
      have h2 : #{o | Hs.Adj (.inr (some ⟨v, i⟩)) (.inr o)} = #{o | M.Adj (some ⟨v, i⟩) o} := rfl
      rw [h1, h2, hMc]
      by_cases hu : unused (g := g) (f := f) d (some ⟨v, i⟩)
      · rw [ite_eq_left (show some ⟨v, i⟩ ∈ {o | unused (g := g) (f := f) d o} from hu)]
        have : f v - d v ≤ i.val := hu
        rw [ite_eq_right (show ¬ (i.val < f v - d v) by omega)]
      · rw [ite_eq_right (show some ⟨v, i⟩ ∉ {o | unused (g := g) (f := f) d o} from hu)]
        have : ¬ f v - d v ≤ i.val := hu
        rw [ite_eq_left (show i.val < f v - d v by omega)]

end Extend

end GFFactor
