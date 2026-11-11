/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import Mathlib
public import FFactorLib.FFactor
public import FFactorLib.FFactorComp
public import FFactorLib.FFactorCount
public import LovaszGF.Factor

/-!
# Components of the gadget minus `S* ∪ T*`

For disjoint `S*, T*` in the gadget, with `V`-parts `S, T`, every component of
`G* − (S* ∪ T*)` either is a component `C` of `G − (S ∪ T)` all of whose slack vertices lie in
`S* ∪ T*` (`C` *closed*), or contains a slack vertex outside `S* ∪ T*`; the latter form at most one
component (the slack vertices form a clique).

* `hCount_le_oddCount`: `h(S, T) ≤ q*(S*, T*)`.
* `oddCount_le`: `q*(S*, T*) ≤ h(S, T) + N + [some slack vertex is outside S* ∪ T*]`, where `N`
  counts the slack vertices in `S* ∪ T*` whose owner is outside `S ∪ T`.
-/

@[expose] public section

open Finset SimpleGraph Classical

namespace GFFactor

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {g f : V → ℕ}
  {Ss Ts : Finset (GW g f)}

set_option quotPrecheck false

local notation "ΓG" =>
  (gadget G g f).induce ((Ss ∪ Ts : Finset (GW g f)) : Set (GW g f))ᶜ
local notation "ΛG" => G.induce ((vpart Ss ∪ vpart Ts : Finset V) : Set V)ᶜ

theorem inl_mem_compl {w : V} :
    w ∈ ((vpart Ss ∪ vpart Ts : Finset V) : Set V)ᶜ ↔
      (.inl w : GW g f) ∈ ((Ss ∪ Ts : Finset (GW g f)) : Set (GW g f))ᶜ := by
  simp

variable (G Ss Ts) in
/-- The inclusion `G − (S ∪ T) → G* − (S* ∪ T*)`. -/
def emb : ΛG →g ΓG where
  toFun w := ⟨.inl w.1, inl_mem_compl.1 w.2⟩
  map_rel' h := h

variable (G Ss Ts) in
/-- A component of `G − (S ∪ T)` is closed if all its slack vertices are in `S* ∪ T*`. -/
def Closed (C : (ΛG).ConnectedComponent) : Prop :=
  ∀ w, (ΛG).connectedComponentMk w = C →
    ∀ i : Fin (f w.1 - g w.1), (.inr (some ⟨w.1, i⟩) : GW g f) ∈ Ss ∪ Ts

variable (G Ss Ts) in
/-- A component of `G − (S ∪ T)` is tight if `g = f` on it. -/
def Tight (C : (ΛG).ConnectedComponent) : Prop :=
  ∀ w, (ΛG).connectedComponentMk w = C → g w.1 = f w.1

theorem closed_of_tight {C : (ΛG).ConnectedComponent} (h : Tight G Ss Ts C) :
    Closed G Ss Ts C := by
  intro w hw i
  have := h w hw
  have := i.2
  omega

variable (G Ss Ts) in
/-- Label of a vertex of `G`. -/
noncomputable def rho (a : V) : Option (ΛG).ConnectedComponent :=
  if h : a ∈ ((vpart Ss ∪ vpart Ts : Finset V) : Set V)ᶜ then
    (if Closed G Ss Ts ((ΛG).connectedComponentMk ⟨a, h⟩) then
      some ((ΛG).connectedComponentMk ⟨a, h⟩) else none)
  else none

variable (G Ss Ts) in
/-- Label of a vertex of `G* − (S* ∪ T*)`. -/
noncomputable def phi (x : ↥((Ss ∪ Ts : Finset (GW g f)) : Set (GW g f))ᶜ) :
    Option (ΛG).ConnectedComponent :=
  Sum.elim (rho G Ss Ts) (fun _ => none) x.1

theorem phi_emb (w : ↥((vpart Ss ∪ vpart Ts : Finset V) : Set V)ᶜ) :
    phi G Ss Ts (emb G Ss Ts w) = if Closed G Ss Ts ((ΛG).connectedComponentMk w) then
      some ((ΛG).connectedComponentMk w) else none := by
  change rho G Ss Ts w.1 = _
  unfold rho
  rw [dite_eq_left w.2]

theorem phi_inl_some {a : V} {i : Fin (f a - g a)}
    (ha : (.inl a : GW g f) ∈ ((Ss ∪ Ts : Finset (GW g f)) : Set (GW g f))ᶜ)
    (hy : (.inr (some ⟨a, i⟩) : GW g f) ∈ ((Ss ∪ Ts : Finset (GW g f)) : Set (GW g f))ᶜ) :
    phi G Ss Ts ⟨.inl a, ha⟩ = none := by
  have ha' := inl_mem_compl.2 ha
  change rho G Ss Ts a = none
  unfold rho
  rw [dite_eq_left ha', ite_eq_right]
  intro hc
  exact hy (by simpa using hc ⟨a, ha'⟩ rfl i)

theorem phi_adj (x y : ↥((Ss ∪ Ts : Finset (GW g f)) : Set (GW g f))ᶜ) (h : (ΓG).Adj x y) :
    phi G Ss Ts x = phi G Ss Ts y := by
  obtain ⟨x, hx⟩ := x
  obtain ⟨y, hy⟩ := y
  change (gadget G g f).Adj x y at h
  rcases x with a | _ | ⟨v, i⟩ <;> rcases y with b | _ | ⟨v', i'⟩
  · have ha := inl_mem_compl.2 hx
    have hb := inl_mem_compl.2 hy
    have hab : (ΛG).connectedComponentMk ⟨a, ha⟩ = (ΛG).connectedComponentMk ⟨b, hb⟩ :=
      ConnectedComponent.sound (Adj.reachable (G := ΛG) h)
    change rho G Ss Ts a = rho G Ss Ts b
    unfold rho
    rw [dite_eq_left ha, dite_eq_left hb, hab]
  · exact absurd h (by simp)
  · simp only [gadget_inl_some] at h
    subst h
    rw [phi_inl_some hx hy]; rfl
  · exact absurd h (by simp)
  · rfl
  · rfl
  · simp only [gadget_some_inl] at h
    subst h
    rw [phi_inl_some hy hx]; rfl
  · rfl
  · rfl

variable (G Ss Ts) in
/-- The label of a component of `G* − (S* ∪ T*)`. -/
noncomputable def phiBar : (ΓG).ConnectedComponent → Option (ΛG).ConnectedComponent :=
  ConnectedComponent.lift (phi G Ss Ts)
    (fun _ _ p _ => FFactor.label_eq_of_reachable _ _ phi_adj ⟨p⟩)

theorem phiBar_mk (x) : phiBar G Ss Ts ((ΓG).connectedComponentMk x) = phi G Ss Ts x := rfl

theorem mk_emb (w) : (ΓG).connectedComponentMk (emb G Ss Ts w) =
    ((ΛG).connectedComponentMk w).map (emb G Ss Ts) := by
  rw [ConnectedComponent.map_mk]

theorem mk_emb_eq {w w'} (h : (ΛG).connectedComponentMk w = (ΛG).connectedComponentMk w') :
    (ΓG).connectedComponentMk (emb G Ss Ts w) = (ΓG).connectedComponentMk (emb G Ss Ts w') := by
  rw [mk_emb, mk_emb, h]

theorem phiBar_map {C : (ΛG).ConnectedComponent} (hC : Closed G Ss Ts C) :
    phiBar G Ss Ts (C.map (emb G Ss Ts)) = some C := by
  induction C using ConnectedComponent.ind with | h w => ?_
  rw [← mk_emb, phiBar_mk, phi_emb, ite_eq_left hC]

theorem eq_emb_of_phi {x} {C : (ΛG).ConnectedComponent} (h : phi G Ss Ts x = some C) :
    ∃ w, x = emb G Ss Ts w ∧ (ΛG).connectedComponentMk w = C ∧ Closed G Ss Ts C := by
  obtain ⟨x, hx⟩ := x
  rcases x with a | o
  · have ha := inl_mem_compl.2 hx
    change rho G Ss Ts a = some C at h
    unfold rho at h
    rw [dite_eq_left ha] at h
    by_cases hc : Closed G Ss Ts ((ΛG).connectedComponentMk ⟨a, ha⟩)
    · rw [ite_eq_left hc] at h
      cases h
      exact ⟨⟨a, ha⟩, rfl, rfl, hc⟩
    · rw [ite_eq_right hc] at h
      cases h
  · simp [phi] at h

theorem eq_map_of_phiBar {c} {C : (ΛG).ConnectedComponent} (h : phiBar G Ss Ts c = some C) :
    c = C.map (emb G Ss Ts) ∧ Closed G Ss Ts C := by
  induction c using ConnectedComponent.ind with | h x => ?_
  obtain ⟨w, rfl, rfl, hc⟩ := eq_emb_of_phi (x := x) h
  exact ⟨mk_emb w, hc⟩

/-- The fibre of a closed component. -/
theorem mem_fiber_iff {C : (ΛG).ConnectedComponent} (hC : Closed G Ss Ts C) (x) :
    (ΓG).connectedComponentMk x = C.map (emb G Ss Ts) ↔
      ∃ w, (ΛG).connectedComponentMk w = C ∧ emb G Ss Ts w = x := by
  constructor
  · intro h
    have h1 : phi G Ss Ts x = some C := by rw [← phiBar_mk, h, phiBar_map hC]
    obtain ⟨w, rfl, hw, -⟩ := eq_emb_of_phi h1
    exact ⟨w, hw, rfl⟩
  · rintro ⟨w, rfl, rfl⟩
    exact mk_emb w

theorem card_adj_inl (a : V) :
    #{t ∈ Ts | (gadget G g f).Adj (.inl a) t} =
      #{t ∈ vpart Ts | G.Adj a t} +
        #{i : Fin (f a - g a) | (.inr (some ⟨a, i⟩) : GW g f) ∈ Ts} := by
  have h0 : #{t ∈ Ts | (gadget G g f).Adj (.inl a) t} =
      #{t | t ∈ Ts ∧ (gadget G g f).Adj (.inl a) t} := by
    congr 1; ext; simp
  rw [h0, FFactor.card_filter_sum_type]
  congr 1
  · congr 1; ext; simp
  · rw [FFactor.card_filter_congr' _
      (fun o => ∃ i, o = some ⟨a, i⟩ ∧ (.inr (some ⟨a, i⟩) : GW g f) ∈ Ts)
      (fun o => by
        rw [adj_inl_inr_iff]
        constructor
        · rintro ⟨h, i, rfl⟩; exact ⟨i, rfl, h⟩
        · rintro ⟨i, rfl, h⟩; exact ⟨h, i, rfl⟩), card_owner]

/-- Parity sums agree on closed tight components. -/
theorem sum_fiber_eq {C : (ΛG).ConnectedComponent} (hC : Tight G Ss Ts C) :
    ∑ x ∈ univ.filter (fun x => (ΓG).connectedComponentMk x = C.map (emb G Ss Ts)),
        (fs g f x + #{t ∈ Ts | (gadget G g f).Adj x t}) =
      ∑ w ∈ univ.filter (fun w => (ΛG).connectedComponentMk w = C),
        (f w + #{t ∈ vpart Ts | G.Adj w t}) := by
  symm
  apply sum_bij (fun w _ => emb G Ss Ts w)
  · intro w hw
    simp only [mem_filter, mem_univ, true_and] at hw ⊢
    exact (mem_fiber_iff (closed_of_tight hC) _).2 ⟨w, hw, rfl⟩
  · intro w _ w' _ h
    have : (Sum.inl w.1 : GW g f) = Sum.inl w'.1 := congrArg Subtype.val h
    exact Subtype.ext (Sum.inl_injective this)
  · intro x hx
    simp only [mem_filter, mem_univ, true_and] at hx
    obtain ⟨w, hw, rfl⟩ := (mem_fiber_iff (closed_of_tight hC) _).1 hx
    exact ⟨w, by simpa using hw, rfl⟩
  · intro w hw
    simp only [mem_filter, mem_univ, true_and] at hw
    show _ = fs g f (.inl w.1) + #{t ∈ Ts | (gadget G g f).Adj (.inl w.1) t}
    rw [fs_inl, card_adj_inl]
    have hgw := hC w hw
    have : #{i : Fin (f w.1 - g w.1) | (.inr (some ⟨w.1, i⟩) : GW g f) ∈ Ts} = 0 := by
      rw [card_eq_zero, filter_eq_empty_iff]
      intro i _ _
      have := i.2
      omega
    omega

/-- A component labelled `none` contains a slack vertex outside `S* ∪ T*`. -/
theorem exists_inr_of_phi {x} (h : phi G Ss Ts x = none) :
    ∃ o, ∃ ho : (.inr o : GW g f) ∈ ((Ss ∪ Ts : Finset (GW g f)) : Set (GW g f))ᶜ,
      (ΓG).connectedComponentMk x = (ΓG).connectedComponentMk ⟨.inr o, ho⟩ := by
  obtain ⟨x, hx⟩ := x
  rcases x with a | o
  · have ha := inl_mem_compl.2 hx
    change rho G Ss Ts a = none at h
    unfold rho at h
    rw [dite_eq_left ha] at h
    by_cases hc : Closed G Ss Ts ((ΛG).connectedComponentMk ⟨a, ha⟩)
    · rw [ite_eq_left hc] at h
      cases h
    simp only [Closed, not_forall] at hc
    obtain ⟨w, hw, i, hi⟩ := hc
    have hi' : (.inr (some ⟨w.1, i⟩) : GW g f) ∈
        ((Ss ∪ Ts : Finset (GW g f)) : Set (GW g f))ᶜ := by simpa using hi
    refine ⟨some ⟨w.1, i⟩, hi', ?_⟩
    have h1 : (ΓG).connectedComponentMk ⟨.inl a, hx⟩ =
        (ΓG).connectedComponentMk (emb G Ss Ts w) := mk_emb_eq hw.symm
    rw [h1]
    have hadj : (ΓG).Adj (emb G Ss Ts w) ⟨.inr (some ⟨w.1, i⟩), hi'⟩ := by
      change (gadget G g f).Adj (.inl w.1) (.inr (some ⟨w.1, i⟩))
      simp
    exact ConnectedComponent.sound hadj.reachable
  · exact ⟨o, hx, rfl⟩

omit [Fintype V] in
theorem mk_inr_eq (o o' : Option (Slack g f)) (ho ho') :
    (ΓG).connectedComponentMk ⟨(.inr o : GW g f), ho⟩ =
      (ΓG).connectedComponentMk ⟨(.inr o' : GW g f), ho'⟩ := by
  by_cases h : o = o'
  · subst h; rfl
  · exact ConnectedComponent.sound
      (Adj.reachable (G := ΓG) (show (gadget G g f).Adj _ _ by simpa using h))

theorem card_odd_eq (G' : SimpleGraph V) (S T : Finset V) (P : (G'.induce
    ((S ∪ T : Finset V) : Set V)ᶜ).ConnectedComponent → Prop) :
    Nat.card {c // P c} = #{c | P c} := by
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]

/-- `h(S, T) ≤ q*(S*, T*)`. -/
theorem hCount_le_oddCount :
    hCount G g f (vpart Ss) (vpart Ts) ≤ FFactor.oddCount (gadget G g f) (fs g f) Ss Ts := by
  unfold hCount FFactor.oddCount
  rw [card_odd_eq, Nat.card_eq_fintype_card, Fintype.card_subtype]
  apply card_le_card_of_injOn (fun C => C.map (emb G Ss Ts))
  · intro C hC
    simp only [Finset.mem_coe, mem_filter, mem_univ, true_and] at hC ⊢
    rw [sum_fiber_eq hC.1]
    exact hC.2
  · intro C hC C' hC' h
    simp only [Finset.mem_coe, mem_filter, mem_univ, true_and] at hC hC'
    have := congrArg (phiBar G Ss Ts)
      (show C.map (emb G Ss Ts) = C'.map (emb G Ss Ts) from h)
    rw [phiBar_map (closed_of_tight hC.1), phiBar_map (closed_of_tight hC'.1)] at this
    exact Option.some.inj this

/-- `q*(S*, T*) ≤ h(S, T) + N + [R ≠ ∅]`. -/
theorem oddCount_le (hgf : ∀ v, g v ≤ f v) :
    FFactor.oddCount (gadget G g f) (fs g f) Ss Ts ≤ hCount G g f (vpart Ss) (vpart Ts) +
      #{y : Slack g f | (.inr (some y) : GW g f) ∈ Ss ∪ Ts ∧ y.1 ∉ vpart Ss ∪ vpart Ts} +
      (if ∃ o : Option (Slack g f), (.inr o : GW g f) ∉ Ss ∪ Ts then 1 else 0) := by
  unfold hCount FFactor.oddCount
  set Odd' : (ΓG).ConnectedComponent → Prop := fun c =>
    Odd (∑ x ∈ univ.filter (fun x => (ΓG).connectedComponentMk x = c),
      (fs g f x + #{t ∈ Ts | (gadget G g f).Adj x t})) with hOdd'
  set A := univ.filter (fun c => Odd' c ∧ ∃ C, phiBar G Ss Ts c = some C ∧ Tight G Ss Ts C)
  set B := univ.filter (fun c => ∃ C, phiBar G Ss Ts c = some C ∧ ¬ Tight G Ss Ts C)
  set D := univ.filter (fun c => phiBar G Ss Ts c = none)
  have hsub : univ.filter Odd' ⊆ A ∪ B ∪ D := by
    intro c hc
    simp only [mem_filter, mem_univ, true_and, mem_union, A, B, D] at hc ⊢
    rcases hp : phiBar G Ss Ts c with _ | C
    · exact Or.inr rfl
    · by_cases ht : Tight G Ss Ts C
      · exact Or.inl (Or.inl ⟨hc, C, rfl, ht⟩)
      · exact Or.inl (Or.inr ⟨C, rfl, ht⟩)
  have hA : #A ≤ Nat.card {C : (ΛG).ConnectedComponent //
      (∀ w, (ΛG).connectedComponentMk w = C → g w.1 = f w.1) ∧
      Odd (∑ w ∈ univ.filter (fun w => (ΛG).connectedComponentMk w = C),
        (f w + #{t ∈ vpart Ts | G.Adj w t}))} := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    apply card_le_card_of_surjOn (fun C => C.map (emb G Ss Ts))
    intro c hc
    simp only [Finset.mem_coe, mem_filter, mem_univ, true_and, A, Set.mem_image] at hc ⊢
    obtain ⟨hodd, C, hC, ht⟩ := hc
    obtain ⟨rfl, -⟩ := eq_map_of_phiBar hC
    refine ⟨C, ⟨ht, ?_⟩, rfl⟩
    rw [← sum_fiber_eq ht]
    exact hodd
  have hB : #B ≤ #{y : Slack g f | (.inr (some y) : GW g f) ∈ Ss ∪ Ts ∧
      y.1 ∉ vpart Ss ∪ vpart Ts} := by
    let κ : Slack g f → Option (ΓG).ConnectedComponent := fun y =>
      if h : y.1 ∈ ((vpart Ss ∪ vpart Ts : Finset V) : Set V)ᶜ then
        some ((ΓG).connectedComponentMk (emb G Ss Ts ⟨y.1, h⟩)) else none
    rw [← card_map (Function.Embedding.some)]
    apply card_le_card_of_surjOn κ
    intro oc hoc
    simp only [Finset.mem_coe, mem_map, mem_filter, mem_univ, true_and, B,
      Function.Embedding.some_apply] at hoc
    obtain ⟨c, ⟨C, hC, ht⟩, rfl⟩ := hoc
    obtain ⟨rfl, hcl⟩ := eq_map_of_phiBar hC
    simp only [Tight, not_forall] at ht
    obtain ⟨w, hw, hne⟩ := ht
    have hlt : 0 < f w.1 - g w.1 := by have := hgf w.1; omega
    simp only [Set.mem_image, Finset.mem_coe, mem_filter, mem_univ, true_and]
    refine ⟨⟨w.1, ⟨0, hlt⟩⟩, ⟨hcl w hw ⟨0, hlt⟩, by simpa using w.2⟩, ?_⟩
    simp only [κ, dite_eq_left w.2]
    rw [← hw, ← mk_emb]
  have hD : #D ≤ if ∃ o : Option (Slack g f), (.inr o : GW g f) ∉ Ss ∪ Ts then 1 else 0 := by
    have key : ∀ c ∈ D, ∃ o, ∃ ho : (.inr o : GW g f) ∈
        ((Ss ∪ Ts : Finset (GW g f)) : Set (GW g f))ᶜ,
        c = (ΓG).connectedComponentMk ⟨.inr o, ho⟩ := by
      intro c hc
      simp only [mem_filter, mem_univ, true_and, D] at hc
      induction c using ConnectedComponent.ind with | h x => ?_
      exact exists_inr_of_phi hc
    split_ifs with hex
    · rw [card_le_one]
      intro c hc c' hc'
      obtain ⟨o, ho, rfl⟩ := key c hc
      obtain ⟨o', ho', rfl⟩ := key c' hc'
      exact mk_inr_eq o o' ho ho'
    · rw [Nat.le_zero, card_eq_zero, eq_empty_iff_forall_notMem]
      intro c hc
      obtain ⟨o, ho, -⟩ := key c hc
      exact hex ⟨o, by simpa using ho⟩
  calc Nat.card {c // Odd' c} = #(univ.filter Odd') := by
        rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    _ ≤ #(A ∪ B ∪ D) := card_le_card hsub
    _ ≤ #A + #B + #D := (card_union_le _ _).trans (by gcongr; exact card_union_le _ _)
    _ ≤ _ := by gcongr

end GFFactor
