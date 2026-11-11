/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import Mathlib

/-!
# The slack gadget for (g,f)-factors

`h(S, T)` (`GFFactor.hCount`) and the gadget `G*` reducing (g,f)-factors of `G` to f-factors:
the vertex set is `V ⊕ Option (Σ v, Fin (f v - g v))`; the slack vertex `some ⟨v, i⟩` is joined to
`v`, and the slack vertices together with the extra vertex `none` form a clique. The target degree
is `f v` on `V`, `1` on slack vertices and `(∑ g) % 2` on `none`.
-/

@[expose] public section

open Finset SimpleGraph

namespace GFFactor

variable {V : Type*} [Fintype V] [DecidableEq V]

open Classical in
/-- `h(S, T)`: the number of components `C` of `G − (S ∪ T)` with `g = f` on `C` and
`∑_{v ∈ C} f v + e(C, T)` odd. -/
noncomputable def hCount (G : SimpleGraph V) (g f : V → ℕ) (S T : Finset V) : ℕ :=
  Nat.card {c : (G.induce ((S ∪ T : Finset V) : Set V)ᶜ).ConnectedComponent //
    (∀ w : ↥(((S ∪ T : Finset V) : Set V)ᶜ),
      (G.induce ((S ∪ T : Finset V) : Set V)ᶜ).connectedComponentMk w = c → g w = f w) ∧
    Odd (∑ w ∈ univ.filter (fun w : ↥(((S ∪ T : Finset V) : Set V)ᶜ) =>
        (G.induce ((S ∪ T : Finset V) : Set V)ᶜ).connectedComponentMk w = c),
      (f w + #{t ∈ T | G.Adj w t}))}

/-- Slack vertices. -/
abbrev Slack (g f : V → ℕ) := Σ v : V, Fin (f v - g v)

/-- Vertices of the gadget. -/
abbrev GW (g f : V → ℕ) := V ⊕ Option (Slack g f)

variable (G : SimpleGraph V) (g f : V → ℕ)

/-- Adjacency of the gadget. -/
def gAdj : GW g f → GW g f → Prop
  | .inl a, .inl b => G.Adj a b
  | .inl a, .inr (some y) => y.1 = a
  | .inr (some y), .inl a => y.1 = a
  | .inl _, .inr none => False
  | .inr none, .inl _ => False
  | .inr x, .inr y => x ≠ y

/-- The gadget `G*`. -/
def gadget : SimpleGraph (GW g f) where
  Adj := gAdj G g f
  symm := ⟨by
    rintro (a | _ | y) (b | _ | y') h <;> simp_all [gAdj, G.adj_comm, eq_comm]⟩
  loopless := ⟨by rintro (a | _ | y) h <;> simp_all [gAdj]⟩

/-- Target degrees in the gadget. -/
def fs : GW g f → ℕ
  | .inl v => f v
  | .inr (some _) => 1
  | .inr none => (∑ v, g v) % 2

variable {G g f}

omit [Fintype V] [DecidableEq V] in
@[simp] theorem gadget_inl_inl {a b : V} :
    (gadget G g f).Adj (.inl a) (.inl b) ↔ G.Adj a b := Iff.rfl
omit [Fintype V] [DecidableEq V] in
@[simp] theorem gadget_inl_some {a : V} {y : Slack g f} :
    (gadget G g f).Adj (.inl a) (.inr (some y)) ↔ y.1 = a := Iff.rfl
omit [Fintype V] [DecidableEq V] in
@[simp] theorem gadget_some_inl {a : V} {y : Slack g f} :
    (gadget G g f).Adj (.inr (some y)) (.inl a) ↔ y.1 = a := Iff.rfl
omit [Fintype V] [DecidableEq V] in
@[simp] theorem gadget_inl_none {a : V} :
    ¬ (gadget G g f).Adj (.inl a) (.inr none) := id
omit [Fintype V] [DecidableEq V] in
@[simp] theorem gadget_none_inl {a : V} :
    ¬ (gadget G g f).Adj (.inr none) (.inl a) := id
omit [Fintype V] [DecidableEq V] in
@[simp] theorem gadget_inr_inr {x y : Option (Slack g f)} :
    (gadget G g f).Adj (.inr x) (.inr y) ↔ x ≠ y := by
  rcases x with _ | x <;> rcases y with _ | y <;> rfl

omit [DecidableEq V] in
@[simp] theorem fs_inl (v : V) : fs g f (.inl v) = f v := rfl
omit [DecidableEq V] in
@[simp] theorem fs_some (y : Slack g f) : fs g f (.inr (some y)) = 1 := rfl
omit [DecidableEq V] in
@[simp] theorem fs_none : fs g f (.inr none) = (∑ v, g v) % 2 := rfl

/-- The `V`-part of a set of gadget vertices. -/
def vpart (A : Finset (GW g f)) : Finset V := univ.filter (fun a => (.inl a : GW g f) ∈ A)

@[simp] theorem mem_vpart {A : Finset (GW g f)} {a : V} : a ∈ vpart A ↔ (.inl a : GW g f) ∈ A := by
  simp [vpart]

end GFFactor
