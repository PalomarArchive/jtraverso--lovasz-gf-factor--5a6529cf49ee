/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import Mathlib
public import LovaszGF.Main

/-!
# Proofs of the statements in `LovaszGFChallenge.lean`

The theorems are proved in `LovaszGF/` (namespace `GFFactor`) by a reduction to Tutte's f-factor
theorem `FFactor.tutte_f_factor` (PALOMAR-2026-10-18-000005, imported as a lake dependency).
The gadget (`Gadget.lean`) adds `f v − g v` slack vertices joined to each `v`, all slack vertices
and one extra vertex forming a clique; its target degrees are `f` on `V`, `1` on slack vertices and
`(∑ g) mod 2` on the extra vertex. Its f-factors correspond to (g,f)-factors of `G`
(`Factor.lean`, using Mathlib's matchings of cliques). For the condition, the components of the
gadget minus `S* ∪ T*` are compared with those of `G − (S ∪ T)` (`Comp.lean`); the deficiency of
the gadget is even (`Parity.lean`) and at least the Lovász deficiency minus one (`Main.lean`).
The definition `tightOddCount` below is the same as `GFFactor.hCount` in the library.
-/

@[expose] public section

open Finset SimpleGraph

namespace LovaszGF

variable {V : Type*} [Fintype V] [DecidableEq V]

open Classical in
/-- `h(S, T)`: the number of connected components `C` of `G − (S ∪ T)` such that `g v = f v` for
every vertex `v` of `C` and `∑_{v ∈ C} f v + e(C, T)` is odd, where `e(C, T)` counts the edges
between `C` and `T`. -/
noncomputable def tightOddCount (G : SimpleGraph V) (g f : V → ℕ) (S T : Finset V) : ℕ :=
  Nat.card {c : (G.induce ((S ∪ T : Finset V) : Set V)ᶜ).ConnectedComponent //
    (∀ w : ↥(((S ∪ T : Finset V) : Set V)ᶜ),
      (G.induce ((S ∪ T : Finset V) : Set V)ᶜ).connectedComponentMk w = c → g w = f w) ∧
    Odd (∑ w ∈ univ.filter (fun w : ↥(((S ∪ T : Finset V) : Set V)ᶜ) =>
        (G.induce ((S ∪ T : Finset V) : Set V)ᶜ).connectedComponentMk w = c),
      (f w + #{t ∈ T | G.Adj w t}))}

/-- **Lovász's (g,f)-factor theorem.** For `g ≤ f`, a finite simple graph `G` has a spanning
subgraph `H` with `g v ≤ deg_H v ≤ f v` for every vertex `v` if and only if, for all disjoint vertex
sets `S` and `T`, `h(S, T) ≤ ∑_{v ∈ S} f v + ∑_{v ∈ T} (deg_{G − S} v − g v)`. -/
theorem lovasz_gf_factor (G : SimpleGraph V) [DecidableRel G.Adj] (g f : V → ℕ)
    (hgf : ∀ v, g v ≤ f v) :
    (∃ H : SimpleGraph V, ∃ _ : DecidableRel H.Adj, H ≤ G ∧
        ∀ v, g v ≤ H.degree v ∧ H.degree v ≤ f v) ↔
      ∀ S T : Finset V, Disjoint S T →
        (tightOddCount G g f S T : ℤ) ≤ ∑ v ∈ S, (f v : ℤ) +
          ∑ v ∈ T, ((#{u ∈ G.neighborFinset v | u ∉ S} : ℤ) - g v) :=
  GFFactor.lovasz_gf_factor G g f hgf

/-- **The (g,f)-factor theorem for `g < f`** (Heinrich–Hell–Kirkpatrick–Liu). If `g v < f v` for
every vertex, `G` has a (g,f)-factor if and only if, for all disjoint vertex sets `S` and `T`,
`0 ≤ ∑_{v ∈ S} f v + ∑_{v ∈ T} (deg_{G − S} v − g v)`. -/
theorem gf_factor_of_lt (G : SimpleGraph V) [DecidableRel G.Adj] (g f : V → ℕ)
    (hgf : ∀ v, g v < f v) :
    (∃ H : SimpleGraph V, ∃ _ : DecidableRel H.Adj, H ≤ G ∧
        ∀ v, g v ≤ H.degree v ∧ H.degree v ≤ f v) ↔
      ∀ S T : Finset V, Disjoint S T →
        0 ≤ ∑ v ∈ S, (f v : ℤ) + ∑ v ∈ T, ((#{u ∈ G.neighborFinset v | u ∉ S} : ℤ) - g v) :=
  GFFactor.gf_factor_of_lt G g f hgf

end LovaszGF
