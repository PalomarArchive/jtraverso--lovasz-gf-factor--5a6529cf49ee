/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import Mathlib

/-!
# Lovász's (g,f)-factor theorem

Let `G` be a finite simple graph and `g f : V → ℕ` with `g ≤ f`. A *(g,f)-factor* of `G` is a
spanning subgraph `H ≤ G` with `g v ≤ deg_H v ≤ f v` for every vertex `v`.

For disjoint vertex sets `S` and `T`, let `h(S, T)` (`LovaszGF.tightOddCount`) be the number of
connected components `C` of `G − (S ∪ T)` such that `g v = f v` for every `v ∈ C` and
`∑_{v ∈ C} f v + e(C, T)` is odd, where `e(C, T)` is the number of edges between `C` and `T`.

* `LovaszGF.lovasz_gf_factor`: **Lovász (1970).** `G` has a (g,f)-factor if and only if, for all
  disjoint `S, T`,
  `h(S, T) ≤ ∑_{v ∈ S} f v + ∑_{v ∈ T} (deg_{G − S} v − g v)`,
  where `deg_{G − S} v` is the number of neighbours of `v` outside `S`.
* `LovaszGF.gf_factor_of_lt`: **Heinrich–Hell–Kirkpatrick–Liu (1990).** If `g v < f v` for every
  `v`, then `G` has a (g,f)-factor if and only if
  `0 ≤ ∑_{v ∈ S} f v + ∑_{v ∈ T} (deg_{G − S} v − g v)` for all disjoint `S, T`.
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
          ∑ v ∈ T, ((#{u ∈ G.neighborFinset v | u ∉ S} : ℤ) - g v) := by
  sorry

/-- **The (g,f)-factor theorem for `g < f`** (Heinrich–Hell–Kirkpatrick–Liu). If `g v < f v` for
every vertex, `G` has a (g,f)-factor if and only if, for all disjoint vertex sets `S` and `T`,
`0 ≤ ∑_{v ∈ S} f v + ∑_{v ∈ T} (deg_{G − S} v − g v)`. -/
theorem gf_factor_of_lt (G : SimpleGraph V) [DecidableRel G.Adj] (g f : V → ℕ)
    (hgf : ∀ v, g v < f v) :
    (∃ H : SimpleGraph V, ∃ _ : DecidableRel H.Adj, H ≤ G ∧
        ∀ v, g v ≤ H.degree v ∧ H.degree v ≤ f v) ↔
      ∀ S T : Finset V, Disjoint S T →
        0 ≤ ∑ v ∈ S, (f v : ℤ) + ∑ v ∈ T, ((#{u ∈ G.neighborFinset v | u ∉ S} : ℤ) - g v) := by
  sorry

end LovaszGF
