# Lovász's (g,f)-factor theorem in Lean 4

A Lean 4 / Mathlib formalization of **Lovász's (g,f)-factor theorem** (L. Lovász, *Subgraphs
with prescribed valencies*, J. Combin. Theory 8 (1970) 391–416): for a finite simple graph `G` and
`g ≤ f : V → ℕ`, `G` has a spanning subgraph `H` with `g v ≤ deg_H v ≤ f v` for all `v` if and only
if for all disjoint `S, T ⊆ V`

    h(S, T) ≤ ∑_{v ∈ S} f v + ∑_{v ∈ T} (deg_{G−S} v − g v),

where `h(S, T)` counts the components `C` of `G − (S ∪ T)` with `g = f` on `C` and
`∑_{v ∈ C} f v + e(C, T)` odd. Corollary: the criterion of Heinrich–Hell–Kirkpatrick–Liu for
`g < f` (no component term).

## Statements (`LovaszGFChallenge.lean`)

* `LovaszGF.lovasz_gf_factor`
* `LovaszGF.gf_factor_of_lt`

## Proof

Reduction to Tutte's f-factor theorem `FFactor.tutte_f_factor`, registered as
PALOMAR-2026-10-18-000005 (`jtraverso/tutte-f-factor @ dc3bbce`) and imported as a lake
dependency. The gadget adds, for every vertex `v`, `f v − g v` slack vertices joined to `v`; the
slack vertices and one extra vertex form a clique. Target degrees: `f` on `V`, `1` on slack
vertices, `(∑ g) mod 2` on the extra vertex. See `NOTES.md` for the mathematics.

* `LovaszGF/Gadget.lean` — the gadget and `hCount` (= `h(S, T)`).
* `LovaszGF/Factor.lean` — (g,f)-factors of `G` ↔ f-factors of the gadget.
* `LovaszGF/Parity.lean` — Tutte's deficiency has the parity of `∑ f` (any graph).
* `LovaszGF/Comp.lean` — components of the gadget minus `S* ∪ T*` versus those of `G − (S ∪ T)`.
* `LovaszGF/Main.lean` — counting, assembly, corollaries; `hCount_self` checks that `h = q` for
  `g = f`.

Build: `lake build` (Lean `v4.35.0-rc3`, Mathlib `v4.35.0-rc3`).

License: Apache 2.0.
