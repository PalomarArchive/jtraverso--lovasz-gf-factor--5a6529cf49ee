# Lovász's (g,f)-factor theorem — notes on the proof

## Statement (source checked)

Source used for the exact statement: M. Kano, *[a,b]-factorization of a graph* (Osaka University
thesis, 1984, hdl:11094/27765), Lemma 2.2, which cites L. Lovász, *Subgraphs with prescribed
valencies*, J. Combin. Theory 8 (1970) 391–416, and W. T. Tutte, *Graph factors*, Combinatorica 1
(1981) 79–97, Theorem 7.2. Same statement as Akiyama–Kano, *Factors and Factorizations of Graphs*
(LNM 2031), "Lovász's (g,f)-factor theorem". Kano notes that the hypothesis 0 ≤ g ≤ f ≤ deg of
Lovász/Tutte can be replaced by g ≤ f.

G finite simple, g, f : V → ℕ with g ≤ f. G has a spanning subgraph H with g ≤ deg_H ≤ f iff for
all disjoint S, T ⊆ V

  δ(S,T) = Σ_{s∈S} f(s) + Σ_{t∈T} (deg_{G−S}(t) − g(t)) − h(S,T) ≥ 0,

h(S,T) = #components C of G − (S ∪ T) with g = f on C and Σ_C f + e(C,T) odd.
(Kano writes Σ_T (d_G(t) − g(t)) + f(S) − e(S,T); Σ_T d_G − e(S,T) = Σ_T deg_{G−S}.)

Brute force (scratch gf_check.py): all S,T, random graphs n ≤ 5, random g ≤ f: the
equivalence holds in 530/530 instances.

## Reduction to Tutte's f-factor theorem (PALOMAR-2026-10-18-000005)

Gadget G* on W = V ⊕ Option Slack, Slack = Σ v, Fin (f v − g v), z = none.
* inl a ~ inl b iff G.Adj a b;  inl a ~ some ⟨a,i⟩;  inr o ~ inr o' iff o ≠ o' (clique on Y ∪ {z}).
* f*(inl v) = f v, f*(some y) = 1, f*(z) = p := (Σ_v g v) mod 2.

Σ_W f* = Σf + Σ(f−g) + p ≡ 0 (mod 2).

**(g,f)-factor ⇒ f*-factor.** v uses slack i < f v − deg_H v; unused slack (count
Σ(deg_H − g)) plus z if p = 1 is an even set (Σ deg_H even), perfectly matched inside the clique
(Mathlib `IsClique.even_iff_exists_isMatching`).

**f*-factor ⇒ (g,f)-factor.** Restrict to V: deg_H v = f v − #(used slack of v) ∈ [g v, f v].

**Condition transfer.** For disjoint S*, T* ⊆ W put S, T = V-parts, Y-parts S_Y, T_Y (incl. z),
R = (Y∪{z}) \ (S*∪T*), a = |T_Y|, r = |R|. Tutte deficiency δ*(S*,T*).

1. Parity: for every graph, δ*(S*,T*) ≡ Σ_W f* (mod 2), so δ* is even.
2. Components of G* − (S*∪T*): label φ(inl w) = component C_w of G−(S∪T) if C_w is *closed*
   (all slack of C_w lies in S*∪T*), else ⊥; φ(inr _) = ⊥. φ is constant along edges. Each
   G*-component c is: (a) φ c = C closed and tight (g = f on C): then c = C as vertex set and the
   parities agree (no slack), so odd ones inject into the h-set; (b) φ c = C closed, not tight: a
   slack vertex ⟨w,0⟩, w ∈ C, lies in S*∪T* with owner ∉ S∪T — injective; (c) φ c = ⊥: c contains
   an R-vertex, R is a clique, so at most one such c, and none if R = ∅.
   Hence q* ≤ h(S,T) + N + [r > 0], N = #{y ∈ Slack : y ∈ S*∪T*, owner(y) ∉ S∪T}.
3. Counting: d*(inl t) = deg_{G−S}(t) + (f t − g t) − #(slack of t in S*),
   d*(inr o) ≥ (r + a − 1) + [o = some y, owner(y) ∉ S] for inr o ∈ T*. Then
   Σ_{S*} f* − Σ_{T*} f* + Σ_{T*} d* ≥ Σ_S f + Σ_T (deg_{G−S} − g) + N + a(r+a−1) − a
   and a(r + a − 1) − a ≥ [r > 0] − 1 (cases a = 0, 1, ≥ 2).
4. So δ* ≥ δ(S,T) − 1 ≥ −1, and δ* even ⇒ δ* ≥ 0. Tutte ⇒ f*-factor ⇒ (g,f)-factor.

Brute force check of 1 and of δ* ≥ δ(S,T) − 1 over all S*, T* of the gadget (|W| ≤ 9): OK.

**Necessity.** (g,f)-factor ⇒ f*-factor ⇒ Tutte condition at S* = inl S, T* = inl T:
there δ* = Σ_S f + Σ_T(deg_{G−S} − g) − q* and q* ≥ h(S,T) (tight components are closed and
keep their parity), so δ(S,T) ≥ δ* ≥ 0.

## Corollaries
* g < f everywhere (Heinrich–Hell–Kirkpatrick–Liu 1990): h ≡ 0, condition without components.
* g = f: h = Tutte's q, recovering the statement of `FFactor.tutte_f_factor` (library sanity
  lemma only).

## Build / verification (2026-11-11)
All modules compiled with lean v4.35.0-rc3 against the shared Mathlib and the pinned
tutte-f-factor clone (C:\lean\lovasz_gf_deps\tutte-f-factor @ dc3bbce, oleans built in its own
.lake/build), via C:\lean\lovasz_gf_deps\lgfrun.py / build_own.sh under the global Lean lock
(`lake build` itself stalled > 15 min in trace checking, so modules were compiled directly in
dependency order). Axioms: propext, Classical.choice, Quot.sound. Challenge vs Solution
`pp.all` of both theorems and of `tightOddCount`: identical (C:\lean\lovasz_gf_deps\check).
