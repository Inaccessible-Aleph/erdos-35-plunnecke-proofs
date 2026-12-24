# Formal Proof of Plünnecke's Theorem for Erdős Problem 35 (Palomar-ready Lean 4)

Standalone, sorry-free Lean 4 (`module` system) formalization of **Plünnecke's theorem** for
[Erdős Problem 35](https://www.erdosproblems.com/35), structured as a Palomar Challenge/Solution
pair depending only on canonical Mathlib (`v4.36.0`), with `Set.IsAddBasisOfOrder` and
`Erdos35.erdos_35.variants.plunnecke` copied verbatim from
`google-deepmind/formal-conjectures` at commit `e1528c85e79cbeb98f16943eeef9079c068c79e7`.

## Main Result

- **Theorem**: `Erdos35.erdos_35.variants.plunnecke`
  ```lean
  theorem erdos_35.variants.plunnecke (B : Set ℕ) (k : ℕ) (h0 : 0 ∈ B) (hB : B.IsAddBasisOfOrder k)
      (A : Set ℕ) (hA : 0 < schnirelmannDensity A) :
      schnirelmannDensity A ^ (1 - (k : ℝ)⁻¹) ≤ schnirelmannDensity (A + B)
  ```
- **Challenge**: `Erdos35PlunneckeProofs/Plunnecke/Challenge.lean`
- **Solution**: `Erdos35PlunneckeProofs/Plunnecke/Solution.lean`
- **Comparator config**: `Erdos35PlunneckeProofs/Plunnecke/comparator.json`
- **Metadata**: `Erdos35PlunneckeProofs/Plunnecke/formalization.yaml`

## Proof Architecture

Following Plünnecke (1970), Ruzsa (1989), and Petridis (2011, `arXiv:1101.2532`):

1. `Erdos35PlunneckeProofs/CommutativeGraph.lean`: Finite layered directed graphs, Plünnecke's
   upward/downward commutativity conditions, directed paths, iterated images `Im^{(m)}(Z)`,
   separating vertex families, and exponential layer weights.
2. `Erdos35PlunneckeProofs/WeightedSeparator.lean`: 3-layer active channels, degree-partition
   double counting with slack (Petridis Lemma 3.5), 3-layer pull-down via reversal symmetry
   (Lemma 3.6), and full boundary minimum-weight separator pull-down to `V 0 ∪ V h` (Lemma 3.3).
3. `Erdos35PlunneckeProofs/Magnification.lean`: Minimum separating weight bound (Corollary 3.4)
   and Plünnecke's full magnification ratio theorem `D_h(G)^(i/h) ≤ D_i(G)` (Theorem 1.1).
4. `Erdos35PlunneckeProofs/SchnirelmannBridge.lean`: Reversed truncated addition graph
   `G_N^*(A, B)` with layers `(A + (k - j) • B) ∩ {1, ..., N}`, verification of commutativity and
   `D_k(G_N^*) ≥ d_s(A)`, and infimum bridge to `schnirelmannDensity (A + B)`.
5. `Erdos35PlunneckeProofs/Plunnecke/Solution.lean`: Handles boundary cases `k = 0` and `k = 1`,
   and closes `k ≥ 2` via `SchnirelmannBridge`.

## Build & Verify

```bash
lake exe cache get
lake --wfail build
```

All proved theorems depend only on `[propext, Classical.choice, Quot.sound]`.

## License

Apache-2.0
