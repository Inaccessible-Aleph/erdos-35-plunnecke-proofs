/-
Copyright 2026 The Formal Conjectures Authors.
Copyright 2026 Inaccessible-Aleph.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/
module

public import Mathlib
public import Erdos35PlunneckeProofs.SchnirelmannBridge

/-!
# Solution: Erdős Problem 35 — Plünnecke's Variant

Complete formalization of Plünnecke's theorem (`Erdos35.erdos_35.variants.plunnecke`):
if `B ⊆ ℕ` is an additive basis of order `k` with `0 ∈ B` and `A ⊆ ℕ` has positive Schnirelmann
density, then `schnirelmannDensity A ^ (1 - k⁻¹) ≤ schnirelmannDensity (A + B)`.

The proof handles the degenerate boundary cases `k = 0` (impossible) and `k = 1` (`B = univ`, so
`{0}ᶜ ⊆ A + B` and `d_s(A + B) = 1`), and delegates `k ≥ 2` to
`Erdos35Plunnecke.schnirelmannDensity_add_ge_rpow`.
-/

@[expose] public section

open Set Pointwise

namespace Set
variable {M : Type*} [CommMonoid M] {A : Set M} {m n : ℕ}

/-- A set `A : Set M` is a multiplicative basis of order `n` if any element `a : M`
can be expressed as a product of `n` elements lying in `A`. -/
@[to_additive
/-- A set `A : Set M` is an additive basis of order `n` if for any element
`a : M`, it can be expressed as a sum of `n` elements lying in `A`. -/]
def IsMulBasisOfOrder (A : Set M) (n : ℕ) : Prop := ∀ a, a ∈ A ^ n

end Set

namespace Erdos35

open scoped Classical in
/--
Plünnecke [Pl70] proved that if $B\subseteq\mathbb{N}$ is an additive basis of order $k$ with
$0\in B$ then $d_S(A+B)\geq d_s(A)^{1-1/k}$ for every $A\subseteq\mathbb{N}$ with $d_s(A)>0$.
-/
theorem erdos_35.variants.plunnecke (B : Set ℕ) (k : ℕ) (h0 : 0 ∈ B) (hB : B.IsAddBasisOfOrder k)
    (A : Set ℕ) (hA : 0 < schnirelmannDensity A) :
    schnirelmannDensity A ^ (1 - (k : ℝ)⁻¹) ≤ schnirelmannDensity (A + B) := by
  let _ := h0
  rcases k with _ | _ | k
  · have h1 : (1 : ℕ) ∈ (0 : ℕ) • B := hB 1
    simp at h1
  · have hB_univ : B = Set.univ :=
      Set.eq_univ_of_forall fun n ↦ by simpa [Set.IsAddBasisOfOrder] using hB n
    have h1A : 1 ∈ A := by
      by_contra h1
      linarith [schnirelmannDensity_eq_zero_of_one_notMem h1]
    have hsub : ({0}ᶜ : Set ℕ) ⊆ A + B := by
      intro n hn
      simp only [Set.mem_compl_iff, Set.mem_singleton_iff] at hn
      exact Set.mem_add.mpr ⟨1, h1A, n - 1, by simp [hB_univ], by omega⟩
    have hd1 : schnirelmannDensity (A + B) = 1 := schnirelmannDensity_eq_one_iff.mpr hsub
    rw [hd1]
    simp
  · exact Erdos35Plunnecke.schnirelmannDensity_add_ge_rpow (by omega) hB hA

end Erdos35
