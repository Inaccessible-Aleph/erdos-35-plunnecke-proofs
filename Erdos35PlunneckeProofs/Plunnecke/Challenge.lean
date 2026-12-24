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

/-!
# Challenge: Erdős Problem 35 — Plünnecke's Variant

Definition `Set.IsMulBasisOfOrder` (generating `Set.IsAddBasisOfOrder` via `@[to_additive]`) is
copied verbatim from `FormalConjecturesForMathlib/Combinatorics/Additive/Basis.lean` and theorem
`Erdos35.erdos_35.variants.plunnecke` is copied verbatim from
`FormalConjectures/ErdosProblems/35.lean` in `google-deepmind/formal-conjectures` at commit
`e1528c85e79cbeb98f16943eeef9079c068c79e7` (The Formal Conjectures Authors, Apache-2.0).
The `sorry` marks the statement to be proved.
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
  sorry

end Erdos35
