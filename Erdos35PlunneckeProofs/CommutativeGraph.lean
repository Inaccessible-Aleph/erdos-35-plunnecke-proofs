/-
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
# Commutative Layered Directed Graphs

This module defines finite layered directed graphs (`LayeredGraph`), Plünnecke's upward and
downward commutativity conditions (`LayeredGraph.IsCommutative`), directed paths, iterated forward
images (`LayeredGraph.image`), separating vertex families (`LayeredGraph.IsSeparating`), and their
exponentially weighted sizes (`LayeredGraph.familyWeight`).

## References

- H. Plünnecke, *Eine zahlentheoretische Anwendung der Graphentheorie*, J. Reine Angew. Math.
  243 (1970), 171–183.
- I. Z. Ruzsa, *An application of graph theory to additive number theory*, Scientia Ser. A
  3 (1989), 97–109.
- G. Petridis, *Plünnecke's Inequality*, arXiv:1101.2532 (2011), Section 2.
-/

@[expose] public section

namespace Erdos35Plunnecke

/-- A finite layered directed graph of level `h` with vertices in an ambient type `α`.
Layer `i : Fin (h + 1)` has vertex set `V i : Finset α`, and directed edges `E i` run only from
layer `i.castSucc` to layer `i.succ`. -/
structure LayeredGraph (α : Type*) (h : ℕ) where
  V : Fin (h + 1) → Finset α
  E : Fin h → α → α → Prop
  edge_mem_left : ∀ (i : Fin h) (x y : α), E i x y → x ∈ V i.castSucc
  edge_mem_right : ∀ (i : Fin h) (x y : α), E i x y → y ∈ V i.succ

namespace LayeredGraph

variable {α : Type*} {h : ℕ}

/-- Plünnecke's upward and downward commutativity conditions on a layered directed graph `G`.

- **Upward condition**: whenever `u → v` (from layer `i` to `i + 1`) and `W` is any subset of
  out-neighbors of `v` in layer `i + 2`, there is an injection `f : W → V (i + 1)` with
  `u → f w → w` for all `w ∈ W`.
- **Downward condition**: whenever `v → w` (from layer `i + 1` to `i + 2`) and `U` is any subset of
  in-neighbors of `v` in layer `i`, there is an injection `g : U → V (i + 1)` with
  `u → g u → w` for all `u ∈ U`.

In additive combinatorics, these conditions encode the commutativity `(x + b) + c = (x + c) + b`
of addition in an abelian monoid. -/
structure IsCommutative (G : LayeredGraph α h) : Prop where
  upward : ∀ (i : ℕ) (hi : i + 1 < h) (u v : α),
    G.E ⟨i, by omega⟩ u v →
    ∀ (W : Finset α), (∀ w ∈ W, G.E ⟨i + 1, hi⟩ v w) →
      ∃ f : α → α, Set.InjOn f W ∧
        ∀ w ∈ W, G.E ⟨i, by omega⟩ u (f w) ∧ G.E ⟨i + 1, hi⟩ (f w) w
  downward : ∀ (i : ℕ) (hi : i + 1 < h) (v w : α),
    G.E ⟨i + 1, hi⟩ v w →
    ∀ (U : Finset α), (∀ u ∈ U, G.E ⟨i, by omega⟩ u v) →
      ∃ g : α → α, Set.InjOn g U ∧
        ∀ u ∈ U, G.E ⟨i, by omega⟩ u (g u) ∧ G.E ⟨i + 1, hi⟩ (g u) w

/-- A full directed path from layer `0` to layer `h` in `G`. -/
def IsFullPath (G : LayeredGraph α h) (p : Fin (h + 1) → α) : Prop :=
  (∀ i : Fin (h + 1), p i ∈ G.V i) ∧ ∀ i : Fin h, G.E i (p i.castSucc) (p i.succ)

open scoped Classical in
/-- One-step forward neighborhood of `Z` across edge layer `i : Fin h`. -/
noncomputable def stepImage (G : LayeredGraph α h) (i : Fin h) (Z : Finset α) : Finset α :=
  (G.V i.succ).filter fun y ↦ ∃ x ∈ Z, G.E i x y

lemma stepImage_subset (G : LayeredGraph α h) (i : Fin h) (Z : Finset α) :
    G.stepImage i Z ⊆ G.V i.succ := by
  classical
  exact Finset.filter_subset _ _

lemma mem_stepImage {G : LayeredGraph α h} {i : Fin h} {Z : Finset α} {y : α} :
    y ∈ G.stepImage i Z ↔ y ∈ G.V i.succ ∧ ∃ x ∈ Z, G.E i x y := by
  classical
  exact Finset.mem_filter

/-- The `m`-step forward image `Im^{(m)}(Z)` of `Z ⊆ G.V 0` in layer `m` (for `m ≤ h`). -/
noncomputable def image [DecidableEq α] (G : LayeredGraph α h) :
    (m : ℕ) → (hm : m ≤ h) → Finset α → Finset α
  | 0, _, Z => Z ∩ G.V 0
  | m + 1, hm, Z => G.stepImage ⟨m, hm⟩ (G.image m (Nat.le_of_succ_le hm) Z)

/-- Every vertex in `G.image m hm Z` belongs to layer `m`.

- **Intuition**: `image 0` intersects with `G.V 0`, and each `stepImage` filters `G.V (m + 1)`.
- **Necessity of hypotheses**: `hm : m ≤ h` ensures layer `m` exists in `Fin (h + 1)`. -/
lemma image_subset [DecidableEq α] (G : LayeredGraph α h) (m : ℕ) (hm : m ≤ h) (Z : Finset α) :
    G.image m hm Z ⊆ G.V ⟨m, Nat.lt_succ_of_le hm⟩ := by
  cases m with
  | zero => exact Finset.inter_subset_right
  | succ m => exact G.stepImage_subset ⟨m, hm⟩ _

/-- Forward image along a prefix of a valid directed path lands in `G.image m hm Z`.

- **Intuition**: Inducting on `m`, each edge `p r → p (r + 1)` advances membership by one
  `stepImage`.
- **Necessity of hypotheses**: `hp0 : p 0 ∈ Z` seeds the base case; `hp_edge` provides each step.
-/
lemma mem_image_of_path [DecidableEq α] (G : LayeredGraph α h) (m : ℕ) (hm : m ≤ h)
    {Z : Finset α} (p : Fin (m + 1) → α) (hp0 : p 0 ∈ Z) (hpV0 : p 0 ∈ G.V 0)
    (hp_edge : ∀ r : Fin m, G.E ⟨r.1, by omega⟩ (p r.castSucc) (p r.succ)) :
    p ⟨m, Nat.lt_succ_self m⟩ ∈ G.image m hm Z := by
  induction m with
  | zero =>
    exact Finset.mem_inter.mpr ⟨hp0, hpV0⟩
  | succ m ih =>
    have hlast : G.E ⟨m, hm⟩ (p ⟨m, by omega⟩) (p ⟨m + 1, Nat.lt_succ_self (m + 1)⟩) :=
      hp_edge ⟨m, Nat.lt_succ_self m⟩
    have hprev : p ⟨m, by omega⟩ ∈ G.image m (Nat.le_of_succ_le hm) Z :=
      ih (Nat.le_of_succ_le hm) (fun r ↦ p r.castSucc) hp0 hpV0
        (fun r ↦ hp_edge r.castSucc)
    exact mem_stepImage.mpr
      ⟨G.edge_mem_right ⟨m, hm⟩ _ _ hlast, p ⟨m, by omega⟩, hprev, hlast⟩

/-- Along any full path starting in `Z`, the `m`-th vertex lies in `G.image m hm Z`.

- **Intuition**: Restricting the full path to its length-`m` prefix gives a path from `Z` to `p m`.
- **Necessity of hypotheses**: Requires `hp : G.IsFullPath p` and `hp0 : p 0 ∈ Z`. -/
lemma mem_image_of_isFullPath [DecidableEq α] (G : LayeredGraph α h) (m : ℕ) (hm : m ≤ h)
    {Z : Finset α} {p : Fin (h + 1) → α} (hp : G.IsFullPath p) (hp0 : p 0 ∈ Z) :
    p ⟨m, Nat.lt_succ_of_le hm⟩ ∈ G.image m hm Z :=
  G.mem_image_of_path m hm (fun r ↦ p ⟨r.1, by omega⟩) hp0 (hp.1 0)
    (fun r ↦ hp.2 ⟨r.1, by omega⟩)

/-- Every vertex in `G.image m hm Z` is the endpoint of a directed path of length `m` starting in
`Z ∩ G.V 0`.

- **Intuition**: Induct on `m`, extending a length-`m` path by appending `y` at position `m + 1`.
- **Necessity of hypotheses**: `hy : y ∈ G.image m hm Z` witnesses reachability in `m` steps. -/
lemma exists_path_of_mem_image [DecidableEq α] (G : LayeredGraph α h) (m : ℕ) (hm : m ≤ h)
    {Z : Finset α} {y : α} (hy : y ∈ G.image m hm Z) :
    ∃ p : Fin (m + 1) → α,
      p 0 ∈ Z ∧
      (∀ r : Fin (m + 1), p r ∈ G.V ⟨r.1, by omega⟩) ∧
      p ⟨m, Nat.lt_succ_self m⟩ = y ∧
      ∀ r : Fin m, G.E ⟨r.1, by omega⟩ (p r.castSucc) (p r.succ) := by
  induction m generalizing y with
  | zero =>
    obtain ⟨hyZ, hyV⟩ := Finset.mem_inter.mp hy
    refine ⟨fun _ ↦ y, hyZ, fun r ↦ ?_, rfl, fun r ↦ Fin.elim0 r⟩
    have hr : (⟨r.1, by omega⟩ : Fin (h + 1)) = 0 :=
      Fin.ext (Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ r.2))
    rwa [hr]
  | succ m ih =>
    obtain ⟨hyV, x, hx, hxy⟩ := mem_stepImage.mp hy
    obtain ⟨p, hp0, hpV, hpend, hpedge⟩ := ih (Nat.le_of_succ_le hm) hx
    let q : Fin (m + 2) → α := fun r ↦ if hr : r.1 < m + 1 then p ⟨r.1, hr⟩ else y
    refine ⟨q, ?_, ?_, ?_, ?_⟩
    · simpa [q] using hp0
    · intro r
      by_cases hr : r.1 < m + 1
      · simp only [q, hr, ↓reduceDIte]
        exact hpV ⟨r.1, hr⟩
      · simp only [q, hr, ↓reduceDIte]
        have hr_eq : r.1 = m + 1 := by omega
        have hfin : (⟨r.1, by omega⟩ : Fin (h + 1)) = (⟨m, hm⟩ : Fin h).succ :=
          Fin.ext (by simp [hr_eq])
        rw [hfin]
        exact hyV
    · simp [q]
    · intro r
      by_cases hr : r.1 < m
      · have h1 : r.castSucc.1 < m + 1 := by simp; omega
        have h2 : r.succ.1 < m + 1 := by simp; omega
        simp only [q, h1, h2, ↓reduceDIte]
        exact hpedge ⟨r.1, hr⟩
      · have hr_eq : r.1 = m := by omega
        have h1 : r.castSucc.1 < m + 1 := by simp; omega
        have h2 : ¬ r.succ.1 < m + 1 := by simp; omega
        simp only [q, h1, h2, ↓reduceDIte]
        have hcast : (⟨r.castSucc.1, h1⟩ : Fin (m + 1)) = ⟨m, Nat.lt_succ_self m⟩ :=
          Fin.ext (by simp [hr_eq])
        have hidx : (⟨r.1, by omega⟩ : Fin h) = ⟨m, hm⟩ := Fin.ext hr_eq
        rw [hcast, hpend, hidx]
        exact hxy

/-- Every vertex in `G.image h le_rfl Z` is the final endpoint of a full directed path starting in
`Z`.

- **Intuition**: Specializes `exists_path_of_mem_image` to `m = h`.
- **Necessity of hypotheses**: `hy : y ∈ G.image h le_rfl Z`. -/
lemma exists_isFullPath_of_mem_image_last [DecidableEq α] (G : LayeredGraph α h)
    {Z : Finset α} {y : α} (hy : y ∈ G.image h le_rfl Z) :
    ∃ p : Fin (h + 1) → α, G.IsFullPath p ∧ p 0 ∈ Z ∧ p (Fin.last h) = y := by
  obtain ⟨p, hp0, hpV, hpend, hpedge⟩ := G.exists_path_of_mem_image h le_rfl hy
  exact ⟨p, ⟨fun i ↦ hpV i, fun i ↦ hpedge i⟩, hp0, hpend⟩

/-- A valid layered vertex family selects a subset `S i ⊆ G.V i` from each layer `i`. -/
def IsVertexFamily (G : LayeredGraph α h) (S : Fin (h + 1) → Finset α) : Prop :=
  ∀ i : Fin (h + 1), S i ⊆ G.V i

/-- A vertex family `S` separates layer `0` from layer `h` in `G` if every full directed path
intersects `S` at some layer. -/
def IsSeparating (G : LayeredGraph α h) (S : Fin (h + 1) → Finset α) : Prop :=
  G.IsVertexFamily S ∧ ∀ p : Fin (h + 1) → α, G.IsFullPath p → ∃ i : Fin (h + 1), p i ∈ S i

/-- Exponential weight of a vertex family `S` with base `C`: vertices in layer `i` carry weight
`(C⁻¹) ^ (i : ℕ)`. -/
noncomputable def familyWeight (C : ℝ) (S : Fin (h + 1) → Finset α) : ℝ :=
  ∑ i : Fin (h + 1), ((S i).card : ℝ) * (C⁻¹) ^ (i : ℕ)

/-- Taking the full `0`-th layer and empty higher layers is a separating set of weight `|V 0|`.

- **Intuition**: Every full path starts at `p 0 ∈ G.V 0`.
- **Necessity of hypotheses**: Always holds for any layered graph. -/
lemma isSeparating_zero_layer (G : LayeredGraph α h) :
    G.IsSeparating (fun i ↦ if i = 0 then G.V 0 else ∅) := by
  refine ⟨fun i ↦ ?_, fun p hp ↦ ⟨0, by simp [hp.1 0]⟩⟩
  dsimp only
  split_ifs with hi
  · rw [hi]
  · exact Finset.empty_subset _

/-- The weight of the `0`-th layer separating set equals `|(G.V 0)|`.

- **Intuition**: Only the `i = 0` summand is nonzero, and `(C⁻¹) ^ 0 = 1`.
- **Necessity of hypotheses**: Requires no assumption on `C`. -/
lemma familyWeight_zero_layer (G : LayeredGraph α h) (C : ℝ) :
    familyWeight C (fun i : Fin (h + 1) ↦ if i = 0 then G.V 0 else ∅) = ((G.V 0).card : ℝ) := by
  unfold familyWeight
  rw [Finset.sum_eq_single (0 : Fin (h + 1))]
  · simp
  · intro i _ hi
    simp [hi]
  · simp

/-- For any `Z ⊆ G.V 0` and any `m` with `1 ≤ m ≤ h`, placing `G.V 0 \ Z` at layer `0` and
`G.image m hm Z` at layer `m` forms a separating set.

- **Intuition**: A full path either starts outside `Z` (hitting `G.V 0 \ Z` at layer `0`) or starts
  in `Z` (hitting `G.image m hm Z` at layer `m`).
- **Necessity of hypotheses**: `1 ≤ m` ensures layers `0` and `m` are distinct so the two pieces
  do not collide. -/
lemma isSeparating_sdiff_image [DecidableEq α] (G : LayeredGraph α h) {m : ℕ}
    (hm1 : 1 ≤ m) (hm : m ≤ h) {Z : Finset α} (_hZ : Z ⊆ G.V 0) :
    G.IsSeparating (fun i : Fin (h + 1) ↦
      if i = 0 then G.V 0 \ Z
      else if i = ⟨m, Nat.lt_succ_of_le hm⟩ then G.image m hm Z
      else ∅) := by
  have hm0 : (⟨m, Nat.lt_succ_of_le hm⟩ : Fin (h + 1)) ≠ 0 := by
    intro heq
    have := congrArg Fin.val heq
    simp at this
    omega
  refine ⟨fun i ↦ ?_, fun p hp ↦ ?_⟩
  · dsimp only
    split_ifs with h0 hmi
    · rw [h0]
      exact Finset.sdiff_subset
    · rw [hmi]
      exact G.image_subset m hm Z
    · exact Finset.empty_subset _
  · by_cases hp0 : p 0 ∈ Z
    · refine ⟨⟨m, Nat.lt_succ_of_le hm⟩, ?_⟩
      simp only [hm0, ↓reduceIte]
      exact G.mem_image_of_isFullPath m hm hp hp0
    · exact ⟨0, by simp [hp.1 0, hp0]⟩

/-- Exact weight formula for the `(V 0 \ Z) ∪ Im^{(m)}(Z)` separating set when `1 ≤ m ≤ h`.

- **Intuition**: Layer `0` contributes `|V 0| - |Z|` with weight `1`, and layer `m ≠ 0`
  contributes `|Im^{(m)}(Z)|` with weight `(C⁻¹) ^ m`.
- **Necessity of hypotheses**: `1 ≤ m` guarantees layer `m ≠ 0`; `hZ : Z ⊆ G.V 0` gives
  `|V 0 \ Z| = |V 0| - |Z|`. -/
lemma familyWeight_sdiff_image [DecidableEq α] (G : LayeredGraph α h) (C : ℝ) {m : ℕ}
    (hm1 : 1 ≤ m) (hm : m ≤ h) {Z : Finset α} (hZ : Z ⊆ G.V 0) :
    familyWeight C (fun i : Fin (h + 1) ↦
      if i = 0 then G.V 0 \ Z
      else if i = ⟨m, Nat.lt_succ_of_le hm⟩ then G.image m hm Z
      else ∅) =
      ((G.V 0).card : ℝ) - (Z.card : ℝ) + ((G.image m hm Z).card : ℝ) * (C⁻¹) ^ m := by
  let jm : Fin (h + 1) := ⟨m, Nat.lt_succ_of_le hm⟩
  have hjm0 : jm ≠ 0 := by
    intro heq
    have := congrArg Fin.val heq
    simp [jm] at this
    omega
  unfold familyWeight
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin (h + 1)))]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hjm0, Finset.mem_univ jm⟩)]
  have hrest : ∑ i ∈ (Finset.univ.erase (0 : Fin (h + 1))).erase jm,
      (((if i = 0 then G.V 0 \ Z else if i = jm then G.image m hm Z else ∅).card : ℝ) *
        (C⁻¹) ^ (i : ℕ)) = 0 := by
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    have hijm : i ≠ jm := (Finset.mem_erase.mp hi).1
    have hi0 : i ≠ 0 := (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
    simp [hi0, hijm]
  rw [hrest, add_zero]
  simp only [↓reduceIte, Fin.val_zero, pow_zero, mul_one, hjm0, jm]
  have hcard : ((G.V 0 \ Z).card : ℝ) + (Z.card : ℝ) = ((G.V 0).card : ℝ) := by
    exact_mod_cast Finset.card_sdiff_add_card_eq_card hZ
  linarith

end LayeredGraph

end Erdos35Plunnecke
