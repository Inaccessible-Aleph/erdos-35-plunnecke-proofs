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

public import Erdos35PlunneckeProofs.WeightedSeparator

/-!
# Plünnecke's Magnification Theorem

This module deduces Plünnecke's full commutative-graph magnification theorem (Theorem 1.1 and
Corollary 3.4 of Petridis 2011, arXiv:1101.2532; originally Plünnecke 1970 / Ruzsa 1989) from
`LayeredGraph.exists_min_separating_boundary`:

- `LayeredGraph.min_separating_weight_ge`: If `∀ Z ⊆ V 0, c * |Z| ≤ |Im^{(h)}(Z)|` with `c > 0`,
  then with weight base `C = c ^ (1 / h)`, every separating set has weight at least `|V 0|`.
- `LayeredGraph.plunnecke_magnification_bound`: Under the same hypothesis, for every `1 ≤ i ≤ h`
  and every `Z ⊆ V 0`, `c ^ (i / h) * |Z| ≤ |Im^{(i)}(Z)|`.
- `LayeredGraph.magnificationRatio` and `LayeredGraph.plunnecke_magnificationRatio`: the textbook
  form `D_h(G) ^ (i / h) ≤ D_i(G)`.
-/

@[expose] public section

namespace Erdos35Plunnecke

namespace LayeredGraph

variable {α : Type*} {h : ℕ}

/-- Lower bound on every separating set weight (Petridis 2011, Corollary 3.4): if `G` is a
commutative layered graph of level `h ≥ 1` with `∀ Z ⊆ V 0, c * |Z| ≤ |Im^{(h)}(Z)|` (`c > 0`),
then with `C = c ^ ((h : ℝ)⁻¹)` every separating set `T` has `|V 0| ≤ familyWeight C T`.

- **Intuition**: By `exists_min_separating_boundary`, take a minimum-weight separating set `S`
  supported in `V 0 ∪ V h`. Then `Im^{(h)}(V 0 \ S 0) ⊆ S h`, so
  `|S h| ≥ c * (|V 0| - |S 0|)` and `(C⁻¹)^h = c⁻¹`, giving
  `w(T) ≥ w(S) = |S 0| + |S h| * c⁻¹ ≥ |S 0| + (|V 0| - |S 0|) = |V 0|`.
- **Necessity of hypotheses**:
  - `hh : 1 ≤ h` ensures `0 ≠ Fin.last h` and `C^h = c`.
  - `hc : 0 < c` ensures `C > 0` and `(C⁻¹)^h = c⁻¹`. -/
theorem min_separating_weight_ge [DecidableEq α] (G : LayeredGraph α h)
    (hComm : G.IsCommutative) (hh : 1 ≤ h) {c : ℝ} (hc : 0 < c)
    (hD : ∀ Z ⊆ G.V 0, c * (Z.card : ℝ) ≤ ((G.image h le_rfl Z).card : ℝ))
    {T : Fin (h + 1) → Finset α} (hT : G.IsSeparating T) :
    ((G.V 0).card : ℝ) ≤ familyWeight (c ^ ((h : ℝ)⁻¹)) T := by
  let C : ℝ := c ^ ((h : ℝ)⁻¹)
  have hC : 0 < C := Real.rpow_pos_of_pos hc _
  have hCh : C ^ h = c := Real.rpow_inv_natCast_pow hc.le (by omega)
  have hCinv_h : (C⁻¹) ^ h = c⁻¹ := by rw [inv_pow, hCh]
  obtain ⟨S, hS_sep, hS_bdry, hS_min⟩ := G.exists_min_separating_boundary hComm hC
  have himg_sub : G.image h le_rfl (G.V 0 \ S 0) ⊆ S (Fin.last h) := by
    intro y hy
    obtain ⟨p, hp_full, hp0, hpend⟩ := G.exists_isFullPath_of_mem_image_last hy
    have hp0_not : p 0 ∉ S 0 := (Finset.mem_sdiff.mp hp0).2
    obtain ⟨i, hiS⟩ := hS_sep.2 p hp_full
    have hi0 : 0 < i.1 := by
      by_contra hle
      have hi_eq : i = 0 := Fin.ext (Nat.eq_zero_of_not_pos hle)
      exact hp0_not (hi_eq ▸ hiS)
    have hih : ¬ i.1 < h := by
      intro hlt
      rw [hS_bdry i hi0 hlt] at hiS
      exact Finset.notMem_empty _ hiS
    have hi_last : i = Fin.last h := Fin.ext (by simp; omega)
    rw [← hpend, ← hi_last]
    exact hiS
  have h0_ne_last : (0 : Fin (h + 1)) ≠ Fin.last h := by
    intro heq
    have := congrArg Fin.val heq
    simp at this
    omega
  have hwS : familyWeight C S =
      ((S 0).card : ℝ) + ((S (Fin.last h)).card : ℝ) * (C⁻¹) ^ h := by
    unfold familyWeight
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin (h + 1)))]
    rw [← Finset.add_sum_erase _ _
      (Finset.mem_erase.mpr ⟨h0_ne_last.symm, Finset.mem_univ (Fin.last h)⟩)]
    have hrest : ∑ i ∈ (Finset.univ.erase (0 : Fin (h + 1))).erase (Fin.last h),
        ((S i).card : ℝ) * (C⁻¹) ^ (i : ℕ) = 0 := by
      refine Finset.sum_eq_zero fun i hi ↦ ?_
      have hi_last : i ≠ Fin.last h := (Finset.mem_erase.mp hi).1
      have hi_zero : i ≠ 0 := (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
      have hi_pos : 0 < i.1 := Nat.pos_of_ne_zero (fun h0 ↦ hi_zero (Fin.ext h0))
      have hi_lt : i.1 < h := by
        have hne : i.1 ≠ h := fun hEq ↦ hi_last (Fin.ext hEq)
        omega
      simp [hS_bdry i hi_pos hi_lt]
    rw [hrest, add_zero]
    simp only [Fin.val_zero, pow_zero, mul_one, Fin.val_last]
  have hcard_last : c * ((G.V 0 \ S 0).card : ℝ) ≤ ((S (Fin.last h)).card : ℝ) := by
    have h1 := hD (G.V 0 \ S 0) Finset.sdiff_subset
    have h2 : ((G.image h le_rfl (G.V 0 \ S 0)).card : ℝ) ≤ ((S (Fin.last h)).card : ℝ) := by
      exact_mod_cast Finset.card_le_card himg_sub
    exact h1.trans h2
  have hterm_last : ((G.V 0 \ S 0).card : ℝ) ≤ ((S (Fin.last h)).card : ℝ) * (C⁻¹) ^ h := by
    rw [hCinv_h]
    have hmul := mul_le_mul_of_nonneg_right hcard_last (inv_nonneg.mpr hc.le)
    rw [mul_comm c, mul_assoc, mul_inv_cancel₀ hc.ne', mul_one] at hmul
    exact hmul
  have hcard_split : ((G.V 0 \ S 0).card : ℝ) + ((S 0).card : ℝ) = ((G.V 0).card : ℝ) := by
    exact_mod_cast Finset.card_sdiff_add_card_eq_card (hS_sep.1 0)
  have hminT : familyWeight C S ≤ familyWeight C T := hS_min T hT
  linarith

/-- Plünnecke's Magnification Theorem (Plünnecke 1970; Ruzsa 1989; Petridis 2011, Theorem 1.1):
if `G` is a commutative layered graph of level `h ≥ 1` and `c > 0` satisfies
`c * |Z| ≤ |Im^{(h)}(Z)|` for all `Z ⊆ V 0`, then for every `1 ≤ i ≤ h` and every `Z ⊆ V 0`,
`c ^ ((i : ℝ) / h) * |Z| ≤ |Im^{(i)}(Z)|`.

- **Intuition**: Apply `min_separating_weight_ge` to the separating set `(V 0 \ Z) ∪ Im^{(i)}(Z)`,
  obtaining `|V 0| ≤ (|V 0| - |Z|) + |Im^{(i)}(Z)| * (C⁻¹)^i`, and rearrange using
  `C^i = (c ^ h⁻¹)^i = c ^ (i / h)`.
- **Necessity of hypotheses**:
  - `hComm : G.IsCommutative` is essential for Plünnecke's theorem.
  - `hc : 0 < c` ensures `c ^ (h⁻¹) > 0`.
  - `hi1 : 1 ≤ i` and `hih : i ≤ h` ensure layer `i` is distinct from layer `0` and in range. -/
theorem plunnecke_magnification_bound [DecidableEq α] (G : LayeredGraph α h)
    (hComm : G.IsCommutative) (hh : 1 ≤ h) {c : ℝ} (hc : 0 < c)
    (hD : ∀ Z ⊆ G.V 0, c * (Z.card : ℝ) ≤ ((G.image h le_rfl Z).card : ℝ))
    {i : ℕ} (hi1 : 1 ≤ i) (hih : i ≤ h) {Z : Finset α} (hZ : Z ⊆ G.V 0) :
    c ^ ((i : ℝ) / (h : ℝ)) * (Z.card : ℝ) ≤ ((G.image i hih Z).card : ℝ) := by
  let C : ℝ := c ^ ((h : ℝ)⁻¹)
  have hC : 0 < C := Real.rpow_pos_of_pos hc _
  have hsep := G.isSeparating_sdiff_image hi1 hih hZ
  have hge := G.min_separating_weight_ge hComm hh hc hD hsep
  rw [G.familyWeight_sdiff_image C hi1 hih hZ] at hge
  have hZ_le : (Z.card : ℝ) ≤ ((G.image i hih Z).card : ℝ) * (C⁻¹) ^ i := by linarith
  have hpow_pos : (0 : ℝ) < C ^ i := pow_pos hC i
  have hmul := mul_le_mul_of_nonneg_left hZ_le hpow_pos.le
  have hcancel : C ^ i * (((G.image i hih Z).card : ℝ) * (C⁻¹) ^ i) =
      ((G.image i hih Z).card : ℝ) := by
    rw [inv_pow, mul_comm ((G.image i hih Z).card : ℝ), ← mul_assoc,
      mul_inv_cancel₀ hpow_pos.ne', one_mul]
  rw [hcancel] at hmul
  have hCi : C ^ i = c ^ ((i : ℝ) / (h : ℝ)) := by
    dsimp only [C]
    rw [← Real.rpow_natCast (c ^ ((h : ℝ)⁻¹)) i, ← Real.rpow_mul hc.le, div_eq_inv_mul]
  rwa [hCi] at hmul

/-- The `i`-th magnification ratio `D_i(G) = min_{∅ ≠ Z ⊆ V 0} |Im^{(i)}(Z)| / |Z|`, defined when
`V 0` is nonempty. -/
noncomputable def magnificationRatio [DecidableEq α] (G : LayeredGraph α h)
    (hV0 : (G.V 0).Nonempty) (i : ℕ) (hi : i ≤ h) : ℝ :=
  ((G.V 0).powerset.filter Finset.Nonempty).inf'
    (Finset.filter_nonempty_iff.mpr ⟨G.V 0, Finset.mem_powerset_self _, hV0⟩)
    fun Z ↦ ((G.image i hi Z).card : ℝ) / (Z.card : ℝ)

/-- Textbook form of Plünnecke's Magnification Theorem: for a commutative layered graph `G` with
nonempty `V 0` and `0 < D_h(G)`, we have `D_h(G) ^ (i / h) ≤ D_i(G)` for all `1 ≤ i ≤ h`.

- **Intuition**: Directly unfolds `magnificationRatio` into `plunnecke_magnification_bound`.
- **Necessity of hypotheses**: `hV0` makes the minimum over nonempty subsets well-defined; `hDh`
  ensures `D_h(G) > 0`. -/
theorem plunnecke_magnificationRatio [DecidableEq α] (G : LayeredGraph α h)
    (hComm : G.IsCommutative) (hh : 1 ≤ h) (hV0 : (G.V 0).Nonempty)
    (hDh : 0 < G.magnificationRatio hV0 h le_rfl) {i : ℕ} (hi1 : 1 ≤ i) (hih : i ≤ h) :
    (G.magnificationRatio hV0 h le_rfl) ^ ((i : ℝ) / (h : ℝ)) ≤
      G.magnificationRatio hV0 i hih := by
  have hD : ∀ Z ⊆ G.V 0,
      G.magnificationRatio hV0 h le_rfl * (Z.card : ℝ) ≤ ((G.image h le_rfl Z).card : ℝ) := by
    intro Z hZ
    rcases Z.eq_empty_or_nonempty with rfl | hZ_ne
    · simp
    · have hZ_mem : Z ∈ (G.V 0).powerset.filter Finset.Nonempty :=
        Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hZ, hZ_ne⟩
      have hinf : G.magnificationRatio hV0 h le_rfl ≤
          ((G.image h le_rfl Z).card : ℝ) / (Z.card : ℝ) :=
        Finset.inf'_le _ hZ_mem
      have hpos : (0 : ℝ) < (Z.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr hZ_ne
      exact (le_div_iff₀ hpos).mp hinf
  unfold magnificationRatio
  refine Finset.le_inf' _ _ fun Z hZ_mem ↦ ?_
  obtain ⟨hZ_pow, hZ_ne⟩ := Finset.mem_filter.mp hZ_mem
  have hZ : Z ⊆ G.V 0 := Finset.mem_powerset.mp hZ_pow
  have hpos : (0 : ℝ) < (Z.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr hZ_ne
  exact (le_div_iff₀ hpos).mpr
    (G.plunnecke_magnification_bound hComm hh hDh hD hi1 hih hZ)

end LayeredGraph

end Erdos35Plunnecke
