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

public import Erdos35PlunneckeProofs.Magnification

/-!
# Schnirelmann Density Bridge via the Reversed Truncated Addition Graph

For sets `A, B ⊆ ℕ`, basis order `k ≥ 2` (`∀ n, n ∈ k • B`), and truncation horizon `N ≥ 1`, we
construct the reversed `(k + 1)`-layered addition graph `reversedTruncatedGraph A B k N`:

- Layer `j` (`0 ≤ j ≤ k`): `W j = {x ∈ Ioc 0 N | x ∈ A + (k - j) • B}`.
- Edges from layer `j` to layer `j + 1`: `x → y` iff `∃ b ∈ B, x = y + b`.

Because `1 ∈ A` (from `0 < schnirelmannDensity A`) and `k • B = univ`, layer `0` is all of
`Ioc 0 N`, layer `k - 1` is `{x ∈ Ioc 0 N | x ∈ A + B}`, and layer `k` is `{x ∈ Ioc 0 N | x ∈ A}`.
Moreover, for every nonempty `Z ⊆ Ioc 0 N` with `m = Z.max'`, every `a ∈ A ∩ Ioc 0 m` is reachable
in `k` steps from `m ∈ Z`, yielding `schnirelmannDensity A * |Z| ≤ |Im^{(k)}(Z)|`. Applying
`LayeredGraph.plunnecke_magnification_bound` at `i = k - 1` and taking the infimum over `N ≥ 1`
gives Plünnecke's theorem `schnirelmannDensity A ^ (1 - k⁻¹) ≤ schnirelmannDensity (A + B)`.
-/

@[expose] public section

open scoped Pointwise Classical

namespace Erdos35Plunnecke

/-- Adding an element `b ∈ B` advances `A + m • B` to `A + (m + 1) • B`.

- **Intuition**: `(m + 1) • B = m • B + B`, so `(a + y) + b = a + (y + b) ∈ A + (m + 1) • B`.
- **Necessity of hypotheses**: Uses `hx : x ∈ A + m • B` and `hb : b ∈ B`. -/
private lemma add_mem_add_nsmul_succ {A B : Set ℕ} {m x b : ℕ}
    (hx : x ∈ A + m • B) (hb : b ∈ B) : x + b ∈ A + (m + 1) • B := by
  obtain ⟨a, ha, y, hy, rfl⟩ := Set.mem_add.mp hx
  rw [succ_nsmul]
  exact Set.mem_add.mpr ⟨a, ha, y + b, Set.add_mem_add hy hb, (add_assoc a y b).symm⟩

/-- The reversed truncated addition graph `G_N^*(A, B)` of level `k` on `{1, ..., N}`:
layer `j` consists of `(A + (k - j) • B) ∩ Ioc 0 N`, and an edge `x → y` from layer `j` to `j + 1`
means `x = y + b` for some `b ∈ B`. -/
noncomputable def reversedTruncatedGraph (A B : Set ℕ) (k N : ℕ) : LayeredGraph ℕ k where
  V j := (Finset.Ioc 0 N).filter fun x ↦ x ∈ A + (k - j.1) • B
  E j x y :=
    x ∈ (Finset.Ioc 0 N).filter (fun z ↦ z ∈ A + (k - j.1) • B) ∧
    y ∈ (Finset.Ioc 0 N).filter (fun z ↦ z ∈ A + (k - (j.1 + 1)) • B) ∧
    ∃ b ∈ B, x = y + b
  edge_mem_left _ _ _ h := h.1
  edge_mem_right _ _ _ h := h.2.1

/-- The reversed truncated addition graph satisfies Plünnecke's upward and downward commutativity
conditions.

- **Intuition**: If `u = v + b` and `v = w + c`, then the swapped intermediate vertex `w + b` lies
  between `w` and `u` (hence in `Ioc 0 N`), belongs to `A + (k - (i + 1)) • B` (since
  `w ∈ A + (k - (i + 2)) • B` and `b ∈ B`), and gives an injective shift `w ↦ w + b` (upward) or
  `u ↦ w + (u - v)` (downward).
- **Necessity of hypotheses**: Holds unconditionally for any `A, B : Set ℕ` and any `k, N : ℕ`. -/
lemma reversedTruncatedGraph_isCommutative (A B : Set ℕ) (k N : ℕ) :
    (reversedTruncatedGraph A B k N).IsCommutative where
  upward := by
    intro i hi u v huv W hW
    obtain ⟨huV, _, b, hb, huv_eq⟩ := huv
    have hu_Ioc : 0 < u ∧ u ≤ N := Finset.mem_Ioc.mp (Finset.mem_filter.mp huV).1
    refine ⟨fun w ↦ w + b, fun w₁ _ w₂ _ heq ↦ by dsimp only at heq; omega, fun w hw ↦ ?_⟩
    obtain ⟨_, hwV, c, hc, hvw_eq⟩ := hW w hw
    obtain ⟨hw_Ioc_mem, hw_sum⟩ := Finset.mem_filter.mp hwV
    have hw_Ioc : 0 < w ∧ w ≤ N := Finset.mem_Ioc.mp hw_Ioc_mem
    have hwb_Ioc : w + b ∈ Finset.Ioc 0 N := Finset.mem_Ioc.mpr ⟨by omega, by omega⟩
    have hwb_sum : w + b ∈ A + (k - (i + 1)) • B := by
      have hsub : k - (i + 1) = k - (i + 1 + 1) + 1 := by omega
      rw [hsub]
      exact add_mem_add_nsmul_succ hw_sum hb
    have hwbV : w + b ∈ (Finset.Ioc 0 N).filter (fun z ↦ z ∈ A + (k - (i + 1)) • B) :=
      Finset.mem_filter.mpr ⟨hwb_Ioc, hwb_sum⟩
    exact ⟨⟨huV, hwbV, c, hc, by dsimp only; omega⟩, ⟨hwbV, hwV, b, hb, rfl⟩⟩
  downward := by
    intro i hi v w hvw U hU
    obtain ⟨_, hwV, c, hc, hvw_eq⟩ := hvw
    obtain ⟨hw_Ioc_mem, hw_sum⟩ := Finset.mem_filter.mp hwV
    have hw_Ioc : 0 < w ∧ w ≤ N := Finset.mem_Ioc.mp hw_Ioc_mem
    refine ⟨fun u ↦ w + (u - v), ?_, fun u hu ↦ ?_⟩
    · intro u₁ hu₁ u₂ hu₂ heq
      dsimp only at heq
      obtain ⟨_, _, b₁, _, hu₁_eq⟩ := hU u₁ hu₁
      obtain ⟨_, _, b₂, _, hu₂_eq⟩ := hU u₂ hu₂
      omega
    · obtain ⟨huV, _, b, hb, huv_eq⟩ := hU u hu
      have hu_Ioc : 0 < u ∧ u ≤ N := Finset.mem_Ioc.mp (Finset.mem_filter.mp huV).1
      have hsub_eq : w + (u - v) = w + b := by omega
      have hgu_Ioc : w + (u - v) ∈ Finset.Ioc 0 N := Finset.mem_Ioc.mpr ⟨by omega, by omega⟩
      have hgu_sum : w + (u - v) ∈ A + (k - (i + 1)) • B := by
        rw [hsub_eq]
        have hsub : k - (i + 1) = k - (i + 1 + 1) + 1 := by omega
        rw [hsub]
        exact add_mem_add_nsmul_succ hw_sum hb
      have hguV : w + (u - v) ∈ (Finset.Ioc 0 N).filter (fun z ↦ z ∈ A + (k - (i + 1)) • B) :=
        Finset.mem_filter.mpr ⟨hgu_Ioc, hgu_sum⟩
      exact ⟨⟨huV, hguV, c, hc, by dsimp only; omega⟩, ⟨hguV, hwV, b, hb, by dsimp only; omega⟩⟩

/-- When `1 ∈ A` and `∀ n, n ∈ k • B`, layer `0` of `reversedTruncatedGraph A B k N` is the full
interval `Finset.Ioc 0 N`.

- **Intuition**: Every `x ∈ Ioc 0 N` satisfies `x = 1 + (x - 1)` with `1 ∈ A` and `x - 1 ∈ k • B`.
- **Necessity of hypotheses**: Without `1 ∈ A`, `1` might be omitted from `A + k • B`; without
  `∀ n, n ∈ k • B`, gaps may remain in `Ioc 0 N`. -/
lemma reversedTruncatedGraph_V_zero {A B : Set ℕ} {k : ℕ} (h1 : 1 ∈ A)
    (hB : ∀ n : ℕ, n ∈ k • B) (N : ℕ) :
    (reversedTruncatedGraph A B k N).V 0 = Finset.Ioc 0 N := by
  ext x
  simp only [reversedTruncatedGraph, Finset.mem_filter, and_iff_left_iff_imp]
  intro hx
  simp only [Fin.val_zero, Nat.sub_zero]
  have hx_pos : 0 < x := (Finset.mem_Ioc.mp hx).1
  exact Set.mem_add.mpr ⟨1, h1, x - 1, hB (x - 1), by omega⟩

/-- For `k ≥ 1`, layer `k - 1` of `reversedTruncatedGraph A B k N` is
`(Finset.Ioc 0 N).filter (· ∈ A + B)`.

- **Intuition**: `k - (k - 1) = 1` and `1 • B = B`.
- **Necessity of hypotheses**: Requires `1 ≤ k` so `k - (k - 1) = 1`. -/
lemma reversedTruncatedGraph_V_pred (A B : Set ℕ) {k : ℕ} (hk : 1 ≤ k) (N : ℕ) :
    (reversedTruncatedGraph A B k N).V ⟨k - 1, by omega⟩ =
      (Finset.Ioc 0 N).filter fun x ↦ x ∈ A + B := by
  ext x
  have hsub : k - (k - 1) = 1 := by omega
  simp [reversedTruncatedGraph, hsub]

/-- Lower bound on the `k`-step image in `reversedTruncatedGraph A B k N`: for every subset `Z` of
layer `0`, `schnirelmannDensity A * |Z| ≤ |Im^{(k)}(Z)|`.

- **Intuition**: For nonempty `Z ⊆ Ioc 0 N`, let `m = Z.max'`. Then `|Z| ≤ m`, and every
  `a ∈ A ∩ Ioc 0 m` satisfies `m - a = b_0 + ... + b_{k-1} ∈ k • B`, producing a length-`k` path
  from `m ∈ Z` to `a` inside `reversedTruncatedGraph A B k N`. Thus
  `|Im^{(k)}(Z)| ≥ |A ∩ Ioc 0 m| ≥ d_s(A) * m ≥ d_s(A) * |Z|`.
- **Necessity of hypotheses**: `hB : ∀ n, n ∈ k • B` decomposes `m - a` into `k` steps in `B`. -/
lemma reversedTruncatedGraph_image_last_ge {A B : Set ℕ} {k : ℕ}
    (hB : ∀ n : ℕ, n ∈ k • B) (N : ℕ)
    {Z : Finset ℕ} (hZ : Z ⊆ (reversedTruncatedGraph A B k N).V 0) :
    schnirelmannDensity A * (Z.card : ℝ) ≤
      (((reversedTruncatedGraph A B k N).image k le_rfl Z).card : ℝ) := by
  rcases Z.eq_empty_or_nonempty with rfl | hZ_ne
  · simp
  let G := reversedTruncatedGraph A B k N
  let m := Z.max' hZ_ne
  have hmZ : m ∈ Z := Finset.max'_mem Z hZ_ne
  have hmV0 : m ∈ G.V 0 := hZ hmZ
  have hm_Ioc : m ∈ Finset.Ioc 0 N := (Finset.mem_filter.mp hmV0).1
  have hm_le_N : m ≤ N := (Finset.mem_Ioc.mp hm_Ioc).2
  have hZ_sub_Ioc : Z ⊆ Finset.Ioc 0 m := by
    intro z hz
    have hz_pos : 0 < z := (Finset.mem_Ioc.mp (Finset.mem_filter.mp (hZ hz)).1).1
    exact Finset.mem_Ioc.mpr ⟨hz_pos, Finset.le_max' Z z hz⟩
  have hZ_card_le : (Z.card : ℝ) ≤ (m : ℝ) := by
    have hle : Z.card ≤ (Finset.Ioc 0 m).card := Finset.card_le_card hZ_sub_Ioc
    rw [Nat.card_Ioc, Nat.sub_zero] at hle
    exact_mod_cast hle
  have hsub_img : (Finset.Ioc 0 m).filter (· ∈ A) ⊆ G.image k le_rfl Z := by
    intro a ha
    obtain ⟨ha_Ioc, haA⟩ := Finset.mem_filter.mp ha
    obtain ⟨ha_pos, ha_le⟩ := Finset.mem_Ioc.mp ha_Ioc
    obtain ⟨b, hbB, hbsum⟩ := Set.mem_nsmul_iff_sum.mp (hB (m - a))
    let p : Fin (k + 1) → ℕ := fun r ↦
      a + ∑ i ∈ Finset.univ.filter (fun i : Fin k ↦ r.1 ≤ i.1), b i
    have hp0 : p 0 = m := by
      have hall : Finset.univ.filter (fun i : Fin k ↦ (0 : Fin (k + 1)).1 ≤ i.1) = Finset.univ := by
        ext i; simp
      dsimp only [p]
      rw [hall, hbsum]
      omega
    have hpk : p ⟨k, Nat.lt_succ_self k⟩ = a := by
      have hempty : Finset.univ.filter (fun i : Fin k ↦ k ≤ i.1) = ∅ := by
        ext i; simp
      dsimp only [p]
      rw [hempty, Finset.sum_empty, add_zero]
    have hpV : ∀ r : Fin (k + 1), p r ∈ G.V r := by
      intro r
      have hsum_le : ∑ i ∈ Finset.univ.filter (fun i : Fin k ↦ r.1 ≤ i.1), b i ≤ m - a := by
        rw [← hbsum]
        exact Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
      have hpr_Ioc : p r ∈ Finset.Ioc 0 N := by
        dsimp only [p]
        exact Finset.mem_Ioc.mpr ⟨by omega, by omega⟩
      have hpr_sum : ∑ i ∈ Finset.univ.filter (fun i : Fin k ↦ r.1 ≤ i.1), b i ∈
          (k - r.1) • B := by
        refine Set.mem_nsmul_iff_sum.mpr ⟨fun t : Fin (k - r.1) ↦ b ⟨r.1 + t.1, by omega⟩,
          fun t ↦ hbB _, ?_⟩
        refine Finset.sum_nbij (fun t : Fin (k - r.1) ↦ (⟨r.1 + t.1, by omega⟩ : Fin k))
          (fun t _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩)
          (fun t₁ _ t₂ _ heq ↦ Fin.ext (by
            have := congrArg Fin.val heq; simp at this; omega))
          (fun i hi ↦ ?_)
          (fun _ _ ↦ rfl)
        have hri : r.1 ≤ i.1 := (Finset.mem_filter.mp hi).2
        refine ⟨⟨i.1 - r.1, by omega⟩, Finset.mem_univ _, Fin.ext (by simp; omega)⟩
      exact Finset.mem_filter.mpr ⟨hpr_Ioc, Set.add_mem_add haA hpr_sum⟩
    have hpedge : ∀ r : Fin k, G.E r (p r.castSucc) (p r.succ) := by
      intro r
      refine ⟨hpV r.castSucc, hpV r.succ, b r, hbB r, ?_⟩
      have hfilt : Finset.univ.filter (fun i : Fin k ↦ r.1 ≤ i.1) =
          insert r (Finset.univ.filter (fun i : Fin k ↦ r.1 + 1 ≤ i.1)) := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
        constructor
        · intro hle
          rcases eq_or_lt_of_le hle with heq | hlt
          · exact Or.inl (Fin.ext heq.symm)
          · exact Or.inr hlt
        · rintro (rfl | hlt)
          · exact le_rfl
          · omega
      have hnot : r ∉ Finset.univ.filter (fun i : Fin k ↦ r.1 + 1 ≤ i.1) := by
        simp
      dsimp only [p, Fin.val_castSucc, Fin.val_succ]
      rw [hfilt, Finset.sum_insert hnot]
      omega
    rw [← hpk]
    exact G.mem_image_of_path k le_rfl p (hp0 ▸ hmZ) (hp0 ▸ hmV0) hpedge
  have h1 : schnirelmannDensity A * (Z.card : ℝ) ≤ schnirelmannDensity A * (m : ℝ) :=
    mul_le_mul_of_nonneg_left hZ_card_le schnirelmannDensity_nonneg
  have h2 : schnirelmannDensity A * (m : ℝ) ≤ (((Finset.Ioc 0 m).filter (· ∈ A)).card : ℝ) :=
    schnirelmannDensity_mul_le_card_filter
  have h3 : (((Finset.Ioc 0 m).filter (· ∈ A)).card : ℝ) ≤ ((G.image k le_rfl Z).card : ℝ) := by
    exact_mod_cast Finset.card_le_card hsub_img
  exact h1.trans (h2.trans h3)

/-- Plünnecke's Schnirelmann density inequality for basis order `k ≥ 2`: if `∀ n, n ∈ k • B` and
`0 < schnirelmannDensity A`, then
`schnirelmannDensity A ^ (1 - (k : ℝ)⁻¹) ≤ schnirelmannDensity (A + B)`.

- **Intuition**: For each `N ≥ 1`, apply `LayeredGraph.plunnecke_magnification_bound` to
  `reversedTruncatedGraph A B k N` with `c = schnirelmannDensity A`, `i = k - 1`, and
  `Z = Finset.Ioc 0 N`, divide by `N`, and conclude via `le_schnirelmannDensity_iff`.
- **Necessity of hypotheses**:
  - `hk : 2 ≤ k` ensures `1 ≤ k - 1 ≤ k` for applying Plünnecke's theorem at layer `k - 1`.
  - `hA : 0 < schnirelmannDensity A` ensures `c > 0` and `1 ∈ A`. -/
theorem schnirelmannDensity_add_ge_rpow {A B : Set ℕ} {k : ℕ} (hk : 2 ≤ k)
    (hB : ∀ n : ℕ, n ∈ k • B) (hA : 0 < schnirelmannDensity A) :
    schnirelmannDensity A ^ (1 - (k : ℝ)⁻¹) ≤ schnirelmannDensity (A + B) := by
  have h1A : 1 ∈ A := by
    by_contra h1
    linarith [schnirelmannDensity_eq_zero_of_one_notMem h1]
  rw [le_schnirelmannDensity_iff]
  intro N hN
  let G := reversedTruncatedGraph A B k N
  have hV0 : G.V 0 = Finset.Ioc 0 N := reversedTruncatedGraph_V_zero h1A hB N
  have hVpred : G.V ⟨k - 1, by omega⟩ = (Finset.Ioc 0 N).filter (· ∈ A + B) :=
    reversedTruncatedGraph_V_pred A B (by omega) N
  have hbound := G.plunnecke_magnification_bound
    (reversedTruncatedGraph_isCommutative A B k N) (by omega) hA
    (fun Z hZ ↦ reversedTruncatedGraph_image_last_ge hB N hZ) (i := k - 1) (by omega) (by omega)
    (Finset.Subset.refl (G.V 0))
  have himg_le : ((G.image (k - 1) (by omega) (G.V 0)).card : ℝ) ≤
      (((Finset.Ioc 0 N).filter (· ∈ A + B)).card : ℝ) := by
    rw [← hVpred]
    exact_mod_cast Finset.card_le_card (G.image_subset (k - 1) (by omega) (G.V 0))
  have hcard0 : ((G.V 0).card : ℝ) = (N : ℝ) := by
    rw [hV0, Nat.card_Ioc, Nat.sub_zero]
  have hexp : (((k - 1 : ℕ) : ℝ) / (k : ℝ)) = 1 - (k : ℝ)⁻¹ := by
    have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [Nat.cast_sub (by omega), Nat.cast_one, sub_div, div_self hk0, one_div]
  rw [hcard0, hexp] at hbound
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  exact (le_div_iff₀ hN_pos).mpr (hbound.trans himg_le)

end Erdos35Plunnecke
