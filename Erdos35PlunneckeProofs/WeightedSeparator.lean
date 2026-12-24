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

public import Erdos35PlunneckeProofs.CommutativeGraph

/-!
# Weighted Separating Sets and Pull-Down Lemma

This module formalizes Section 3.3 of Petridis (2011) (*Plünnecke's Inequality*,
arXiv:1101.2532):

1. `Level2Channel`: an active 3-layered graph `(U₀, U₁, U₂)` satisfying degree monotonicity
   (`d⁺(u) ≥ d⁺(v)` and `d⁻(w) ≥ d⁻(v)`).
2. `Level2Channel.edge_count_ineq_with_slack` (Petridis Lemma 3.5): partitioning `U₁` by in-degree
   and `U₂` greedily gives `|U₂| - C |U₁| ≤ |E₁| - C |E₀|` whenever `∀ S ⊆ U₁, C |S| ≤ |Im(S)|`.
3. `Level2Channel.pull_down_card_le` (Petridis Lemma 3.6): applying the slack inequality to both
   `H` (with `C`) and its reversal `H.rev` (with `C⁻¹`) immediately forces `|U₀| ≤ C⁻¹ |U₁|`
   whenever `U₁` is a minimum-weight separating set in `H`.
4. `LayeredGraph.exists_min_separating_boundary` (Petridis Lemma 3.3): pulling down layer by layer
   from `j = h - 1` to `1` yields a minimum-weight separating set supported entirely in `V 0 ∪ V h`.
-/

@[expose] public section

namespace Erdos35Plunnecke

open scoped Classical in
/-- An active 3-layered directed graph `(U₀, U₁, U₂)` whose edges satisfy Plünnecke's degree
monotonicity inequalities `d⁺(u) ≥ d⁺(v)` and `d⁻(w) ≥ d⁻(v)`. -/
structure Level2Channel (α : Type*) where
  U₀ : Finset α
  U₁ : Finset α
  U₂ : Finset α
  E₀ : α → α → Prop
  E₁ : α → α → Prop
  E₀_mem : ∀ u v, E₀ u v → u ∈ U₀ ∧ v ∈ U₁
  E₁_mem : ∀ v w, E₁ v w → v ∈ U₁ ∧ w ∈ U₂
  U₀_active : ∀ u ∈ U₀, ∃ v ∈ U₁, E₀ u v
  U₁_in_active : ∀ v ∈ U₁, ∃ u ∈ U₀, E₀ u v
  U₁_out_active : ∀ v ∈ U₁, ∃ w ∈ U₂, E₁ v w
  U₂_active : ∀ w ∈ U₂, ∃ v ∈ U₁, E₁ v w
  outDeg_mono : ∀ u v, E₀ u v → (U₂.filter (E₁ v)).card ≤ (U₁.filter (E₀ u)).card
  inDeg_mono : ∀ v w, E₁ v w →
    (U₀.filter fun u ↦ E₀ u v).card ≤ (U₁.filter fun v' ↦ E₁ v' w).card

namespace Level2Channel

variable {α : Type*}

/-- Reversing all edges and swapping `U₀` with `U₂` turns a `Level2Channel` into another
`Level2Channel`. -/
def rev (H : Level2Channel α) : Level2Channel α where
  U₀ := H.U₂
  U₁ := H.U₁
  U₂ := H.U₀
  E₀ w v := H.E₁ v w
  E₁ v u := H.E₀ u v
  E₀_mem w v h := ⟨(H.E₁_mem v w h).2, (H.E₁_mem v w h).1⟩
  E₁_mem v u h := ⟨(H.E₀_mem u v h).2, (H.E₀_mem u v h).1⟩
  U₀_active := H.U₂_active
  U₁_in_active := H.U₁_out_active
  U₁_out_active := H.U₁_in_active
  U₂_active := H.U₀_active
  outDeg_mono w v h := H.inDeg_mono v w h
  inDeg_mono v u h := H.outDeg_mono u v h

open scoped Classical in
/-- Forward image of `S ⊆ U₁` in `U₂`. -/
noncomputable def fwdImg (H : Level2Channel α) (S : Finset α) : Finset α :=
  H.U₂.filter fun w ↦ ∃ v ∈ S, H.E₁ v w

lemma fwdImg_subset (H : Level2Channel α) (S : Finset α) : H.fwdImg S ⊆ H.U₂ := by
  classical
  exact Finset.filter_subset _ _

lemma mem_fwdImg {H : Level2Channel α} {S : Finset α} {w : α} :
    w ∈ H.fwdImg S ↔ w ∈ H.U₂ ∧ ∃ v ∈ S, H.E₁ v w := by
  classical
  exact Finset.mem_filter

open scoped Classical in
/-- Backward image of `S ⊆ U₁` in `U₀`. -/
noncomputable def bwdImg (H : Level2Channel α) (S : Finset α) : Finset α :=
  H.U₀.filter fun u ↦ ∃ v ∈ S, H.E₀ u v

lemma bwdImg_subset (H : Level2Channel α) (S : Finset α) : H.bwdImg S ⊆ H.U₀ := by
  classical
  exact Finset.filter_subset _ _

lemma mem_bwdImg {H : Level2Channel α} {S : Finset α} {u : α} :
    u ∈ H.bwdImg S ↔ u ∈ H.U₀ ∧ ∃ v ∈ S, H.E₀ u v := by
  classical
  exact Finset.mem_filter

open scoped Classical in
/-- In-degree of `v` from `U₀` across `E₀`. -/
noncomputable def inDeg₀ (H : Level2Channel α) (v : α) : ℕ :=
  (H.U₀.filter fun u ↦ H.E₀ u v).card

open scoped Classical in
/-- In-degree of `w` from `U₁` across `E₁`. -/
noncomputable def inDeg₁ (H : Level2Channel α) (w : α) : ℕ :=
  (H.U₁.filter fun v ↦ H.E₁ v w).card

/-- Number of edges between `U₀` and `U₁`. -/
noncomputable def edgeCount₀ (H : Level2Channel α) : ℕ :=
  ∑ v ∈ H.U₁, H.inDeg₀ v

/-- Number of edges between `U₁` and `U₂`. -/
noncomputable def edgeCount₁ (H : Level2Channel α) : ℕ :=
  ∑ w ∈ H.U₂, H.inDeg₁ w

/-- Reversing `H` swaps `edgeCount₀` and `edgeCount₁`.

- **Intuition**: Double counting edges in the bipartite graph `(U₁, U₂; E₁)` gives the same count
  whether summed by `U₁` or by `U₂`.
- **Necessity of hypotheses**: Holds for any `Level2Channel`. -/
lemma edgeCount₀_rev (H : Level2Channel α) : H.rev.edgeCount₀ = H.edgeCount₁ := by
  classical
  unfold edgeCount₀ edgeCount₁ inDeg₀ inDeg₁ rev
  dsimp only
  simp only [Finset.card_filter]
  exact Finset.sum_comm (f := fun v w ↦ if H.E₁ v w then (1 : ℕ) else 0)

/-- Reversing `H` maps `edgeCount₁` to `edgeCount₀`.

- **Intuition**: Double counting edges in `(U₀, U₁; E₀)` from both sides.
- **Necessity of hypotheses**: Holds for any `Level2Channel`. -/
lemma edgeCount₁_rev (H : Level2Channel α) : H.rev.edgeCount₁ = H.edgeCount₀ := by
  classical
  unfold edgeCount₀ edgeCount₁ inDeg₀ inDeg₁ rev
  dsimp only
  simp only [Finset.card_filter]
  exact Finset.sum_comm (f := fun u v ↦ if H.E₀ u v then (1 : ℕ) else 0)

/-- Forward image of the entire middle layer `U₁` is `U₂`.

- **Intuition**: Every vertex in `U₂` has an incoming edge from `U₁` by `H.U₂_active`.
- **Necessity of hypotheses**: Uses `H.U₂_active`. -/
lemma fwdImg_self (H : Level2Channel α) : H.fwdImg H.U₁ = H.U₂ := by
  classical
  ext w
  simp only [fwdImg, Finset.mem_filter, and_iff_left_iff_imp]
  exact H.U₂_active w

/-- Double-sum identity over `Finset.Icc 1 K`:
`∑_{j=1}^K ∑_{i=j}^K f i = ∑_{i=1}^K i * f i`.

- **Intuition**: Each term `f i` appears once for every `j ∈ {1, ..., i}`, i.e. `i` times.
- **Necessity of hypotheses**: Holds for any `K : ℕ` and `f : ℕ → ℝ`. -/
private lemma sum_Icc_tail_eq (K : ℕ) (f : ℕ → ℝ) :
    ∑ j ∈ Finset.Icc 1 K, ∑ i ∈ Finset.Icc j K, f i =
      ∑ i ∈ Finset.Icc 1 K, (i : ℝ) * f i := by
  induction K with
  | zero => simp
  | succ K ih =>
    have hIcc : Finset.Icc 1 (K + 1) = insert (K + 1) (Finset.Icc 1 K) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnot : K + 1 ∉ Finset.Icc 1 K := by simp
    rw [hIcc, Finset.sum_insert hnot, Finset.sum_insert hnot]
    have hsplit : ∑ j ∈ Finset.Icc 1 K, ∑ i ∈ Finset.Icc j (K + 1), f i =
        (∑ j ∈ Finset.Icc 1 K, ∑ i ∈ Finset.Icc j K, f i) + (K : ℝ) * f (K + 1) := by
      have hterm : ∀ j ∈ Finset.Icc 1 K,
          ∑ i ∈ Finset.Icc j (K + 1), f i = (∑ i ∈ Finset.Icc j K, f i) + f (K + 1) := by
        intro j hj
        have hjK : j ≤ K := (Finset.mem_Icc.mp hj).2
        have hjIcc : Finset.Icc j (K + 1) = insert (K + 1) (Finset.Icc j K) := by
          ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        rw [hjIcc, Finset.sum_insert (by simp), add_comm]
      rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_const, Nat.card_Icc,
        nsmul_eq_mul]
      have hcard : K + 1 - 1 = K := by omega
      rw [hcard]
    rw [hsplit, ih]
    have hself : Finset.Icc (K + 1) (K + 1) = {K + 1} := Finset.Icc_self (K + 1)
    rw [hself, Finset.sum_singleton]
    push_cast
    ring

/-- One-sided degree-partition double counting with slack (Petridis 2011, Lemma 3.5).

- **Intuition**: Partition `U₁` into `X_i = {v ∈ U₁ | d⁻(v) = i}` and `U₂` greedily from the top
  into `T_i = Im(X_i) \ Im(⋃_{r > i} X_r)`. For every threshold `j ≥ 1`,
  `∑_{i ≥ j} |T_i| - C ∑_{i ≥ j} |X_i| ≥ 0`; summing over `j = 1, ..., K` yields
  `(|U₂| - C |U₁|) ≤ ∑_i i (|T_i| - C |X_i|) ≤ |E₁| - C |E₀|`, where the last step uses
  `d⁻(w) ≥ i` for every `w ∈ T_i` by `H.inDeg_mono`.
- **Necessity of hypotheses**:
  - `hExp` is the expansion hypothesis from minimality of `U₁`.
  - `H.inDeg_mono` is required so each `w ∈ T_i` receives at least `i` incoming edges.
  - `H.U₁_in_active` ensures every `v ∈ U₁` has `1 ≤ inDeg₀ v` (no zero-degree vertices missed).
-/
lemma edge_count_ineq_with_slack [DecidableEq α] (H : Level2Channel α) {C : ℝ} (_hC : 0 < C)
    (hExp : ∀ S ⊆ H.U₁, C * (S.card : ℝ) ≤ ((H.fwdImg S).card : ℝ)) :
    (H.U₂.card : ℝ) - C * (H.U₁.card : ℝ) ≤ (H.edgeCount₁ : ℝ) - C * (H.edgeCount₀ : ℝ) := by
  classical
  rcases H.U₁.eq_empty_or_nonempty with hU₁_empty | ⟨v₀, hv₀⟩
  · have hU₂_empty : H.U₂ = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro w hw
      obtain ⟨v, hv, _⟩ := H.U₂_active w hw
      simp [hU₁_empty] at hv
    simp [edgeCount₀, edgeCount₁, hU₁_empty, hU₂_empty]
  let K : ℕ := H.U₀.card
  have hK : 1 ≤ K := by
    obtain ⟨u₀, hu₀, _⟩ := H.U₁_in_active v₀ hv₀
    exact Finset.card_pos.mpr ⟨u₀, hu₀⟩
  have hdeg_bounds : ∀ v ∈ H.U₁, 1 ≤ H.inDeg₀ v ∧ H.inDeg₀ v ≤ K := by
    intro v hv
    obtain ⟨u, hu, huv⟩ := H.U₁_in_active v hv
    refine ⟨Finset.card_pos.mpr ⟨u, Finset.mem_filter.mpr ⟨hu, huv⟩⟩, ?_⟩
    exact Finset.card_filter_le _ _
  let X : ℕ → Finset α := fun i ↦ H.U₁.filter fun v ↦ H.inDeg₀ v = i
  let Xge : ℕ → Finset α := fun j ↦ H.U₁.filter fun v ↦ j ≤ H.inDeg₀ v
  let T : ℕ → Finset α := fun i ↦ H.fwdImg (X i) \ H.fwdImg (Xge (i + 1))
  have hX_disj : Set.PairwiseDisjoint (Finset.Icc 1 K : Set ℕ) X := by
    intro i _ j _ hij
    change Disjoint (X i) (X j)
    rw [Finset.disjoint_left]
    intro v hvi hvj
    exact hij ((Finset.mem_filter.mp hvi).2.symm.trans (Finset.mem_filter.mp hvj).2)
  have hXge_eq : ∀ j ∈ Finset.Icc 1 K, Xge j = (Finset.Icc j K).biUnion X := by
    intro j _
    ext v
    simp only [Xge, X, Finset.mem_filter, Finset.mem_biUnion, Finset.mem_Icc]
    constructor
    · intro ⟨hv, hjv⟩
      exact ⟨H.inDeg₀ v, ⟨hjv, (hdeg_bounds v hv).2⟩, hv, rfl⟩
    · rintro ⟨i, ⟨hji, _⟩, hv, rfl⟩
      exact ⟨hv, hji⟩
  have hXge_one : Xge 1 = H.U₁ := by
    ext v
    simp only [Xge, Finset.mem_filter, and_iff_left_iff_imp]
    exact fun hv ↦ (hdeg_bounds v hv).1
  have hXge_card : ∀ j ∈ Finset.Icc 1 K,
      ((Xge j).card : ℝ) = ∑ i ∈ Finset.Icc j K, ((X i).card : ℝ) := by
    intro j hj
    rw [hXge_eq j hj, Finset.card_biUnion]
    · push_cast; rfl
    · exact hX_disj.subset (by
        intro x hx
        exact Finset.mem_coe.mpr (Finset.mem_Icc.mpr
          ⟨(Finset.mem_Icc.mp hj).1.trans (Finset.mem_Icc.mp hx).1, (Finset.mem_Icc.mp hx).2⟩))
  have hT_disj : Set.PairwiseDisjoint (Finset.Icc 1 K : Set ℕ) T := by
    intro i _ j _ hij
    change Disjoint (T i) (T j)
    rw [Finset.disjoint_left]
    intro w hwi hwj
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · have hmem : w ∈ H.fwdImg (Xge (i + 1)) := by
        obtain ⟨hwU₂, v, hv, hvw⟩ := mem_fwdImg.mp (Finset.mem_sdiff.mp hwj).1
        refine mem_fwdImg.mpr ⟨hwU₂, v, ?_, hvw⟩
        have hv' := Finset.mem_filter.mp hv
        exact Finset.mem_filter.mpr ⟨hv'.1, by omega⟩
      exact (Finset.mem_sdiff.mp hwi).2 hmem
    · have hmem : w ∈ H.fwdImg (Xge (j + 1)) := by
        obtain ⟨hwU₂, v, hv, hvw⟩ := mem_fwdImg.mp (Finset.mem_sdiff.mp hwi).1
        refine mem_fwdImg.mpr ⟨hwU₂, v, ?_, hvw⟩
        have hv' := Finset.mem_filter.mp hv
        exact Finset.mem_filter.mpr ⟨hv'.1, by omega⟩
      exact (Finset.mem_sdiff.mp hwj).2 hmem
  have hfwd_Xge : ∀ j ∈ Finset.Icc 1 K, H.fwdImg (Xge j) = (Finset.Icc j K).biUnion T := by
    intro j _
    ext w
    simp only [Finset.mem_biUnion, Finset.mem_Icc]
    constructor
    · intro hw
      obtain ⟨hwU₂, v₁, hv₁, hv₁w⟩ := mem_fwdImg.mp hw
      have hv₁' := Finset.mem_filter.mp hv₁
      let degs : Finset ℕ := (H.U₁.filter fun v ↦ H.E₁ v w).image H.inDeg₀
      have hdegs_ne : degs.Nonempty :=
        ⟨H.inDeg₀ v₁, Finset.mem_image.mpr ⟨v₁, Finset.mem_filter.mpr ⟨hv₁'.1, hv₁w⟩, rfl⟩⟩
      let i₀ := degs.max' hdegs_ne
      have hi₀_mem : i₀ ∈ degs := Finset.max'_mem degs hdegs_ne
      obtain ⟨v₂, hv₂_filt, hv₂_deg⟩ := Finset.mem_image.mp hi₀_mem
      obtain ⟨hv₂U₁, hv₂w⟩ := Finset.mem_filter.mp hv₂_filt
      have hj_le : j ≤ i₀ := by
        have hv₁_in : H.inDeg₀ v₁ ∈ degs :=
          Finset.mem_image.mpr ⟨v₁, Finset.mem_filter.mpr ⟨hv₁'.1, hv₁w⟩, rfl⟩
        exact hv₁'.2.trans (Finset.le_max' degs _ hv₁_in)
      have hi₀_le : i₀ ≤ K := by
        rw [← hv₂_deg]
        exact (hdeg_bounds v₂ hv₂U₁).2
      refine ⟨i₀, ⟨hj_le, hi₀_le⟩, Finset.mem_sdiff.mpr ⟨?_, ?_⟩⟩
      · exact mem_fwdImg.mpr ⟨hwU₂, v₂, Finset.mem_filter.mpr ⟨hv₂U₁, hv₂_deg⟩, hv₂w⟩
      · intro hbad
        obtain ⟨_, v₃, hv₃, hv₃w⟩ := mem_fwdImg.mp hbad
        obtain ⟨hv₃U₁, hv₃_ge⟩ := Finset.mem_filter.mp hv₃
        have hv₃_in : H.inDeg₀ v₃ ∈ degs :=
          Finset.mem_image.mpr ⟨v₃, Finset.mem_filter.mpr ⟨hv₃U₁, hv₃w⟩, rfl⟩
        have hle : H.inDeg₀ v₃ ≤ i₀ := Finset.le_max' degs _ hv₃_in
        omega
    · rintro ⟨i, ⟨hji, _⟩, hwT⟩
      obtain ⟨hwU₂, v, hv, hvw⟩ := mem_fwdImg.mp (Finset.mem_sdiff.mp hwT).1
      obtain ⟨hvU₁, hv_eq⟩ := Finset.mem_filter.mp hv
      exact mem_fwdImg.mpr ⟨hwU₂, v, Finset.mem_filter.mpr ⟨hvU₁, by omega⟩, hvw⟩
  have hfwd_card : ∀ j ∈ Finset.Icc 1 K,
      ((H.fwdImg (Xge j)).card : ℝ) = ∑ i ∈ Finset.Icc j K, ((T i).card : ℝ) := by
    intro j hj
    rw [hfwd_Xge j hj, Finset.card_biUnion]
    · push_cast; rfl
    · exact hT_disj.subset (by
        intro x hx
        exact Finset.mem_coe.mpr (Finset.mem_Icc.mpr
          ⟨(Finset.mem_Icc.mp hj).1.trans (Finset.mem_Icc.mp hx).1, (Finset.mem_Icc.mp hx).2⟩))
  have hU₁_sum : (H.U₁.card : ℝ) = ∑ i ∈ Finset.Icc 1 K, ((X i).card : ℝ) := by
    rw [← hXge_one, hXge_card 1 (Finset.mem_Icc.mpr ⟨le_rfl, hK⟩)]
  have hU₂_sum : (H.U₂.card : ℝ) = ∑ i ∈ Finset.Icc 1 K, ((T i).card : ℝ) := by
    rw [← H.fwdImg_self, ← hXge_one, hfwd_card 1 (Finset.mem_Icc.mpr ⟨le_rfl, hK⟩)]
  have hedge₀ : (H.edgeCount₀ : ℝ) = ∑ i ∈ Finset.Icc 1 K, (i : ℝ) * ((X i).card : ℝ) := by
    have hnat : H.edgeCount₀ = ∑ i ∈ Finset.Icc 1 K, i * (X i).card := by
      unfold edgeCount₀
      rw [← hXge_one, hXge_eq 1 (Finset.mem_Icc.mpr ⟨le_rfl, hK⟩), Finset.sum_biUnion hX_disj]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hconst : ∑ v ∈ X i, H.inDeg₀ v = ∑ _v ∈ X i, i :=
        Finset.sum_congr rfl fun v hv ↦ (Finset.mem_filter.mp hv).2
      rw [hconst, Finset.sum_const, smul_eq_mul, mul_comm]
    rw [hnat]
    push_cast
    rfl
  have hedge₁ : ∑ i ∈ Finset.Icc 1 K, (i : ℝ) * ((T i).card : ℝ) ≤ (H.edgeCount₁ : ℝ) := by
    have hnat : ∑ i ∈ Finset.Icc 1 K, i * (T i).card ≤ H.edgeCount₁ := by
      unfold edgeCount₁
      rw [← H.fwdImg_self, ← hXge_one, hfwd_Xge 1 (Finset.mem_Icc.mpr ⟨le_rfl, hK⟩),
        Finset.sum_biUnion hT_disj]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      have hle : ∑ _w ∈ T i, i ≤ ∑ w ∈ T i, H.inDeg₁ w := by
        refine Finset.sum_le_sum fun w hw ↦ ?_
        obtain ⟨_, v, hv, hvw⟩ := mem_fwdImg.mp (Finset.mem_sdiff.mp hw).1
        have hv_eq : H.inDeg₀ v = i := (Finset.mem_filter.mp hv).2
        rw [← hv_eq]
        exact H.inDeg_mono v w hvw
      simpa [Finset.sum_const, smul_eq_mul, mul_comm] using hle
    exact_mod_cast hnat
  let d : ℕ → ℝ := fun j ↦
    (∑ i ∈ Finset.Icc j K, ((T i).card : ℝ)) - C * (∑ i ∈ Finset.Icc j K, ((X i).card : ℝ))
  have hd_nonneg : ∀ j ∈ Finset.Icc 1 K, 0 ≤ d j := by
    intro j hj
    dsimp only [d]
    rw [← hfwd_card j hj, ← hXge_card j hj]
    linarith [hExp (Xge j) (Finset.filter_subset _ _)]
  have hd1_le : d 1 ≤ ∑ j ∈ Finset.Icc 1 K, d j :=
    Finset.single_le_sum hd_nonneg (Finset.mem_Icc.mpr ⟨le_rfl, hK⟩)
  have hsum_d : ∑ j ∈ Finset.Icc 1 K, d j =
      (∑ i ∈ Finset.Icc 1 K, (i : ℝ) * ((T i).card : ℝ)) -
        C * (∑ i ∈ Finset.Icc 1 K, (i : ℝ) * ((X i).card : ℝ)) := by
    dsimp only [d]
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, sum_Icc_tail_eq, sum_Icc_tail_eq]
  have hd1_eq : d 1 = (H.U₂.card : ℝ) - C * (H.U₁.card : ℝ) := by
    dsimp only [d]
    rw [← hU₂_sum, ← hU₁_sum]
  rw [hd1_eq, hsum_d, ← hedge₀] at hd1_le
  linarith

/-- Three-layer pull-down lemma (Petridis 2011, Lemma 3.6): if `U₁` expands forward by `C` and
backward by `C⁻¹`, then `|U₀| ≤ C⁻¹ |U₁|`.

- **Intuition**: Applying `edge_count_ineq_with_slack` to `H` (with `C`) gives
  `0 ≤ |E₁| - C |E₀|`, and applying it to `H.rev` (with `C⁻¹`) gives
  `|U₀| - C⁻¹ |U₁| ≤ |E₀| - C⁻¹ |E₁| ≤ 0`.
- **Necessity of hypotheses**: Both forward expansion `hFwd` and backward expansion `hBwd` are
  needed; without one side, `|E₁| / |E₀|` is unbounded. -/
lemma pull_down_card_le [DecidableEq α] (H : Level2Channel α) {C : ℝ} (hC : 0 < C)
    (hFwd : ∀ S ⊆ H.U₁, C * (S.card : ℝ) ≤ ((H.fwdImg S).card : ℝ))
    (hBwd : ∀ S ⊆ H.U₁, C⁻¹ * (S.card : ℝ) ≤ ((H.bwdImg S).card : ℝ)) :
    (H.U₀.card : ℝ) ≤ C⁻¹ * (H.U₁.card : ℝ) := by
  have h1 := H.edge_count_ineq_with_slack hC hFwd
  have htop : C * (H.U₁.card : ℝ) ≤ (H.U₂.card : ℝ) := by
    simpa only [H.fwdImg_self] using hFwd H.U₁ (Finset.Subset.refl _)
  have hedge : C * (H.edgeCount₀ : ℝ) ≤ (H.edgeCount₁ : ℝ) := by linarith
  have h2 := H.rev.edge_count_ineq_with_slack (inv_pos.mpr hC) hBwd
  rw [H.edgeCount₀_rev, H.edgeCount₁_rev] at h2
  have hmul : (H.edgeCount₀ : ℝ) ≤ C⁻¹ * (H.edgeCount₁ : ℝ) := by
    have hinv := mul_le_mul_of_nonneg_left hedge (inv_nonneg.mpr hC.le)
    rwa [← mul_assoc, inv_mul_cancel₀ hC.ne', one_mul] at hinv
  change (H.U₀.card : ℝ) - C⁻¹ * (H.U₁.card : ℝ) ≤
    (H.edgeCount₀ : ℝ) - C⁻¹ * (H.edgeCount₁ : ℝ) at h2
  linarith

end Level2Channel

namespace LayeredGraph

variable {α : Type*} {h : ℕ}

/-- A separating set `S` is supported on layers `{0, ..., j} ∪ {h}` if `S i = ∅` for all
`j < i < h`. -/
def SupportedUpTo (S : Fin (h + 1) → Finset α) (j : ℕ) : Prop :=
  ∀ i : Fin (h + 1), j < i.1 → i.1 < h → S i = ∅

/-- One-layer pull-down step: given a minimum-weight separating set `S` of a commutative layered
graph `G` supported on `{0, ..., j} ∪ {h}` with `1 ≤ j < h`, there exists a separating set `S'`
supported on `{0, ..., j - 1} ∪ {h}` with `familyWeight C S' ≤ familyWeight C S`.

- **Intuition**: Form the 3-layer channel `H` between vertices in `V (j - 1)` reachable from `V 0`
  avoiding `S 0, ..., S (j - 1)` and vertices in `V (j + 1)` that can reach `V h` avoiding
  `S (j + 1), ..., S h`. Minimality of `S` makes `H.U₁ ⊆ S j` satisfy both `hFwd` and `hBwd`;
  `Level2Channel.pull_down_card_le` gives `|H.U₀| ≤ C⁻¹ |H.U₁|`, so replacing `S j` by `H.U₀`
  preserves separation without increasing total weight.
- **Necessity of hypotheses**:
  - `hComm : G.IsCommutative` supplies `outDeg_mono` and `inDeg_mono` for the extracted channel `H`.
  - `hMin` ensures `H.U₁` satisfies the forward and backward expansion bounds.
  - `hj1 : 1 ≤ j` and `hjh : j < h` ensure both adjacent layers `j - 1` and `j + 1` exist. -/
lemma pull_down_one_layer [DecidableEq α] (G : LayeredGraph α h) (hComm : G.IsCommutative)
    {C : ℝ} (hC : 0 < C) {j : ℕ} (hj1 : 1 ≤ j) (hjh : j < h)
    (S : Fin (h + 1) → Finset α) (hS : G.IsSeparating S)
    (hMin : ∀ T, G.IsSeparating T → familyWeight C S ≤ familyWeight C T)
    (hSupp : SupportedUpTo S j) :
    ∃ S' : Fin (h + 1) → Finset α,
      G.IsSeparating S' ∧
      familyWeight C S' ≤ familyWeight C S ∧
      SupportedUpTo S' (j - 1) := by
  classical
  let j₀ : Fin (h + 1) := ⟨j - 1, by omega⟩
  let j₁ : Fin (h + 1) := ⟨j, by omega⟩
  let j₂ : Fin (h + 1) := ⟨j + 1, by omega⟩
  let e₀ : Fin h := ⟨j - 1, by omega⟩
  let e₁ : Fin h := ⟨j, hjh⟩
  have hj₀₁ : j₀ ≠ j₁ := by
    intro heq; have := congrArg Fin.val heq; simp [j₀, j₁] at this; omega
  have hj₁₂ : j₁ ≠ j₂ := by
    intro heq; have := congrArg Fin.val heq; simp [j₁, j₂] at this
  have hcomm_idx : (j - 1) + 1 < h := by omega
  have he₀_eq : (⟨j - 1, by omega⟩ : Fin h) = e₀ := rfl
  have he₁_eq : (⟨(j - 1) + 1, hcomm_idx⟩ : Fin h) = e₁ := Fin.ext (by simp [e₁]; omega)
  let L : α → Prop := fun u ↦
    ∃ p : Fin j → α,
      (∀ r : Fin j, p r ∈ G.V ⟨r.1, by omega⟩ ∧ p r ∉ S ⟨r.1, by omega⟩) ∧
      p ⟨j - 1, by omega⟩ = u ∧
      ∀ r : Fin (j - 1), G.E ⟨r.1, by omega⟩ (p ⟨r.1, by omega⟩) (p ⟨r.1 + 1, by omega⟩)
  let R : α → Prop := fun w ↦
    ∃ q : Fin (h - j) → α,
      (∀ r : Fin (h - j), q r ∈ G.V ⟨j + 1 + r.1, by omega⟩ ∧ q r ∉ S ⟨j + 1 + r.1, by omega⟩) ∧
      q ⟨0, by omega⟩ = w ∧
      ∀ r : Fin (h - j - 1),
        G.E ⟨j + 1 + r.1, by omega⟩ (q ⟨r.1, by omega⟩) (q ⟨r.1 + 1, by omega⟩)
  have hL_notMem : ∀ u, L u → u ∉ S j₀ := by
    rintro u ⟨p, hp, rfl, _⟩
    exact (hp ⟨j - 1, by omega⟩).2
  have hR_notMem : ∀ w, R w → w ∉ S j₂ := by
    rintro w ⟨q, hq, rfl, _⟩
    simpa [j₂] using (hq ⟨0, by omega⟩).2
  have hglue : ∀ u v w, L u → R w → G.E e₀ u v → G.E e₁ v w → v ∈ S j₁ := by
    rintro u v w ⟨p, hp, hpu, hpe⟩ ⟨q, hq, hqw, hqe⟩ huv hvw
    let P : Fin (h + 1) → α := fun i ↦
      if hi1 : i.1 < j then p ⟨i.1, hi1⟩
      else if hi2 : i.1 = j then v
      else q ⟨i.1 - (j + 1), by omega⟩
    have hP_lt : ∀ (i : Fin (h + 1)) (hi : i.1 < j), P i = p ⟨i.1, hi⟩ := fun i hi ↦ by
      simp only [P, hi, ↓reduceDIte]
    have hP_eq : ∀ (i : Fin (h + 1)), i.1 = j → P i = v := fun i hi ↦ by
      simp [P, hi]
    have hP_gt : ∀ (i : Fin (h + 1)) (hi : j < i.1),
        P i = q ⟨i.1 - (j + 1), by omega⟩ := fun i hi ↦ by
      have h1 : ¬ i.1 < j := by omega
      have h2 : ¬ i.1 = j := by omega
      simp only [P, h1, h2, ↓reduceDIte]
    have hP_full : G.IsFullPath P := by
      refine ⟨fun i ↦ ?_, fun i ↦ ?_⟩
      · by_cases hi1 : i.1 < j
        · rw [hP_lt i hi1]
          exact (hp ⟨i.1, hi1⟩).1
        · by_cases hi2 : i.1 = j
          · rw [hP_eq i hi2]
            have hi_eq : i = e₀.succ := Fin.ext (by simp [e₀]; omega)
            rw [hi_eq]
            exact G.edge_mem_right e₀ u v huv
          · have hgt : j < i.1 := by omega
            rw [hP_gt i hgt]
            have hqV := (hq ⟨i.1 - (j + 1), by omega⟩).1
            have hi_eq : (⟨j + 1 + (i.1 - (j + 1)), by omega⟩ : Fin (h + 1)) = i :=
              Fin.ext (by simp; omega)
            simpa only [hi_eq] using hqV
      · by_cases hi1 : i.1 + 1 < j
        · rw [hP_lt i.castSucc (by simp; omega), hP_lt i.succ (by simp; omega)]
          exact hpe ⟨i.1, by omega⟩
        · by_cases hi2 : i.1 + 1 = j
          · rw [hP_lt i.castSucc (by simp; omega), hP_eq i.succ (by simp; omega)]
            have hcast : (⟨i.castSucc.1, by simp; omega⟩ : Fin j) = ⟨j - 1, by omega⟩ :=
              Fin.ext (by simp; omega)
            have hi_eq : i = e₀ := Fin.ext (by simp [e₀]; omega)
            rw [hcast, hpu, hi_eq]
            exact huv
          · by_cases hi3 : i.1 = j
            · rw [hP_eq i.castSucc (by simp; omega), hP_gt i.succ (by simp; omega)]
              have hq0 : (⟨i.succ.1 - (j + 1), by omega⟩ : Fin (h - j)) = ⟨0, by omega⟩ :=
                Fin.ext (by simp; omega)
              have hi_eq : i = e₁ := Fin.ext (by simp [e₁]; omega)
              rw [hq0, hqw, hi_eq]
              exact hvw
            · rw [hP_gt i.castSucc (by simp; omega), hP_gt i.succ (by simp; omega)]
              have hqe' := hqe ⟨i.1 - (j + 1), by omega⟩
              have hi_eq : (⟨j + 1 + (i.1 - (j + 1)), by omega⟩ : Fin h) = i :=
                Fin.ext (by simp; omega)
              have h1 : (⟨i.castSucc.1 - (j + 1), by omega⟩ : Fin (h - j)) =
                  ⟨i.1 - (j + 1), by omega⟩ := Fin.ext (by simp)
              have h2 : (⟨i.succ.1 - (j + 1), by omega⟩ : Fin (h - j)) =
                  ⟨i.1 - (j + 1) + 1, by omega⟩ := Fin.ext (by simp; omega)
              rw [h1, h2]
              simpa only [hi_eq] using hqe'
    obtain ⟨i, hiS⟩ := hS.2 P hP_full
    by_cases hij : i.1 = j
    · rw [hP_eq i hij] at hiS
      have hi_eq : i = j₁ := Fin.ext hij
      rwa [hi_eq] at hiS
    · exfalso
      by_cases hi1 : i.1 < j
      · rw [hP_lt i hi1] at hiS
        exact (hp ⟨i.1, hi1⟩).2 hiS
      · have hgt : j < i.1 := by omega
        rw [hP_gt i hgt] at hiS
        have hqS := (hq ⟨i.1 - (j + 1), by omega⟩).2
        have hi_eq : (⟨j + 1 + (i.1 - (j + 1)), by omega⟩ : Fin (h + 1)) = i :=
          Fin.ext (by simp; omega)
        rw [hi_eq] at hqS
        exact hqS hiS
  have hpath_L : ∀ (P : Fin (h + 1) → α), G.IsFullPath P →
      (∀ i : Fin (h + 1), i ≠ j₁ → P i ∉ S i) → L (P j₀) := by
    intro P hP havoid
    refine ⟨fun r ↦ P ⟨r.1, by omega⟩, fun r ↦ ?_, rfl, fun r ↦ hP.2 ⟨r.1, by omega⟩⟩
    exact ⟨hP.1 ⟨r.1, by omega⟩, havoid ⟨r.1, by omega⟩ (by
      intro heq; have := congrArg Fin.val heq; simp [j₁] at this; omega)⟩
  have hpath_R : ∀ (P : Fin (h + 1) → α), G.IsFullPath P →
      (∀ i : Fin (h + 1), i ≠ j₁ → P i ∉ S i) → R (P j₂) := by
    intro P hP havoid
    refine ⟨fun r ↦ P ⟨j + 1 + r.1, by omega⟩, fun r ↦ ?_, rfl,
      fun r ↦ ?_⟩
    · exact ⟨hP.1 ⟨j + 1 + r.1, by omega⟩, havoid ⟨j + 1 + r.1, by omega⟩ (by
        intro heq; have := congrArg Fin.val heq; simp [j₁] at this; omega)⟩
    · have he := hP.2 ⟨j + 1 + r.1, by omega⟩
      have h1 : (⟨j + 1 + r.1, by omega⟩ : Fin h).castSucc = ⟨j + 1 + r.1, by omega⟩ :=
        Fin.ext rfl
      have h2 : (⟨j + 1 + r.1, by omega⟩ : Fin h).succ = ⟨j + 1 + (r.1 + 1), by omega⟩ :=
        Fin.ext (by simp; omega)
      simpa only [h1, h2] using he
  let U₀ : Finset α := (G.V j₀).filter fun u ↦ L u ∧ ∃ v w, G.E e₀ u v ∧ G.E e₁ v w ∧ R w
  let U₁ : Finset α := (G.V j₁).filter fun v ↦ (∃ u, L u ∧ G.E e₀ u v) ∧ (∃ w, G.E e₁ v w ∧ R w)
  let U₂ : Finset α := (G.V j₂).filter fun w ↦ R w ∧ ∃ u v, L u ∧ G.E e₀ u v ∧ G.E e₁ v w
  let H : Level2Channel α := {
    U₀ := U₀
    U₁ := U₁
    U₂ := U₂
    E₀ := fun u v ↦ u ∈ U₀ ∧ v ∈ U₁ ∧ G.E e₀ u v
    E₁ := fun v w ↦ v ∈ U₁ ∧ w ∈ U₂ ∧ G.E e₁ v w
    E₀_mem := fun _ _ h ↦ ⟨h.1, h.2.1⟩
    E₁_mem := fun _ _ h ↦ ⟨h.1, h.2.1⟩
    U₀_active := by
      intro u hu
      obtain ⟨_, hLu, v, w, huv, hvw, hRw⟩ := Finset.mem_filter.mp hu
      have hvV : v ∈ G.V j₁ := by
        have h1 : e₀.succ = j₁ := Fin.ext (by simp [e₀, j₁]; omega)
        rw [← h1]; exact G.edge_mem_right e₀ u v huv
      have hvU₁ : v ∈ U₁ := Finset.mem_filter.mpr ⟨hvV, ⟨u, hLu, huv⟩, ⟨w, hvw, hRw⟩⟩
      exact ⟨v, hvU₁, hu, hvU₁, huv⟩
    U₁_in_active := by
      intro v hv
      obtain ⟨_, ⟨u, hLu, huv⟩, ⟨w, hvw, hRw⟩⟩ := Finset.mem_filter.mp hv
      have huV : u ∈ G.V j₀ := G.edge_mem_left e₀ u v huv
      have huU₀ : u ∈ U₀ := Finset.mem_filter.mpr ⟨huV, hLu, v, w, huv, hvw, hRw⟩
      exact ⟨u, huU₀, huU₀, hv, huv⟩
    U₁_out_active := by
      intro v hv
      obtain ⟨_, ⟨u, hLu, huv⟩, ⟨w, hvw, hRw⟩⟩ := Finset.mem_filter.mp hv
      have hwV : w ∈ G.V j₂ := G.edge_mem_right e₁ v w hvw
      have hwU₂ : w ∈ U₂ := Finset.mem_filter.mpr ⟨hwV, hRw, u, v, hLu, huv, hvw⟩
      exact ⟨w, hwU₂, hv, hwU₂, hvw⟩
    U₂_active := by
      intro w hw
      obtain ⟨_, hRw, u, v, hLu, huv, hvw⟩ := Finset.mem_filter.mp hw
      have hvV : v ∈ G.V j₁ := G.edge_mem_left e₁ v w hvw
      have hvU₁ : v ∈ U₁ := Finset.mem_filter.mpr ⟨hvV, ⟨u, hLu, huv⟩, ⟨w, hvw, hRw⟩⟩
      exact ⟨v, hvU₁, hvU₁, hw, hvw⟩
    outDeg_mono := by
      intro u v ⟨huU₀, _, huv⟩
      have hLu : L u := (Finset.mem_filter.mp huU₀).2.1
      have hW_edge : ∀ w ∈ (U₂.filter fun w ↦ v ∈ U₁ ∧ w ∈ U₂ ∧ G.E e₁ v w),
          G.E ⟨(j - 1) + 1, hcomm_idx⟩ v w := by
        intro w hw
        rw [he₁_eq]
        exact (Finset.mem_filter.mp hw).2.2.2
      obtain ⟨f, hf_inj, hf_edge⟩ :=
        hComm.upward (j - 1) hcomm_idx u v huv _ hW_edge
      have hle : (U₂.filter fun w ↦ v ∈ U₁ ∧ w ∈ U₂ ∧ G.E e₁ v w).card ≤
          (U₁.filter fun v' ↦ u ∈ U₀ ∧ v' ∈ U₁ ∧ G.E e₀ u v').card := by
        refine Finset.card_le_card_of_injOn f (fun w hw ↦ ?_) hf_inj
        have hwU₂ : w ∈ U₂ := (Finset.mem_filter.mp hw).1
        have hRw : R w := (Finset.mem_filter.mp hwU₂).2.1
        obtain ⟨hufw, hfww⟩ := hf_edge w hw
        rw [he₁_eq] at hfww
        have hfwV : f w ∈ G.V j₁ := G.edge_mem_left e₁ (f w) w hfww
        have hfwU₁ : f w ∈ U₁ := Finset.mem_filter.mpr ⟨hfwV, ⟨u, hLu, hufw⟩, ⟨w, hfww, hRw⟩⟩
        exact Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨hfwU₁, huU₀, hfwU₁, hufw⟩)
      convert hle using 1 <;> congr 1 <;> exact Finset.filter_congr_decidable _ _ _
    inDeg_mono := by
      intro v w ⟨_, hwU₂, hvw⟩
      have hRw : R w := (Finset.mem_filter.mp hwU₂).2.1
      have hU_edge : ∀ u ∈ (U₀.filter fun u ↦ u ∈ U₀ ∧ v ∈ U₁ ∧ G.E e₀ u v),
          G.E ⟨j - 1, by omega⟩ u v := fun u hu ↦
        (Finset.mem_filter.mp hu).2.2.2
      have hvw' : G.E ⟨(j - 1) + 1, hcomm_idx⟩ v w := by rwa [he₁_eq]
      obtain ⟨g, hg_inj, hg_edge⟩ :=
        hComm.downward (j - 1) hcomm_idx v w hvw' _ hU_edge
      have hle : (U₀.filter fun u ↦ u ∈ U₀ ∧ v ∈ U₁ ∧ G.E e₀ u v).card ≤
          (U₁.filter fun v' ↦ v' ∈ U₁ ∧ w ∈ U₂ ∧ G.E e₁ v' w).card := by
        refine Finset.card_le_card_of_injOn g (fun u hu ↦ ?_) hg_inj
        have huU₀ : u ∈ U₀ := (Finset.mem_filter.mp hu).1
        have hLu : L u := (Finset.mem_filter.mp huU₀).2.1
        obtain ⟨hugu, hguw⟩ := hg_edge u hu
        rw [he₁_eq] at hguw
        have hguV : g u ∈ G.V j₁ := G.edge_mem_left e₁ (g u) w hguw
        have hguU₁ : g u ∈ U₁ := Finset.mem_filter.mpr ⟨hguV, ⟨u, hLu, hugu⟩, ⟨w, hguw, hRw⟩⟩
        exact Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨hguU₁, hguU₁, hwU₂, hguw⟩)
      convert hle using 1 <;> congr 1 <;> exact Finset.filter_congr_decidable _ _ _
  }
  have hU₀_disj : Disjoint H.U₀ (S j₀) := by
    rw [Finset.disjoint_left]
    intro u hu
    exact hL_notMem u (Finset.mem_filter.mp hu).2.1
  have hU₁_sub : H.U₁ ⊆ S j₁ := by
    intro v hv
    obtain ⟨_, ⟨u, hLu, huv⟩, ⟨w, hvw, hRw⟩⟩ := Finset.mem_filter.mp hv
    exact hglue u v w hLu hRw huv hvw
  have hU₂_disj : Disjoint H.U₂ (S j₂) := by
    rw [Finset.disjoint_left]
    intro w hw
    exact hR_notMem w (Finset.mem_filter.mp hw).2.1
  have hU₀_subV : H.U₀ ⊆ G.V j₀ := Finset.filter_subset _ _
  have hU₂_subV : H.U₂ ⊆ G.V j₂ := Finset.filter_subset _ _
  have hweight_two : ∀ (a b : Fin (h + 1)) (hab : a ≠ b) (X Y : Finset α),
      familyWeight C (fun i ↦ if i = a then X else if i = b then Y else S i) - familyWeight C S =
        (((X.card : ℝ) - ((S a).card : ℝ)) * (C⁻¹) ^ (a : ℕ)) +
        (((Y.card : ℝ) - ((S b).card : ℝ)) * (C⁻¹) ^ (b : ℕ)) := by
    intro a b hab X Y
    unfold familyWeight
    rw [← Finset.sum_sub_distrib]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a)]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ b⟩)]
    have hzero : ∑ i ∈ (Finset.univ.erase a).erase b,
        ((((if i = a then X else if i = b then Y else S i).card : ℝ) * (C⁻¹) ^ (i : ℕ)) -
          (((S i).card : ℝ) * (C⁻¹) ^ (i : ℕ))) = 0 := by
      refine Finset.sum_eq_zero fun i hi ↦ ?_
      have hib : i ≠ b := (Finset.mem_erase.mp hi).1
      have hia : i ≠ a := (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
      simp [hia, hib]
    rw [hzero, add_zero]
    simp only [↓reduceIte, hab.symm]
    ring
  have hFwd : ∀ A ⊆ H.U₁, C * (A.card : ℝ) ≤ ((H.fwdImg A).card : ℝ) := by
    intro A hA
    let T : Fin (h + 1) → Finset α :=
      fun i ↦ if i = j₁ then S j₁ \ A else if i = j₂ then S j₂ ∪ H.fwdImg A else S i
    have hT_sep : G.IsSeparating T := by
      refine ⟨fun i ↦ ?_, fun P hP ↦ ?_⟩
      · dsimp only [T]
        split_ifs with h1 h2
        · rw [h1]; exact Finset.sdiff_subset.trans (hS.1 j₁)
        · rw [h2]
          exact Finset.union_subset (hS.1 j₂) ((H.fwdImg_subset A).trans hU₂_subV)
        · exact hS.1 i
      · by_cases hex : ∃ i : Fin (h + 1), i ≠ j₁ ∧ P i ∈ S i
        · obtain ⟨i, hi1, hiS⟩ := hex
          refine ⟨i, ?_⟩
          dsimp only [T]
          split_ifs with h1 h2
          · exact False.elim (hi1 h1)
          · subst h2; exact Finset.mem_union_left _ hiS
          · exact hiS
        · push Not at hex
          have hLP : L (P j₀) := hpath_L P hP hex
          have hRP : R (P j₂) := hpath_R P hP hex
          have he₀P : G.E e₀ (P j₀) (P j₁) := by
            have h1 : e₀.castSucc = j₀ := Fin.ext (by simp [e₀, j₀])
            have h2 : e₀.succ = j₁ := Fin.ext (by simp [e₀, j₁]; omega)
            rw [← h1, ← h2]; exact hP.2 e₀
          have he₁P : G.E e₁ (P j₁) (P j₂) := by
            have h1 : e₁.castSucc = j₁ := Fin.ext (by simp [e₁, j₁])
            have h2 : e₁.succ = j₂ := Fin.ext (by simp [e₁, j₂])
            rw [← h1, ← h2]; exact hP.2 e₁
          have hvS : P j₁ ∈ S j₁ := hglue _ _ _ hLP hRP he₀P he₁P
          by_cases hPA : P j₁ ∈ A
          · refine ⟨j₂, ?_⟩
            dsimp only [T]
            simp only [hj₁₂.symm, ↓reduceIte]
            refine Finset.mem_union_right _ (Level2Channel.mem_fwdImg.mpr ⟨?_, P j₁, hPA, ?_⟩)
            · exact Finset.mem_filter.mpr ⟨hP.1 j₂, hRP, P j₀, P j₁, hLP, he₀P, he₁P⟩
            · exact ⟨hA hPA, Finset.mem_filter.mpr ⟨hP.1 j₂, hRP, P j₀, P j₁, hLP, he₀P, he₁P⟩,
                he₁P⟩
          · refine ⟨j₁, ?_⟩
            dsimp only [T]
            simp only [↓reduceIte, Finset.mem_sdiff]
            exact ⟨hvS, hPA⟩
    have hminT := hMin T hT_sep
    have hdiff := hweight_two j₁ j₂ hj₁₂ (S j₁ \ A) (S j₂ ∪ H.fwdImg A)
    have hcard1 : ((S j₁ \ A).card : ℝ) - ((S j₁).card : ℝ) = -(A.card : ℝ) := by
      have := Finset.card_sdiff_add_card_eq_card (hA.trans hU₁_sub)
      have hcast : ((S j₁ \ A).card : ℝ) + (A.card : ℝ) = ((S j₁).card : ℝ) := by
        exact_mod_cast this
      linarith
    have hdisj2 : Disjoint (S j₂) (H.fwdImg A) :=
      (hU₂_disj.mono_left (H.fwdImg_subset A)).symm
    have hcard2 : ((S j₂ ∪ H.fwdImg A).card : ℝ) - ((S j₂).card : ℝ) = ((H.fwdImg A).card : ℝ) := by
      rw [Finset.card_union_of_disjoint hdisj2]
      push_cast
      ring
    have hineq : 0 ≤ -(A.card : ℝ) * (C⁻¹) ^ j + ((H.fwdImg A).card : ℝ) * (C⁻¹) ^ (j + 1) := by
      have : 0 ≤ familyWeight C T - familyWeight C S := sub_nonneg.mpr hminT
      rw [hdiff, hcard1, hcard2] at this
      simpa [j₁, j₂] using this
    have hpow_pos : (0 : ℝ) < (C⁻¹) ^ j := pow_pos (inv_pos.mpr hC) j
    rw [pow_succ] at hineq
    have hcancel : (A.card : ℝ) ≤ ((H.fwdImg A).card : ℝ) * C⁻¹ := by
      have : (A.card : ℝ) * (C⁻¹) ^ j ≤ ((H.fwdImg A).card : ℝ) * C⁻¹ * (C⁻¹) ^ j := by linarith
      exact le_of_mul_le_mul_right this hpow_pos
    have hmul := mul_le_mul_of_nonneg_right hcancel hC.le
    rw [mul_assoc, inv_mul_cancel₀ hC.ne', mul_one, mul_comm] at hmul
    exact hmul
  have hBwd : ∀ A ⊆ H.U₁, C⁻¹ * (A.card : ℝ) ≤ ((H.bwdImg A).card : ℝ) := by
    intro A hA
    let T : Fin (h + 1) → Finset α :=
      fun i ↦ if i = j₁ then S j₁ \ A else if i = j₀ then S j₀ ∪ H.bwdImg A else S i
    have hT_sep : G.IsSeparating T := by
      refine ⟨fun i ↦ ?_, fun P hP ↦ ?_⟩
      · dsimp only [T]
        split_ifs with h1 h0
        · rw [h1]; exact Finset.sdiff_subset.trans (hS.1 j₁)
        · rw [h0]
          exact Finset.union_subset (hS.1 j₀) ((H.bwdImg_subset A).trans hU₀_subV)
        · exact hS.1 i
      · by_cases hex : ∃ i : Fin (h + 1), i ≠ j₁ ∧ P i ∈ S i
        · obtain ⟨i, hi1, hiS⟩ := hex
          refine ⟨i, ?_⟩
          dsimp only [T]
          split_ifs with h1 h0
          · exact False.elim (hi1 h1)
          · subst h0; exact Finset.mem_union_left _ hiS
          · exact hiS
        · push Not at hex
          have hLP : L (P j₀) := hpath_L P hP hex
          have hRP : R (P j₂) := hpath_R P hP hex
          have he₀P : G.E e₀ (P j₀) (P j₁) := by
            have h1 : e₀.castSucc = j₀ := Fin.ext (by simp [e₀, j₀])
            have h2 : e₀.succ = j₁ := Fin.ext (by simp [e₀, j₁]; omega)
            rw [← h1, ← h2]; exact hP.2 e₀
          have he₁P : G.E e₁ (P j₁) (P j₂) := by
            have h1 : e₁.castSucc = j₁ := Fin.ext (by simp [e₁, j₁])
            have h2 : e₁.succ = j₂ := Fin.ext (by simp [e₁, j₂])
            rw [← h1, ← h2]; exact hP.2 e₁
          have hvS : P j₁ ∈ S j₁ := hglue _ _ _ hLP hRP he₀P he₁P
          by_cases hPA : P j₁ ∈ A
          · refine ⟨j₀, ?_⟩
            dsimp only [T]
            simp only [hj₀₁, ↓reduceIte]
            refine Finset.mem_union_right _ (Level2Channel.mem_bwdImg.mpr ⟨?_, P j₁, hPA, ?_⟩)
            · exact Finset.mem_filter.mpr ⟨hP.1 j₀, hLP, P j₁, P j₂, he₀P, he₁P, hRP⟩
            · exact ⟨Finset.mem_filter.mpr ⟨hP.1 j₀, hLP, P j₁, P j₂, he₀P, he₁P, hRP⟩,
                hA hPA, he₀P⟩
          · refine ⟨j₁, ?_⟩
            dsimp only [T]
            simp only [↓reduceIte, Finset.mem_sdiff]
            exact ⟨hvS, hPA⟩
    have hminT := hMin T hT_sep
    have hdiff := hweight_two j₁ j₀ hj₀₁.symm (S j₁ \ A) (S j₀ ∪ H.bwdImg A)
    have hcard1 : ((S j₁ \ A).card : ℝ) - ((S j₁).card : ℝ) = -(A.card : ℝ) := by
      have := Finset.card_sdiff_add_card_eq_card (hA.trans hU₁_sub)
      have hcast : ((S j₁ \ A).card : ℝ) + (A.card : ℝ) = ((S j₁).card : ℝ) := by
        exact_mod_cast this
      linarith
    have hdisj0 : Disjoint (S j₀) (H.bwdImg A) :=
      (hU₀_disj.mono_left (H.bwdImg_subset A)).symm
    have hcard0 : ((S j₀ ∪ H.bwdImg A).card : ℝ) - ((S j₀).card : ℝ) = ((H.bwdImg A).card : ℝ) := by
      rw [Finset.card_union_of_disjoint hdisj0]
      push_cast
      ring
    have hineq : 0 ≤ -(A.card : ℝ) * (C⁻¹) ^ j + ((H.bwdImg A).card : ℝ) * (C⁻¹) ^ (j - 1) := by
      have : 0 ≤ familyWeight C T - familyWeight C S := sub_nonneg.mpr hminT
      rw [hdiff, hcard1, hcard0] at this
      simpa [j₁, j₀] using this
    have hpow_j : (C⁻¹) ^ j = (C⁻¹) ^ (j - 1) * C⁻¹ := by
      conv_lhs => rw [show j = (j - 1) + 1 by omega]
      rw [pow_succ]
    rw [hpow_j] at hineq
    have hpow_pos : (0 : ℝ) < (C⁻¹) ^ (j - 1) := pow_pos (inv_pos.mpr hC) (j - 1)
    have hcancel : (C⁻¹ * (A.card : ℝ)) * (C⁻¹) ^ (j - 1) ≤
        ((H.bwdImg A).card : ℝ) * (C⁻¹) ^ (j - 1) := by linarith
    exact le_of_mul_le_mul_right hcancel hpow_pos
  have hpull : (H.U₀.card : ℝ) ≤ C⁻¹ * (H.U₁.card : ℝ) := H.pull_down_card_le hC hFwd hBwd
  let S' : Fin (h + 1) → Finset α :=
    fun i ↦ if i = j₁ then ∅ else if i = j₀ then S j₀ ∪ H.U₀ else S i
  refine ⟨S', ?_, ?_, ?_⟩
  · refine ⟨fun i ↦ ?_, fun P hP ↦ ?_⟩
    · dsimp only [S']
      split_ifs with h1 h0
      · exact Finset.empty_subset _
      · rw [h0]; exact Finset.union_subset (hS.1 j₀) hU₀_subV
      · exact hS.1 i
    · by_cases hex : ∃ i : Fin (h + 1), i ≠ j₁ ∧ P i ∈ S i
      · obtain ⟨i, hi1, hiS⟩ := hex
        refine ⟨i, ?_⟩
        dsimp only [S']
        split_ifs with h1 h0
        · exact False.elim (hi1 h1)
        · subst h0; exact Finset.mem_union_left _ hiS
        · exact hiS
      · push Not at hex
        have hLP : L (P j₀) := hpath_L P hP hex
        have hRP : R (P j₂) := hpath_R P hP hex
        have he₀P : G.E e₀ (P j₀) (P j₁) := by
          have h1 : e₀.castSucc = j₀ := Fin.ext (by simp [e₀, j₀])
          have h2 : e₀.succ = j₁ := Fin.ext (by simp [e₀, j₁]; omega)
          rw [← h1, ← h2]; exact hP.2 e₀
        have he₁P : G.E e₁ (P j₁) (P j₂) := by
          have h1 : e₁.castSucc = j₁ := Fin.ext (by simp [e₁, j₁])
          have h2 : e₁.succ = j₂ := Fin.ext (by simp [e₁, j₂])
          rw [← h1, ← h2]; exact hP.2 e₁
        refine ⟨j₀, ?_⟩
        dsimp only [S']
        simp only [hj₀₁, ↓reduceIte]
        exact Finset.mem_union_right _
          (Finset.mem_filter.mpr ⟨hP.1 j₀, hLP, P j₁, P j₂, he₀P, he₁P, hRP⟩)
  · have hdiff := hweight_two j₁ j₀ hj₀₁.symm ∅ (S j₀ ∪ H.U₀)
    have hcard0 : ((S j₀ ∪ H.U₀).card : ℝ) - ((S j₀).card : ℝ) = (H.U₀.card : ℝ) := by
      rw [Finset.card_union_of_disjoint hU₀_disj.symm]
      push_cast
      ring
    have hU₁_le : (H.U₁.card : ℝ) ≤ ((S j₁).card : ℝ) := by
      exact_mod_cast Finset.card_le_card hU₁_sub
    have hpow_nonneg : (0 : ℝ) ≤ (C⁻¹) ^ (j - 1) := pow_nonneg (inv_nonneg.mpr hC.le) (j - 1)
    have hpow_j : (C⁻¹) ^ j = (C⁻¹) ^ (j - 1) * C⁻¹ := by
      conv_lhs => rw [show j = (j - 1) + 1 by omega]
      rw [pow_succ]
    have hsub : familyWeight C S' - familyWeight C S ≤ 0 := by
      rw [hdiff, hcard0]
      simp only [Finset.card_empty, Nat.cast_zero, zero_sub, j₁, j₀]
      rw [hpow_j]
      nlinarith [mul_le_mul_of_nonneg_right hpull hpow_nonneg,
        mul_le_mul_of_nonneg_right hU₁_le (mul_nonneg hpow_nonneg (inv_nonneg.mpr hC.le))]
    linarith
  · intro i hi1 hi2
    dsimp only [S']
    by_cases hij : i = j₁
    · simp [hij]
    · have hij0 : i ≠ j₀ := by
        intro heq; have := congrArg Fin.val heq; simp [j₀] at this; omega
      have hgt : j < i.1 := by
        have hne : i.1 ≠ j := fun heq ↦ hij (Fin.ext heq)
        omega
      simp only [hij, hij0, ↓reduceIte]
      exact hSupp i hgt hi2

/-- Boundary minimum-weight separator theorem (Petridis 2011, Lemma 3.3): every finite commutative
layered graph `G` weighted by `w(v) = (C⁻¹) ^ i` (`C > 0`) possesses a minimum-weight separating
set supported entirely in the boundary layers `V 0 ∪ V h`.

- **Intuition**: Since there are finitely many valid vertex families and the `0`-th layer is
  separating, a minimum-weight separating set exists; inducting `pull_down_one_layer` from
  `j = h - 1` down to `0` clears all intermediate layers `1, ..., h - 1`.
- **Necessity of hypotheses**:
  - `hComm : G.IsCommutative` is essential (a non-commutative 3-layer bottleneck `|V₀|=|V₂|=2,
    |V₁|=1` has its unique minimum separator in `V₁`).
  - `hC : 0 < C` ensures positive layer weights and well-defined `C⁻¹`. -/
theorem exists_min_separating_boundary [DecidableEq α] (G : LayeredGraph α h)
    (hComm : G.IsCommutative) {C : ℝ} (hC : 0 < C) :
    ∃ S : Fin (h + 1) → Finset α,
      G.IsSeparating S ∧
      (∀ i : Fin (h + 1), 0 < i.1 → i.1 < h → S i = ∅) ∧
      ∀ T, G.IsSeparating T → familyWeight C S ≤ familyWeight C T := by
  classical
  let allFams : Finset (Fin (h + 1) → Finset α) :=
    Fintype.piFinset fun i ↦ (G.V i).powerset
  let sepFams : Finset (Fin (h + 1) → Finset α) :=
    allFams.filter fun S ↦ G.IsSeparating S
  have hmem_sep : ∀ S, S ∈ sepFams ↔ G.IsSeparating S := by
    intro S
    simp only [sepFams, allFams, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_powerset,
      and_iff_right_iff_imp]
    exact fun hS i ↦ hS.1 i
  have hsep_ne : sepFams.Nonempty :=
    ⟨fun i ↦ if i = 0 then G.V 0 else ∅, (hmem_sep _).mpr G.isSeparating_zero_layer⟩
  obtain ⟨S₀, hS₀_mem, hS₀_min⟩ := Finset.exists_min_image sepFams (familyWeight C) hsep_ne
  have hS₀_sep : G.IsSeparating S₀ := (hmem_sep S₀).mp hS₀_mem
  have hS₀_opt : ∀ T, G.IsSeparating T → familyWeight C S₀ ≤ familyWeight C T :=
    fun T hT ↦ hS₀_min T ((hmem_sep T).mpr hT)
  rcases Nat.eq_zero_or_pos h with rfl | hh
  · exact ⟨S₀, hS₀_sep, fun i h1 h2 ↦ by omega, hS₀_opt⟩
  have hind : ∀ (j : ℕ), j < h →
      ∀ S, G.IsSeparating S →
        (∀ T, G.IsSeparating T → familyWeight C S ≤ familyWeight C T) →
        SupportedUpTo S j →
        ∃ S', G.IsSeparating S' ∧ SupportedUpTo S' 0 ∧
          ∀ T, G.IsSeparating T → familyWeight C S' ≤ familyWeight C T := by
    intro j
    induction j with
    | zero =>
      intro _ S hS hopt hsupp
      exact ⟨S, hS, hsupp, hopt⟩
    | succ j ih =>
      intro hjh S hS hopt hsupp
      obtain ⟨S₁, hS₁_sep, hS₁_w, hS₁_supp⟩ :=
        G.pull_down_one_layer hComm hC (Nat.succ_pos j) hjh S hS hopt hsupp
      have hS₁_opt : ∀ T, G.IsSeparating T → familyWeight C S₁ ≤ familyWeight C T :=
        fun T hT ↦ hS₁_w.trans (hopt T hT)
      exact ih (by omega) S₁ hS₁_sep hS₁_opt hS₁_supp
  have hS₀_supp : SupportedUpTo S₀ (h - 1) := fun i hi1 hi2 ↦ by omega
  obtain ⟨S', hS'_sep, hS'_supp, hS'_opt⟩ := hind (h - 1) (by omega) S₀ hS₀_sep hS₀_opt hS₀_supp
  exact ⟨S', hS'_sep, hS'_supp, hS'_opt⟩

end LayeredGraph

end Erdos35Plunnecke
