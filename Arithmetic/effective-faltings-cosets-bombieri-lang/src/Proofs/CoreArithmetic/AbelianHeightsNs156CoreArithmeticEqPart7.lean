module

public import Proofs.AbelianHeights.AbelianHeightsNs156CoreArithmeticNs3112

@[expose] public section

noncomputable section

namespace Corollaries.AbelianHeightsNs156

open NumberField AbcStatement Arithmetic2.V.EffectiveForm MatrixLinearNs1572

private theorem core_arithmetic_eq_lem_5352 {K L : Type} [Field K] [Field L] (φ : K →+* L)
    (α β γ δ z w : K) :
    φ (abelianHeightsDef_602 α β γ δ z w) = abelianHeightsDef_602 (φ α) (φ β) (φ γ) (φ δ) (φ z) (φ w) := by
  simp [abelianHeightsDef_602]

private theorem combinatorics_graph_le_lem_2052 {G G' : ℕ → ℕ} (h : Lift G G') (g : ℕ) :
    3 ^ (2 * G (G g) + 1) ≤ G' g := by
  have hG := h.1
  have hb : G (G g) ≤ G^[2] g := le_rfl
  have h2 : 2 ≤ G^[2] g := le_trans (by norm_num) (hG.core_arithmetic_le_lem_2840 g)
  have h1 : 1 ≤ G^[3] g := le_trans (by norm_num) (hG.up (hG.core_arithmetic_le_lem_2840 g) (by norm_num))
  have h3 : 3 ≤ G^[4] g := le_trans (by norm_num) (hG.up (hG.core_arithmetic_le_lem_2840 g) (by norm_num))
  exact h.le (hG.artin_galois_le_of_nat_deg_lem h3 (hG.log_le_lem_14 (hG.tensor_liouville_le_lem_8 h2 hb) h1)) (by norm_num)

theorem core_arithmetic_eq_lem_9394 : IsAbelianHeightsEqPred808 := by
  intro G G' hL hD hC hQ hF g S p hS hp hp0 hp1 hp2
  obtain ⟨hinj, hpS, hpd⟩ := hp
  have core_arithmetic_exists_lem_828 : ∀ i, AbelianHeightsFieldNs g (p i) 0 := fun i => by rw [← hp0]; exact hpd i 0
  have core_arithmetic_eq_lem_3242 : ∀ i, AbelianHeightsFieldNs g (p i) 1 := fun i => by rw [← hp1]; exact hpd i 1
  have h_step_hyp_48054 : (0 : ℂ) ∈ S := by rw [← hp0]; exact hpS 0
  have h_mem_hyp_3632 : (1 : ℂ) ∈ S := by rw [← hp1]; exact hpS 1
  obtain ⟨F, _, _, τ, φ, h_step_hyp_11026, h_step_hyp_61564, h_step_hyp_12860, h_eq_hyp_7622⟩ :=
    hQ g S (p 2) hS h_step_hyp_48054 h_mem_hyp_3632 (hpS 2) hp2 (core_arithmetic_exists_lem_828 2) (core_arithmetic_eq_lem_3242 2)
  choose q hq using fun i => Set.mem_range.mp (h_step_hyp_12860 (hpS i))
  have hT : IsArtinGaloisExistsPred124 τ (φ ⁻¹' S) := by
    intro x hx y hy
    obtain ⟨t, hdist⟩ := hS _ hx _ hy
    refine ⟨t, φ.injective ?_⟩
    rw [map_mul, h_step_hyp_61564, map_sub, Complex.mul_conj, Complex.normSq_eq_norm_sq, hdist]
    simp
  have h_step_hyp_43328 : ∀ i, q i ∈ φ ⁻¹' S := fun i => by
    rw [Set.mem_preimage, hq]
    exact hpS i
  have h_inj_hyp_168 : Function.Injective q := fun i j h => hinj (by rw [← hq, ← hq, h])
  have h_le_hyp_5456 : ∀ i, ht (q i) ≤ G g := fun i =>
    h_eq_hyp_7622 _ (by rw [hq]; exact core_arithmetic_exists_lem_828 i) (by rw [hq]; exact core_arithmetic_eq_lem_3242 i)
  have h_step_hyp_47996 : ∀ x ∈ φ ⁻¹' S, ht x ≤ G (G g) → ∀ i, AbelianHeightsFieldNs (G' g) (φ x) (p i) := by
    intro x hx hxh i
    have hb : (G g : ℝ) ≤ G (G g) := by exact_mod_cast (hL.1.core_arithmetic_le_lem_36 _).le
    obtain ⟨t, hdist⟩ := hS _ hx _ (hpS i)
    rw [← hq i]
    refine (hD F τ φ h_step_hyp_61564 _ x (q i) hxh ((h_le_hyp_5456 i).trans hb) ⟨t, ?_⟩).mono (combinatorics_graph_le_lem_2052 hL g)
    rw [Complex.dist_eq, hq, hdist]
  rcases hF (G g) F τ (φ ⁻¹' S) q h_step_hyp_11026 hT h_inj_hyp_168 h_step_hyp_43328 h_le_hyp_5456 with
    core_arithmetic_eq_lem_7230 | ⟨α, β, γ, δ, coeff_ne_zero_of_val_lem, ⟨e, he⟩, hoff⟩
  · left
    intro z hz i
    obtain ⟨x, rfl⟩ := h_step_hyp_12860 hz
    exact h_step_hyp_47996 x hz (core_arithmetic_eq_lem_7230 x hz) i
  right
  have h_exists_hyp_20 : ∀ x, abelianHeightsDef_602 α β γ δ x (τ x) = 0 →
      abelianHeightsDef_602 (φ α) (φ β) (φ γ) (φ δ) (φ x) (starRingEnd ℂ (φ x)) = 0 := fun x h => by
    rw [← h_step_hyp_61564, ← core_arithmetic_eq_lem_5352, h, map_zero]
  have hne' : φ α ≠ 0 ∨ φ β ≠ 0 ∨ φ γ ≠ 0 ∨ φ δ ≠ 0 := by
    simpa only [map_ne_zero] using coeff_ne_zero_of_val_lem
  have matrix_linear_le_lem_662 : φ (q (e 0)) ≠ φ (q (e 1)) := fun h => by
    simpa using e.injective (h_inj_hyp_168 (φ.injective h))
  obtain ⟨Γ, hΓ, hon⟩ := hC _ _ _ _ _ _ hne' matrix_linear_le_lem_662 (h_exists_hyp_20 _ (he 0)) (h_exists_hyp_20 _ (he 1))
  refine ⟨Γ, hΓ, ⟨e, fun k => ?_⟩, ?_⟩
  · rw [← hq]
    exact hon _ (h_exists_hyp_20 _ (he k))
  · rintro z ⟨hz, h_mem_hyp_1094⟩ i
    obtain ⟨x, rfl⟩ := h_step_hyp_12860 hz
    exact h_step_hyp_47996 x hz (hoff x hz fun h => h_mem_hyp_1094 (hon _ (h_exists_hyp_20 x h))) i

end Corollaries.AbelianHeightsNs156
