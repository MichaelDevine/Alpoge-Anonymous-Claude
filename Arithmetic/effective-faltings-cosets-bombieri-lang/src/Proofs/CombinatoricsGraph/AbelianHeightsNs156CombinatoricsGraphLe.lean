module
public import Proofs.AbelianHeights.AbelianHeightsNs156CoreArithmeticNs3112
public import Proofs.WittSubspace.CorollariesWittSubspaceEq
public import Proofs.AbelianHeights.CorollariesFinrankLt38
public import Proofs.AbelianHeights.CorollariesLogHeightEq

@[expose] public section

namespace Corollaries.AbelianHeightsNs156

open Polynomial AbcStatement Arithmetic2.V.EffectiveForm

private theorem combinatorics_graph_le_lem_522 {G G' : ℕ → ℕ} (hG : Lift G G') (g : ℕ) :
    50 * (g + 1) + 3 * G (g + 40) ≤ G' g := by
  have h₀ := hG.1.core_arithmetic_le_lem_2840 g
  have h₀' : 1000 ≤ G^[3] g := hG.1.up h₀ (by norm_num)
  have h₁ : g + 40 ≤ G^[3] g := hG.1.log_le_lem_14 (hG.1.core_arithmetic_le_lem_262 2 g) (by omega)
  have h₂ : 3 * G (g + 40) ≤ G^[5] g :=
    hG.1.tensor_liouville_le_lem_8 (hG.1.up (i := 3) (by omega) (by norm_num)) (hG.1.abelian_heights_le_lem_2 h₁)
  have h₃ : 50 * (g + 1) ≤ G^[4] g := hG.1.tensor_liouville_le_lem_8 (by omega) (by omega)
  exact hG.le (hG.1.log_le_lem_14 (hG.1.up h₃ (by norm_num)) h₂) (by norm_num)

open scoped Classical in
theorem combinatorics_graph_le_lem_184 : IsAbelianHeightsEqPred558 := by
  intro G G' hG h_step_hyp_45128 h_card_hyp_132 zmodDef_48 g F _ _ τ T p A B hF hT hp hpT hpg hAn h_le_hyp_1628 hA hB hAB z hz hL
  have h_le_hyp_1140 : ∀ ρ ∈ artinGaloisDef_966 τ p, ht ρ ≤ g := by
    intro ρ hρ
    rcases Finset.mem_union.mp hρ with h | h <;> obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp h
    · exact hpg i
    · rw [witt_subspace_eq_lem_2014 F τ]
      exact hpg i
  have hR : (artinGaloisDef_966 τ p).card ≤ 40 := by
    refine (Finset.card_union_le _ _).trans ?_
    have h₁ := Finset.card_image_le (s := (Finset.univ : Finset (Fin 20))) (f := p)
    have h₂ := Finset.card_image_le (s := (Finset.univ : Finset (Fin 20))) (f := fun i => τ (p i))
    simp only [Finset.card_univ, Fintype.card_fin] at h₁ h₂
    omega
  have hN : ((50 * (g + 1) + 3 * G (g + 40) : ℕ) : ℝ) ≤ G' g := by
    exact_mod_cast combinatorics_graph_le_lem_522 hG g
  refine le_trans ?_ hN
  push_cast
  have hG₁ : (0 : ℝ) ≤ G (g + 40) := Nat.cast_nonneg _
  by_cases h_mem_hyp_2100 : z ∈ artinGaloisDef_966 τ p
  · linarith [h_le_hyp_1140 z h_mem_hyp_2100]
  have hg₁ : (g : ℝ) ≤ (g + 40 : ℕ) := by exact_mod_cast (by omega : g ≤ g + 40)
  have polynomial_rings_le_of_mvpoly_poly_lem_152 := h_step_hyp_45128 g F hF (g + 40) (artinGaloisDef_966 τ p) (by omega) (by omega)
    (fun ρ hρ => (h_le_hyp_1140 ρ hρ).trans hg₁) z h_mem_hyp_2100
  have mvpoly_poly_ideal_exists_lem_42 := h_card_hyp_132 (g + 40) F τ 20 p A B (by omega) (fun i => (hpg i).trans hg₁)
    (hA.mono (by omega)) (hB.mono (by omega)) hAB z (fun i => hT z hz (p i) (hpT i)) h_mem_hyp_2100 hL
  have h_step_hyp_58444 := zmodDef_48 (g + 40) 10 F A B (by omega) hAn h_le_hyp_1628 (hA.mono (by omega))
    (hB.mono (by omega)) z (τ z)
  rw [witt_subspace_eq_lem_2014 F τ] at mvpoly_poly_ideal_exists_lem_42 h_step_hyp_58444
  set R := artinGaloisDef_966 τ p
  set E := R \ Finset.univ.image p
  have hsub : Finset.univ.image p ⊆ R := Finset.subset_union_left
  have hcard : (R.card : ℝ) = 20 + E.card := by
    rw [← Finset.card_sdiff_add_card_eq_card hsub,
      Finset.card_image_of_injective _ hp, Finset.card_univ, Fintype.card_fin]
    push_cast
    ring
  have hE : (E.card : ℝ) ≤ 40 := by
    exact_mod_cast (Finset.card_le_card Finset.sdiff_subset).trans hR
  have hdiff : ∑ i, ht (z - p i) ≤ ∑ _i : Fin 20, (ht z + (g + 1)) :=
    Finset.sum_le_sum fun i _ => by
      linarith [finrank_lt_lem_38 F z (p i), hpg i, Real.log_two_lt_d9]
  have h_sum_mem_hyp_20 : ∑ ρ ∈ E, ht (z - ρ) ≤ ∑ h_step_hyp_38662 ∈ E, (ht z + (g + 1)) :=
    Finset.sum_le_sum fun ρ hρ => by
      linarith [finrank_lt_lem_38 F z ρ, h_le_hyp_1140 ρ (Finset.sdiff_subset hρ), Real.log_two_lt_d9]
  clear_value E R
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    Nat.cast_ofNat] at hdiff h_sum_mem_hyp_20
  rw [hcard] at polynomial_rings_le_of_mvpoly_poly_lem_152
  push_cast at polynomial_rings_le_of_mvpoly_poly_lem_152 h_step_hyp_58444
  have hh := log_height_eq_lem_4 F z
  have hε : 1 / ((g : ℝ) + 40 + 1) * ht z ≤ 1 / 2 * ht z :=
    mul_le_mul_of_nonneg_right
      (one_div_le_one_div_of_le (by norm_num) (by linarith [(g.cast_nonneg : (0 : ℝ) ≤ g)])) hh
  have h_le_hyp_1616 : (E.card : ℝ) * ((g : ℝ) + 1) ≤ 40 * ((g : ℝ) + 1) :=
    mul_le_mul_of_nonneg_right hE (by positivity)
  linarith

end Corollaries.AbelianHeightsNs156
