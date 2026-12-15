module
public import Proofs.AbelianHeights.CoreArithmeticNs1362DerivEq298
public import Proofs.CoreArithmetic.CoreArithmeticNs1362CoreArithmeticEqPart3
public import Proofs.CoreArithmetic.CoreArithmeticNs1362CoreArithmeticEqPart4
public import Proofs.MatrixLinear.CoreArithmeticNs1362MatrixLinearEq
public import Proofs.CoreArithmetic.CoreArithmeticNs1362AbsLe64
public import Proofs.CoreArithmetic.CoreArithmeticNs1362CoreArithmeticEqPart2
public import Proofs.CoreArithmetic.CoreArithmeticNs1362ZmodEq610
public import Proofs.ArtinGalois.CoreArithmeticNs1362ZmodNeZero
public import Proofs.AbelianHeights.CoreArithmeticNs1362CoreArithmetic1302
public import Proofs.AbelianHeights.CoreArithmeticNs1362LogHeightEq
public import Proofs.CoreArithmetic.CoreArithmeticNs1362LogLe1276
public import Proofs.CoreArithmetic.CoreArithmeticNs1362CoreArithmeticEq

@[expose] public section

namespace Corollaries.CoreArithmeticNs3564

open AbcStatement Real Module Matrix Complex CoreArithmeticNs1362 CoreArithmeticNs1362.AbelianHeightsNs574
  CoreArithmeticNs1362.MatrixLinearNs2542 CoreArithmeticNs1362.CoreArithmeticNs3108 CoreArithmeticNs1362.CoreArithmeticNs2692
  CoreArithmeticNs1362.CoreArithmeticNs1524 CoreArithmeticNs1362.ArtinGaloisNs656
  CoreArithmeticNs1362.AbelianHeightsNs532 CoreArithmeticNs1362.CoreArithmeticNs3358

private theorem abelian_heights_prop_lem_434 (h_step_hyp_32700 : AbelianHeightsNs574) (h_eq_hyp_244 : IsSumIffPred20)
    (h_step_hyp_22502 : IsArtinGaloisEqPred252) (h_step_hyp_6928 : MatrixLinearNs2542) (core_arithmetic_le_lem_4802 : CoreArithmeticNs3108)
    (h_eq_hyp_8170 : CoreArithmeticNs2692) (h_step_hyp_35676 : CoreArithmeticNs1524) (hAlg : ArtinGaloisNs656)
    (h_step_hyp_23044 : AbelianHeightsNs532) (h_step_hyp_50236 : ArtinGaloisStruct662) (h_step_hyp_1820 : CoreArithmeticNs3358)
    (h_step_hyp_52294 : IsLogExpLePred6) (h_step_hyp_10256 : IsExpNormAbsNeZeroPred) (h_step_hyp_34162 : IsMvpolyPolyFinrankExistsPred42) :
    IsFinrankPrimeZmodNeZeroPred := by
  intro p _ L _ j Λ ν h_step_hyp_26672 hν h_step_hyp_49662 hp
  by_contra hM
  push Not at hM
  have hpp : p.Prime := Fact.out
  set l := tensorLiouvilleDef_6 (finrank ℚ L) (ht j) p with hl
  have hh := h_step_hyp_50236 L j
  obtain ⟨hp3, polynomial_rings_mem_of_mvpoly_poly_lem_170⟩ := h_step_hyp_1820 p (finrank ℚ L) (ht j) hpp hh hp
  obtain ⟨h_step_hyp_23374, ν₁, α, β, diff_det_eq_of_matrix_lem_6, hmax, coeff_ne_zero_of_val_lem, h_step_hyp_32468⟩ := h_eq_hyp_8170 p ν hν
  rw [← h_step_hyp_32468] at h_step_hyp_49662
  obtain ⟨Λ', h1, h2, hmem, hdist, hIm⟩ := h_step_hyp_6928 Λ p h_step_hyp_23374 ν₁ α β hpp diff_det_eq_of_matrix_lem_6
  obtain ⟨hτ, hω, -⟩ := h_step_hyp_34162 p L j Λ _ l hp3 h_step_hyp_26672 h_step_hyp_49662 rfl
  have h_ne_zero_hyp_1974 : h_step_hyp_23374 ≠ 0 ∨ ν₁ ≠ 0 := by
    by_contra hc
    push Not at hc
    rw [hc.1, hc.2] at diff_det_eq_of_matrix_lem_6
    simp at diff_det_eq_of_matrix_lem_6
  obtain ⟨hN1, hN2⟩ := core_arithmetic_le_lem_4802 Λ l (max h_step_hyp_23374.natAbs ν₁.natAbs) h_step_hyp_23374 ν₁ h_step_hyp_26672 polynomial_rings_mem_of_mvpoly_poly_lem_170 hτ (le_max_left _ _)
    (le_max_right _ _) h_ne_zero_hyp_1974
  have hnot : Λ'.ω₂ / 2 ∉ Λ'.lattice := Λ'.ω₂_div_two_notMem_lattice
  have hcos := h_step_hyp_22502 h_step_hyp_32700 h_eq_hyp_244 Λ Λ' p Λ'.ω₁ (Λ'.ω₂ / 2) hmem hdist hnot
  have hper : ∀ z, ∀ ω ∈ Λ.lattice, (6 * Λ.weierstrassP (z + ω) ^ 2 - Λ.g₂ / 2) =
      6 * Λ.weierstrassP z ^ 2 - Λ.g₂ / 2 := by
    intro z ω hω
    rw [Λ.weierstrassP_add_coe z ⟨ω, hω⟩]
  have core_arithmetic_eq_of_has_deriv_lem_2 := h_step_hyp_35676 Λ p h_step_hyp_23374 ν₁ α β (fun z => 6 * Λ.weierstrassP z ^ 2 - Λ.g₂ / 2) hper
  obtain ⟨γ, hγ⟩ := hAlg p L j Λ ![(h_step_hyp_23374 : ZMod p), ν₁] ![(α : ZMod 2), β] coeff_ne_zero_of_val_lem h_step_hyp_49662
  have hsum : 6 * Λ'.weierstrassP (Λ'.ω₂ / 2) ^ 2 - Λ'.g₂ / 2 = ((γ : Algebraic2) : ℂ) := by
    rw [hcos, hγ, ← core_arithmetic_eq_of_has_deriv_lem_2, h1, h2]
  obtain ⟨h_step_hyp_11710, h_step_hyp_47216⟩ := h_step_hyp_10256 Λ'
  have h_le_hyp_8336 : γ ≠ 0 := by
    rintro rfl
    apply h_step_hyp_11710
    rw [hsum]
    simp
  have polynomial_rings_le_of_mvpoly_poly_lem_152 := h_step_hyp_23044 h_step_hyp_34162 p L j Λ _ _ γ hp3 h_step_hyp_26672 h_step_hyp_49662 hγ h_le_hyp_8336
  have h_step_hyp_2520 : Λ.ω₁ ≠ 0 := by
    intro h0
    have := Λ.indep.ne_zero 0
    simp [h0] at this
  have hMp : max h_step_hyp_23374.natAbs ν₁.natAbs ^ 4 ≤ p :=
    le_trans (Nat.pow_le_pow_left hmax 4) hM
  refine h_step_hyp_52294 p (finrank ℚ L) (max h_step_hyp_23374.natAbs ν₁.natAbs) (ht j) ‖((γ : Algebraic2) : ℂ)‖ ‖Λ.ω₁‖
    ‖Λ'.ω₁‖ |(Λ.ω₂ / Λ.ω₁).im| (‖(h_step_hyp_23374 : ℂ) + ν₁ * (Λ.ω₂ / Λ.ω₁)‖ ^ 2) |(Λ'.ω₂ / Λ'.ω₁).im| hh hp hMp
    ?_ (norm_pos_iff.mpr h_step_hyp_2520) (abs_nonneg _) ?_ hIm hN2 (by simpa using polynomial_rings_le_of_mvpoly_poly_lem_152) hω ?_ ?_
  · rw [norm_pos_iff]
    intro h0
    apply h_le_hyp_8336
    exact_mod_cast h0
  · nlinarith
  · have hpos : (0 : ℝ) < p := by exact_mod_cast hpp.pos
    rw [h1, norm_div, Complex.norm_natCast, mul_div_cancel₀ _ hpos.ne']
    have : (h_step_hyp_23374 : ℂ) * Λ.ω₁ + ν₁ * Λ.ω₂ = Λ.ω₁ * ((h_step_hyp_23374 : ℂ) + ν₁ * (Λ.ω₂ / Λ.ω₁)) := by
      field_simp
    rw [this, norm_mul]
    nlinarith [norm_nonneg Λ.ω₁]
  · intro hY
    rw [← hsum]
    exact h_step_hyp_47216 hY

theorem abelian_heights_eq_lem_254 : IsAbelianHeightsEqPred1182 := fun h_step_hyp_10256 h_step_hyp_34162 =>
  abelian_heights_prop_lem_434 abelian_heights_eq_lem_1182 core_arithmetic_eq_lem_22118 core_arithmetic_eq_lem_5162
    matrix_linear_ne_zero_lem_714 core_arithmetic_eq_lem_24804 core_arithmetic_eq_lem_5046 core_arithmetic_eq_lem_11282 artin_galois_eq_lem_2700
    abelian_heights_eq_lem_1578 log_height_eq_lem_26 core_arithmetic_eq_lem_5116 core_arithmetic_eq_lem_1062 h_step_hyp_10256 h_step_hyp_34162

end Corollaries.CoreArithmeticNs3564
