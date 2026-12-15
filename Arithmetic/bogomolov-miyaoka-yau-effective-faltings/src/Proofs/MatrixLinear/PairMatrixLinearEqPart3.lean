import Proofs.ArtinGalois.PairBirational
import Proofs.MatrixLinear.MatrixLinearRankNsRankFinrankSubmoduleEq

namespace Arithmetic2.CoreArithmeticNs3662.Pair

open Module MatrixLinearRankNs

theorem matrix_linear_eq_lem_8972 : IsArtinGaloisEqPred1692 := by
  intro hL hS hB hO k F F' _ _ _ _ _ _ _ X X' g U matrix_eq_zero_lem_168 c hc h_le_hyp_11280 h_step_hyp_54196
  obtain ⟨constantH, h_step_hyp_10740⟩ := matrix_eq_zero_lem_168.genus
  have hUf : FiniteDimensional k U := matrix_linear_finite_of_submodule_lem_2 hL matrix_eq_zero_lem_168
  have h_eq_hyp_7034 : FiniteDimensional k (U ^ 100 : Submodule k (F × F')) :=
    Module.Finite.iff_fg.mpr ((Module.Finite.iff_fg.mp hUf).pow 100)
  have hinj : ∀ V ≤ U, finrank k (V.map (LinearMap.fst k F F')) = finrank k V ∧
      finrank k (V.map (LinearMap.snd k F F')) = finrank k V := by
    intro V hV
    have : FiniteDimensional k V := Submodule.finiteDimensional_of_le hV
    have h1 := finrank_submodule_eq_lem_26 (LinearMap.fst k F F') V
    have h2 := finrank_submodule_eq_lem_26 (LinearMap.snd k F F') V
    have e1 : (LinearMap.ker (LinearMap.fst k F F') ⊓ V : Submodule k (F × F')) = ⊥ := by
      rw [eq_bot_iff]
      rintro u ⟨hu1, hu2⟩
      exact matrix_eq_zero_lem_168.inj u (hV hu2) (Or.inl hu1)
    have e2 : (LinearMap.ker (LinearMap.snd k F F') ⊓ V : Submodule k (F × F')) = ⊥ := by
      rw [eq_bot_iff]
      rintro u ⟨hu1, hu2⟩
      exact matrix_eq_zero_lem_168.inj u (hV hu2) (Or.inr hu1)
    rw [e1, finrank_bot] at h1
    rw [e2, finrank_bot] at h2
    omega
  obtain ⟨val_fld_4958, polynomial_rings_le_lem_644⟩ := hinj U le_rfl
  have h_val_hyp_138 : U.map (LinearMap.fst k F F') ≤ X.R 2 0 := Submodule.map_le_iff_le_comap.mpr
    fun u hu => (matrix_eq_zero_lem_168.le hu).1
  have h_sum_hyp_116 : U.map (LinearMap.snd k F F') ≤ X'.R 2 0 := Submodule.map_le_iff_le_comap.mpr
    fun u hu => (matrix_eq_zero_lem_168.le hu).2
  obtain ⟨E, hE, h_eq_hyp_8224, h_eq_hyp_6986⟩ := hB k F X (U.map (LinearMap.fst k F F')) c h_val_hyp_138
    (by rw [constantH, val_fld_4958]; omega) (by rw [constantH]; omega)
  obtain ⟨E', h_exp_le_hyp_114, h_step_hyp_22124, h_step_hyp_52772⟩ := hB k F' X' (U.map (LinearMap.snd k F F')) c h_sum_hyp_116
    (by rw [h_step_hyp_10740, polynomial_rings_le_lem_644]; omega) (by rw [h_step_hyp_10740]; omega)
  have h1 := hO k F X (U.map (LinearMap.fst k F F')) (U.map (LinearMap.fst k F F')) c E h_val_hyp_138 le_rfl
    (by rw [constantH, val_fld_4958]; omega) (by rw [constantH]; omega) hE (by rw [val_fld_4958]; omega) h_eq_hyp_8224 h_eq_hyp_6986
  rw [show U.map (LinearMap.fst k F F') ^ 95 * U.map (LinearMap.fst k F F') ^ 5 =
      (U ^ 100).map (LinearMap.fst k F F') by rw [matrix_linear_eq_of_submodule_lem_62, ← pow_add], constantH] at h1
  obtain ⟨a, ha⟩ : ∃ a, finrank k U = 2 * g + 1 + a := ⟨finrank k U - (2 * g + 1), by omega⟩
  obtain ⟨V, hVU, E₁, hV, h_step_hyp_23638, h_step_hyp_12194, h_eq_hyp_1992⟩ := core_arithmetic_prop_lem_28 hS a U ((2 : ℤ) • X.K + 0) E' matrix_eq_zero_lem_168 ha h_val_hyp_138 h_exp_le_hyp_114
  have hV2 := (hinj V hVU).2
  have h2 := hO k F' X' (U.map (LinearMap.snd k F F')) (V.map (LinearMap.snd k F F')) c E' h_sum_hyp_116
    (Submodule.map_mono hVU) (by rw [h_step_hyp_10740, polynomial_rings_le_lem_644]; omega) (by rw [h_step_hyp_10740]; omega) h_eq_hyp_1992
    (by rw [hV2]; omega) h_step_hyp_22124 h_step_hyp_52772
  rw [← matrix_linear_eq_of_submodule_lem_16, ← matrix_linear_eq_of_submodule_lem_16, ← matrix_linear_eq_of_submodule_lem_14, h_step_hyp_10740] at h2
  have hT : (V ^ 95 * U ^ 5 : Submodule k (F × F')) ≤ U ^ 100 := by
    rw [show U ^ 100 = U ^ 95 * U ^ 5 by rw [← pow_add]]
    exact mul_le_mul' (pow_le_pow_left' hVU 95) le_rfl
  have h3 : ((V ^ 95 * U ^ 5 : Submodule k (F × F')).map (LinearMap.fst k F F')) ≤
      matrixDef_200 k (((95 : ℕ) : ℤ) • E₁ + ((5 : ℕ) : ℤ) • ((2 : ℤ) • X.K + 0)) := by
    rw [matrix_linear_eq_of_submodule_lem_6, matrix_linear_eq_of_submodule_lem_62, matrix_linear_eq_of_submodule_lem_62]
    refine (mul_le_mul' ?_ ?_).trans (submodule_le_lem_114 hL _ _)
    · exact (pow_le_pow_left' h_step_hyp_12194 95).trans (submodule_le_lem_152 hL E₁ 95)
    · exact (pow_le_pow_left' h_val_hyp_138 5).trans (submodule_le_lem_152 hL _ 5)
  have : FiniteDimensional k (matrixDef_200 k (((95 : ℕ) : ℤ) • E₁ + ((5 : ℕ) : ℤ) • ((2 : ℤ) • X.K + 0))) :=
    hL.val_fld_3990 k F _
  have h4 := Submodule.finrank_mono h3
  have h5 := finrank_le_lem_58 hL (((95 : ℕ) : ℤ) • E₁ + ((5 : ℕ) : ℤ) • ((2 : ℤ) • X.K + 0))
  have core_arithmetic_eq_lem_23628 := finrank_le_of_submodule_lem_28 (LinearMap.fst k F F') hT
  have : FiniteDimensional k (V ^ 95 * U ^ 5 : Submodule k (F × F')) :=
    Submodule.finiteDimensional_of_le hT
  have h7 := Submodule.finrank_map_le (LinearMap.snd k F F') (V ^ 95 * U ^ 5 : Submodule k (F × F'))
  have h0 : (0 : SchemesCurvesNs8 k F).deg_ne_lem = 0 := Finsupp.sum_zero_index
  simp only [SchemesCurvesNs8.witt_subspace_le_lem_1044, SchemesCurvesNs8.matrix_linear_le_lem_708, h0, hL.val_fld_2456 k F X, constantH, le_max_iff] at h5 h_step_hyp_23638
  push_cast at *
  omega

end Arithmetic2.CoreArithmeticNs3662.Pair
