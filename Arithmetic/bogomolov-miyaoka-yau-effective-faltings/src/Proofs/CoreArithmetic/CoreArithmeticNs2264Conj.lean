import Proofs.MatrixLinear.CoreArithmeticNs2264FinrankLinIndep
import Proofs.CoreArithmetic.CoreArithmeticNs3662ValuesLogIff4
import Proofs.MatrixLinear.CoreArithmeticNs3662ArtinGaloisEq

noncomputable section

namespace Arithmetic2.CoreArithmeticNs3662.CoreArithmeticNs2264

open Module Finset
open scoped NNReal Classical

namespace CoreArithmeticNs3670

variable {L K K' : Type} [Field L] [Field K] [Field K'] [Algebra L K] [Algebra L K']

def conj (φ : K ≃ₐ[L] K') (D : Derivation L K' K') : Derivation L K K :=
  Derivation.mk' (φ.symm.toLinearMap ∘ₗ (D : K' →ₗ[L] K') ∘ₗ φ.toLinearMap) fun f g => by
    simp [Derivation.leibniz, smul_eq_mul]

theorem matrix_linear_eq_of_poly_lem (φ : K ≃ₐ[L] K') (D : Derivation L K' K') (f : K) :
    conj φ D f = φ.symm (D (φ f)) := rfl

theorem tendsto_exists_lem (hC : LinearRecurrenceNs64) [MatrixLinearNs232 L K] (X : Frame L K) (X' : Frame L K') (φ : K ≃ₐ[L] K')
    (f : K) : X'.D (φ f) = φ (X.D f) * X'.D (φ X.x) := by
  have h := DFunLike.congr_fun (hC.val_fld_2134 L K X.D (conj φ X'.D) X.x X.hD) f
  rw [Derivation.smul_apply, smul_eq_mul, matrix_linear_eq_of_poly_lem, matrix_linear_eq_of_poly_lem] at h
  have h2 := congrArg φ h
  rw [AlgEquiv.apply_symm_apply, map_mul, AlgEquiv.apply_symm_apply] at h2
  rw [h2, mul_comm]

theorem matrix_linear_ne_zero_of_matrix_lem_2 (hC : LinearRecurrenceNs64) [MatrixLinearNs232 L K] (X : Frame L K) (X' : Frame L K') (φ : K ≃ₐ[L] K') :
    X'.D (φ X.x) ≠ 0 := by
  intro h
  have := tendsto_exists_lem hC X X' φ (φ.symm X'.x)
  rw [AlgEquiv.apply_symm_apply, X'.hD, h, mul_zero] at this
  exact one_ne_zero this

theorem mvpoly_poly_eq_lem_4 (hC : LinearRecurrenceNs64) [MatrixLinearNs232 L K] (φ : K ≃ₐ[L] K') (P : Place L K) (f : K) :
    (P.convex_measure_le_lem_14 ⟨φ.toRingEquiv, .refl L, φ.commutes⟩).nat_deg_exists_lem (φ f) = P.nat_deg_exists_lem f ∧
    (P.convex_measure_le_lem_14 ⟨φ.toRingEquiv, .refl L, φ.commutes⟩).val (φ f) = P.val f :=
  hC.val_fld_4910 L K K' ⟨φ.toRingEquiv, .refl L, φ.commutes⟩ P f

theorem norm_iff_lem (hC : LinearRecurrenceNs64) [MatrixLinearNs232 L K] [MatrixLinearNs232 L K'] (X : Frame L K) (X' : Frame L K')
    (φ : K ≃ₐ[L] K') (P : Place L K) (P' : Place L K')
    (matrix_linear_mem_lem_1702 : ∀ f, P'.nat_deg_exists_lem (φ f) = P.nat_deg_exists_lem f ∧ P'.val (φ f) = P.val f) :
    (∀ q, q ≠ 0 → P'.nat_deg_exists_lem (φ q * X'.D (φ X.x) ^ 2) + 2 * X'.K P' = P.nat_deg_exists_lem q + 2 * X.K P) ∧
    ∀ q, P.suppSumProdDef (-(2 * X.K P + 2)) q →
      P'.val (φ q * X'.D (φ X.x) ^ 2 * (P'.polynomial_rings_exists_lem_18 / X'.D P'.polynomial_rings_exists_lem_18) ^ 2) =
        P.val (q * (P.polynomial_rings_exists_lem_18 / X.D P.polynomial_rings_exists_lem_18) ^ 2) := by
  have hM := hC.val_eq_lem_308
  have hc := matrix_linear_ne_zero_of_matrix_lem_2 hC X X' φ
  have hinj : ∀ f : K, f ≠ 0 → φ f ≠ 0 := fun f hf h => hf (φ.injective (h.trans (map_zero φ).symm))
  have hz := P.matrix_linear_exists_lem_1188 hC.val_fld_3306
  have h_step_hyp_21172 := P.matrix_linear_ne_zero_lem_230 hC.val_fld_3306
  obtain ⟨hDz, hK⟩ := X.matrix_linear_ne_zero_lem_864 hC.val_fld_270 hC.val_fld_2444 hC.val_fld_2134 hC.val_fld_2682 P hz
  have hu : P'.nat_deg_exists_lem (φ P.polynomial_rings_exists_lem_18) = 1 := (matrix_linear_mem_lem_1702 _).1.trans hz
  obtain ⟨h_step_hyp_36800, hK'⟩ := X'.matrix_linear_ne_zero_lem_864 hC.val_fld_270 hC.val_fld_2444 hC.val_fld_2134 hC.val_fld_2682 P' hu
  have h_eq_hyp_2378 := tendsto_exists_lem hC X X' φ P.polynomial_rings_exists_lem_18
  have h_step_hyp_16426 : P'.nat_deg_exists_lem (X'.D (φ P.polynomial_rings_exists_lem_18)) = P.nat_deg_exists_lem (X.D P.polynomial_rings_exists_lem_18) + P'.nat_deg_exists_lem (X'.D (φ X.x)) := by
    rw [h_eq_hyp_2378, hM L K' P' _ _ (hinj _ hDz) hc, (matrix_linear_mem_lem_1702 _).1]
  refine ⟨fun q hq => ?_, fun q hq => ?_⟩
  · rw [hM L K' P' _ _ (hinj q hq) (pow_ne_zero 2 hc), P'.artin_galois_eq_lem_18 hM hc, (matrix_linear_mem_lem_1702 q).1, hK', h_step_hyp_16426, hK]
    push_cast; ring
  · by_cases polynomial_rings_eq_lem_1442 : q = 0
    · subst polynomial_rings_eq_lem_1442
      simp only [map_zero, zero_mul]
      have := (matrix_linear_mem_lem_1702 0).2
      rwa [map_zero] at this
    have hz' := P'.matrix_linear_exists_lem_1188 hC.val_fld_3306
    have h_ne_zero_hyp_1306 := P'.matrix_linear_ne_zero_lem_230 hC.val_fld_3306
    obtain ⟨h_step_hyp_27910, h_eq_hyp_5634⟩ := X'.matrix_linear_ne_zero_lem_864 hC.val_fld_270 hC.val_fld_2444 hC.val_fld_2134 hC.val_fld_2682 P' hz'
    have hu0 : φ P.polynomial_rings_exists_lem_18 ≠ 0 := hinj _ h_step_hyp_21172
    have h_eq_hyp_434 : φ (X.D P.polynomial_rings_exists_lem_18) ≠ 0 := hinj _ hDz
    have ha0 : X'.D P'.polynomial_rings_exists_lem_18 / P'.polynomial_rings_exists_lem_18 ≠ 0 := div_ne_zero h_step_hyp_27910 h_ne_zero_hyp_1306
    obtain ⟨r, hr⟩ : ∃ r, r = X'.D P'.polynomial_rings_exists_lem_18 / P'.polynomial_rings_exists_lem_18 * φ P.polynomial_rings_exists_lem_18 / X'.D (φ P.polynomial_rings_exists_lem_18) := ⟨_, rfl⟩
    have hr0 : r ≠ 0 := by rw [hr]; exact div_ne_zero (mul_ne_zero ha0 hu0) h_step_hyp_36800
    have matrix_eq_of_mvpoly_poly_lem_14 : P'.nat_deg_exists_lem r = 0 := by
      rw [hr, P'.sum_prod_ne_zero_lem_10 hM (mul_ne_zero ha0 hu0) h_step_hyp_36800, hM L K' P' _ _ ha0 hu0,
        P'.sum_prod_ne_zero_lem_10 hM h_step_hyp_27910 h_ne_zero_hyp_1306, hz', hu]
      linarith [hK', h_eq_hyp_5634]
    have h_step_hyp_54514 := hC.val_fld_2478 L K' X' P' P'.polynomial_rings_exists_lem_18 h_ne_zero_hyp_1306
    rw [hz', Int.cast_one] at h_step_hyp_54514
    have IsSumExistsPred28 : P'.suppSumProdDef (-(X'.K P') - 1) (X'.D P'.polynomial_rings_exists_lem_18 / P'.polynomial_rings_exists_lem_18) := by
      rw [P'.matrix_linear_iff_lem_570 ha0, P'.sum_prod_ne_zero_lem_10 hM h_step_hyp_27910 h_ne_zero_hyp_1306, hz', h_eq_hyp_5634]
      linarith
    have h_step_hyp_29408 := hC.val_fld_2530 L K' X' P' (φ P.polynomial_rings_exists_lem_18) _ hu IsSumExistsPred28
    have h_step_hyp_868 : P'.val r = 1 := by rw [hr, ← h_step_hyp_29408, h_step_hyp_54514]
    have coreArithmeticDef_2274 : φ q * X'.D (φ X.x) ^ 2 * (P'.polynomial_rings_exists_lem_18 / X'.D P'.polynomial_rings_exists_lem_18) ^ 2 =
        φ (q * (P.polynomial_rings_exists_lem_18 / X.D P.polynomial_rings_exists_lem_18) ^ 2) * (r⁻¹) ^ 2 := by
      rw [hr, map_mul, map_pow, map_div₀, h_eq_hyp_2378]
      field_simp
    have hw : P.suppSumProdDef 0 (q * (P.polynomial_rings_exists_lem_18 / X.D P.polynomial_rings_exists_lem_18) ^ 2) := by
      have h1 : (P.polynomial_rings_exists_lem_18 / X.D P.polynomial_rings_exists_lem_18) ^ 2 ≠ 0 := pow_ne_zero _ (div_ne_zero h_step_hyp_21172 hDz)
      rw [P.matrix_linear_iff_lem_570 (mul_ne_zero polynomial_rings_eq_lem_1442 h1), hM L K P _ _ polynomial_rings_eq_lem_1442 h1, P.artin_galois_eq_lem_18 hM (div_ne_zero h_step_hyp_21172 hDz),
        P.sum_prod_ne_zero_lem_10 hM h_step_hyp_21172 hDz, hz]
      rw [P.matrix_linear_iff_lem_570 polynomial_rings_eq_lem_1442] at hq
      push_cast
      linarith [hK]
    have hw' : P'.suppSumProdDef 0 (φ (q * (P.polynomial_rings_exists_lem_18 / X.D P.polynomial_rings_exists_lem_18) ^ 2)) := by
      rcases hw with h | h
      · left; rw [h, map_zero]
      · right; rw [(matrix_linear_mem_lem_1702 _).1]; exact h
    have h_step_hyp_18486 : P'.suppSumProdDef 0 r⁻¹ := Or.inr (by rw [P'.artin_galois_eq_lem_9850 hM hr0, matrix_eq_of_mvpoly_poly_lem_14]; simp)
    have hri : P'.suppSumProdDef 0 (r⁻¹ ^ 2) := by
      right; rw [P'.artin_galois_eq_lem_18 hM (inv_ne_zero hr0), P'.artin_galois_eq_lem_9850 hM hr0, matrix_eq_of_mvpoly_poly_lem_14]; simp
    rw [coreArithmeticDef_2274, P'.artin_galois_mem_lem_24 hM hC.artinGaloisDef_482 hC.val_fld_270 hC.val_fld_4816 hw' hri, (matrix_linear_mem_lem_1702 _).2,
      P'.artin_galois_eq_zero_lem_8 hC h_step_hyp_18486 2, P'.abs_ne_zero_lem hC hr0 matrix_eq_of_mvpoly_poly_lem_14, h_step_hyp_868]
    simp

end CoreArithmeticNs3670

theorem core_arithmetic_eq_lem_9274 : IsMatrixLinearEqPred822 := by
  intro hC L K K' _ _ _ _ _ _ _ X X' φ
  exact ⟨CoreArithmeticNs3670.matrix_linear_ne_zero_of_matrix_lem_2 hC X X' φ, CoreArithmeticNs3670.tendsto_exists_lem hC X X' φ, fun P P' hP =>
    CoreArithmeticNs3670.norm_iff_lem hC X X' φ P P' (by subst hP; exact CoreArithmeticNs3670.mvpoly_poly_eq_lem_4 hC φ P)⟩

end Arithmetic2.CoreArithmeticNs3662.CoreArithmeticNs2264
