import Proofs.MatrixLinear.TorsionPointsPolynomialRingsExists

set_option autoImplicit false
noncomputable section
namespace TorsionPoints.P.CoreArithmeticNs3050
open Matrix
open MatrixLinearNs2372.MatrixLinearNs1854 (AlgClosureLoc10)
open Fintype (card)

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

theorem matrix_lt_lem_26 {R : Type} [Ring R] (δ : ℕ) : IsAbsPropPred2 R (δ • (1 : Matrix ι ι ℤ)) = (δ : R) • 1 := by
  ext i j; simp only [IsAbsPropPred2, map_apply, Matrix.smul_apply, one_apply]; split_ifs <;> simp

theorem witt_subspace_prop_lem_2 (core_arithmetic_eq_lem_5790 : IsPolynomialRingsExistsPred32) {m n : Type} {δ : ℕ} (hδ : 0 < δ) {A B : Matrix m n CoreArithmeticNs2548}
    (h : (δ : CoreArithmeticNs2548) • A = (δ : CoreArithmeticNs2548) • B) : A = B := by
  refine Matrix.ext fun i j => ?_
  have h1 : (δ : CoreArithmeticNs2548) * A i j = δ * B i j := congrFun (congrFun h i) j
  refine sub_eq_zero.1 (core_arithmetic_eq_lem_5790.2.1 δ _ (by exact_mod_cast hδ.ne') ?_)
  rw [zsmul_eq_mul, Int.cast_natCast, mul_sub, h1, sub_self]

theorem matrix_linear_mem_lem_14 {δ : ℕ} (hc : card κ = card ι) (hδ : 0 < δ) {T : Matrix ι κ ℤ} {T' : Matrix κ ι ℤ}
    (h : T' * T = δ • 1) : T * T' = δ • 1 := by
  have h0 : (δ : ℚ) ≠ 0 := by exact_mod_cast hδ.ne'
  have hq : ((δ : ℚ)⁻¹ • IsAbsPropPred2 ℚ T') * IsAbsPropPred2 ℚ T = 1 := by
    rw [Matrix.smul_mul, ← matrix_eq_lem_372, h, matrix_lt_lem_26, smul_smul, inv_mul_cancel₀ h0, one_smul]
  have h2 := (Matrix.mul_eq_one_comm_of_equiv (Fintype.equivOfCardEq hc.symm)).2 hq
  rw [Matrix.mul_smul, ← matrix_eq_lem_372] at h2
  apply Matrix.map_injective (f := (Int.cast : ℤ → ℚ)) Int.cast_injective
  change IsAbsPropPred2 ℚ (T * T') = IsAbsPropPred2 ℚ (δ • 1)
  rw [matrix_lt_lem_26]
  calc IsAbsPropPred2 ℚ (T * T') = (δ : ℚ) • ((δ : ℚ)⁻¹ • IsAbsPropPred2 ℚ (T * T')) := by
        rw [smul_smul, mul_inv_cancel₀ h0, one_smul]
    _ = (δ : ℚ) • 1 := by rw [h2]

theorem move {R : Type} [CommRing R] {δ : ℕ} {T : Matrix ι κ ℤ} {T' : Matrix κ ι ℤ} (h1 : T' * T = δ • 1)
    (h2 : T * T' = δ • 1) {A : Matrix ι ι R} {B : Matrix κ κ R} (h : IsAbsPropPred2 R T * B = A * IsAbsPropPred2 R T) :
    (δ : R) • (B * IsAbsPropPred2 R T') = (δ : R) • (IsAbsPropPred2 R T' * A) := by
  calc (δ : R) • (B * IsAbsPropPred2 R T') = IsAbsPropPred2 R (T' * T) * B * IsAbsPropPred2 R T' := by
        rw [h1, matrix_lt_lem_26]; simp only [Matrix.smul_mul, Matrix.one_mul]
    _ = IsAbsPropPred2 R T' * A * IsAbsPropPred2 R (T * T') := by
        rw [matrix_eq_lem_372, matrix_eq_lem_372, Matrix.mul_assoc (IsAbsPropPred2 R T'), h]; simp only [Matrix.mul_assoc]
    _ = (δ : R) • (IsAbsPropPred2 R T' * A) := by rw [h2, matrix_lt_lem_26, Matrix.mul_smul, Matrix.mul_one]

theorem core_arithmetic_prop_lem_832 (core_arithmetic_eq_lem_5790 : IsPolynomialRingsExistsPred32) (k : AlgClosureLoc10) (L : WittSubspaceNs1120 (SchemesCurvesNs450 k) ι) (L' : WittSubspaceNs1120 (SchemesCurvesNs450 k) κ) (hi : CoreArithmeticNs2436 L' L) (hm : MatrixLinearNs2044 k L) :
    MatrixLinearNs2044 k L' := by
  obtain ⟨hc, T, hT, δ, hδ, T', hT'⟩ := hi
  have val_fld_6406 : IsAbsPropPred2 ℝ T * L'.j = L.j * IsAbsPropPred2 ℝ T ∧
      ∀ s ∈ (⊤ : Subgroup (SchemesCurvesNs450 k)), IsAbsPropPred2 CoreArithmeticNs2548 T * L'.ρ s = L.ρ s * IsAbsPropPred2 CoreArithmeticNs2548 T := hT
  have h_step_hyp_26376 := matrix_linear_mem_lem_14 hc hδ hT'
  have hj' : IsAbsPropPred2 ℝ T' * L.j = L'.j * IsAbsPropPred2 ℝ T' :=
    ((smul_right_injective _ (by exact_mod_cast hδ.ne' : (δ : ℝ) ≠ 0)) (move hT' h_step_hyp_26376 val_fld_6406.1)).symm
  have h_le_hyp_10960 : ∀ s, IsAbsPropPred2 CoreArithmeticNs2548 T' * L.ρ s = L'.ρ s * IsAbsPropPred2 CoreArithmeticNs2548 T' := fun s =>
    (witt_subspace_prop_lem_2 core_arithmetic_eq_lem_5790 hδ (move hT' h_step_hyp_26376 (val_fld_6406.2 s (Subgroup.mem_top s)))).symm
  obtain ⟨h, τ, E, φ, hh, hs, hE, matrix_eq_zero_lem_168, hj, hρ⟩ := hm
  have h0 : (δ : ℚ) ≠ 0 := by exact_mod_cast hδ.ne'
  have e2 : IsAbsPropPred2 ℚ T * IsAbsPropPred2 ℚ T' = (δ : ℚ) • 1 := by rw [← matrix_eq_lem_372, h_step_hyp_26376, matrix_lt_lem_26]
  refine ⟨h, τ, ((δ : ℚ) ^ 2)⁻¹ • ((IsAbsPropPred2 ℚ T)ᵀ * E * IsAbsPropPred2 ℚ T), fun i => T' * φ i,
    hh.trans (by rw [hc]), hs, ?_, ?_, ?_, ?_⟩
  · rw [transpose_smul, transpose_mul, transpose_mul, transpose_transpose, hE]
    simp only [Matrix.neg_mul, Matrix.mul_neg, Matrix.mul_assoc, smul_neg]
  · rw [← matrix_eq_zero_lem_168]
    refine Finset.sum_congr rfl fun i _ => ?_
    dsimp only
    rw [matrix_eq_lem_372, transpose_mul]
    calc (IsAbsPropPred2 ℚ (φ i))ᵀ * (IsAbsPropPred2 ℚ T')ᵀ * (((δ : ℚ) ^ 2)⁻¹ • ((IsAbsPropPred2 ℚ T)ᵀ * E * IsAbsPropPred2 ℚ T)) * (IsAbsPropPred2 ℚ T' * IsAbsPropPred2 ℚ (φ i))
        = ((δ : ℚ) ^ 2)⁻¹ • ((IsAbsPropPred2 ℚ (φ i))ᵀ * (IsAbsPropPred2 ℚ T * IsAbsPropPred2 ℚ T')ᵀ * E * (IsAbsPropPred2 ℚ T * IsAbsPropPred2 ℚ T') * IsAbsPropPred2 ℚ (φ i)) := by
          simp only [transpose_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc]
      _ = _ := by
          rw [e2, transpose_smul, transpose_one]
          simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, Matrix.one_mul, smul_smul]
          rw [show ((δ : ℚ) ^ 2)⁻¹ * ((δ : ℚ) * (δ : ℚ)) = 1 by
            rw [← sq, inv_mul_cancel₀ (pow_ne_zero 2 h0)], one_smul]
  · intro i; dsimp only; rw [matrix_eq_lem_372, Matrix.mul_assoc, hj i, ← Matrix.mul_assoc, hj', Matrix.mul_assoc]
  · intro σ
    obtain ⟨u, hu, hu2⟩ := hρ σ
    exact ⟨u, hu, fun i => by dsimp only; rw [matrix_eq_lem_372, Matrix.mul_assoc, hu2 i, ← Matrix.mul_assoc, h_le_hyp_10960, Matrix.mul_assoc]⟩

end TorsionPoints.P.CoreArithmeticNs3050
