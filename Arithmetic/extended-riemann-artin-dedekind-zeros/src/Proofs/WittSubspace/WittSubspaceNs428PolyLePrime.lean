module

public import Proofs.WittSubspace.CoreArithmeticNs1810Matrix852
public import Proofs.WittSubspace.CoreArithmeticNs1810WittSubspaceLe
public import Proofs.WittSubspace.AnalyticZeroFreeCoreArithmeticEq
public import Proofs.MatrixLinear.WittSubspaceNs470CoreArithmeticEq
public import Proofs.CoreArithmetic.WittSubspaceNs470CoeffEqNat
public import Proofs.WittSubspace.WittSubspaceNs470ConvexMeasureLe
public import Proofs.WittSubspace.WittSubspaceNs470PadicSumMem

@[expose] public section

noncomputable section

namespace ArtinDedekindLSeries.CoreArithmeticNs1810.WittSubspaceNs428

open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs110 PlacedTensorLiouville.ConvexMeasureNs2026 Matrix Polynomial WittSubspaceNs470
open scoped ENNReal

variable {A : MatrixLinearNs110} {k : ℕ} (F : WittSubspaceNs1028 A k)

theorem poly_le_of_prime_lem_2 (ℓ : Nat.Primes) {𝔟 : MatrixLinearNs1896 A.M} (h_eq_hyp_258 : 𝔟.ConvexMeasureNs128) {b i : ℕ}
    (hb : 1 ≤ b) (matrix_linear_eq_lem_7622 : b ≤ i) (hi : i ≤ 2 * F.MatrixLinearNs1918) {ε : ℝ} (hε : 0 < ε) : ∃ e : ℕ,
      (A.pl ℓ).T.rel (CoreArithmeticNs170.Sub.coreArithmeticDef_34 fun v => A.IsPolynomialRingsExistsPred102 ℓ (𝔟.mvpoly_poly_ideal_eq_zero_lem_10 (F.E.g v) b))
          ((A.IsPolynomialRingsExistsPred102 ℓ (𝔟.b e)).map (F.matrixDef_334 b e) ⊔
            CoreArithmeticNs170.Sub.coreArithmeticDef_34 fun v => (A.IsPolynomialRingsExistsPred102 ℓ (𝔟.mvpoly_poly_ideal_eq_zero_lem_10 (F.E.g v) b)).map
              (matrixCoeffDef_6 (((F.polyProdDef_6 v).comp (Polynomial.X + Polynomial.C (F.node v))) ^ i) b b)) ≤
        ENNReal.ofReal (𝔟.artinGaloisDef_56 * ((b : ℝ) ^ 2 / 2) * ∑ v, (padicValInt ℓ (F.matrix_linear_eq_lem_10600 v) : ℝ)) +
          ENNReal.ofReal (∑ v, F.padicValMatrixPrimeDef ℓ v * AnalyticZeroFree.nat_deg_exists_lem ℓ 𝔟 (F.node v : ZMod ℓ) b) + ENNReal.ofReal ε := by
  classical
  have hρ : 0 ≤ 𝔟.artinGaloisDef_56 := convex_measure_le_lem_1960 h_eq_hyp_258
  have h_step_hyp_44916 : ∀ m, 0 ≤ F.padicValMatrixPrimeDef ℓ m := fun m => by unfold WittSubspaceNs1028.padicValMatrixPrimeDef; positivity
  have h_step_hyp_30152 : ∀ m : Fin k, 0 ≤ AnalyticZeroFree.nat_deg_exists_lem ℓ 𝔟 (F.node m : ZMod ℓ) b := fun m => AnalyticZeroFree.val_eq_zero_lem_16 ℓ h_eq_hyp_258 _ _
  choose f' c hc0 h_exp_le_hyp_16 hqf using fun m => padic_val_coeff_ne_zero_of_prime_lem F ℓ matrix_linear_eq_lem_7622 hi m
  have hk : 0 < k := by have := F.two_le; omega
  have hS0 : 0 < ∑ m, (F.padicValMatrixPrimeDef ℓ m + 1) :=
    Finset.sum_pos (fun m _ => by linarith [h_step_hyp_44916 m]) ⟨⟨0, hk⟩, Finset.mem_univ _⟩
  obtain ⟨δ, hδ, h_le_hyp_6056⟩ : ∃ δ : ℝ, 0 < δ ∧ δ * ∑ m, (F.padicValMatrixPrimeDef ℓ m + 1) = ε :=
    ⟨ε / ∑ m, (F.padicValMatrixPrimeDef ℓ m + 1), div_pos hε hS0, div_mul_cancel₀ ε hS0.ne'⟩
  have matrix_linear_eq_of_mvpoly_poly_lem_12 : ∀ᶠ e' in Filter.atTop, ∀ m : Fin k,
      b * 𝔟.artinGaloisDef_56 - AnalyticZeroFree.nat_deg_exists_lem ℓ 𝔟 (F.node m : ZMod ℓ) b - δ < (A.pl ℓ).T.artinGaloisDef_56 (primeDef_230 F ℓ 𝔟 b e' m) :=
    Filter.eventually_all.2 fun m =>
      (tendsto_zmod_eq_of_prime_lem F ℓ h_eq_hyp_258 b m).eventually (lt_mem_nhds (by linarith))
  obtain ⟨E, hE⟩ := Filter.eventually_atTop.1 matrix_linear_eq_of_mvpoly_poly_lem_12
  have h_step_hyp_336 := hE E le_rfl
  refine ⟨E + k * b, ?_⟩
  have hJC : ∀ v, primePrimeDef_34 F ℓ 𝔟 b v ∈ (A.pl ℓ).T.C (Fin b) := fun v => (A.prop_fld_224 ℓ _).1.1
  have hB : primePrimeDef_6 F ℓ 𝔟 b (E + k * b) ⊔ IsAbsExistsPred384 F ℓ 𝔟 b i ∈ (A.pl ℓ).T.C (Fin b × Fin k) :=
    ((A.pl ℓ).T.C _).supClosed ((A.pl ℓ).T.matrix_mem_fld_2 _ _ (A.prop_fld_224 ℓ _).1.1)
      (matrix_linear_mem_lem_1050 _ _ fun v => (A.pl ℓ).T.matrix_mem_fld_2 _ _ (hJC v))
  have h_le_hyp_8136 := sup_le (core_arithmetic_le_of_prime_lem_72 F ℓ 𝔟 b (E + k * b)) (core_arithmetic_le_of_prime_lem_96 F ℓ 𝔟 b i)
  have hsplit := sum_le_lem_748 (A.pl ℓ).T (primePrimeDef_34 F ℓ 𝔟 b) hJC hB h_le_hyp_8136 _
    (fun m => core_arithmetic_le_of_prime_lem_74 F ℓ 𝔟 matrix_linear_eq_lem_7622 (e' := E) (e := E + k * b) le_rfl m)
  have coreArithmeticDef_2740 : ∀ m : Fin k, (A.pl ℓ).T.rel (primePrimeDef_34 F ℓ 𝔟 b m)
      ((primeDef_230 F ℓ 𝔟 b E m ⊔ (primePrimeDef_34 F ℓ 𝔟 b m).map (matrixCoeffDef_6 (IsPolyProdLtPred F b i m) b b)).map
        (matrixCoeffDef_6 (IsPolyProdLtPred2 F b m) b b)) ≤
      ENNReal.ofReal (padicValInt ℓ ((IsPolyProdLtPred2 F b m).coeff 0) * (b * 𝔟.artinGaloisDef_56)) +
        ENNReal.ofReal (F.padicValMatrixPrimeDef ℓ m * (AnalyticZeroFree.nat_deg_exists_lem ℓ 𝔟 (F.node m : ZMod ℓ) b + δ)) := by
    intro m
    refine (padic_val_coeff_le_of_prime_lem F ℓ h_eq_hyp_258 m ((A.pl ℓ).T.matrix_mem_fld_2 _ _ (A.prop_fld_224 ℓ _).1.1)
      (core_arithmetic_le_of_prime_lem_56 F ℓ 𝔟 b E m) (IsPolyProdLtPred2 F b m) (IsPolyProdLtPred F b i m) (f' m) (padic_val_prime_coeff_ne_zero_lem F b m)
      (hc0 m) (hqf m)).trans (add_le_add le_rfl ?_)
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    refine ENNReal.ofReal_le_ofReal ?_
    have h1 := h_step_hyp_336 m
    have h3 : 0 ≤ AnalyticZeroFree.nat_deg_exists_lem ℓ 𝔟 (F.node m : ZMod ℓ) b + δ := by linarith [h_step_hyp_30152 m]
    calc ((padicValInt ℓ (c m) : ℕ) : ℝ) * (b * 𝔟.artinGaloisDef_56 - (A.pl ℓ).T.artinGaloisDef_56 (primeDef_230 F ℓ 𝔟 b E m))
        ≤ ((padicValInt ℓ (c m) : ℕ) : ℝ) * (AnalyticZeroFree.nat_deg_exists_lem ℓ 𝔟 (F.node m : ZMod ℓ) b + δ) :=
          mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)
      _ ≤ F.padicValMatrixPrimeDef ℓ m * (AnalyticZeroFree.nat_deg_exists_lem ℓ 𝔟 (F.node m : ZMod ℓ) b + δ) :=
          mul_le_mul_of_nonneg_right (h_exp_le_hyp_16 m) h3
  have h_step_hyp_44948 : ∑ m, (padicValInt ℓ ((IsPolyProdLtPred2 F b m).coeff 0) : ℝ) * (b * 𝔟.artinGaloisDef_56) =
      𝔟.artinGaloisDef_56 * ((b : ℝ) ^ 2 / 2) * ∑ v, (padicValInt ℓ (F.matrix_linear_eq_lem_10600 v) : ℝ) := by
    rw [← Finset.sum_mul, padic_val_coeff_eq_of_prime_lem F ℓ b]
    ring
  have h_eq_hyp_1790 : ∑ m, F.padicValMatrixPrimeDef ℓ m * (AnalyticZeroFree.nat_deg_exists_lem ℓ 𝔟 (F.node m : ZMod ℓ) b + δ) ≤
      (∑ v, F.padicValMatrixPrimeDef ℓ v * AnalyticZeroFree.nat_deg_exists_lem ℓ 𝔟 (F.node v : ZMod ℓ) b) + ε := by
    have hle : δ * ∑ m, F.padicValMatrixPrimeDef ℓ m ≤ ε := by
      rw [← h_le_hyp_6056]
      exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun m _ => by linarith) hδ.le
    have heq : ∑ m, F.padicValMatrixPrimeDef ℓ m * (AnalyticZeroFree.nat_deg_exists_lem ℓ 𝔟 (F.node m : ZMod ℓ) b + δ) =
        (∑ v, F.padicValMatrixPrimeDef ℓ v * AnalyticZeroFree.nat_deg_exists_lem ℓ 𝔟 (F.node v : ZMod ℓ) b) + δ * ∑ m, F.padicValMatrixPrimeDef ℓ m := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun m _ => by ring
    linarith
  show (A.pl ℓ).T.rel (CoreArithmeticNs170.Sub.coreArithmeticDef_34 (primePrimeDef_34 F ℓ 𝔟 b)) (primePrimeDef_6 F ℓ 𝔟 b (E + k * b) ⊔ IsAbsExistsPred384 F ℓ 𝔟 b i) ≤ _
  refine (hsplit.trans (Finset.sum_le_sum fun m _ => coreArithmeticDef_2740 m)).trans ?_
  rw [Finset.sum_add_distrib,
    ← ENNReal.ofReal_sum_of_nonneg (fun m _ => mul_nonneg (Nat.cast_nonneg _)
      (mul_nonneg (Nat.cast_nonneg _) hρ)),
    ← ENNReal.ofReal_sum_of_nonneg (fun m _ => mul_nonneg (h_step_hyp_44916 m) (by linarith [h_step_hyp_30152 m])),
    h_step_hyp_44948, add_assoc]
  exact add_le_add le_rfl ((ENNReal.ofReal_le_ofReal h_eq_hyp_1790).trans ENNReal.ofReal_add_le)

end ArtinDedekindLSeries.CoreArithmeticNs1810.WittSubspaceNs428
