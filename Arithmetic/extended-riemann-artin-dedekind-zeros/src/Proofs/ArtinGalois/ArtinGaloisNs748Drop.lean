module

public import Proofs.ArtinGalois.ArtinGaloisNs748AbsExistsPred58
public import Proofs.CoreArithmetic.CoreArithmeticNs2400CoreArithmeticEq
public import Proofs.ArtinGalois.CoreArithmeticNs2400ArtinGalois1894

@[expose] public section

noncomputable section

namespace ArtinDedekindLSeries.ArtinGaloisNs748

open PlacedTensorLiouville PlacedTensorLiouville.CoreArithmeticNs3666 PlacedTensorLiouville.MatrixLinearNs370 AnalyticZeroFree.Field ArtinDedekindLSeries.ArtinGaloisNs748.Closed2
open scoped NNReal NumberField

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {h : ConvexMeasureReductionNs L} {p : CoreArithmeticNs226 L} {ι : Type}
  {ℓ : ι → h.W.M.F × h.W.M.F} {A : ℝ≥0} {ρ o : ℝ}

namespace ConvexMeasureNs30

theorem drop (U : ConvexMeasureNs30 h p ℓ A ρ o) {γ : ℝ}
    (hγ : 2 * (U.r' + 1) * √(U.e + 2 * U.κ) + U.κ + U.r' * √(2 * (U.e + U.κ)) +
      A * U.θ * (10 * ρ + 5 * U.θ) ≤ A * γ) :
    ∀ y u : h.W.M.F, (y, u) ∈ AbsVariant h.toExt ℓ o → ∀ z w : h.W.M.F, ConvexMeasurePermNs h.toExt ρ z →
      ConvexMeasurePermNs h.toExt ρ w → CoreArithmeticNs1634 h.toExt {u} {z, w} →
        |U.s.prodDef_4.b z (U.s.prodDef_4.nu_2 (A • (u ⊞₂ w))) - U.s.prodDef_4.b z (U.s.prodDef_4.nu_2 (A • w))| ≤ A * γ := by
  intro y u h_step_hyp_306 z w hz hw hap
  obtain ⟨i, u₁, z₁, w₁, J, matrix_eq_zero_lem_168, hzJ, h_ideal_hyp_148, hu₁, hz₁, hw₁, hnz, h_step_hyp_41738, hdu, h_eq_hyp_2426, heq⟩ :=
    CoreArithmeticNs2400.artin_galois_eq_lem_5160 U h_step_hyp_306 hz hw hap
  obtain ⟨z₂, h_step_hyp_55028, h_step_hyp_55142, h_step_hyp_20526, h_norm_lt_hyp_44⟩ := convex_measure_exists_lem_492 h.toExt hz₁ hzJ U.val_fld_6056
  obtain ⟨w₂, h_step_hyp_56126, h_step_hyp_19488, h_step_hyp_43766, h_deg_hyp_22⟩ := convex_measure_exists_lem_492 h.toExt hw₁ h_ideal_hyp_148 U.val_fld_6056
  have hρ : 0 ≤ ρ := (CoreArithmeticNs3666.convex_measure_eq_zero_lem_728 _).trans hnz
  have hθ : 0 ≤ U.θ := U.val_fld_6056.le
  have hA : (1 : ℝ) ≤ A := by exact_mod_cast U.ideal_prime_card_le_lem_2
  have h_eq_hyp_76 := U.core_arithmetic_le_lem_2526
  have hmono : ρ + U.θ ≤ A * (ρ + U.θ) := le_mul_of_one_le_left (by linarith) hA
  have h_le_hyp_13178 : norm_integral_eq_of_measurable_lem z₂ ≤ ρ + U.θ := by
    have := dist_triangle z₂ z₁ 0
    rw [dist_comm] at h_norm_lt_hyp_44
    change dist z₁ 0 ≤ ρ at hnz
    change dist z₂ 0 ≤ ρ + U.θ
    linarith
  have h_le_hyp_3376 : norm_integral_eq_of_measurable_lem w₂ ≤ ρ + U.θ := by
    have := dist_triangle w₂ w₁ 0
    rw [dist_comm] at h_deg_hyp_22
    change dist w₁ 0 ≤ ρ at h_step_hyp_41738
    change dist w₂ 0 ≤ ρ + U.θ
    linarith
  have h_mem_hyp_3482 : z₂ ∈ IsAbsExistsPred58 h.toExt U.r' := ⟨h_step_hyp_55028, h_step_hyp_55142, by linarith, J, matrix_eq_zero_lem_168, h_step_hyp_20526⟩
  have h_mem_hyp_2688 : A • w₂ ∈ IsAbsExistsPred58 h.toExt U.r' := by
    obtain ⟨a, ha⟩ := h_step_hyp_19488
    refine ⟨CoreArithmeticNs3676.core_arithmetic_le_lem_5044 h_step_hyp_56126 A, ⟨A * a, ha.smul A⟩, ?_, J, matrix_eq_zero_lem_168, CoreArithmeticNs2400.artin_galois_prop_lem_1894 A h_step_hyp_43766⟩
    rw [CoreArithmeticNs3666.convex_measure_eq_lem_6884]
    exact (mul_le_mul_of_nonneg_left h_le_hyp_3376 A.2).trans h_eq_hyp_76
  have h_ne_zero_hyp_810 : IsCardLePred12 ((injDef_80 h.toExt).φ (U.val_fld_2370 i).2) := by
    obtain ⟨h_exists_hyp_348, -⟩ := U.IsCoreArithmeticMemPred22
    have h0 : IsCardLePred12 (A • (injDef_80 h.toExt).φ (U.val_fld_2370 i).2) := (h_exists_hyp_348 _ (U.mem i).2.1).1
    unfold IsCardLePred12 at h0 ⊢
    rw [FilteredRingGrading.integral_le_lem_12] at h0
    exact (mul_eq_zero.1 h0).resolve_left (ne_of_gt (show (0 : ℝ) < A by linarith))
  have key := CoreArithmeticNs2400.core_arithmetic_prop_lem_506 (TensorLiouvilleNs6.coreArithmeticDef_1344 (h.core_arithmetic_eq_lem_17920 p)) U.s.artin_galois_mem_lem_414 U.schemes_curves_eq_lem_248 U.IsCoreArithmeticMemPred22 U.adm
    (U.mem i).2.1 h_ne_zero_hyp_810 hu₁ hz₁ hw₁ h_mem_hyp_3482 h_step_hyp_56126 h_mem_hyp_2688 hdu h_norm_lt_hyp_44 h_deg_hyp_22 h_eq_hyp_2426 hnz h_step_hyp_41738 U.tot_deg_le_lem_36 U.prop_fld_2326
  rw [heq]
  have schemes_curves_eq_lem_3492 : A * U.θ * (6 * ρ + 4 * U.θ) ≤ A * U.θ * (10 * ρ + 5 * U.θ) :=
    mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg A.2 hθ)
  linarith

end ConvexMeasureNs30

end ArtinDedekindLSeries.ArtinGaloisNs748
