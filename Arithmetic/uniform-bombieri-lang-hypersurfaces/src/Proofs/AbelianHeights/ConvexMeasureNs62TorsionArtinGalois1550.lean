module
public import Proofs.AbelianHeights.ConvexMeasureNs62Sum532
public import Proofs.AbelianHeights.CorollariesZmodEq778
import Proofs.PolynomialRings.CorollariesStablePolynomialRings750
import Proofs.AbelianHeights.CorollariesNonsingularComplexAnalyticEq
import Proofs.ZetaLSeries.CorollariesZetaLseriesEq
import Proofs.ComplexAnalytic.CorollariesComplexAnalyticEq
import Proofs.AbelianHeights.CorollariesAbelianHeightsEqPart43

@[expose] public section

namespace Corollaries.ConvexMeasureNs62

open AbcStatement IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix Polynomial
open scoped MatrixGroups Classical NNReal

section Torsion

open WeierstrassCurve WeierstrassCurve.Affine

private noncomputable def artinGaloisDef_1550 {W : WeierstrassCurve ℂ} : W.toAffine.Point → ℂ
  | 0 => 0
  | .some x _ _ => x

private noncomputable def artinGaloisDef_428 {W : WeierstrassCurve ℂ} : W.toAffine.Point → ℂ
  | 0 => 0
  | .some _ y _ => y

private def abelianHeightsDef_20 {F : Type} [Field F] (a b : F) : WeierstrassCurve F :=
  ⟨0, 0, 0, -(a / 4), -(b / 4)⟩

private lemma abelian_heights_eq_lem_1716 {F : Type} [Field F] (σ : F →+* ℂ) (a b : F) :
    (abelianHeightsDef_20 a b).map σ = abelianHeightsDef_20 (σ a) (σ b) := by
  ext <;> simp [abelianHeightsDef_20, map_div₀, map_ofNat]

private lemma abelian_heights_prop_lem_324 (M : PeriodPair) :
    IsAbelianHeightsEqPred336 (abelianHeightsDef_20 M.g₂ M.g₃) M := by
  refine ⟨?_, ?_⟩ <;> simp only [abelianHeightsDef_20, c₄, c₆, b₂, b₄, b₆] <;> ring

end Torsion

open WeierstrassCurve WeierstrassCurve.Affine in
theorem deriv_exists_of_prime_spectrum_lem {L : Type} [Field L] [NumberField L] (ι : L →+* ℂ)
    (w : HeightOneSpectrum (𝓞 L)) (M : PeriodPair) (hg₂ : IsAlgebraic ℚ M.g₂)
    (hg₃ : IsAlgebraic ℚ M.g₃) {m : ℕ} (hm : 0 < m) :
    ∃ (K : Subfield ℂ) (hK : ∀ x : L, ι x ∈ K) (v : Valuation K ℝ≥0), IsPrimeSpectrumPropPred2 ι w K hK v ∧
      M.g₂ ∈ K ∧ M.g₃ ∈ K ∧ ∀ z, (m : ℂ) * z ∈ M.lattice → z ∉ M.lattice →
        M.weierstrassP z ∈ K ∧ M.derivWeierstrassP z ∈ K := by
  have hF := deriv_eq_lem_500
  set E := IntermediateField.adjoin ℚ ({M.g₂, M.g₃} : Set ℂ)
  have : FiniteDimensional ℚ E := IntermediateField.finiteDimensional_adjoin (by
    rintro s (rfl | rfl)
    exacts [hg₂.isIntegral, hg₃.isIntegral])
  have : NumberField E := ⟨⟩
  let a : E := ⟨M.g₂, IntermediateField.subset_adjoin ℚ _ (by simp)⟩
  let b : E := ⟨M.g₃, IntermediateField.subset_adjoin ℚ _ (by simp)⟩
  let σ : E →+* ℂ := E.val.toRingHom
  set C := (abelianHeightsDef_20 a b).map σ with h_step_hyp_33144
  have h_step_hyp_50554 : C = abelianHeightsDef_20 M.g₂ M.g₃ := abelian_heights_eq_lem_1716 σ a b
  have hL : IsAbelianHeightsEqPred336 C M := h_step_hyp_50554 ▸ abelian_heights_prop_lem_324 M
  have hΔ : (abelianHeightsDef_20 a b).Δ ≠ 0 := by
    intro h
    apply ((abelian_heights_eq_lem_2432 hF) M).1
    have hC : C.Δ = 0 := by rw [h_step_hyp_33144, WeierstrassCurve.map_Δ, h, map_zero]
    rw [abelianHeightsDef_48, hL.1, hL.2, ← hC]
    linear_combination -C.c_relation / 1728
  set T := {P : C.toAffine.Point | m • P = 0}
  have hT : T.Finite := abs_eq_zero_lem_276 hF hL hm
  have h_step_hyp_35408 : ∀ P ∈ T, IsAlgebraic ℚ (artinGaloisDef_1550 P) ∧ IsAlgebraic ℚ (artinGaloisDef_428 P) := by
    rintro (_ | ⟨x, y, h⟩) hP
    · exact ⟨isAlgebraic_zero, isAlgebraic_zero⟩
    · exact polynomial_rings_prop_lem_482 zeta_lseries_eq_lem_36 hF (abelianHeightsDef_20 a b) σ hΔ hm h hP
  set S := artinGaloisDef_1550 '' T ∪ artinGaloisDef_428 '' T ∪ {M.g₂, M.g₃}
  have hS : S.Finite := ((hT.image _).union (hT.image _)).union (by simp)
  have h_sum_hyp_320 : ∀ s ∈ S, IsAlgebraic ℚ s := by
    rintro s ((⟨P, hP, rfl⟩ | ⟨P, hP, rfl⟩) | (rfl | rfl))
    exacts [(h_step_hyp_35408 P hP).1, (h_step_hyp_35408 P hP).2, hg₂, hg₃]
  obtain ⟨K, hK, v, hSK, schemes_curves_eq_lem_3492⟩ := abelian_heights_exists_of_prime_spectrum_lem_4 ι w S hS h_sum_hyp_320
  refine ⟨K, hK, v, schemes_curves_eq_lem_3492, hSK (by simp [S]), hSK (by simp [S]), fun z h_norm_le_hyp_160 hz => ?_⟩
  obtain ⟨h, hP⟩ := abelian_heights_eq_lem_882 hF hL hz
  have h_step_hyp_50318 : matrixMatrixDef_236 C M z ∈ T := by
    change m • matrixMatrixDef_236 C M z = 0
    rw [← show abelianHeightsDef_606 hF hL z = matrixMatrixDef_236 C M z from rfl, ← map_nsmul, nsmul_eq_mul]
    exact (abelian_heights_iff_lem_158 hF hL _).2 h_norm_le_hyp_160
  have hx : artinGaloisDef_1550 (matrixMatrixDef_236 C M z) = M.weierstrassP z := by
    rw [hP]
    change abelianHeightsDef_220 C M z = _
    rw [abelianHeightsDef_220, h_step_hyp_50554]
    simp [abelianHeightsDef_20, b₂]
  have hy : 2 * artinGaloisDef_428 (matrixMatrixDef_236 C M z) = M.derivWeierstrassP z := by
    rw [hP]
    change 2 * derivDef_62 C M z = _
    rw [derivDef_62, h_step_hyp_50554]
    simp [abelianHeightsDef_20]
    ring
  refine ⟨hx ▸ hSK (Or.inl (Or.inl ⟨_, h_step_hyp_50318, rfl⟩)), hy ▸ K.mul_mem (ofNat_mem K 2) ?_⟩
  exact hSK (Or.inl (Or.inr ⟨_, h_step_hyp_50318, rfl⟩))

end Corollaries.ConvexMeasureNs62
