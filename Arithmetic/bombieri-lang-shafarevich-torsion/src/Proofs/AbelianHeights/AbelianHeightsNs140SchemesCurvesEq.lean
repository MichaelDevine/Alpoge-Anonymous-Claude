import Proofs.CoreArithmetic.PolynomialRingsNs1366MatrixIff8
import Proofs.AbelianHeights.AbelianHeightsNs4AbelianHeightsEqPart2
import Proofs.CoreArithmetic.AbelianSettingComputableEq
import Proofs.CoreArithmetic.CoreArithmeticNs2522MatrixExists182
import Proofs.SchemesCurves.CoreArithmeticNs2522SchemesCurvesExists
import Proofs.SchemesCurves.CoreArithmeticNs2522SchemesCurvesExistsPart5

namespace CoreArithmeticNs2522.AbelianHeightsNs4.AbelianHeightsNs140

open CoreArithmeticNs1168.K PolynomialRingsNs410 Matrix SchemesCurvesGaloisNs4 NumberField Height Module CategoryTheory AlgebraicGeometry PolynomialRingsNs1366 Filter MonObj
open AbelianSetting (Ground AbelianVariety)
open AbelianSetting.AbelianVariety

variable {K : Ground} {A : AbelianVariety K} {m : ℕ}

theorem schemes_curves_eq_lem_1968 [NumberField K] (A : AbelianVariety K) : ∃ m, Nonempty (A.WittSubspaceNs1084 m) := by
  have : Algebra.IsAlgebraic ℚ AlgebraicNumbers := AlgebraicClosure.isAlgebraic ℚ
  obtain ⟨ε⟩ : Nonempty (AlgebraicNumbers →+* ℂ) := ⟨(IsAlgClosed.lift : AlgebraicNumbers →ₐ[ℚ] ℂ).toRingHom⟩
  obtain ⟨k, h⟩ := schemes_curves_eq_lem_1878.2 K A.coreArithmeticDef_1620.abelianHeightsDef_818 ε
  obtain ⟨m, ⟨X⟩⟩ := h 16 (by decide) dvd_rfl
  exact ⟨m, ⟨⟨X.artin_galois_iff_of_mvpoly_poly_lem_72.1, X.artin_galois_iff_of_mvpoly_poly_lem_72.2, X.artin_galois_iff_of_mvpoly_poly_lem_72.3, X.artin_galois_iff_of_mvpoly_poly_lem_72.4, X.artin_galois_iff_of_mvpoly_poly_lem_72.5, X.artin_galois_iff_of_mvpoly_poly_lem_72.6, X.artin_galois_iff_of_mvpoly_poly_lem_72.7, X.artin_galois_iff_of_mvpoly_poly_lem_72.8⟩⟩⟩

theorem abelian_heights_subset_lem_8 (P : A.WittSubspaceNs60) : abelianHeightsDef_8 P ⊆ submoduleDef_120 P := by
  rintro _ ⟨j, rfl⟩
  have := A.proper
  have := A.integral
  have : IsCommMonObj A.toGrp.X := isCommMonObj_of_isProper_of_geometricallyIntegral A.X
  refine ⟨(𝟙 A.toGrp) ^ j, ?_⟩
  show P ≫ ((𝟙 A.toGrp) ^ j).hom.hom = P ^ j
  rw [Grp.Hom.hom_hom_zpow, GrpObj.comp_zpow]
  rfl

def artinGaloisDef_50 (X : A.WittSubspaceNs1084 m) : SchemesCurvesNs6 A.X (Fin m) := ⟨X.1, X.2, X.3, X.4, X.5, X.6, X.7, X.8⟩

theorem abelian_heights_ne_zero_lem_80 {X : A.WittSubspaceNs1084 m} {P : A.WittSubspaceNs60} {y y' : Fin m → K}
    (hy : X.IsAbelianHeightsExistsPred134 P y) (hy' : X.IsAbelianHeightsExistsPred134 P y') : ∃ c : K, c ≠ 0 ∧ y = c • y' := by
  obtain ⟨j, h₁, h₂, h₃⟩ := hy'
  obtain ⟨i, g₁, g₂, g₃⟩ := hy
  have core_arithmetic_mem_lem_676 : (artinGaloisDef_50 X).ArtinGaloisNs1958 P.left y := ⟨i, g₁, g₂.isUnit, g₃⟩
  obtain ⟨u, e⟩ := SchemesCurvesNs6.ArtinGaloisNs1958.artin_galois_eq_lem_7100 (artinGaloisDef_50 X) core_arithmetic_mem_lem_676 j
  have unit := u.1 h₁
  refine ⟨y j / y' j, div_ne_zero unit.ne_zero h₂, funext fun l => ?_⟩
  rw [e unit l, Pi.smul_apply, smul_eq_mul, h₃ l, div_mul_eq_mul_div, mul_div_assoc, mul_div_cancel_left₀ _ h₂]
  rfl

theorem abelian_heights_exists_lem_48 (X : A.WittSubspaceNs1084 m) (P : A.WittSubspaceNs60) : ∃ y, X.IsAbelianHeightsExistsPred134 P y := by
  obtain ⟨y, j, h₁, h₂, h₃⟩ := (artinGaloisDef_50 X).schemes_curves_exists_lem_120 P.left
  exact ⟨y, j, h₁, h₂.ne_zero, h₃⟩

theorem log_height_finrank_eq_lem_56 [NumberField K] (X : A.WittSubspaceNs1084 m) {P : A.WittSubspaceNs60} {y : Fin m → K}
    (hy : X.IsAbelianHeightsExistsPred134 P y) : X.height_2 P = logHeight y / finrank ℚ K := by
  have : {t | ∃ y', X.IsAbelianHeightsExistsPred134 P y' ∧ t = logHeight y' / finrank ℚ K} = {logHeight y / finrank ℚ K} := by
    ext t
    constructor
    · rintro ⟨y', hy', rfl⟩
      obtain ⟨c, c₀, rfl⟩ := abelian_heights_ne_zero_lem_80 hy' hy
      rw [Set.mem_singleton_iff, logHeight_smul_eq_logHeight _ c₀]
    · rintro rfl
      exact ⟨y, hy, rfl⟩
  rw [WittSubspaceNs1084.height_2, this, csInf_singleton]

theorem core_arithmetic_eq_lem_9504 : AbelianSetting.CoreArithmeticNs1458 1 fun A => ∃ P : A.WittSubspaceNs60, IsDense (abelianHeightsDef_8 P) := by
  obtain ⟨K, _, A, σ, m, X, P, hP⟩ := schemes_curves_dvd_lem_18 16 (by decide) dvd_rfl
  refine ⟨K, ‹_›, ⟨Grp.mk A.X, A.proper, A.integral⟩, X.dim_eq, P.hom, fun O hO => ?_⟩
  obtain ⟨j, hj⟩ := hP O hO
  refine ⟨_, ⟨(j : ℤ), rfl⟩, ?_⟩
  show ⊤ ≤ (P.hom ^ (j : ℤ)).left ⁻¹ᵁ O
  rw [zpow_natCast]
  exact hj

end CoreArithmeticNs2522.AbelianHeightsNs4.AbelianHeightsNs140
