import Proofs.MatrixLinear.CoreArithmeticNs3214MatrixLinearNs696
import Proofs.MatrixLinear.SchemesCurvesNs650AbelianHeights260
set_option autoImplicit false

open Filter Topology
open scoped InnerProductSpace
namespace ProjectiveVarieties.CoreArithmeticNs3214

theorem core_arithmetic_eq_lem_12046 : IsMatrixLinearMemPred6 → IsMatrixLinearIffPred2 → IsFinrankNormExistsPred2 := by
  intro matrix_linear_eq_lem_7212 sl S _ _ P hP
  obtain ⟨k, e1, e2, -, -, -, -, -, -, -, -, -, -, -, -, -, nn⟩ := matrix_linear_eq_lem_7212 S P hP.1
  have st := (sl S P hP).1
  obtain ⟨J, matrix_eq_zero_lem_168⟩ := hP.2
  have ad : ∀ u v, ⟪P.d u, v⟫_ℂ = ⟪u, P.d' v⟫_ℂ := fun u v => by
    rw [e1, e2, LinearMap.add_apply, LinearMap.add_apply, inner_add_left, inner_add_right, k.adj u v, k.val_fld_26 u v]
  have core_arithmetic_le_lem_4580 : ∀ u v, ⟪P.d' u, v⟫_ℂ = ⟪u, P.d v⟫_ℂ := fun u v => by rw [← inner_conj_symm, ← ad v u, inner_conj_symm]
  obtain ⟨n, A, R, hA, hR, e⟩ := (matrix_eq_zero_lem_168.homotopy (1 / 4) (by norm_num)).exists
  obtain ⟨m, F, hF⟩ := matrix_eq_zero_lem_168.compact n (1 / 4) (by norm_num)
  refine SchemesCurvesNs650.abelian_heights_eq_lem_3072 (P.d + P.d') (fun u v => ?_) P.ConvexMeasureNs1628 (fun u => (st u).2.2.2) (fun u hu => ?_) F fun s =>
    SchemesCurvesNs650.norm_le_lem_740 ad hA hR (e s) (hF s) (nn s).1 (norm_nonneg _) (norm_nonneg _)
  · rw [LinearMap.add_apply, LinearMap.add_apply, inner_add_left, inner_add_right, ad, core_arithmetic_le_lem_4580, add_comm]
  · obtain ⟨s, s1, s2⟩ := (st u).1.1 hu
    have := ((s2 P.derivDef_8 (by simp)).add (s2 P.IsPolynomialRingsExistsPred102 (by simp))).add ((s2 P.matrixLinearDef_1004 (by simp)).add (s2 P.matrixLinearDef_476 (by simp)))
    rw [add_zero, add_zero] at this
    refine ⟨s, s1, this.congr fun j => ?_⟩
    exact (congrArg₂ (· + ·) (LinearMap.congr_fun e1 (s j)) (LinearMap.congr_fun e2 (s j))).symm

end ProjectiveVarieties.CoreArithmeticNs3214
