import Mathlib
import Proofs.ArtinGalois.GArtinGalois778
import Proofs.MatrixLinear.MatrixLinearNs1378CoreArithmeticNs180
import Proofs.MatrixLinear.AbelianHeightsNs220RiemannZetaNe
import Proofs.PolynomialRings.PolynomialRingsNs1476LogSqrtSum

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace PolynomialRingsNs360.G.AbelianHeightsNs202

noncomputable section

theorem artin_galois_eq_lem_4986 (l : ℂ) :
    (AbelianHeightsNs446.CoreArithmeticNs2748 l).c₄ = 16 * (l ^ 2 - l + 1) ∧ (AbelianHeightsNs446.CoreArithmeticNs2748 l).Δ = 16 * l ^ 2 * (l - 1) ^ 2 := by
  constructor
  · simp only [WeierstrassCurve.c₄, WeierstrassCurve.b₂, WeierstrassCurve.b₄, AbelianHeightsNs446.CoreArithmeticNs2748, AbelianHeightsNs446.polynomial_rings_le_lem_2]
    ring
  · simp only [WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆,
      WeierstrassCurve.b₈, AbelianHeightsNs446.CoreArithmeticNs2748, AbelianHeightsNs446.polynomial_rings_le_lem_2]
    ring

open Polynomial in
theorem artin_galois_eq_lem_1528 : PolynomialRingsNs360.G.IsFinrankExistsPred156 := by
  intro F hF x hx
  set polynomial_rings_eq_lem_7034 : F := ⟨x, hx⟩ with hxF
  set P : F[X] := C 256 * (X ^ 2 - X + 1) ^ 3 - C polynomial_rings_eq_lem_7034 * (X ^ 4 - 2 * X ^ 3 + X ^ 2) with hP
  set Q : ℂ[X] := C 256 * (X ^ 2 - X + 1) ^ 3 - C x * (X ^ 4 - 2 * X ^ 3 + X ^ 2) with hQ
  have hPQ : P.map (algebraMap F ℂ) = Q := by
    simp [hP, hQ, hxF]
    left
    rfl
  have IsPolyCoeffNatDegLePred6 : Q.natDegree = 6 := by rw [hQ]; compute_degree!
  have h_ne_zero_hyp_604 : Q ≠ 0 := by
    intro h; rw [h] at IsPolyCoeffNatDegLePred6; simp at IsPolyCoeffNatDegLePred6
  have h_step_hyp_19510 : Q.degree ≠ 0 := by
    rw [degree_eq_natDegree h_ne_zero_hyp_604, IsPolyCoeffNatDegLePred6]; decide
  obtain ⟨l, hl⟩ := IsAlgClosed.exists_root Q h_step_hyp_19510
  have hl' : 256 * (l ^ 2 - l + 1) ^ 3 - x * (l ^ 4 - 2 * l ^ 3 + l ^ 2) = 0 := by
    simpa [hQ, IsRoot] using hl
  have h_ne_zero_hyp_608 : l ≠ 0 := by
    rintro rfl; norm_num at hl'
  have val_fld_1682 : l ≠ 1 := by
    rintro rfl; norm_num at hl'
  have hP0 : P ≠ 0 := by
    intro h; apply h_ne_zero_hyp_604; rw [← hPQ, h, Polynomial.map_zero]
  have h_step_hyp_23690 : aeval l P = 0 := by
    rw [aeval_def, eval₂_eq_eval_map, hPQ]; exact hl
  have hint : IsIntegral F l := (IsAlgebraic.isIntegral ⟨P, hP0, h_step_hyp_23690⟩)
  have hPdeg : P.natDegree ≤ 6 := by rw [hP]; compute_degree
  have hfr : Module.finrank F (IntermediateField.adjoin F {l}) ≤ 6 := by
    rw [IntermediateField.adjoin.finrank hint]
    exact (natDegree_le_natDegree (minpoly.degree_le_of_ne_zero F l hP0 h_step_hyp_23690)).trans hPdeg
  have h_finrank_le_hyp_114 : 0 < Module.finrank F (IntermediateField.adjoin F {l}) := by
    have : FiniteDimensional F (IntermediateField.adjoin F {l}) :=
      IntermediateField.adjoin.finiteDimensional hint
    exact Module.finrank_pos
  have hF0 : 0 < Module.finrank ℚ F := Module.finrank_pos
  have h_step_hyp_6498 : Module.finrank ℚ ((IntermediateField.adjoin F {l}).restrictScalars ℚ) =
      Module.finrank ℚ F * Module.finrank F (IntermediateField.adjoin F {l}) := by
    rw [Module.finrank_mul_finrank ℚ F (IntermediateField.adjoin F {l})]
    rfl
  refine ⟨l, h_ne_zero_hyp_608, val_fld_1682, ?_, (IntermediateField.adjoin F {l}).restrictScalars ℚ, ?_, ?_, ?_, ?_⟩
  · obtain ⟨h4, hD⟩ := artin_galois_eq_lem_4986 l
    rw [h4, hD]
    have coeff_ne_zero_of_val_lem : 16 * l ^ 2 * (l - 1) ^ 2 ≠ 0 := by
      have : l - 1 ≠ 0 := sub_ne_zero.2 val_fld_1682
      exact mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero _ h_ne_zero_hyp_608)) (pow_ne_zero _ this)
    rw [div_eq_iff coeff_ne_zero_of_val_lem]
    linear_combination 16 * hl'
  · intro y hy
    rw [IntermediateField.mem_restrictScalars]
    exact IntermediateField.algebraMap_mem (IntermediateField.adjoin F {l}) (⟨y, hy⟩ : F)
  · rw [IntermediateField.mem_restrictScalars]
    exact IntermediateField.mem_adjoin_simple_self F l
  · exact Module.finite_of_finrank_pos (by rw [h_step_hyp_6498]; positivity)
  · rw [h_step_hyp_6498, mul_comm]
    exact Nat.mul_le_mul_right _ hfr


theorem artin_galois_eq_lem_554 {R S : Type} [Field R] [Field S] (φ : R →+* S) (l : R) :
    (AbelianHeightsNs446.CoreArithmeticNs2748 l).map φ = AbelianHeightsNs446.CoreArithmeticNs2748 (φ l) := by
  simp only [AbelianHeightsNs446.CoreArithmeticNs2748, AbelianHeightsNs446.polynomial_rings_le_lem_2, WeierstrassCurve.map, map_zero, map_neg, map_add, map_one]

theorem artin_galois_eq_lem_9532 {R S : Type} [Field R] [Field S] (φ : R →+* S) (l : R) :
    (AbelianHeightsNs446.CoreArithmeticNs2748 (φ l)).c₄ ^ 3 / (AbelianHeightsNs446.CoreArithmeticNs2748 (φ l)).Δ = φ ((AbelianHeightsNs446.CoreArithmeticNs2748 l).c₄ ^ 3 / (AbelianHeightsNs446.CoreArithmeticNs2748 l).Δ) := by
  rw [← artin_galois_eq_lem_554, WeierstrassCurve.map_c₄, WeierstrassCurve.map_Δ, map_div₀, map_pow]

theorem artin_galois_eq_lem_5138 {K : Type} [Field K] [CharZero K] (W : WeierstrassCurve K)
    (l' : AlgebraicClosure K) (h_step_hyp_4362 : AbelianHeightsNs446.MatrixLinearNs1640.IsAbelianHeightsPropPred24 W l') :
    (AbelianHeightsNs446.CoreArithmeticNs2748 l').c₄ ^ 3 / (AbelianHeightsNs446.CoreArithmeticNs2748 l').Δ =
      algebraMap K (AlgebraicClosure K) (W.c₄ ^ 3 / W.Δ) := by
  obtain ⟨ConvexMeasureNs1758, h_step_hyp_35444⟩ := h_step_hyp_4362
  have hu : (↑ConvexMeasureNs1758.u⁻¹ : AlgebraicClosure K) ≠ 0 := Units.ne_zero _
  rw [← h_step_hyp_35444, WeierstrassCurve.variableChange_c₄, WeierstrassCurve.variableChange_Δ,
    WeierstrassCurve.baseChange, WeierstrassCurve.map_c₄, WeierstrassCurve.map_Δ, map_div₀,
    map_pow]
  rcases eq_or_ne (algebraMap K (AlgebraicClosure K) W.Δ) 0 with h | h
  · rw [h]; simp
  · field_simp

theorem artin_galois_eq_lem_5598 (h_step_hyp_20296 : PolynomialRingsNs360.G.MvpolyPolyCardStruct66) : PolynomialRingsNs360.G.IsArtinGaloisEqPred1162 := by
  intro F hF l h_not_hyp_142 l' h_step_hyp_4362 ι L h_step_hyp_7434 β hβ
  by_contra coeff_ne_zero_of_val_lem
  have hβ' : β ∉ Set.range (Int.cast : ℤ → ℂ) := by
    rintro ⟨n, rfl⟩; exact coeff_ne_zero_of_val_lem ⟨n, rfl⟩
  have abs_eq_lem_1044 : PolynomialRingsNs360.IsCM (PolynomialRingsNs360.P.combinatoricsGraphDef_230 L) := (PolynomialRingsNs360.J.matrix_linear_eq_lem_5040 _).2 ⟨L, rfl, β, hβ', hβ⟩
  have hj : PolynomialRingsNs360.P.combinatoricsGraphDef_230 L = (ι.comp (algebraMap F (AlgebraicClosure F)))
      ((AbelianHeightsNs446.CoreArithmeticNs2748 l).c₄ ^ 3 / (AbelianHeightsNs446.CoreArithmeticNs2748 l).Δ) := by
    rw [PolynomialRingsNs360.J.matrix_linear_eq_lem_10262.2.1 L (ι l') h_step_hyp_7434, artin_galois_eq_lem_9532, artin_galois_eq_lem_5138 _ l' h_step_hyp_4362]
    rfl
  have hx : ((AbelianHeightsNs446.CoreArithmeticNs2748 (l : ℂ)).c₄ ^ 3 / (AbelianHeightsNs446.CoreArithmeticNs2748 (l : ℂ)).Δ) =
      algebraMap F ℂ ((AbelianHeightsNs446.CoreArithmeticNs2748 l).c₄ ^ 3 / (AbelianHeightsNs446.CoreArithmeticNs2748 l).Δ) := artin_galois_eq_lem_9532 (algebraMap F ℂ) l
  have : Algebra.IsAlgebraic ℚ F := Algebra.IsAlgebraic.of_finite ℚ F
  obtain ⟨σ, hσ⟩ := PolynomialRingsNs360.C.polynomial_rings_eq_lem_2950 ℚ F ((ι.comp (algebraMap F (AlgebraicClosure F))).toRatAlgHom)
    (IsScalarTower.toAlgHom ℚ F ℂ)
  have h_step_hyp_32424 : σ (PolynomialRingsNs360.P.combinatoricsGraphDef_230 L) = (AbelianHeightsNs446.CoreArithmeticNs2748 (l : ℂ)).c₄ ^ 3 / (AbelianHeightsNs446.CoreArithmeticNs2748 (l : ℂ)).Δ := by
    rw [hj, hx]
    exact congrArg (fun φ : F →ₐ[ℚ] ℂ => φ ((AbelianHeightsNs446.CoreArithmeticNs2748 l).c₄ ^ 3 / (AbelianHeightsNs446.CoreArithmeticNs2748 l).Δ)) hσ
  obtain ⟨N, hN2, hN⟩ := (PolynomialRingsNs360.J.matrix_linear_eq_lem_2022 _).1 abs_eq_lem_1044
  have h2 := h_step_hyp_20296 σ.toRingHom N _ _ hN
  simp only [AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom] at h2
  rw [h_step_hyp_32424] at h2
  exact h_not_hyp_142 ((PolynomialRingsNs360.J.matrix_linear_eq_lem_2022 _).2 ⟨N, hN2, h2⟩)

end

end PolynomialRingsNs360.G.AbelianHeightsNs202

namespace PolynomialRingsNs360.G

theorem artin_galois_eq_lem_3212 : IsFinrankExistsPred156 := AbelianHeightsNs202.artin_galois_eq_lem_1528

theorem artin_galois_eq_lem_1386 (h : MvpolyPolyCardStruct66) : IsArtinGaloisEqPred1162 := AbelianHeightsNs202.artin_galois_eq_lem_5598 h

end PolynomialRingsNs360.G
