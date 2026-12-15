import Proofs.ComplexAnalytic.CoreArithmeticNs2522CoreArithmeticLe
import Proofs.PolynomialRings.CoreArithmeticNs2522MatrixIff8
import Proofs.WittSubspace.WittSubspaceNs1154WittSubspace1048
import Proofs.PolynomialRings.AbelianHeightsMvpolyPolyMatrixPart4

noncomputable section

namespace Arithmetic2.AbelianHeights.WittSubspaceNs1154

open Complex Matrix CoreArithmeticNs1168.K CoreArithmeticNs2522

variable {g : ℕ} {ι : Type} [Fintype ι]

theorem core_arithmetic_eq_lem_12380 {f : (Fin g → ℂ) → ι → ℂ} {Λ : AddSubgroup (Fin g → ℂ)}
    (h : ComplexAnalyticNs28 f Λ) (w₀ : Fin g → ℂ) : ComplexAnalyticNs28 (fun w => f (w + w₀)) Λ where
  differentiable := h.differentiable.comp (differentiable_id.add_const w₀)
  ne_zero z := h.ne_zero (z + w₀)
  deriv_eq_zero_fld z t c e := by
    rw [fderiv_comp_add_right] at e
    exact h.deriv_eq_zero_fld (z + w₀) t c e
  fibre z w := by
    rw [h.fibre (z + w₀) (w + w₀), add_sub_add_right_eq_sub]
  compact := by
    obtain ⟨K, hK, hc⟩ := h.compact
    refine ⟨(fun x => x - w₀) '' K, hK.image (continuous_id.sub continuous_const), fun z => ?_⟩
    obtain ⟨w, hw, hm⟩ := hc (z + w₀)
    refine ⟨w - w₀, ⟨w, hw, rfl⟩, ?_⟩
    rwa [show z - (w - w₀) = z + w₀ - w by abel]

private def coreArithmeticDef_1616 (c : CoreArithmeticNs3768 g 2) : ℂ :=
  ex (-(wittSubspaceDef_1048 2 c ⬝ᵥ matrixDef_66 2 c))

private theorem matrix_ne_zero_lem_14 (c : CoreArithmeticNs3768 g 2) : coreArithmeticDef_1616 c ≠ 0 :=
  matrix_linear_ne_zero_lem_362 _

private theorem core_arithmetic_eq_of_matrix_lem_648 {Ω : Matrix (Fin g) (Fin g) ℂ} (h_step_hyp_61992 : Ω.IsSymm) (w : Fin g → ℂ)
    (c : CoreArithmeticNs3768 g 2) :
    abelianHeightsDef_556 2 Ω w c = coreArithmeticDef_1616 c * matrixMatrixDef_128 2 Ω ((2 : ℂ) • w) c := by
  rw [witt_subspace_eq_of_matrix_lem_138 h_step_hyp_61992 w c]
  simp [coreArithmeticDef_1616, matrixMatrixDef_128]

private theorem core_arithmetic_iff_of_matrix_lem_12 {Ω Ω' : Matrix (Fin g) (Fin g) ℂ} (h_step_hyp_61992 : Ω.IsSymm)
    (h_step_hyp_31450 : Ω'.IsSymm) (w w' : Fin g → ℂ) (a : ℂ) :
    abelianHeightsDef_556 2 Ω w = a • abelianHeightsDef_556 2 Ω' w' ↔
      matrixMatrixDef_128 2 Ω ((2 : ℂ) • w) = a • matrixMatrixDef_128 2 Ω' ((2 : ℂ) • w') := by
  constructor <;> intro e <;> funext c <;> have e' := congrFun e c <;>
    simp only [Pi.smul_apply, smul_eq_mul, core_arithmetic_eq_of_matrix_lem_648 h_step_hyp_61992, core_arithmetic_eq_of_matrix_lem_648 h_step_hyp_31450] at e' ⊢
  · exact mul_left_cancel₀ (matrix_ne_zero_lem_14 c) (by rw [e']; ring)
  · rw [e']; ring

theorem core_arithmetic_eq_lem_11458 : IsMatrixExistsPred10 := by
  intro g τ τ' hτ hτ' h_eq_hyp_534
  have h : MatrixLinearNs1282 τ := hτ
  have h' : MatrixLinearNs1282 τ' := hτ'
  have two : (2 : ℂ) ≠ 0 := two_ne_zero
  have k : ∀ w, ∃ w', ∃ a : ℂ, abelianHeightsDef_556 2 τ w = a • abelianHeightsDef_556 2 τ' w' := by
    intro w
    obtain ⟨z', κ, hκ, e⟩ := h_eq_hyp_534 ((2 : ℂ) • w)
    refine ⟨(2 : ℂ)⁻¹ • z', κ⁻¹, (core_arithmetic_iff_of_matrix_lem_12 h.1 h'.1 _ _ _).2 ?_⟩
    rw [smul_inv_smul₀ two, e, smul_smul, inv_mul_cancel₀ hκ, one_smul]
  obtain ⟨w₀, a₀, e₀⟩ := k 0
  have emb' := core_arithmetic_eq_lem_12380 (polynomial_rings_eq_lem_1352 h') w₀
  have k' : ∀ w, ∃ w', ∃ a : ℂ, abelianHeightsDef_556 2 τ w = a • (fun v => abelianHeightsDef_556 2 τ' (v + w₀)) w' := by
    intro w
    obtain ⟨w', a, e⟩ := k w
    exact ⟨w' - w₀, a, by simpa using e⟩
  obtain ⟨T, -, hT⟩ := (polynomial_rings_eq_lem_1352 h).complex_analytic_eq_lem_242 emb' k' ⟨a₀, by simpa using e₀⟩
  refine ⟨LinearMap.toMatrix' T.toLinearMap, (2 : ℂ) • w₀, fun z => ?_⟩
  obtain ⟨a, e⟩ := hT ((2 : ℂ)⁻¹ • z)
  have e2 := (core_arithmetic_iff_of_matrix_lem_12 h.1 h'.1 _ _ a).1 e
  rw [smul_inv_smul₀ two, smul_add, ← map_smul, smul_inv_smul₀ two] at e2
  have ha : a ≠ 0 := by
    rintro rfl
    exact (polynomial_rings_eq_lem_1352 h).ne_zero _ (by rw [e, zero_smul])
  refine ⟨a⁻¹, inv_ne_zero ha, ?_⟩
  rw [LinearMap.toMatrix'_mulVec, e2, smul_smul, inv_mul_cancel₀ ha, one_smul]
  rfl

end Arithmetic2.AbelianHeights.WittSubspaceNs1154
