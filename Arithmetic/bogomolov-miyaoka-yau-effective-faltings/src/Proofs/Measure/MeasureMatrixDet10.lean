import Proofs.Measure.MeasureComplexDeriv7

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace aux_sym_5167.aux_sym_7962.AuxNs362.AuxNs6048
open AuxNs5459 (AuxStruct22 aux_sym_1914)

variable {X : Type} [TopologicalSpace X] {n : ℕ} {U : aux_sym_2191 X n} {f : Fin n → X → ℂ} {h : X → ℂ}

theorem det_of_matrix_complex_lem_11 {A : X → Matrix (Fin n) (Fin n) ℂ} (hA : ∀ i j, U.AuxNs3221 fun x => A x i j) :
    U.AuxNs3221 fun x => (A x).det := by
  simp only [Matrix.det_apply']
  exact sum_of_complex_lem_22 fun s _ => aux_lem_8303 (of_complex_lem_250 _) (prod_mem_of_complex_finset_lem fun i _ => hA _ _)

theorem matrix_det_eq_of_complex_lem_4 (A : AuxStruct22 n →L[ℂ] AuxStruct22 n) : A.det = (Matrix.of fun i j => A (Pi.single j 1) i).det := by
  rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix']
  congr 1

private theorem complex_deriv_lem_23 {u v : AuxStruct22 n → ℂ} {ξ : AuxStruct22 n} (hu : DifferentiableAt ℂ u ξ)
    (aux_sym_6589 : DifferentiableAt ℂ v ξ) (h₀ : v ξ ≠ 0) : HasFDerivAt (fun ζ => u ζ / v ζ)
      ((v ξ)⁻¹ ^ 2 • (v ξ • fderiv ℂ u ξ - u ξ • fderiv ℂ v ξ)) ξ := by
  have h := hu.hasFDerivAt.mul ((hasDerivAt_inv h₀).comp_hasFDerivAt ξ aux_sym_6589.hasFDerivAt)
  simp only [div_eq_mul_inv]
  refine HasFDerivAt.congr_fderiv h (ContinuousLinearMap.ext fun w => ?_)
  simp only [add_apply, smul_apply, sub_apply, smul_eq_mul, Function.comp_apply]
  field_simp
  ring

theorem complex_deriv_lem_59 (pa : complexDerivDef_21) (hU : U.mvpolyEvalDef_9) (hf : ∀ i, U.AuxNs3221 (f i)) (hh : U.AuxNs3221 h) :
    ∃ K, U.AuxNs3221 K ∧ ∀ O σ, U.auxDef_2664 O σ → ∀ ξ ∈ O, h (σ ξ) ≠ 0 →
      (fderiv ℂ (fun ζ i => f i (σ ζ) / h (σ ζ)) ξ).det = K (σ ξ) * (h (σ ξ))⁻¹ ^ (2 * n) := by
  choose D hD hD' using fun i => pa n X U (f i) hU (hf i)
  obtain ⟨E, hE, h_step_42058⟩ := pa n X U h hU hh
  refine ⟨fun x => (Matrix.of fun i j => h x * D i j x - f i x * E j x).det,
    det_of_matrix_complex_lem_11 fun i j => aux_lem_23602 (aux_lem_8303 hh (hD i j)) (aux_lem_8303 (hf i) (hE j)),
    fun O σ hσ ξ hξ h₀ => ?_⟩
  have hO := hσ.1.mem_nhds hξ
  have hd := hasFDerivAt_pi.2 fun i => complex_deriv_lem_23 (((hf i).1 O σ hσ).differentiableAt hO)
    ((hh.1 O σ hσ).differentiableAt hO) h₀
  have e : (Matrix.of fun i j => fderiv ℂ (fun ζ i => f i (σ ζ) / h (σ ζ)) ξ (Pi.single j 1) i) =
      (h (σ ξ))⁻¹ ^ 2 • Matrix.of fun i j => h (σ ξ) * D i j (σ ξ) - f i (σ ξ) * E j (σ ξ) := by
    ext i j
    rw [show fderiv ℂ (fun ζ i => f i (σ ζ) / h (σ ζ)) ξ = _ from hd.fderiv]
    simp [hD' i O σ hσ ξ hξ j, h_step_42058 O σ hσ ξ hξ j]
  rw [matrix_det_eq_of_complex_lem_4, e, Matrix.det_smul, Fintype.card_fin, ← pow_mul, mul_comm]

end aux_sym_5167.aux_sym_7962.AuxNs362.AuxNs6048
