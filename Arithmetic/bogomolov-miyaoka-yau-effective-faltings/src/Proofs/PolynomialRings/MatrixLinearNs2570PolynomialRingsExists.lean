import Proofs.MatrixLinear.MatrixLinearNs2570DetEqMatrix
import Proofs.MatrixLinear.MatrixLinearNs2570DiffEqMvpoly
import Proofs.ConvexMeasure.MatrixLinearNs2570ConvexMeasureNs2102
import Proofs.TensorLiouville.MatrixLinearNs2570TensorLiouvilleMvpoly

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace Arithmetic2.MilnorWood.MatrixLinearNs116.MatrixLinearNs2570
open Hyperbolic (Space2 matrixNormSumDef)

variable {X : Type} [TopologicalSpace X] {n : ℕ} {U : MatrixLinearNs626 X n} {f : Fin n → X → ℂ} {g h : X → ℂ}

private theorem polynomial_rings_exists_lem_288 (sh : IsMvpolyPolyDerivNeZeroPred) (hU : U.IsMatrixLinearEqPred1430) (hg : U.MatrixLinearNs1264 g) (hh : U.MatrixLinearNs1264 h)
    (g₀ : ∃ x ∈ U.Ω, g x ≠ 0) (h₀ : ∃ x ∈ U.Ω, h x ≠ 0) : ∃ x ∈ U.Ω, g x * h x ≠ 0 :=
  (core_arithmetic_exists_lem_340 sh hU hg.1 hh.1 g₀ h₀).imp fun _ hx => ⟨hx.1, mul_ne_zero hx.2.1 hx.2.2⟩

theorem polynomial_rings_exists_lem_408 (hl : Hyperbolic.ConvexMeasureNs814) (sh : IsMvpolyPolyDerivNeZeroPred) (mvpolyPolyDef_182 : IsMvpolyPolyProdExistsPred2) (al : Algebraic2)
    (pa : IsDerivExistsPred6) (hU : U.IsMatrixLinearEqPred1430) (hg : U.MatrixLinearNs1264 g) (g₀ : ∃ x ∈ U.Ω, g x ≠ 0) (hf : ∀ i, U.MatrixLinearNs1264 (f i))
    (hh : U.MatrixLinearNs1264 h) (hi : U.Indep f h) :
    ∃ V J, U.IsCoeffEqZeroPred6 V J ∧ (V.p = fun x i => f i x / h x) ∧ ∀ x ∈ V.Ω, g x ≠ 0 ∧ h x ≠ 0 := by
  obtain ⟨K, hK, diff_det_eq_of_matrix_lem_6⟩ := det_deriv_exists_lem pa hU.1 hf hh
  obtain ⟨h_step_hyp_54108, σ₀, h_step_hyp_41162, h_poly_hyp_58, h_step_hyp_19986, hh₀, hd₀⟩ := matrix_det_ne_zero_lem_44 sh al hU hf hh hi
  have K₀ : ∃ x ∈ U.Ω, K x ≠ 0 :=
    ⟨σ₀ h_poly_hyp_58, (h_step_hyp_41162.2.2 _ h_step_hyp_19986).1, fun e => hd₀ (by rw [diff_det_eq_of_matrix_lem_6 h_step_hyp_54108 σ₀ h_step_hyp_41162 h_poly_hyp_58 h_step_hyp_19986 hh₀, e, zero_mul])⟩
  have hH : U.MatrixLinearNs1264 fun x => h x * (g x * K x) := polynomial_rings_eq_lem_1782 hh (polynomial_rings_eq_lem_1782 hg hK)
  have H₀ : ∃ x ∈ U.Ω, h x * (g x * K x) ≠ 0 := polynomial_rings_exists_lem_288 sh hU hh (polynomial_rings_eq_lem_1782 hg hK)
    ⟨σ₀ h_poly_hyp_58, (h_step_hyp_41162.2.2 _ h_step_hyp_19986).1, hh₀⟩ (polynomial_rings_exists_lem_288 sh hU hg hK g₀ K₀)
  obtain ⟨D, C, M, hD, hc⟩ := mvpoly_poly_exists_lem_206 al hU hf hh hi hH H₀
  obtain ⟨N, G, hG, h_step_hyp_26470⟩ := mvpoly_poly_eq_lem_1594 hf hh D
  have G₀ : ∃ x ∈ U.Ω, G x ≠ 0 := by
    obtain ⟨x, hx, h₁, h₂⟩ := hi D hD
    exact ⟨x, hx, by rw [h_step_hyp_26470 x hx h₁]; exact mul_ne_zero (pow_ne_zero _ h₁) h₂⟩
  let V : MatrixLinearNs626 X n := ⟨{x ∈ U.Ω | h x * (g x * K x) * G x ≠ 0}, fun x i => f i x / h x, D⟩
  have h_step_hyp_61992 : V.Ω = {x ∈ U.Ω | h x * (g x * K x) ≠ 0 ∧ MvPolynomial.eval (V.p x) V.Δ ≠ 0} := by
    refine Set.ext fun x => and_congr_right fun hx => mul_ne_zero_iff.trans (and_congr_right fun h₁ => ?_)
    rw [h_step_hyp_26470 x hx (left_ne_zero_of_mul h₁), mul_ne_zero_iff, and_iff_right (pow_ne_zero _ (left_ne_zero_of_mul h₁))]
  have h_lt_hyp_1960 : ∀ x ∈ V.Ω, h x * (g x * K x) ≠ 0 := fun x hx => left_ne_zero_of_mul hx.2
  have hh' : ∀ x ∈ V.Ω, h x ≠ 0 := fun x hx => left_ne_zero_of_mul (h_lt_hyp_1960 x hx)
  have hK' : ∀ x ∈ V.Ω, K x ≠ 0 := fun x hx => right_ne_zero_of_mul (right_ne_zero_of_mul (h_lt_hyp_1960 x hx))
  have matrix_eq_zero_lem_168 : ∀ x ∈ V.Ω, K x * (h x)⁻¹ ^ (2 * n) ≠ 0 := fun x hx =>
    mul_ne_zero (hK' x hx) (pow_ne_zero _ (inv_ne_zero (hh' x hx)))
  have hs : V.Ω ⊆ U.Ω := fun x hx => hx.1
  have hE : ConvexMeasureNs2102 U V :=
    { subset := hs
      mem_nhdsWithin := fun x hx => abs_ne_zero_lem_270 sh hU.1 (polynomial_rings_eq_lem_1782 hH hG).1 hx.1 hx.2
      prop_fld_700 := fun i => mvpoly_poly_exists_lem_254 (schemes_curves_prop_of_matrix_lem_10 (cont_eq_lem_334 hs (hf i).1) (prod_mem_lem_170 (cont_eq_lem_334 hs hh.1) hh'))
        fun x _ => (div_eq_mul_inv _ _).symm
      det_ne_zero := fun O σ hσ ξ hξ hx => (diff_det_eq_of_matrix_lem_6 O σ hσ ξ hξ (hh' _ hx)).trans_ne (matrix_eq_zero_lem_168 _ hx) }
  have hC : ∀ x ∈ V.Ω, IsPolynomialRingsPropPred54 U (fun x => h x * (g x * K x)) V.Δ C M (V.p x) x := fun x hx =>
    hc x hx.1 (hh' x hx) (h_lt_hyp_1960 x hx)
  have hcont : ∀ u, U.MatrixLinearNs1264 u → ContinuousOn u U.Ω := fun u hu => (sh n X U hU.1).2.2.2.2.2.1 u hu.1
  have hV : V.IsMvpolyPolyAbsNeZeroPred2 := tensor_liouville_prop_of_mvpoly_poly_lem_2 sh hU.1 hH.1 hD h_step_hyp_61992
    (fun x hx h₁ => continuousWithinAt_pi.2 fun i =>
      (hcont _ (hf i) x hx).div (hcont _ hh x hx) (left_ne_zero_of_mul h₁))
    (hE.convex_measure_prop_lem_16 hl sh hU.1) hC
  have absDef_164 : ∀ u, U.MatrixLinearNs1264 u → V.MatrixLinearNs1264 u := fun u hu => polynomial_rings_prop_of_mvpoly_poly_lem_406 hs
    (fun x hx => hU.1.2.1 x hx.1)
    (fun j => polynomial_rings_prop_of_mvpoly_poly_lem_1110 (a := 1) (hE.convex_measure_eq_lem_6268 sh hU.1 j) fun x hx => by
      rw [pow_one]; exact (hC x hx).1 j)
    (polynomial_rings_prop_of_mvpoly_poly_lem_1110 (a := 1) (hE.artin_galois_prop_lem_1672 sh hU.1 (mvpoly_poly_eq_lem_2312 hU.1.2.1).1) fun x hx => by
      rw [pow_one]; exact (hC x hx).2.1) hu (hE.artin_galois_prop_lem_1672 sh hU.1 hu.1)
  refine ⟨V, fun x => K x * (h x)⁻¹ ^ (2 * n), ⟨hV, polynomial_rings_exists_lem_288 sh hU hH hG H₀ G₀,
    ⟨_, polynomial_rings_eq_lem_1782 hH hG, rfl, fun i => ⟨fun x => f i x * (g x * K x * G x),
      polynomial_rings_eq_lem_1782 (hf i) (polynomial_rings_eq_lem_1782 (polynomial_rings_eq_lem_1782 hg hK) hG), fun x hx => ?_⟩⟩, absDef_164,
    polynomial_rings_eq_lem_1782 (absDef_164 K hK) (matrix_linear_eq_lem_12052 ((mvpolyPolyDef_182 n X V hV).2.2.2.2.1 h (absDef_164 h hh) hh') _), matrix_eq_zero_lem_168,
    fun O σ hσ ξ hξ hx => diff_det_eq_of_matrix_lem_6 O σ hσ ξ hξ (hh' _ hx)⟩, rfl,
    fun x hx => ⟨left_ne_zero_of_mul (right_ne_zero_of_mul (h_lt_hyp_1960 x hx)), hh' x hx⟩⟩
  change f i x / h x * (h x * (g x * K x) * G x) = f i x * (g x * K x * G x)
  rw [mul_assoc (h x), ← mul_assoc, div_mul_cancel₀ _ (hh' x hx)]

end Arithmetic2.MilnorWood.MatrixLinearNs116.MatrixLinearNs2570
