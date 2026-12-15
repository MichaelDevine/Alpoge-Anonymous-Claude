import Proofs.PolynomialRings.MatrixLinearNs116PolynomialArtinGaloisEq

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace Arithmetic2.MilnorWood.MatrixLinearNs116
open Hyperbolic (Space2 matrixNormSumDef)

namespace MatrixLinearNs376

variable {X : Type} [TopologicalSpace X] {n : ℕ} {U : MatrixLinearNs626 X n}

theorem polynomial_rings_prop_lem_1622 (fl : IsMvpolyPolyTotDegExistsPred22) (hU : U.IsMvpolyPolyAbsNeZeroPred2) {f : X → ℂ} (hf : U.MatrixLinearNs1264 f) (h : ∀ x ∈ U.Ω, f x ≠ 0) :
    U.MatrixLinearNs1264 f⁻¹ := by
  have hsq : ∀ x, cont_measurable_norm_eq_lem (fun _ : Fin 1 => f) x = ‖f x‖ ^ 2 := fun x => by simp [cont_measurable_norm_eq_lem, matrixNormSumDef]
  obtain ⟨a, C, hC, ha⟩ := polynomial_rings_exists_lem_600 fl hU (W := fun _ : Fin 1 => f) (fun _ => hf)
    fun x hx => by rw [hsq]; exact pow_pos (norm_pos_iff.2 (h x hx)) 2
  obtain ⟨b, C', -, hb⟩ := norm_exists_lem_44 (F := fun _ : Fin 1 => f) fun _ => hf
  refine polynomial_rings_prop_of_norm_lem_6 (prod_mem_lem_170 hf.1 h) (a := a + b) (C := C * C') fun x hx => ?_
  have hpos : 0 < ‖f x‖ := norm_pos_iff.2 (h x hx)
  have h₁ := ha x hx
  rw [hsq] at h₁
  have hr := pow_nonneg (mvpoly_poly_iff_lem_110 U.Δ (U.p x)) b
  rw [Pi.inv_apply, norm_inv, ← div_eq_mul_inv, div_le_iff₀ hpos, pow_add]
  calc artin_galois_eq_lem_56 U.Δ (U.p x) ^ a * artin_galois_eq_lem_56 U.Δ (U.p x) ^ b ≤ C * ‖f x‖ ^ 2 * artin_galois_eq_lem_56 U.Δ (U.p x) ^ b := by gcongr
    _ = C * (artin_galois_eq_lem_56 U.Δ (U.p x) ^ b * ‖f x‖) * ‖f x‖ := by ring
    _ ≤ C * C' * ‖f x‖ := by gcongr; exact hb 0 x hx

theorem polynomial_rings_eq_lem_4976 : U.MatrixLinearNs220 0 :=
  ⟨1, fun _ _ => 1, fun _ => polynomial_rings_eq_lem_2060 1, fun x _ => by simp [cont_measurable_norm_eq_lem, matrixNormSumDef]⟩

theorem polynomial_rings_eq_lem_1314 : U.MatrixLinearNs220 U.α := by
  have hsq : ∀ x, cont_measurable_norm_eq_lem (Fin.cons (fun _ => 1) fun i x => U.p x i : Fin (n + 1) → X → ℂ) x = 1 + matrixNormSumDef (U.p x) :=
    fun x => by simp [cont_measurable_norm_eq_lem, matrixNormSumDef, Fin.sum_univ_succ]
  refine ⟨n + 1, Fin.cons (fun _ => 1) fun i x => U.p x i, fun i => ?_, fun x _ => ?_⟩
  · refine Fin.cases (polynomial_rings_eq_lem_2060 1) (fun j => ?_) i
    simpa using mvpoly_poly_eq_lem_316 (U := U) (MvPolynomial.X j)
  · rw [hsq]
    exact ⟨cont_lt_lem_10 _, rfl⟩

theorem polynomial_rings_eq_lem_5210 {B B' : X → ℝ} (hB : U.MatrixLinearNs220 B) (hB' : U.MatrixLinearNs220 B') : U.MatrixLinearNs220 (B + B') := by
  obtain ⟨r, W, hW, h⟩ := hB
  obtain ⟨r', W', hW', h'⟩ := hB'
  refine ⟨r * r', fun k x => W (finProdFinEquiv.symm k).1 x * W' (finProdFinEquiv.symm k).2 x,
    fun k => polynomial_rings_eq_lem_1782 (hW _) (hW' _), fun x hx => ?_⟩
  have hsq : cont_measurable_norm_eq_lem (fun k x => W (finProdFinEquiv.symm k).1 x * W' (finProdFinEquiv.symm k).2 x) x =
      cont_measurable_norm_eq_lem W x * cont_measurable_norm_eq_lem W' x := by
    simp only [cont_measurable_norm_eq_lem, matrixNormSumDef, norm_mul, mul_pow]
    rw [finProdFinEquiv.symm.sum_comp fun p : Fin r × Fin r' => ‖W p.1 x‖ ^ 2 * ‖W' p.2 x‖ ^ 2,
      Fintype.sum_prod_type, Finset.sum_mul_sum]
  rw [hsq, Real.log_mul (h x hx).1.ne' (h' x hx).1.ne', Pi.add_apply, (h x hx).2, (h' x hx).2]
  exact ⟨mul_pos (h x hx).1 (h' x hx).1, rfl⟩

end MatrixLinearNs376

end Arithmetic2.MilnorWood.MatrixLinearNs116
