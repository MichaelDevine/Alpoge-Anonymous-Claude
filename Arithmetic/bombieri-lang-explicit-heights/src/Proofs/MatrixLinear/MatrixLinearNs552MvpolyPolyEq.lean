import Proofs.CoreArithmetic.HyperbolicCoreArithmeticEqPart4
import Proofs.PolynomialRings.PolynomialRingsNs1856CombinatoricsGraphEq

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex
open scoped ContDiff

namespace Arithmetic2.Hyperbolic.MatrixLinearNs552

open PolynomialRingsNs1856

variable {N n : ℕ}

theorem mvpoly_poly_eq_lem_864 {P : MvPolynomial (Fin N) ℂ} {e : ℕ} (hP : P.IsHomogeneous e) (a : ℂ)
    (y : Space2 N) : MvPolynomial.eval (a • y) P = a ^ e * MvPolynomial.eval y P := by
  rw [MvPolynomial.eval_eq, MvPolynomial.eval_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have IsPolyCoeffNatDegLePred6 : ∑ i ∈ d.support, d i = e := by
    have h := hP (MvPolynomial.mem_support_iff.mp hd)
    simpa [Finsupp.weight_apply, Finsupp.sum] using h
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
  rw [IsPolyCoeffNatDegLePred6]
  ring

theorem matrix_linear_ne_zero_of_mvpoly_poly_lem_28 (h_step_hyp_47220 : IsMvpolyPolyCompactIffPred) {C : MatrixLinearClassesNs N n} {δ : ℝ} {φ : Space2 N → ℝ} {R e : ℕ}
    {σ : Fin R → Fin N → MvPolynomial (Fin N) ℂ} {c : Fin R → Fin R → MvPolynomial (Fin N × Fin N) ℂ}
    (hc : C.IsMvpolyPolyPropPred76 δ φ e σ c) {T : ℝ} {X : ℂ → Space2 N} {B : ℂ → Fin n → Space2 N}
    {L : ℂ → Fin (n + 1) → Space2 N} (hX : C.IsMatrixLinearEqPred736 T X B L) {z : ℂ} (hz : z ∈ closedBall (0 : ℂ) 1)
    {w : Fin n → ℂ} (hw : w ≠ 0) : (combinatorics_graph_eq_of_finrank_lem σ L X z).mulVec w ≠ 0 := by
  intro h0
  apply hw
  have hframe := (hX.1 z hz).1
  have h_sum_hyp_218 := (hX.1 z hz).2
  have hy : X z ∈ C.matrix_linear_nonempty_lem_12 := hframe.1
  have hpos : 0 < matrixNormSumDef (X z) := by
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hy.1
    exact lt_of_lt_of_le (pow_pos (norm_pos_iff.mpr hi) 2)
      (Finset.single_le_sum (f := fun j => ‖X z j‖ ^ 2) (fun j _ => sq_nonneg _) (Finset.mem_univ i))
  set a : ℂ := (((Real.sqrt (matrixNormSumDef (X z)))⁻¹ : ℝ) : ℂ) with ha
  have ha0 : a ≠ 0 := by
    rw [ha]
    exact_mod_cast (inv_pos.mpr (Real.sqrt_pos.mpr hpos)).ne'
  have nat_deg_eq_of_mvpoly_poly_lem_12 := ((h_step_hyp_47220 N n C.toCone).2.2 (X z) hy).1 a ha0
  have hnorm : matrixNormSumDef (a • X z) = 1 := by
    simp only [matrixNormSumDef, Pi.smul_apply, smul_eq_mul, norm_mul, mul_pow]
    rw [← Finset.mul_sum, ha, Complex.norm_real, Real.norm_eq_abs, sq_abs, inv_pow, Real.sq_sqrt hpos.le]
    exact inv_mul_cancel₀ hpos.ne'
  have h_eq_hyp_6184 := hc.2 (a • X z) nat_deg_eq_of_mvpoly_poly_lem_12.1 hnorm
  set ℓ : Space2 N := ∑ b, w b • L z b.succ with hℓ
  have h_eq_hyp_2950 : ∀ v : Space2 N, ℓ ⬝ᵥ v = ∑ b, w b * (L z b.succ ⬝ᵥ v) := by
    intro v
    simp only [hℓ, dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun l _ => by ring
  have hσ : ∀ i, ℓ ⬝ᵥ (fun l => MvPolynomial.eval (a • X z) (σ i l)) = 0 := by
    intro i
    have mvpoly_poly_supp_mem_lem_114 : (fun l => MvPolynomial.eval (a • X z) (σ i l)) = a ^ e • fun l => MvPolynomial.eval (X z) (σ i l) :=
      funext fun l => mvpoly_poly_eq_lem_864 (hc.1 i l) a (X z)
    rw [mvpoly_poly_supp_mem_lem_114, dotProduct_smul, h_eq_hyp_2950]
    have hi := congrFun h0 i
    simp only [Matrix.mulVec, combinatorics_graph_eq_of_finrank_lem, dotProduct, Matrix.of_apply, Pi.zero_apply] at hi
    simp only [dotProduct, smul_eq_mul]
    rw [show (∑ b, w b * ∑ l, L z b.succ l * MvPolynomial.eval (X z) (σ i l)) =
      ∑ b, (∑ l, L z b.succ l * MvPolynomial.eval (X z) (σ i l)) * w b from
        Finset.sum_congr rfl fun b _ => mul_comm _ _, hi, mul_zero]
  let f : Space2 N →ₗ[ℂ] ℂ :=
    { toFun := fun v => ℓ ⬝ᵥ v
      map_add' := fun u v => dotProduct_add ℓ u v
      map_smul' := fun r v => by simp [dotProduct_smul] }
  have det_exists_lem_30 : ∀ V, C.ConvexMeasureConeNs6 (a • X z) V → ℓ ⬝ᵥ V = 0 := by
    intro V hV
    have hmem := h_eq_hyp_6184.2.1 V hV
    have hle : Submodule.span ℂ (Set.range fun i l => MvPolynomial.eval (a • X z) (σ i l)) ≤ LinearMap.ker f :=
      Submodule.span_le.mpr fun v ⟨i, hi⟩ => by
        rw [← hi]
        exact hσ i
    exact hle hmem
  funext b
  have hB : C.ConvexMeasureConeNs6 (X z) (B z b) := by
    have := hframe.2.1 b.succ
    simpa using this
  have h1 := det_exists_lem_30 (B z b) (nat_deg_eq_of_mvpoly_poly_lem_12.2 _ hB)
  rw [h_eq_hyp_2950] at h1
  rw [Finset.sum_eq_single b] at h1
  · have h_ne_zero_hyp_1932 := h_sum_hyp_218 b.succ b.succ
    simp only [Fin.cons_succ, ite_true] at h_ne_zero_hyp_1932
    rw [h_ne_zero_hyp_1932, mul_one] at h1
    exact h1
  · intro b' _ hb'
    have h_ne_zero_hyp_1932 := h_sum_hyp_218 b'.succ b.succ
    simp only [Fin.cons_succ, Fin.succ_inj, hb', ite_false] at h_ne_zero_hyp_1932
    rw [h_ne_zero_hyp_1932, mul_zero]
  · intro hb
    exact absurd (Finset.mem_univ b) hb

end Arithmetic2.Hyperbolic.MatrixLinearNs552
