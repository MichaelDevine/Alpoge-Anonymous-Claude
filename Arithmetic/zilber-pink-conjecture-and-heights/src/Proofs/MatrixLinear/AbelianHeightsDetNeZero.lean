module
public import Proofs.PolynomialRings.AbelianHeightsPolynomialRingsEqPart19
import Proofs.MatrixLinear.MatrixLinearAnalyticNsAnalyticMatrixLinearAbs

namespace Arithmetic2.AbelianHeights

open Matrix

private lemma det_ne_zero_of_lin_indep_matrix_lem_2 {ι : Type} [Fintype ι] {n : ℕ}
    (A : Matrix ι (Fin n) ℂ) (hA : ∀ a : Fin n → ℂ, A *ᵥ a = 0 → a = 0) :
    ∃ I : Fin n → ι, (A.submatrix I id).det ≠ 0 := by
  classical
  have hinj : Function.Injective A.mulVecLin := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    exact fun a ha => hA a ha
  have hrank : Module.finrank ℂ (Submodule.span ℂ (Set.range A.row)) = n := by
    rw [← Matrix.rank_eq_finrank_span_row, Matrix.rank, LinearMap.finrank_range_of_inj hinj,
      Module.finrank_fin_fun]
  have h_mem_hyp_2074 : Submodule.span ℂ (Set.range A.row) = ⊤ :=
    Submodule.eq_top_of_finrank_eq (by rw [hrank, Module.finrank_fin_fun])
  obtain ⟨κ, a, -, mvpoly_poly_submodule_exists_lem_6, hli⟩ := exists_linearIndependent' ℂ A.row
  let B := Module.Basis.mk hli (by rw [mvpoly_poly_submodule_exists_lem_6, h_mem_hyp_2074])
  let e : κ ≃ Fin n := B.indexEquiv (Pi.basisFun ℂ (Fin n))
  refine ⟨a ∘ e.symm, ?_⟩
  have hrows : LinearIndependent ℂ fun j => A.submatrix (a ∘ e.symm) id j :=
    hli.comp e.symm e.symm.injective
  exact ((Matrix.isUnit_iff_isUnit_det _).mp
    (Matrix.linearIndependent_rows_iff_isUnit.mp hrows)).ne_zero

private lemma deriv_eq_of_diff_lem_92 {g : ℕ} {f h : (Fin g → ℂ) → ℂ} {z : Fin g → ℂ}
    (hf : DifferentiableAt ℂ f z) (hh : DifferentiableAt ℂ h z) (hz : h z ≠ 0)
    (v : Fin g → ℂ) :
    fderiv ℂ (fun w => f w / h w) z v =
      (h z * fderiv ℂ f z v - f z * fderiv ℂ h z v) / h z ^ 2 := by
  have hinv := (hasFDerivAt_inv hz).comp z hh.hasFDerivAt
  have mvpoly_poly_tot_deg_le_lem_206 := hf.hasFDerivAt.mul hinv
  simp only [div_eq_mul_inv]
  rw [show (fun w => f w * (h w)⁻¹) = f * ((fun x : ℂ => x⁻¹) ∘ h) from rfl,
    mvpoly_poly_tot_deg_le_lem_206.fderiv]
  simp only [_root_.add_apply, _root_.smul_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul,
    Function.comp_apply]
  field_simp
  ring

public theorem matrix_linear_eq_lem_6166 : IsPolynomialRingsEqPred1174 := by
  intro h_step_hyp_1060 g
  refine ⟨2, two_pos, fun M hM h2 τ hτ b z hb => ?_⟩
  have hind := h_step_hyp_1060 g M τ z (Nat.le_of_dvd hM h2) hτ
  have hdiff : ∀ c, DifferentiableAt ℂ (fun w => matrixDef_362 M τ w c) z := fun c =>
    MatrixLinearAnalyticNs.diff_eq_lem_16 hτ.2 c z
  let A : Matrix (CoreArithmeticNs3768 g M) (Fin g) ℂ := fun c k =>
    fderiv ℂ (fun w => matrixDef_362 M τ w c / matrixDef_362 M τ w b) z (Pi.single k 1)
  have hA : ∀ a : Fin g → ℂ, A *ᵥ a = 0 → a = 0 := by
    intro a ha
    have key := Fintype.linearIndependent_iff.mp hind
      (fun s => s.elim
        (-∑ k, a k * fderiv ℂ (fun w => matrixDef_362 M τ w b) z (Pi.single k 1))
        fun k => matrixDef_362 M τ z b * a k) ?_
    · funext k
      simpa [hb] using key (some k)
    · funext c
      have hc := congrFun ha c
      simp only [mulVec, dotProduct, A, deriv_eq_of_diff_lem_92 (hdiff c) (hdiff b) hb,
        Pi.zero_apply] at hc
      rw [Fintype.sum_option]
      simp only [Option.elim, Pi.add_apply, Pi.smul_apply, Finset.sum_apply, smul_eq_mul,
        Pi.zero_apply, matrixMatrixDef_128]
      have hb2 : matrixDef_362 M τ z b ^ 2 ≠ 0 := pow_ne_zero _ hb
      rw [← mul_right_inj' hb2, mul_zero, Finset.mul_sum] at hc
      rw [← hc, neg_mul, Finset.sum_mul, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      field_simp
      ring
  obtain ⟨I, hI⟩ := det_ne_zero_of_lin_indep_matrix_lem_2 A hA
  exact ⟨I, hI⟩

end Arithmetic2.AbelianHeights
