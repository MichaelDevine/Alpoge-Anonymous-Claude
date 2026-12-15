module
public import Proofs.PolynomialRings.AbelianHeightsLogNormAbs

@[expose] public section

noncomputable section

namespace Arithmetic2.AbelianHeights

open NumberField

private theorem norm_abs_eq_of_prod_lem_4 (L : Type) [Field L] [NumberField L] (c : L) :
    ∏ s : L →+* ℂ, ‖s c‖ = |(Algebra.norm ℚ c : ℝ)| := by
  classical
  have h : ‖algebraMap ℚ ℂ (Algebra.norm ℚ c)‖ = ∏ σ : L →ₐ[ℚ] ℂ, ‖σ c‖ := by
    rw [Algebra.norm_eq_prod_embeddings ℚ ℂ c, norm_prod]
  rw [Fintype.prod_equiv (RingHom.equivRatAlgHom L ℂ) (fun s => ‖s c‖)
      (fun σ => ‖σ c‖) fun _ => by simp [RingHom.equivRatAlgHom_apply], ← h,
    eq_ratCast, ← Complex.ofReal_ratCast, Complex.norm_real, Real.norm_eq_abs]

theorem log_eq_lem_104 : LogNormAbsStruct := by
  intro L _ _ c hc
  rw [← norm_abs_eq_of_prod_lem_4, Real.log_prod]
  intro s _
  rw [norm_ne_zero_iff]
  exact (map_ne_zero s).mpr hc

end Arithmetic2.AbelianHeights
