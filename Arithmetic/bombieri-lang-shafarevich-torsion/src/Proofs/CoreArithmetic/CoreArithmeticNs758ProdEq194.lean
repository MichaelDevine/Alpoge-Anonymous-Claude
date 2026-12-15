module

public import Proofs.MatrixLinear.CoreArithmeticNs758MatrixLinearStruct308

@[expose] public section

noncomputable section

namespace Arithmetic2.AbelianHeights.CoreArithmeticNs758

open Arithmetic2.MatrixLinearNs88 TensorProduct MatrixLinearNs24

variable {R K : Type} [CommRing R] [Field K] [Algebra R K] {g : ℕ} {F : MatrixLinearNs1642 R K g}
  {B T : Type} [CommRing B] [Algebra B K] [CommRing T] [Algebra B T]

private theorem prod_eq_lem_194 (β : Fin F.order → F.val_fld_466) :
    ∏ i, (matrixLinearDef_360 F B T (β i) : T ⊗[B] convexMeasureDef_208 B F.coord) =
      (1 : T) ⊗ₜ[B] polynomialRingsDef_474 B F.coord F.origin F.order
        ⟨prodDef_62 F.coord β, matrix_linear_mem_lem_1108 _ _ _⟩ := by
  have h : polynomialRingsDef_474 B F.coord F.origin F.order
      ⟨prodDef_62 F.coord β, matrix_linear_mem_lem_1108 _ _ _⟩ =
        ∏ i, (polynomialRingsDef_612 B F.witt_subspace_ne_zero_lem_272 F.origin (β i) : convexMeasureDef_208 B F.coord) := by
    apply Subtype.ext
    simp [polynomialRingsDef_474, polynomialRingsDef_612, prodDef_62, Finset.prod_div_distrib]
  rw [h, ← Algebra.TensorProduct.includeRight_apply, map_prod]
  rfl

theorem core_arithmetic_eq_lem_4020 : IsMatrixLinearEqPred1280 := by
  intro sumDef_264 h_step_hyp_18460 R K _ _ _ g F B T _ _ _ _ _ π 𝒟 μ h_step_hyp_58940 h_eq_hyp_5802 h_step_hyp_1004 A _ x h_step_hyp_23802
  refine ⟨?_, ?_⟩
  · obtain ⟨e, he⟩ := π.exists_point A (x.comp (algebraMap B T))
    obtain ⟨e', matrix_linear_eq_zero_lem_1192⟩ :=
      h_step_hyp_18460 B K F.val_fld_466 T A F.coord F.witt_subspace_ne_zero_lem_272 F.origin x e h_step_hyp_58940.2.1 he
    have h_step_hyp_260 : 𝒟.artin_galois_eq_lem_7100 𝒟.origin = mvpolyPolyIdealDef_158 T (matrixLinearDef_360 F B T) F.origin := by
      rw [h_eq_hyp_5802.2.2.2.1, h_eq_hyp_5802.2.2.2.2.2.1]
    refine ⟨e'.comp (Subalgebra.equivOfEq _ _ h_step_hyp_260 : _ →+* _), fun w => ?_⟩
    simpa using matrix_linear_eq_zero_lem_1192 w
  · obtain ⟨β, hβ⟩ := π.independent A (x.comp (algebraMap B T)) h_step_hyp_23802
    refine ⟨β, ?_⟩
    convert hβ using 1
    funext b ⟨E, j, l⟩
    exact congrArg x (sumDef_264 R K g F B T π 𝒟 μ h_eq_hyp_5802 h_step_hyp_1004 _ _
      ((h_step_hyp_1004.1 (β b)).trans (prod_eq_lem_194 (β b))) E j l)

end Arithmetic2.AbelianHeights.CoreArithmeticNs758
