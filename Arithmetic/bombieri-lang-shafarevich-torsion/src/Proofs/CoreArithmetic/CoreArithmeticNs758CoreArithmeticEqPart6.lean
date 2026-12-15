module
public import Proofs.MatrixLinear.CoreArithmeticNs758MatrixLinearStruct308

@[expose] public section

namespace Arithmetic2.AbelianHeights.CoreArithmeticNs758

open Arithmetic2.MatrixLinearNs88 TensorProduct

theorem core_arithmetic_eq_lem_9918 : IsMatrixLinearEqPred488 := by
  intro hF R K _ _ _ g F B T _ _ _ _ _ π 𝒟 μ h_step_hyp_27998 hμ s z hz E j l
  set v := polynomialRingsDef_474 B F.coord F.origin F.order s
  set p : abs_exists_lem_108 B F.coord (F.order + 2) :=
    ⟨_, π.prop_fld_930.matrix_linear_mem_lem_2180 F.witt_subspace_ne_zero_lem_272 E j F.origin s.2⟩
  have core_arithmetic_eq_lem_15176 : ((v : convexMeasureDef_208 B F.coord) : K) = (s : K) / F.coord F.origin ^ F.order := rfl
  have key : π.prop_fld_930.minor π.base • polynomialRingsDef_474 B F.coord F.origin _ p =
      ∑ i, π.mvpoly_poly_tot_deg_exists_lem E j i • 𝒟.val_fld_3152 i v := by
    apply Subtype.ext
    have hw := h_step_hyp_27998.2.2.2.2.2.2
    simp only [Algebra.smul_def, ConvexMeasureNs1584.mvpoly_poly_tot_deg_exists_lem, map_mul, mul_assoc]
    push_cast
    simp only [hw]
    rw [← (hF B K _ _ g F.coord π.prop_fld_930 π.injective).1 π.base E j]
    simp [polynomialRingsDef_474, p, core_arithmetic_eq_lem_15176, mul_div_cancel_left₀ _ (pow_ne_zero _ (F.witt_subspace_ne_zero_lem_272 _))]
  rw [hμ.2 E j l (𝒟.schemesCurvesDef_20 z) ((1 : T) ⊗ₜ[B] p)]
  · simp [polynomialRingsDef_1042, p, Algebra.algebraMap_eq_smul_one]
  · have hd : ∀ i, (𝒟.schemesCurvesDef_20 z : Fin g → T ⊗[B] convexMeasureDef_208 B F.coord) i =
        (1 : T) ⊗ₜ[B] 𝒟.val_fld_3152 i v := fun i => by
      change 𝒟.field i z = _
      rw [hz, ← h_step_hyp_27998.2.1, 𝒟.prop_fld_162, h_step_hyp_27998.2.1]
    simp only [hd, matrixLinearDef_1342, LinearMap.baseChange_tmul, algebraMap_smul, ← tmul_smul,
      ← tmul_sum, key]

end Arithmetic2.AbelianHeights.CoreArithmeticNs758
