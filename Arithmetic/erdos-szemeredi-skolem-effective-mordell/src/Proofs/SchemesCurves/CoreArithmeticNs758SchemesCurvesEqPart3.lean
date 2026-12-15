module
public import Proofs.MatrixLinear.CoreArithmeticNs758MatrixLinearStruct308

@[expose] public section

noncomputable section

namespace Arithmetic2.AbelianHeights.CoreArithmeticNs758

open Arithmetic2.MatrixLinearNs88 TensorProduct MatrixLinearNs24

private theorem schemes_curves_eq_lem_1476 {B K ι : Type} [CommRing B] [Field K] [Algebra B K]
    {y : ι → K} (hy : ∀ a, y a ≠ 0) (o a c : ι) :
    ((((polynomialRingsDef_612 B hy o a * (polynomialRingsDef_612 B hy o c)⁻¹ : (convexMeasureDef_208 B y)ˣ) : convexMeasureDef_208 B y)) : K) =
      y a / y c := by
  simp [polynomialRingsDef_612, div_mul_div_cancel₀ (hy o)]

theorem schemes_curves_eq_lem_260 : IsMatrixLinearEqPred1670 := by
  intro hc hf hb hd R K _ _ _ g F B T _ _ _ _ _ π h_step_hyp_58940
  obtain ⟨hinj, -, h_step_hyp_46074, h_mem_hyp_1406, -⟩ := h_step_hyp_58940
  have hy := F.witt_subspace_ne_zero_lem_272
  have : Nonempty F.val_fld_466 := ⟨F.origin⟩
  obtain ⟨h_step_hyp_260, hadj, polynomial_rings_eq_of_mvpoly_poly_lem_560⟩ := hc B K F.val_fld_466 F.coord hy F.origin
  obtain ⟨e, he, h_mem_hyp_2074⟩ := hb B K F.val_fld_466 F.val_fld_2828 g F.coord π.prop_fld_930 π.base hy
    π.val_fld_2844 (hf B K F.val_fld_466 F.val_fld_2828 g F.coord π.prop_fld_930 F.origin hy
      (π.faithful F.origin))
  have h_step_hyp_27416 : ∀ c a b, e.repr (KaehlerDifferential.D B (convexMeasureDef_208 B F.coord)
      ((polynomialRingsDef_612 B hy F.origin a * (polynomialRingsDef_612 B hy F.origin c)⁻¹ : (convexMeasureDef_208 B F.coord)ˣ) :
        convexMeasureDef_208 B F.coord)) b ∈ mvpolyPolyIdealDef_158 B (polynomialRingsDef_612 B hy F.origin) c := by
    intro c a b
    rw [h_step_hyp_260]
    obtain ⟨u, hu⟩ : IsUnit (polynomialRingsDef_886 (π.prop_fld_930.minor π.base) b) := by
      unfold polynomialRingsDef_886
      split_ifs
      exacts [isUnit_one, π.val_fld_2844]
    have hmem : (((polynomialRingsDef_612 B hy F.origin a * (polynomialRingsDef_612 B hy F.origin c)⁻¹ :
        (convexMeasureDef_208 B F.coord)ˣ) : convexMeasureDef_208 B F.coord) : K) ∈ artin_galois_eq_lem_7100 B F.coord c := by
      rw [schemes_curves_eq_lem_1476]
      exact submodule_abs_mem_lem_46 F.coord a c
    have core_arithmetic_eq_lem_15176 := π.prop_fld_930.matrix_linear_mem_lem_1720 hy π.base b hmem
    rw [← he, ← hu] at core_arithmetic_eq_lem_15176
    have h := Subalgebra.mul_mem _ (Subalgebra.algebraMap_mem _ (↑u⁻¹ : B)) core_arithmetic_eq_lem_15176
    rwa [← mul_assoc, ← map_mul, Units.inv_mul, map_one, one_mul] at h
  have hsum : ∀ c a, ∃ (m : ℕ) (u v : Fin m → convexMeasureDef_208 B F.coord),
      (∀ i, u i ∈ mvpolyPolyIdealDef_158 B (polynomialRingsDef_612 B hy F.origin) c ∧
        v i ∈ mvpolyPolyIdealDef_158 B (polynomialRingsDef_612 B hy F.origin) c) ∧
      e a = ∑ i, u i • KaehlerDifferential.D B (convexMeasureDef_208 B F.coord) (v i) := by
    intro c a
    obtain ⟨m, u, v, huv, h⟩ := h_mem_hyp_2074 c a
    exact ⟨m, u, v, fun i => ⟨(h_step_hyp_260 c _).2 (huv i).1, (h_step_hyp_260 c _).2 (huv i).2⟩, h⟩
  let : Algebra (convexMeasureDef_208 B F.coord) (T ⊗[B] convexMeasureDef_208 B F.coord) :=
    Algebra.TensorProduct.rightAlgebra
  obtain ⟨𝒟, h1, h2, h3, h4, h5, core_arithmetic_eq_lem_23628, -, h_dvd_hyp_98⟩ := hd B (convexMeasureDef_208 B F.coord) T
    (T ⊗[B] convexMeasureDef_208 B F.coord) F.val_fld_466 g F.order (F.order + 2)
    (mvpolyPolyIdealDef_150 B T F.coord) (polynomialRingsDef_612 B hy F.origin) (matrixLinearDef_360 F B T) F.origin e
    (by omega) (Units.ext (Subtype.ext (div_self (hy _)))) (fun _ => rfl) hadj
    (fun c => polynomial_rings_eq_of_mvpoly_poly_lem_560 c (π.smooth c)) h_step_hyp_27416 hsum hinj h_step_hyp_46074 (h_mem_hyp_1406 2 F.order le_rfl)
  refine ⟨𝒟, h1, fun v => ?_, h3, h4, h5, core_arithmetic_eq_lem_23628, fun i v => ?_⟩
  · rw [h2]
    rfl
  · rw [h_dvd_hyp_98]
    exact he v i

end Arithmetic2.AbelianHeights.CoreArithmeticNs758
