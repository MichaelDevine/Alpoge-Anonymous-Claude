module
public import Proofs.PolynomialRings.CoreArithmeticNs758MvpolyPolyIdeal
public import Proofs.MatrixLinear.AbelianHeightsMatrixLinearEqPart19

@[expose] public section

namespace Arithmetic2.AbelianHeights.CoreArithmeticNs758

open MvPolynomial Arithmetic2.MatrixLinearNs88 TensorProduct

variable {B K ι T : Type} [CommRing B] [Field K] [Algebra B K] [CommRing T] [Algebra B T]

private theorem polynomial_rings_eq_lem_834 {y : ι → K} (hy : ∀ a, y a ≠ 0) (o c a : ι) :
    Algebra.TensorProduct.map (AlgHom.id T T) (polynomialRingsDef_1202 B y c)
        ((1 : T) ⊗ₜ[B] (⟨_, submodule_abs_mem_lem_46 y a c⟩ : artin_galois_eq_lem_7100 B y c)) =
      ((polynomialRingsDef_374 B T hy o c)⁻¹ * polynomialRingsDef_374 B T hy o a : (T ⊗[B] convexMeasureDef_208 B y)ˣ) := by
  rw [Algebra.TensorProduct.map_tmul, AlgHom.id_apply, polynomialRingsDef_374, polynomialRingsDef_374, ← map_inv,
    ← map_mul, Units.coe_map]
  change _ = (1 : T) ⊗ₜ[B] _
  congr 1
  ext
  simp [polynomialRingsDef_1202, polynomialRingsDef_612, mul_comm (y o / y c), div_mul_div_cancel₀ (hy o)]

private theorem polynomial_rings_eq_lem_5376 {y : ι → K} (hy : ∀ a, y a ≠ 0) (o a : ι) :
    Algebra.TensorProduct.map (AlgHom.id T T) (polynomialRingsDef_1202 B y o)
        ((1 : T) ⊗ₜ[B] (⟨_, submodule_abs_mem_lem_46 y a o⟩ : artin_galois_eq_lem_7100 B y o)) = polynomialRingsDef_374 B T hy o a := by
  rfl

theorem polynomial_rings_eq_lem_6182 : IsPolynomialRingsEqPred1000 := by
  intro hk hh hm B K ι T _ _ _ _ _ y hy o hg hc
  refine ⟨fun G hG => ?_, fun d G hG h0 c => ?_⟩
  · have h := congrArg (Algebra.TensorProduct.map (AlgHom.id T T) (polynomialRingsDef_1202 B y o))
      (RingHom.mem_ker.1 ((hk B K ι T y o hy hg).ge (Ideal.mem_sup_left hG)))
    rw [comp_aeval_apply, map_zero] at h
    simpa only [polynomial_rings_eq_lem_5376 hy] using h
  · have h : aeval (fun a => (1 : T) ⊗ₜ[B] (⟨_, submodule_abs_mem_lem_46 y a c⟩ : artin_galois_eq_lem_7100 B y c)) G = 0 := by
      refine hc c ?_
      rw [comp_aeval_apply, map_zero]
      simp only [polynomial_rings_eq_lem_834 hy o c, Units.val_mul]
      rw [matrix_linear_eq_of_mvpoly_poly_lem_186 hG, h0, mul_zero]
    have hG' := (hk B K ι T y c hy hg).le (RingHom.mem_ker.2 h)
    refine hh T ι _ c d G (hm B T ι (algebraMap B T) (primePrimeDef B y) fun H hH m => ?_) hG hG'
    exact RingHom.mem_ker.2 (hg H (RingHom.mem_ker.1 hH) m)

end Arithmetic2.AbelianHeights.CoreArithmeticNs758
