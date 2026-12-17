module

public import Proofs.Galois.GaloisNumberFieldPoly3
public import Proofs.Measure.MeasureNumberFieldComplexLt
public import Proofs.Measure.MeasureGaloisNumberField34
public import Proofs.Galois.GaloisIntermediateFieldNumberFieldEq26
public import Proofs.Calculus.ComplexDerivNhdsLt4

@[expose] public section

namespace aux_sym_9833.AuxNs1361

open NumberField

theorem alg_hom_complex_lt_of_galois_lem (L : Type*) [Field L] [NumberField L] [IsGalois ℚ L]
    (h : ∀ δ : ℝ, 0 < δ → δ < 1 / 2 → AuxNs2067 (idealAlgHomPrimeDef L) (primeDef_167 L) δ)
    (c : L ≃ₐ[ℚ] L) :
    ∃ u : ℂ → ℂ, DifferentiableOn ℂ u {w : ℂ | 1 / 2 < w.re} ∧ ∀ w : ℂ, 1 < w.re →
      u w = ∑' p : Nat.Primes, (idealAlgHomPrimeDef L c p * Real.log p : ℂ) * (p : ℂ) ^ (-w) -
        1 / (Fintype.card (L ≃ₐ[ℚ] L) : ℂ) / (w - 1) := by
  refine complex_deriv_lt_lem fun δ hδ aux_sym_5513 => ?_
  exact complex_deriv_lt_lem_8 (aux_lem_678 L) (aux_lem_30964 L) hδ aux_sym_5513.le
    (h δ hδ aux_sym_5513) c

end aux_sym_9833.AuxNs1361
