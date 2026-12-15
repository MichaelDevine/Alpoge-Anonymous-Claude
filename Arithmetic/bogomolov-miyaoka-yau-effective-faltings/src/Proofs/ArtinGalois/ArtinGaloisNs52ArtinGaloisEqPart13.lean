import Proofs.MatrixLinear.ArtinGaloisNs52ConvexMeasureNs12
import Proofs.MatrixLinear.ArtinGaloisNs52PolynomialRingsLe

namespace Arithmetic2.ArtinGaloisNs214.ArtinGaloisNs52

open CoreArithmeticNs3662 IntermediateField Module
open scoped NNReal

theorem artin_galois_eq_lem_9348 : IsMatrixLinearEqPred90 := by
  intro hA hP hD hH hR hW hB F M _ _ _ _ _ fg P N H Z ε hε complexAnalyticDef_48 h
  obtain ⟨_ | r, x, hx⟩ := (hR F M).1 fg
  · refine ⟨0, 1, one_ne_zero, fun v core_arithmetic_eq_lem_15176 => ?_⟩
    have := hx.fin
    rw [Set.range_eq_empty, adjoin_empty] at this
    have : FiniteDimensional F M := .trans F (⊥ : IntermediateField F M) M
    have e : size (fun i => v (id i)) Z = 1 := le_antisymm (matrix_linear_le_lem_2.2 ⟨le_rfl, fun z _ => by
      rcases eq_or_ne z 0 with rfl | z0
      exacts [by simp, ((hA F M v core_arithmetic_eq_lem_15176).2 z z0 (Algebra.IsAlgebraic.isAlgebraic z)).le]⟩) (polynomial_rings_le_lem_1932 _ _)
    simp only [zero_smul, zero_sub, Pi.neg_apply, core_arithmetic_eq_lem_154, e]
    simp
  obtain ⟨l, X, W, c⟩ := hB F M r x hx
  obtain ⟨P', -, p, coreArithmeticDef_660⟩ := hP M P H
  obtain ⟨N', -, q, coreArithmeticDef_782⟩ := hP M N H
  obtain ⟨n, hn⟩ := hW _ _ _ r l X W _ ⟨P', complexAnalyticDef_48.mono p, rfl⟩ _ ⟨N', complexAnalyticDef_48.mono q, rfl⟩ _ ⟨H, complexAnalyticDef_48, rfl⟩ ε hε fun A a => by
    obtain ⟨η, γ, e, g, c⟩ := c A a
    rw [c _ complexAnalyticDef_48, c _ (complexAnalyticDef_48.mono p), c _ (complexAnalyticDef_48.mono q), (hH F M η e).1 _ _ _ coreArithmeticDef_660, (hH F M η e).1 _ _ _ coreArithmeticDef_782]
    nlinarith [mul_le_mul_of_nonneg_left (h η e) g.le]
  obtain ⟨a, ha⟩ := hD F M H Z complexAnalyticDef_48
  refine ⟨a * n, ?_⟩
  have := EffectiveForm.add (EffectiveForm.polynomial_rings_eq_zero_lem_4 hn a) ha
  rwa [coreArithmeticDef_660, coreArithmeticDef_782, add_sub_add_right_eq_sub, smul_sub, sub_add_sub_cancel, smul_smul] at this

end Arithmetic2.ArtinGaloisNs214.ArtinGaloisNs52
