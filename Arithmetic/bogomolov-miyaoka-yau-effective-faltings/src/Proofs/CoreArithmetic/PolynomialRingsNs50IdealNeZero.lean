import Proofs.CoreArithmetic.PolynomialRingsNs50WittSubspaceNs56
import Proofs.MatrixLinear.MatrixLinearNs2834InjEq574
import Proofs.MatrixLinear.MatrixLinearNs212ArtinGaloisEq
import Proofs.MatrixLinear.MatrixLinearNs226MatrixLinear52
import Proofs.MatrixLinear.MatrixLinearFirstOrderNsFirstOrderMvpolyPolyIdeal

noncomputable section

open scoped LaurentSeries

namespace Arithmetic2.MilnorWood.Genus.PolynomialRingsNs50

open ConvexMeasureNs1032.MatrixLinearNs132.MatrixLinearNs2834 ConvexMeasureNs1032.MatrixLinearNs132.MatrixLinearNs212 ConvexMeasureNs1032.MatrixLinearNs132.MatrixLinearNs226
open ConvexMeasureNs1032.MatrixLinearNs132.MatrixLinearFirstOrderNs

theorem ideal_ne_zero_lem_14 : IsCoreArithmeticEqPred2010 := by
  intro s g
  have hfin : ∀ (L : Type) [Field L] (C : CoreArithmeticNs2430 L g), C.CoreArithmeticModelNs → ∀ x : C.ring, x ≠ 0 →
      Module.Finite L (C.ring ⧸ Ideal.span {x}) := fun L _ C hC x hx =>
    (matrix_linear_finite_of_ideal_lem s.val_fld_5536 C hC x hx).1
  have polynomialRingsDef_1086 : ∀ (L : Type) [Field L] [IsAlgClosed L] (C : CoreArithmeticNs2430 L g), C.CoreArithmeticModelNs →
      (IsIntegrallyClosed C.ring ↔ ∀ χ : C.ring →ₐ[L] L, ∃ y ∈ RingHom.ker χ,
        RingHom.ker χ ≤ Ideal.span {y} ⊔ RingHom.ker χ ^ 2) := by
    intro L _ _ C hC
    have := artin_galois_eq_lem_6004 s.val_fld_5560 C hC
    exact ideal_exists_lem_84 (hfin L C hC) (matrix_linear_eq_lem_3808 s.val_fld_5536 C hC)
  refine ⟨fun L _ _ C hC => ⟨polynomialRingsDef_1086 L C hC, fun χ => ?_, fun a y hy hya => ?_⟩, ?_⟩
  · have := artin_galois_eq_lem_6004 s.val_fld_5560 C hC
    exact matrix_linear_le_lem_1044 (matrix_linear_eq_lem_3808 s.val_fld_5536 C hC) χ
  · obtain ⟨h1, h2⟩ := matrix_linear_finite_of_ideal_lem s.val_fld_5536 C hC y hy
    rw [hya, neg_neg, Int.toNat_natCast] at h2
    exact ncard_abs_eq_zero_of_ideal_finrank_lem y a h2
  · intro R _ C hC hS L _ _ ρ
    have hC' : (C.map ρ).CoreArithmeticModelNs := ((s.val_fld_5560 R g C hC).2.2.2.2.2.1 L ρ).1
    have : Algebra.FormallySmooth R C.ring := hS.formallySmooth
    have := matrix_linear_prop_lem_924 C hC ρ
    refine (polynomialRingsDef_1086 L (C.map ρ) hC').2 fun χ => ?_
    obtain ⟨x, hx, hx0, hxo⟩ := matrix_linear_exists_lem_1432 s.val_fld_5560 (C.map ρ) hC' χ
    refine ideal_exists_of_finrank_lem χ x hx (2 * g + 1) fun N _ => ?_
    obtain ⟨h1, h2⟩ := matrix_linear_finite_of_ideal_lem s.val_fld_5536 (C.map ρ) hC' (x ^ N) (pow_ne_zero N hx0)
    refine ⟨h1, h2.trans (le_of_eq ?_)⟩
    have deriv_coeff_nat_deg_le_lem_6 : (x ^ N).1.order = N • x.1.order := by
      rw [SubmonoidClass.coe_pow]; exact HahnSeries.order_pow _ _
    have h3 : -(N • -(((2 * g + 1 : ℕ) : ℤ))) = ((N * (2 * g + 1) : ℕ) : ℤ) := by
      rw [nsmul_eq_mul]; push_cast; ring
    rw [deriv_coeff_nat_deg_le_lem_6, hxo, h3, Int.toNat_natCast]

end Arithmetic2.MilnorWood.Genus.PolynomialRingsNs50
