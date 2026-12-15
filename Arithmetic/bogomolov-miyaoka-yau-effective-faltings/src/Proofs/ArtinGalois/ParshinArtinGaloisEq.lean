import Proofs.MatrixLinear.CoreArithmeticNs12ArtinGaloisStruct86
import Proofs.CoreArithmetic.CoreArithmeticNs3662CoreArithmeticNePart4
import Proofs.MatrixLinear.CoreArithmeticNs3662LocalMatrixLinearEqPart2
import Proofs.MatrixLinear.CoreArithmeticNs3662ArtinGaloisEq
import Proofs.CoreArithmetic.ArtinGaloisNs3152CountSumMem402

noncomputable section

namespace Arithmetic2.Parshin

open Module CoreArithmeticNs3662 IntermediateField
open scoped NNReal Classical

set_option linter.unusedSectionVars false

variable {L Ω F : Type} [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F] {t : Ω}

theorem ArtinGaloisNs206.artin_galois_eq_lem_4804 (k : ArtinGaloisNs206) (h : CoreArithmeticValuesNs L t) : ArtinGaloisStruct332 L t := k.val_fld_1726.mean L Ω t h

theorem ArtinGaloisNs206.artin_galois_eq_lem_106 (k : ArtinGaloisNs206) (h : CoreArithmeticValuesNs L t) (b : ArtinGaloisDefsNs6 L t) : CoreArithmeticCountNs L b.1 := k.val_fld_6612 L Ω t h b

theorem ArtinGaloisNs206.witt_subspace_eq_of_mvpoly_poly_lem (k : ArtinGaloisNs206) (h : CoreArithmeticValuesNs L t) (b : ArtinGaloisDefsNs6 L t) : CoeffStruct8 L b.1 := k.val_fld_2976 L Ω b.1 (k.artin_galois_eq_lem_106 h b)

theorem ArtinGaloisNs206.artin_galois_eq_lem_5900 (k : ArtinGaloisNs206) (h : CoreArithmeticValuesNs L t) : Nonempty (ArtinGaloisDefsNs6 L t) := by
  obtain ⟨hc, π, hπ, -⟩ := (k.artin_galois_eq_lem_4804 h).card_le_lem_860 ⟨⊥, inferInstance⟩
  obtain ⟨P⟩ := (@k.polynomial_rings_mem_of_has_deriv_deriv_lem.val_fld_5518 L _ _ _ _ hc).nonempty
  exact ⟨(hπ P).choose⟩

theorem ArtinGaloisNs206.zmod_eq_of_lin_indep_lem_2 (k : ArtinGaloisNs206) [h : MatrixLinearNs232 Ω F] : Nonempty (Frame Ω F) := by
  obtain ⟨x, hx, -⟩ := h.prime_spectrum_abs_mem_lem
  obtain ⟨D, hD⟩ := k.polynomial_rings_mem_of_has_deriv_deriv_lem.val_fld_2444 Ω F x fun c hc => hx (hc ▸ isAlgebraic_algebraMap c)
  exact ⟨⟨x, D, hD⟩⟩

theorem ArtinGaloisNs206.artin_galois_prop_lem_12 (k : ArtinGaloisNs206) [MatrixLinearNs232 Ω F] (h : CoreArithmeticValuesNs L t) {b : ArtinGaloisDefsNs6 L t} {S : MatrixLinearNs2202 L} {M : ComplexAnalyticNs64 Ω F S}
    (hM : CoreArithmeticNs2878 b.1 M) : M.toCoreArithmeticNs3360.ArtinGaloisNs206 b.1 :=
  k.val_fld_6114 L Ω F b.1 S M.toCoreArithmeticNs3360 (k.artin_galois_eq_lem_106 h b) hM.toCoreArithmeticNs1792

theorem ArtinGaloisNs206.coreArithmeticDef_8 (k : ArtinGaloisNs206) [MatrixLinearNs232 Ω F] (h : CoreArithmeticValuesNs L t) (X : Frame Ω F) {b : ArtinGaloisDefsNs6 L t} {S : MatrixLinearNs2202 L}
    {M : ComplexAnalyticNs64 Ω F S} (hM : CoreArithmeticNs2878 b.1 M) : IsModel X b.1 M :=
  k.loc.fill L Ω F t h X b S M hM

theorem ArtinGaloisNs206.MatrixLinearNs108 (k : ArtinGaloisNs206) [MatrixLinearNs232 Ω F] (h : CoreArithmeticValuesNs L t) {b : ArtinGaloisDefsNs6 L t} {S : MatrixLinearNs2202 L} {M : ComplexAnalyticNs64 Ω F S}
    (hM : CoreArithmeticNs2878 b.1 M) (β : S.CoreArithmeticNs3758) {a : F} (ha : a ≠ 0) : ∑ᶠ (x) (_ : M.Over x β), x.nat_deg_exists_lem a =
      M.idealIdealDef Ω β a + if β ∈ S.convexMeasureDef_14 then M.idealIdealDef Ω (S.matrix_linear_eq_lem_3368 β) a else 0 := by
  obtain ⟨c, hc⟩ := (k.artin_galois_prop_lem_12 h hM).scale β.1 a ha
  obtain ⟨c', hc'⟩ := (k.artin_galois_prop_lem_12 h hM).scale (S.matrix_linear_eq_lem_3368 β).1 a ha
  rw [hM.slope β a c c' hc hc', (k.artin_galois_prop_lem_12 h hM).matrix_linear_eq_of_ideal_lem_72 β a c hc, (k.artin_galois_prop_lem_12 h hM).matrix_linear_eq_of_ideal_lem_72 _ a c' hc']

theorem matrix_linear_eq_lem_6406 (b : Valuation Ω ℝ≥0) : MatrixLinearNs622 b (⊤ : ValuationSubring F) := fun _ _ => trivial

theorem MatrixLinearNs364.mono {S : MatrixLinearNs2202 L} {M : ComplexAnalyticNs64 Ω F S} {Φ Φ' : Finset F} (h : MatrixLinearNs364 M Φ') (hΦ : Φ ⊆ Φ') : MatrixLinearNs364 M Φ :=
  fun u hu => h u (hΦ hu)

theorem artin_galois_eq_zero_lem_866 (k : ArtinGaloisNs206) [MatrixLinearNs232 Ω F] {S : MatrixLinearNs2202 L} (M : ComplexAnalyticNs64 Ω F S) : AbsStruct16 M fun _ => 1 := by
  have h : ∀ x : Place Ω F, x.nat_deg_exists_lem (1 : F) = 0 := fun x => by simpa using k.polynomial_rings_mem_of_has_deriv_deriv_lem.val_fld_270 Ω F x 1 one_ne_zero
  refine ⟨fun _ => one_ne_zero, fun β => ⟨fun x _ => Or.inr ?_, ?_, ?_⟩, fun _ _ _ => rfl, ?_⟩ <;> simp [h]

end Arithmetic2.Parshin
