import Proofs.PolynomialRings.EffectiveFormPolynomialRingsNs748
noncomputable section
namespace Arithmetic2.EffectiveForm
namespace PolynomialRingsNs332
open MvPolynomial CoreArithmeticNs3662
open scoped Classical

section
variable (hD : ArtinGaloisStruct68) (hT : ArtinGaloisStruct208) (h_eq_hyp_4996 : IsMatrixLinearEqPred566) (hP : IrredMvpolyPolyStruct) (hR : CoreArithmeticNs42)
variable {Γ : ComplexAnalyticNs64} {C : ∀ π, Γ.X π → ArtinGaloisNs1732}
include hD hT h_eq_hyp_4996 hP hR

theorem polynomial_rings_eq_lem_3168 (hC : ConvexMeasureNs1422 Γ C) {φ ψ : ∀ π x, (C π x).K} (hφ : ArtinGaloisNs1644 Γ C φ) (hψ : ArtinGaloisNs1644 Γ C ψ) :
    ArtinGaloisNs1644 Γ C fun π x => φ π x + ψ π x := by
  obtain ⟨D, coreArithmeticDef_2268, h_nat_deg_hyp_6, h_mem_hyp_16⟩ := polynomial_rings_prop_of_finrank_lem hD hT hP hR hC hφ hψ
  have hn := hC.1.choose_spec.2
  obtain ⟨e, core_arithmetic_eq_lem_17194, he⟩ := hφ.1
  obtain ⟨e', h_step_hyp_18858, matrix_linear_eq_zero_lem_1192⟩ := hψ.1
  refine ⟨⟨fun π => e π + e' π, core_arithmetic_eq_lem_17194.add h_step_hyp_18858, fun π x =>
    ((h_eq_hyp_4996 ℂ _).add _ _).trans (Nat.add_le_add (he π x) (matrix_linear_eq_zero_lem_1192 π x))⟩, ?_⟩
  have val_fld_1626 := hC.pull (mvpolyPolyDef_370 Γ)
  have h_step_hyp_36318 : ArtinGaloisNs2378 fun p => D ((mvpolyPolyDef_370 Γ).par p) := coreArithmeticDef_2268.comp (mvpolyPolyDef_370 Γ).core_arithmetic_prop_of_prime_lem_8
  have v1 : PolynomialRingsNs1110 (polynomialRingsDef_744 Γ) (fun _ => B) fun _ x w => x.2 (true, w) := polynomial_rings_eq_lem_6652 (hD.var (Γ := PolynomialRingsNs748 Γ) fun _ => Bool × B) fun _ w => (true, w)
  have v2 : PolynomialRingsNs1110 (polynomialRingsDef_744 Γ) (fun _ => B) fun _ x w => x.2 (false, w) := polynomial_rings_eq_lem_6652 (hD.var (Γ := PolynomialRingsNs748 Γ) fun _ => Bool × B) fun _ w => (false, w)
  have witt_subspace_prop_lem_328 : PolynomialRingsNs1110 (polynomialRingsDef_744 Γ) (fun _ => B) fun _ x => x.1.2 := PolynomialRingsNs1110.pull (hD.var _) (Hom.polynomialRingsDef_836 (PolynomialRingsNs748 Γ) _)
  have PolynomialRingsNs244 := polynomial_rings_eq_lem_4144 hD hP h_step_hyp_36318 v1 true
  have CoreArithmeticNs1878 := polynomial_rings_eq_lem_4144 hD hP h_step_hyp_36318 v1 false
  have BinaryPolynomial := polynomial_rings_eq_lem_4144 hD hP h_step_hyp_36318 v2 true
  have IsValProdExistsPred := polynomial_rings_eq_lem_4144 hD hP h_step_hyp_36318 v2 false
  have Z := fun {r} (hr : ArtinGaloisNs26 (polynomialRingsDef_744 Γ) r) => polynomial_rings_eq_zero_lem_430 hD hT hP val_fld_1626 hr
  refine PolynomialRingsNs30.congr (polynomial_rings_exists_lem_80 hD (Γ := PolynomialRingsNs748 Γ) (W := fun _ => Bool × B) (R := fun p x v => φ p.1 x.1 = (C p.1 x.1).linearRecurrenceDef (D p.1) (fun w => v (true, w)) ∧
      ψ p.1 x.1 = (C p.1 x.1).linearRecurrenceDef (D p.1) (fun w => v (false, w)) ∧
      ¬aeval (C p.1 x.1).z (matrix_linear_eq_of_mvpoly_poly_lem_274 (D p.1) fun m => v (true, false, m)) = 0 ∧
      ¬aeval (C p.1 x.1).z (matrix_linear_eq_of_mvpoly_poly_lem_274 (D p.1) fun m => v (false, false, m)) = 0 ∧
      aeval (C p.1 x.1).z (matrix_linear_eq_of_mvpoly_poly_lem_274 (D p.1) (fun m => v (true, true, m)) * matrix_linear_eq_of_mvpoly_poly_lem_274 (D p.1) (fun m => v (false, false, m)) +
        matrix_linear_eq_of_mvpoly_poly_lem_274 (D p.1) (fun m => v (false, true, m)) * matrix_linear_eq_of_mvpoly_poly_lem_274 (D p.1) (fun m => v (true, false, m))) /
      aeval (C p.1 x.1).z (matrix_linear_eq_of_mvpoly_poly_lem_274 (D p.1) (fun m => v (true, false, m)) * matrix_linear_eq_of_mvpoly_poly_lem_274 (D p.1) (fun m => v (false, false, m))) =
        (C p.1 x.1).linearRecurrenceDef p.2 x.2)
    (hD.and (polynomial_rings_eq_lem_7222 hD (hφ.pull (mvpolyPolyDef_370 Γ)) h_step_hyp_36318 v1) (hD.and (polynomial_rings_eq_lem_7222 hD (hψ.pull (mvpolyPolyDef_370 Γ)) h_step_hyp_36318 v2)
      (hD.and (hD.not (Z CoreArithmeticNs1878)) (hD.and (hD.not (Z IsValProdExistsPred))
        (polynomial_rings_eq_lem_654 hD hT hP val_fld_1626 (artin_galois_mem_lem_1180 hT (polynomial_rings_eq_lem_6340 hT PolynomialRingsNs244 IsValProdExistsPred) (polynomial_rings_eq_lem_6340 hT BinaryPolynomial CoreArithmeticNs1878)) (polynomial_rings_eq_lem_6340 hT CoreArithmeticNs1878 IsValProdExistsPred)
          (polynomial_rings_eq_lem_4144 hD hP (ArtinGaloisNs2378.snd ArtinGaloisNs2378.id') witt_subspace_prop_lem_328 true) (polynomial_rings_eq_lem_4144 hD hP (ArtinGaloisNs2378.snd ArtinGaloisNs2378.id') witt_subspace_prop_lem_328 false))))))) fun p x => ?_
  show φ p.1 x.1 + ψ p.1 x.1 = _ ↔ _
  constructor
  · intro h
    obtain ⟨v, e1, e2, matrix_linear_mem_lem_1776, matrix_linear_ne_zero_lem_38⟩ := polynomial_rings_ne_zero_lem_190 hR hP (hn p.1 x.1) (h_nat_deg_hyp_6 p.1 x.1) (h_mem_hyp_16 p.1 x.1)
    refine ⟨v, e1, e2, matrix_linear_mem_lem_1776, matrix_linear_ne_zero_lem_38, ?_⟩
    rw [← h, e1, e2, ArtinGaloisNs1732.linearRecurrenceDef, ArtinGaloisNs1732.linearRecurrenceDef, eq_comm, polynomial_rings_iff_lem_260 matrix_linear_mem_lem_1776 matrix_linear_ne_zero_lem_38]
    simp only [map_add, map_mul]
  · rintro ⟨v, e1, e2, matrix_linear_mem_lem_1776, matrix_linear_ne_zero_lem_38, h⟩
    rw [e1, e2, ArtinGaloisNs1732.linearRecurrenceDef, ArtinGaloisNs1732.linearRecurrenceDef, polynomial_rings_iff_lem_260 matrix_linear_mem_lem_1776 matrix_linear_ne_zero_lem_38, ← h]
    simp only [map_add, map_mul]

theorem polynomial_rings_eq_lem_2094 (hC : ConvexMeasureNs1422 Γ C) {φ ψ : ∀ π x, (C π x).K} (hφ : ArtinGaloisNs1644 Γ C φ) (hψ : ArtinGaloisNs1644 Γ C ψ) :
    ArtinGaloisNs1644 Γ C fun π x => φ π x * ψ π x := by
  obtain ⟨D, coreArithmeticDef_2268, h_nat_deg_hyp_6, h_mem_hyp_16⟩ := polynomial_rings_prop_of_finrank_lem hD hT hP hR hC hφ hψ
  have hn := hC.1.choose_spec.2
  obtain ⟨e, core_arithmetic_eq_lem_17194, he⟩ := hφ.1
  obtain ⟨e', h_step_hyp_18858, matrix_linear_eq_zero_lem_1192⟩ := hψ.1
  refine ⟨⟨fun π => e π + e' π, core_arithmetic_eq_lem_17194.add h_step_hyp_18858, fun π x =>
    ((h_eq_hyp_4996 ℂ _).mul _ _).trans (Nat.add_le_add (he π x) (matrix_linear_eq_zero_lem_1192 π x))⟩, ?_⟩
  have val_fld_1626 := hC.pull (mvpolyPolyDef_370 Γ)
  have h_step_hyp_36318 : ArtinGaloisNs2378 fun p => D ((mvpolyPolyDef_370 Γ).par p) := coreArithmeticDef_2268.comp (mvpolyPolyDef_370 Γ).core_arithmetic_prop_of_prime_lem_8
  have v1 : PolynomialRingsNs1110 (polynomialRingsDef_744 Γ) (fun _ => B) fun _ x w => x.2 (true, w) := polynomial_rings_eq_lem_6652 (hD.var (Γ := PolynomialRingsNs748 Γ) fun _ => Bool × B) fun _ w => (true, w)
  have v2 : PolynomialRingsNs1110 (polynomialRingsDef_744 Γ) (fun _ => B) fun _ x w => x.2 (false, w) := polynomial_rings_eq_lem_6652 (hD.var (Γ := PolynomialRingsNs748 Γ) fun _ => Bool × B) fun _ w => (false, w)
  have witt_subspace_prop_lem_328 : PolynomialRingsNs1110 (polynomialRingsDef_744 Γ) (fun _ => B) fun _ x => x.1.2 := PolynomialRingsNs1110.pull (hD.var _) (Hom.polynomialRingsDef_836 (PolynomialRingsNs748 Γ) _)
  have PolynomialRingsNs244 := polynomial_rings_eq_lem_4144 hD hP h_step_hyp_36318 v1 true
  have CoreArithmeticNs1878 := polynomial_rings_eq_lem_4144 hD hP h_step_hyp_36318 v1 false
  have BinaryPolynomial := polynomial_rings_eq_lem_4144 hD hP h_step_hyp_36318 v2 true
  have IsValProdExistsPred := polynomial_rings_eq_lem_4144 hD hP h_step_hyp_36318 v2 false
  refine PolynomialRingsNs30.congr (polynomial_rings_exists_lem_80 hD (Γ := PolynomialRingsNs748 Γ) (W := fun _ => Bool × B) (R := fun p x v => φ p.1 x.1 = (C p.1 x.1).linearRecurrenceDef (D p.1) (fun w => v (true, w)) ∧
      ψ p.1 x.1 = (C p.1 x.1).linearRecurrenceDef (D p.1) (fun w => v (false, w)) ∧
      aeval (C p.1 x.1).z (matrix_linear_eq_of_mvpoly_poly_lem_274 (D p.1) (fun m => v (true, true, m)) * matrix_linear_eq_of_mvpoly_poly_lem_274 (D p.1) (fun m => v (false, true, m))) /
      aeval (C p.1 x.1).z (matrix_linear_eq_of_mvpoly_poly_lem_274 (D p.1) (fun m => v (true, false, m)) * matrix_linear_eq_of_mvpoly_poly_lem_274 (D p.1) (fun m => v (false, false, m))) =
        (C p.1 x.1).linearRecurrenceDef p.2 x.2)
    (hD.and (polynomial_rings_eq_lem_7222 hD (hφ.pull (mvpolyPolyDef_370 Γ)) h_step_hyp_36318 v1) (hD.and (polynomial_rings_eq_lem_7222 hD (hψ.pull (mvpolyPolyDef_370 Γ)) h_step_hyp_36318 v2)
        (polynomial_rings_eq_lem_654 hD hT hP val_fld_1626 (polynomial_rings_eq_lem_6340 hT PolynomialRingsNs244 BinaryPolynomial) (polynomial_rings_eq_lem_6340 hT CoreArithmeticNs1878 IsValProdExistsPred)
          (polynomial_rings_eq_lem_4144 hD hP (ArtinGaloisNs2378.snd ArtinGaloisNs2378.id') witt_subspace_prop_lem_328 true) (polynomial_rings_eq_lem_4144 hD hP (ArtinGaloisNs2378.snd ArtinGaloisNs2378.id') witt_subspace_prop_lem_328 false))))) fun p x => ?_
  show φ p.1 x.1 * ψ p.1 x.1 = _ ↔ _
  constructor
  · intro h
    obtain ⟨v, e1, e2, -, -⟩ := polynomial_rings_ne_zero_lem_190 hR hP (hn p.1 x.1) (h_nat_deg_hyp_6 p.1 x.1) (h_mem_hyp_16 p.1 x.1)
    refine ⟨v, e1, e2, ?_⟩
    rw [← h, e1, e2, ArtinGaloisNs1732.linearRecurrenceDef, ArtinGaloisNs1732.linearRecurrenceDef, div_mul_div_comm]
    simp only [map_mul]
  · rintro ⟨v, e1, e2, h⟩
    rw [e1, e2, ArtinGaloisNs1732.linearRecurrenceDef, ArtinGaloisNs1732.linearRecurrenceDef, div_mul_div_comm, ← h]
    simp only [map_mul]

theorem polynomial_rings_eq_lem_3092 (hC : ConvexMeasureNs1422 Γ C) {φ : ∀ π x, (C π x).K} (hφ : ArtinGaloisNs1644 Γ C φ) : ArtinGaloisNs1644 Γ C fun π x => (φ π x)⁻¹ := by
  obtain ⟨D, coreArithmeticDef_2268, h_nat_deg_hyp_6, -⟩ := polynomial_rings_prop_of_finrank_lem hD hT hP hR hC hφ hφ
  have hn := hC.1.choose_spec.2
  obtain ⟨e, core_arithmetic_eq_lem_17194, he⟩ := hφ.1
  refine ⟨⟨e, core_arithmetic_eq_lem_17194, fun π x => ((h_eq_hyp_4996 ℂ _).inv _).trans_le (he π x)⟩, ?_⟩
  have val_fld_1626 := hC.pull (mvpolyPolyDef_370 Γ)
  have h_step_hyp_36318 : ArtinGaloisNs2378 fun p => D ((mvpolyPolyDef_370 Γ).par p) := coreArithmeticDef_2268.comp (mvpolyPolyDef_370 Γ).core_arithmetic_prop_of_prime_lem_8
  have v1 : PolynomialRingsNs1110 (polynomialRingsDef_744 Γ) (fun _ => B) fun _ x w => x.2 (true, w) := polynomial_rings_eq_lem_6652 (hD.var (Γ := PolynomialRingsNs748 Γ) fun _ => Bool × B) fun _ w => (true, w)
  have witt_subspace_prop_lem_328 : PolynomialRingsNs1110 (polynomialRingsDef_744 Γ) (fun _ => B) fun _ x => x.1.2 := PolynomialRingsNs1110.pull (hD.var _) (Hom.polynomialRingsDef_836 (PolynomialRingsNs748 Γ) _)
  refine PolynomialRingsNs30.congr (polynomial_rings_exists_lem_80 hD (Γ := PolynomialRingsNs748 Γ) (W := fun _ => Bool × B) (R := fun p x v => φ p.1 x.1 = (C p.1 x.1).linearRecurrenceDef (D p.1) (fun w => v (true, w)) ∧
      aeval (C p.1 x.1).z (matrix_linear_eq_of_mvpoly_poly_lem_274 (D p.1) (fun m => v (true, false, m))) /
      aeval (C p.1 x.1).z (matrix_linear_eq_of_mvpoly_poly_lem_274 (D p.1) (fun m => v (true, true, m))) = (C p.1 x.1).linearRecurrenceDef p.2 x.2)
    (hD.and (polynomial_rings_eq_lem_7222 hD (hφ.pull (mvpolyPolyDef_370 Γ)) h_step_hyp_36318 v1)
        (polynomial_rings_eq_lem_654 hD hT hP val_fld_1626 (polynomial_rings_eq_lem_4144 hD hP h_step_hyp_36318 v1 false) (polynomial_rings_eq_lem_4144 hD hP h_step_hyp_36318 v1 true)
          (polynomial_rings_eq_lem_4144 hD hP (ArtinGaloisNs2378.snd ArtinGaloisNs2378.id') witt_subspace_prop_lem_328 true) (polynomial_rings_eq_lem_4144 hD hP (ArtinGaloisNs2378.snd ArtinGaloisNs2378.id') witt_subspace_prop_lem_328 false)))) fun p x => ?_
  show (φ p.1 x.1)⁻¹ = _ ↔ _
  constructor
  · intro h
    obtain ⟨v, e1, -⟩ := polynomial_rings_ne_zero_lem_190 hR hP (hn p.1 x.1) (h_nat_deg_hyp_6 p.1 x.1) (h_nat_deg_hyp_6 p.1 x.1)
    refine ⟨v, e1, ?_⟩
    rw [← h, e1, ArtinGaloisNs1732.linearRecurrenceDef, inv_div]
  · rintro ⟨v, e1, h⟩
    rw [e1, ArtinGaloisNs1732.linearRecurrenceDef, inv_div, ← h]

end
end PolynomialRingsNs332
end Arithmetic2.EffectiveForm

