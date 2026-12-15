import Proofs.PolynomialRings.KMvpolyPolyCoeff

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds.K
open Finset PolynomialRingsNs274 Matrix P
variable {s : Sc} {i j k l n : ℕ} {K α β γ δ σ τ υ ι E : Type} [Field K] [MatrixLinearNs44 K α] [MatrixLinearNs44 K β] [MatrixLinearNs44 K γ] [MatrixLinearNs44 K δ] [MatrixLinearNs44 K E]

namespace CoreArithmeticNs226
open Complex
variable {α : Type} [MatrixLinearNs44 ℝ α] {f : α → ℂ} {g g' : α → ℝ} [h : CoreArithmeticNs226 ℝ s f i]
instance linear_recurrence_eq_of_computable_lem : CoreArithmeticNs226 ℝ s (fun a => (f a).re) i := ⟨h.c, co h.h (0 : Fin 2)⟩
instance IsSubmoduleAbsExistsPred2 : CoreArithmeticNs226 ℝ s (fun a => (f a).im) i := ⟨h.c, co h.h (1 : Fin 2)⟩
omit h in
theorem polynomial_rings_eq_lem_6904 [h : CoreArithmeticNs226 ℝ s g i] [h' : CoreArithmeticNs226 ℝ s g' j] : CoreArithmeticNs226 ℝ s (fun a => (⟨g a, g' a⟩ : ℂ)) (max i j) :=
  ⟨h.up.c, matrix_linear_le_lem_2000 (Fin.forall_fin_two.2 ⟨h.up.h, h'.up.h⟩)⟩
omit h in
instance val_fld_5404 [h : CoreArithmeticNs226 ℝ s g i] : CoreArithmeticNs226 ℝ s (fun a => (g a : ℂ)) i := have : CoreArithmeticNs1070 s (diff_deriv_eq_lem ℝ α) i := ⟨h.c⟩; (polynomial_rings_eq_lem_6904 (g' := fun _ => 0)).up
instance sum_eq_of_mvpoly_poly_lem : CoreArithmeticNs226 ℝ s (fun a => star (f a)) (i + 1) := (polynomial_rings_eq_lem_6904 (g := fun a => (f a).re) (g' := fun a => -(f a).im)).up
instance val_lt_lem_128 : CoreArithmeticNs226 ℝ s (fun a => starRingEnd ℂ (f a)) (i + 1) := sum_eq_of_mvpoly_poly_lem
instance matrixNormSumDef : CoreArithmeticNs226 ℝ s (fun a => normSq (f a)) (i + 2) :=
  (add (h := mul (h := linear_recurrence_eq_of_computable_lem) (h' := linear_recurrence_eq_of_computable_lem)) (h' := mul (h := IsSubmoduleAbsExistsPred2) (h' := IsSubmoduleAbsExistsPred2))).up.polynomial_rings_eq_lem_78 fun _ => normSq_apply _
instance (priority := 1100) norm_integral_eq_of_measurable_lem : CoreArithmeticNs226 ℝ s (fun a => ‖f a‖ ^ 2) (i + 2) := matrixNormSumDef.polynomial_rings_eq_lem_78 fun _ => (normSq_eq_norm_sq _).symm
omit h
instance h_step_hyp_18006 : CoreArithmeticNs226 ℝ s Complex.re 0 := linear_recurrence_eq_of_computable_lem (h := id')
instance h_step_hyp_52132 : CoreArithmeticNs226 ℝ s Complex.im 0 := IsSubmoduleAbsExistsPred2 (h := id')
instance h_step_hyp_27994 : CoreArithmeticNs226 ℝ s ofReal 0 := val_fld_5404 (h := id')
instance h_step_hyp_32264 : CoreArithmeticNs226 ℝ s (star : ℂ → ℂ) 1 := sum_eq_of_mvpoly_poly_lem (h := id')
variable [Fintype σ] [Fintype τ]
instance h_step_hyp_60232 {f : α → σ → ℂ} [h : PolynomialRingsNs782 ℝ s f i] : CoreArithmeticNs226 ℝ s (fun a => star (f a)) (i + 1) :=
  ⟨h.p.up.c, fun y => (sum_eq_of_mvpoly_poly_lem (h := matrix_linear_exists_lem_20 (h := h.p))).h y.2⟩
instance matrix_linear_le_lem_368 {f : α → Matrix σ τ ℂ} [h : CoreArithmeticNs226 ℝ s f i] : CoreArithmeticNs226 ℝ s (fun a => (f a)ᴴ) (i + 1) :=
  matrixDef h.up.c fun x y => sum_eq_of_mvpoly_poly_lem (h := h.artinGaloisDef_934 y x)
instance : CoreArithmeticNs930 ℝ ℂ ℝ := ⟨fun h h' => (mul (h := val_fld_5404 (h := h)) (h' := h')).up.polynomial_rings_eq_lem_78 fun _ => real_smul⟩
theorem sumDef {β : Type} [MatrixLinearNs44 ℂ α] [MatrixLinearNs44 ℂ β] [MatrixLinearNs44 ℝ β] [CoreArithmeticNs3844 α] [CoreArithmeticNs3844 β] {f : α → β} (h : CoreArithmeticNs226 ℂ s f i) [CoreArithmeticNs1070 s (diff_deriv_eq_lem ℝ α) j] : CoreArithmeticNs226 ℝ s f (max i j + 1) :=
  IsCombinatoricsGraphLePred60 (absDef s _ _) (P.sumDef (s.abs_lt_lem_418 _) h.up.c (absDef s _ _) h.up.h)
end CoreArithmeticNs226

end PureShimuraBounds.K
