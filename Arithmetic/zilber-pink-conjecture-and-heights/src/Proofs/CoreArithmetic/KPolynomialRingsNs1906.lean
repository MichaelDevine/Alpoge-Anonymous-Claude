import Proofs.PolynomialRings.PureShimuraBoundsArtinGaloisNs818
import Proofs.MatrixLinear.KCoreArithmeticNs2252
import Proofs.MatrixLinear.CoreArithmeticNs3740PolynomialRingsEq

set_option autoImplicit false
set_option synthInstance.maxSize 9999
set_option synthInstance.maxHeartbeats 400000
noncomputable section
namespace PureShimuraBounds.K
open PureShimura Matrix Complex
variable {s : Sc} {i j k l n m : ℕ} {K α E : Type} [Field K] [MatrixLinearNs44 K E] {T : CoreArithmeticNs1748 K} {L : MatrixMatrixSumStruct n} {D : PolynomialRingsNs280}

class PolynomialRingsNs1906 (s : Sc) {n : ℕ} (L : MatrixMatrixSumStruct n) (j : outParam ℕ) : Prop where h : ConvexMeasurePermNs L (s.convex_measure_le_lem_54 j)
class complexAnalyticDef_62 (s : Sc) (D : PolynomialRingsNs280) (j : outParam ℕ) : Prop where h : ArtinGaloisNs818 D (s.convex_measure_le_lem_54 j)
theorem PolynomialRingsNs1906.dim (h : PolynomialRingsNs1906 s L j) : CoreArithmeticNs1070 s n j := ⟨h.h.1⟩
theorem CoreArithmeticNs1070.exp_abs_eq_lem {c : ℤ} (h : |c| ≤ s.convex_measure_le_lem_54 j) : CoreArithmeticNs1070 s c.natAbs j := ⟨Int.ofNat_le.1 ((Int.natCast_natAbs c).trans_le h)⟩
instance PolynomialRingsNs1906.c [h : PolynomialRingsNs1906 s L j] {x y z} : CoreArithmeticNs1070 s (L.c x y z).natAbs j := .exp_abs_eq_lem (h.h.2 x y z)
instance complexAnalyticDef_62.idealIdealDef [h : complexAnalyticDef_62 s D j] : PolynomialRingsNs1906 s D.L j := ⟨h.h.2.1⟩
instance complexAnalyticDef_62.dim [h : PolynomialRingsNs1906 s D.L j] : CoreArithmeticNs1070 s D.n j := h.dim
instance complexAnalyticDef_62.y [h : complexAnalyticDef_62 s D j] : LinearRecurrenceNs138 ℝ s D.y₀ j := ⟨h.h.2.2⟩
theorem LinearRecurrenceNs138.cont_measurable_norm_eq_lem {A : Matrix (Fin m) (Fin n) ℚ} (h : MatrixLinearNs1734 (s.convex_measure_le_lem_54 j) A) : LinearRecurrenceNs138 ℚ s A j := ⟨fun y => h y.1 y.2.1⟩
section
variable {A : Matrix (Fin m) (Fin n) ℚ} [LinearRecurrenceNs138 ℚ s A j]
instance LinearRecurrenceNs138.submoduleMatrixMatrixDef_2 : LinearRecurrenceNs138 ℝ s (submoduleMatrixMatrixDef_2 A) (j + 1) := .val_fld_6282
instance LinearRecurrenceNs138.polynomial_rings_eq_of_matrix_lem_166 [MatrixLinearNs44 K ℂ] [PolynomialRingsNs1660 K ℂ] : LinearRecurrenceNs138 K s (CoreArithmeticNs3740.polynomial_rings_eq_of_matrix_lem_166 A) (j + 1) := .val_fld_6282
instance LinearRecurrenceNs138.artin_galois_iff_lem_86 {A : CoreArithmeticNs1920 n ℚ} [LinearRecurrenceNs138 ℚ s A j] : LinearRecurrenceNs138 ℝ s (W.artin_galois_iff_lem_86 A) (j + 1) := .val_fld_6282
instance LinearRecurrenceNs138.matrix_linear_prop_of_prime_lem_26 {x : IsPolynomialRingsEqPred490 n ℚ} [LinearRecurrenceNs138 ℚ s x j] : LinearRecurrenceNs138 ℝ s (matrix_linear_prop_of_prime_lem_26 x) (j + 1) := ⟨fun y => (LinearRecurrenceNs138.linear_recurrence_le_lem (q := x y.1)).al y.2⟩
instance LinearRecurrenceNs138.IsAbsPropPred2 [MatrixLinearNs44 K ℂ] [PolynomialRingsNs1660 K ℂ] {γ : matrixLinearDef_768 D.n} [∀ x y, CoreArithmeticNs1070 s (γ.1 x y).natAbs j] : LinearRecurrenceNs138 K s (CombinatoricsGraphNs1064.IsAbsPropPred2 D γ) (j + 1) := .polynomial_rings_eq_of_mvpoly_poly_lem_438
variable [MatrixLinearNs44 ℝ α] {f : α → IsPolynomialRingsEqPred490 n ℝ} [h : PolynomialRingsNs782 ℝ s f i] [CoreArithmeticNs1070 s n k]
instance CoreArithmeticNs226.coreArithmeticDef_224 : CoreArithmeticNs226 ℝ s (fun a => W.coreArithmeticDef_224 A (f a)) (max i (max j k) + 3) :=
  have : CoreArithmeticNs1070 s (diff_deriv_eq_lem ℝ α) i := ⟨h.p.c⟩
  (PolynomialRingsNs782.matrix_linear_eq_lem_120 (M := fun _ => PureShimura.submoduleMatrixMatrixDef_2 A)).up
instance CoreArithmeticNs226.arithmeticAction {γ : matrixLinearDef_768 n} [∀ x y, CoreArithmeticNs1070 s (γ.1 x y).natAbs l] : CoreArithmeticNs226 ℝ s (fun a => arithmeticAction γ (f a)) (max i (max l k) + 3) :=
  have : CoreArithmeticNs1070 s (diff_deriv_eq_lem ℝ α) i := ⟨h.p.c⟩
  (PolynomialRingsNs782.matrix_linear_eq_lem_120 (M := fun _ => γ.1.map (Int.cast : ℤ → ℝ))).up
instance CoreArithmeticNs226.mvpoly_poly_eq_lem_10 : CoreArithmeticNs226 ℝ s (fun a => mvpoly_poly_eq_lem_10 (f a)) i := ⟨h.p.c, fun y => (CoreArithmeticNs226.val_fld_5404 (h := .matrix_linear_exists_lem_20 (h := h.p))).h y.2⟩
end
section
variable [CommRing E] [PolynomialRingsNs1660 K E] [u : PolynomialRingsNs1906 s L j]
instance CoreArithmeticNs226.ad [MatrixLinearNs44 K α] {f : α → Fin n → E} [h : PolynomialRingsNs782 K s f i] : CoreArithmeticNs226 K s (fun a => ad L E (f a)) (max i j + 3) :=
  have := h.p; have : CoreArithmeticNs1070 s (diff_deriv_eq_lem K α) i := ⟨h.p.c⟩; have := u.dim
  (inferInstance : CoreArithmeticNs226 K s (fun a => ∑ x, f a x • (L.c x).map (Int.cast : ℤ → E)) _).up
instance LinearRecurrenceNs138.matrix_linear_mem_lem_2370 : LinearRecurrenceNs138 K s (matrix_linear_mem_lem_2370 L E) (j + 4) :=
  have := u.dim
  ⟨(show Matrix.of (fun x y => ((L.c x).map (Int.cast : ℤ → E) * (L.c y).map (Int.cast : ℤ → E)).trace) = PureShimura.matrix_linear_mem_lem_2370 L E from
    Matrix.ext fun x y => by simp [PureShimura.matrix_linear_mem_lem_2370, trace, mul_apply]) ▸ core_arithmetic_le_lem s _⟩
end
variable [u : PolynomialRingsNs1906 s D.L j]
instance CoreArithmeticNs226.e2 [MatrixLinearNs44 K α] [MatrixLinearNs44 K ℂ] [PolynomialRingsNs1660 K ℂ] {f : α → IsPolynomialRingsEqPred490 D.n ℂ} [h : PolynomialRingsNs782 K s f i] : CoreArithmeticNs226 K s (fun a => D.e2 (f a)) (max i j + 7) :=
  have : CoreArithmeticNs1070 s (diff_deriv_eq_lem K α) i := ⟨h.p.c⟩
  (inferInstance : CoreArithmeticNs226 K s (fun a => 1 + PureShimura.ad D.L ℂ (f a) + (2 : ℂ)⁻¹ • PureShimura.ad D.L ℂ (f a) ^ 2) _).up
variable [MatrixLinearNs44 ℝ α] {f g : α → IsPolynomialRingsEqPred490 D.n ℝ} [h : PolynomialRingsNs782 ℝ s f i]
instance CoreArithmeticNs226.mvpolyPolyDef_720 : CoreArithmeticNs226 ℝ s (fun a => N.mvpolyPolyDef_720 D (f a)) (max i j + 7) :=
  have : CoreArithmeticNs1070 s (diff_deriv_eq_lem ℝ α) i := ⟨h.p.c⟩
  (inferInstance : CoreArithmeticNs226 ℝ s (fun a => 1 + (2 : ℝ) • PureShimura.ad D.L ℝ (f a) ^ 2) _).up
instance CoreArithmeticNs226.exp_norm_exists_lem_6 : CoreArithmeticNs226 ℝ s (fun a => D.exp_norm_exists_lem_6 (f a)) (max i j + 10) :=
  have : CoreArithmeticNs1070 s (diff_deriv_eq_lem ℝ α) i := ⟨h.p.c⟩
  (inferInstance : CoreArithmeticNs226 ℝ s (fun a => -(matrix_linear_mem_lem_2370 D.L ℝ * N.mvpolyPolyDef_720 D (f a))) _).up
instance CoreArithmeticNs226.euclid_norm_eq_lem_8 [PolynomialRingsNs782 ℝ s g k] : CoreArithmeticNs226 ℝ s (fun a => CoreArithmeticNs3740.euclid_norm_eq_lem_8 D (f a) (g a)) (max i (max j k) + 14) :=
  (inferInstance : CoreArithmeticNs226 ℝ s (fun a => g a ⬝ᵥ D.exp_norm_exists_lem_6 (f a) *ᵥ g a) _).up
instance CoreArithmeticNs226.artinGaloisDef_152 : CoreArithmeticNs226 ℝ s (fun a => D.artinGaloisDef_152 (f a)) (max i j + 3) := CoreArithmeticNs226.ad (f := fun a => PureShimura.mvpoly_poly_eq_lem_10 (f a))
instance CoreArithmeticNs226.pm : CoreArithmeticNs226 ℝ s (fun a => D.pm (f a)) (max i j + 8) :=
  have : CoreArithmeticNs1070 s (diff_deriv_eq_lem ℝ α) i := ⟨h.p.c⟩
  (inferInstance : CoreArithmeticNs226 ℝ s (fun a => (2 : ℂ)⁻¹ • (I • D.artinGaloisDef_152 (f a) - D.artinGaloisDef_152 (f a) ^ 2)) _).up
instance CoreArithmeticNs226.mvpoly_poly_coeff_ne_zero_lem : CoreArithmeticNs226 ℝ s (fun a => D.mvpoly_poly_coeff_ne_zero_lem (f a)) (max i j + 8) :=
  have : CoreArithmeticNs1070 s (diff_deriv_eq_lem ℝ α) i := ⟨h.p.c⟩
  (inferInstance : CoreArithmeticNs226 ℝ s (fun a => -((2 : ℂ)⁻¹ • (I • D.artinGaloisDef_152 (f a) + D.artinGaloisDef_152 (f a) ^ 2))) _).up

end PureShimuraBounds.K
