import Proofs.MatrixLinear.WMatrixLinearNs718
import Proofs.MatrixLinear.AHomCoreArithmeticNs2110

set_option autoImplicit false
noncomputable section
namespace PolynomialRingsNs2250.W
open MvPolynomial ArtinGaloisNs3042 DynamicalSetting

def MatrixStruct62 (H : MatrixLinearNs2814) : Prop := ∀ (W : ArtinGaloisJoinNs) (K : W.F), H W K → ∃ (M b : ℕ) (θ : PolynomialRingsNs582 ℂ M (W.d ^ b)) (B : Set (Fin (M + 1) → ℂ)) (U : Homogeneous2 θ B)
  (c : Fin (M + 1) → W.Ω) (a : W.Ω), 0 < b ∧ A.Std U ∧ A.CombinatoricsGraphNs618 U ∧ core_arithmetic_eq_lem_154 (linear_recurrence_le_lem c) = K ∧ ((W.s ^ b) ∘ c = a • fun i => aeval c (θ.F i)) ∧
    ∀ (e : ℕ) (P : MvPolynomial (Fin (M + 1)) ℂ), P.IsHomogeneous e → (aeval c P = 0 ↔ ∀ x ∈ B, eval x P = 0)
def polynomialRingsDef_30 (A : A.ArtinGaloisNs1916) : AbelianHeightsNs252 := fun _ _ x => A.h x
def IsMatrixLinearEqPred912 (H : MatrixLinearNs2814) : Prop := ∀ (W : ArtinGaloisJoinNs) (T : W.F) (τ : ℂ ≃+* ℂ), ConvexMeasureNs2114 T → ∃ (W' : ArtinGaloisJoinNs) (e : W'.Ω →+* W.Ω), W'.d ∈ Submonoid.powers W.d ∧ Set.range e = T ∧
  (∀ c, e (algebraMap ℂ _ (τ c)) = algebraMap ℂ _ c) ∧ ∀ (K K₁ : W.F) (K' K₁' : W'.F), e '' K' = K → e '' K₁' = K₁ →
    (ConvexMeasureNs2114 K ↔ ConvexMeasureNs2114 K') ∧ mvpolyPolyIdealDef_142 K = mvpolyPolyIdealDef_142 K' ∧ (H W K ↔ H W' K') ∧ (ConvexMeasureNs2114 K₁ → (IsArtinGaloisEqPred166 K K₁ ↔ IsArtinGaloisEqPred166 K' K₁') ∧ (MatrixLinearNs556 K K₁ ↔ MatrixLinearNs556 K' K₁')) ∧ ∀ O, ConvexMeasureNs58 O →
      ConvexMeasureNs58 (W := W') (O.comap e) ∧ (ConvexMeasureNs2114 K → ∀ j, AbelianHeightsNs490 O K j ↔ AbelianHeightsNs490 (O.comap e) K' j) ∧ ∀ A A' : PolynomialRingsNs2250.A.ArtinGaloisNs1916, (∀ n (x : Fin n → ℂ), A'.h (τ ∘ x) = A.h x) →
        ConvexMeasurePermNs (polynomialRingsDef_30 A) O → ConvexMeasurePermNs (W := W') (polynomialRingsDef_30 A') (O.comap e)
def IsPolynomialRingsEqPred1166 (H : MatrixLinearNs2814) : Prop := (∀ A n, IsArtinGaloisEqPred454 H (polynomialRingsDef_30 A) n) → IsArtinGaloisExistsPred520 H → MatrixStruct62 H → A.ArtinGaloisNs2422

theorem top (H : MatrixLinearNs2814) (polynomial_rings_ne_zero_of_matrix_abs_lem : IsArtinGaloisExistsPred476) (tendstoDef_18 : IsArtinGaloisExistsPred520 H) (absDef_436 : IsArtinGaloisEqPred728 H) (g : IsMatrixLinearExistsPred648 H) (core_arithmetic_le_lem_6554 : ∀ A, MatrixLinearNs2604 (polynomialRingsDef_30 A)) (h_eq_hyp_6982 : ∀ A, MatrixLinearNs1398 H (polynomialRingsDef_30 A))
    (mvpoly_poly_ideal_mem_lem_34 : ∀ A, IsMatrixLinearEqPred10 H (polynomialRingsDef_30 A)) (sum_exists_of_lin_indep_lem : WittSubspaceNs70) (e : IsConvexMeasureEqPred150) (convex_measure_eq_lem_4656 : IsMvpolyPolyMemPred14) (complex_analytic_ne_zero_lem_6 : IsMatrixLinearEqPred502) (artin_galois_eq_lem_1526 : IsMatrixLinearEqPred1306) (u : MatrixStruct62 H) (scheme_eq_lem_284 : IsPolynomialRingsEqPred1166 H)
    (polynomial_rings_exists_lem_458 : A.IsLogHeightFinrankExistsPred4) (hh : A.submoduleMatrixDef) (IsNormLePred22 : A.IsConvexMeasureLePred74) (t : A.IsMatrixLinearEqPred862) : IsArtinGaloisEqPred1882 ∧ PolynomialRingsNs1682 :=
  t polynomial_rings_exists_lem_458 hh (scheme_eq_lem_284 (fun A => ideal_exists_of_prime_lem H _ polynomial_rings_ne_zero_of_matrix_abs_lem tendstoDef_18 absDef_436 g (matrix_linear_eq_lem_192 (mvpoly_poly_ideal_mem_lem_34 A) sum_exists_of_lin_indep_lem e convex_measure_eq_lem_4656 complex_analytic_ne_zero_lem_6 artin_galois_eq_lem_1526) (core_arithmetic_le_lem_6554 A) (h_eq_hyp_6982 A)) tendstoDef_18 u) IsNormLePred22

end PolynomialRingsNs2250.W
