import Proofs.SchemesCurves.SchemesCurvesNs948MvpolyPolyIdeal
import Proofs.ArtinGalois.CoreArithmeticNs3352PolyIffInj
import Proofs.CoreArithmetic.CoreArithmeticNs2402IdealPrimeAbs
import Proofs.CoreArithmetic.CoreArithmeticNs1734CoreArithmeticNs2020
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [PureShimuraBounds.CoreArithmeticNs3352.MvpolyPolyStruct20]
set_option autoImplicit false
noncomputable section
namespace PureShimura.ArtinGaloisNs1838.SchemesCurvesNs948
open Matrix CoreArithmeticNs1734 CoreArithmeticNs1734.CoreArithmeticNs2402 CoreArithmeticNs2466
open Ideal (mem_span_singleton mem_span_singleton_self)
open Ideal.Quotient (mk)
variable {p : ℕ} {R S A B W : Type} [CommRing R] [CommRing S] [CommRing A] [CommRing B] [CommRing W] {m : ℕ} {U V T : SchemesCurvesNs794 p W m}
  {β : A →+* B}
def IsDetMemPred : Prop := CoreArithmeticNs2020 (h_step_hyp_11836 := (PureShimuraBounds.Y.convex_measure_le_lem_54 2)) (Sₜ := PureShimuraBounds.Y.CoreArithmeticNs2664.top) fun p _ _ H μ _ _ => ∀ (A : Type) [CommRing A], MatrixLinearNs1720 p A → CoreArithmeticNs1734.CoreArithmeticNs2402.ArtinGaloisNs636 H μ A ∧ ∀ (σ : A →+* A) N, ∀ x ∈ AbelianHeightsNs22 p H μ σ N,
  CoreArithmeticNs3732 H μ x ∧ ∀ (B : Type) [CommRing B] (j : A →+* B), IsRegular (p : B) → IsRegular (x.map j).det
theorem core_arithmetic_eq_lem_13280 : IsDetMemPred := fun _ _ H s => (ideal_prime_abs_le_lem s).core_arithmetic_eq_lem_240 fun c g => ⟨g.1, fun _ p μ hp l w A _ pa => by
  have G := (g.2 p μ hp l w).2 A _ pa.2 (mem_span_singleton_self _)
  have γ : MatrixLinearNs1452.ArtinGaloisNs636 H A := ⟨isUnit_of_mul_isUnit_left (y := 3) (by norm_num; exact G.complex_analytic_ne_zero_lem_6),
    isUnit_of_mul_isUnit_left (y := 2) (by norm_num; exact G.complex_analytic_ne_zero_lem_6), G.k, fun i hi => by
      have := congrArg (Int.castRingHom A).mapMatrix (s.convexMeasureDef_696 i hi)
      rw [map_pow, map_zero, show ad H.L ℤ (Pi.single i 1) = _ from MatrixLinearNs1452.deriv_coeff_nat_deg_eq_lem_10 i] at this
      rw [MatrixLinearNs1452.deriv_coeff_nat_deg_eq_lem_10]; exact this⟩
  refine ⟨G, ?_⟩
  rintro σ N _ ⟨ν, k, ⟨h, -⟩, -, rfl⟩
  refine ⟨matrix_linear_le_lem_816 (schemes_curves_eq_lem_3642 _) (schemesCurvesDef_654 fun i j => not_imp_comm.1 ((γ.matrix_linear_le_lem_1216 h).2 i j)), fun B _ j r => ?_⟩
  rw [Matrix.map_mul, det_mul, schemes_curves_eq_lem_3718, cont_eq_lem_108, det_diagonal, Finset.prod_pow_eq_pow_sum]
  exact (r.pow _).mul (core_arithmetic_le_lem_1128 ((γ.matrix_linear_prop_lem_1686 h).1.map j.mapMatrix)).isRegular⟩
end PureShimura.ArtinGaloisNs1838.SchemesCurvesNs948
