import Proofs.CoreArithmetic.CoreArithmeticNs3740WittSubspaceNs754
import Proofs.ArtinGalois.CoreArithmeticNs3352PolyIffInj
import Proofs.CoreArithmetic.ArtinGaloisNs1838CoreArithmeticExists
import Proofs.CoreArithmetic.SchemesCurvesNs588CoreArithmeticEq
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [PureShimuraBounds.CoreArithmeticNs3352.MvpolyPolyStruct20]
set_option autoImplicit false
noncomputable section
namespace PureShimura.ArtinGaloisNs1838.CoreArithmeticNs3740
open Matrix CoreArithmeticNs1734 CoreArithmeticNs1734.CoreArithmeticNs2402
open PureShimura.SchemesCurvesNs588 (CoreArithmeticNs2678 matrix_linear_eq_lem_3778 core_arithmetic_prop_of_ideal_lem_10 combinatorics_graph_eq_lem_798 ideal_le_lem_62 matrix_linear_le_lem core_arithmetic_eq_of_prime_lem_26 core_arithmetic_eq_lem_6920 SchemesCurvesNs856 ideal_exists_lem_74)
open PolynomialRingsNs1684 (ArtinGaloisNs1828)
open Ideal (span mem_span_singleton mem_span_singleton_self)
variable {n l m m' p N k : ℕ} {H : ArtinGaloisNs1828 n l} {μ : Fin l → ℤ} {Λ Λ' : MatrixLinearNs1452.ArtinGaloisFramesNs l} {R R' A B W : Type} [CommRing R] [CommRing R']
  [CommRing A] [CommRing B] [CommRing W] {a : CoreArithmeticNs812 n m R} {b : CoreArithmeticNs812 n m' R'} {x x' : R →+* A} {φ : A →+* A} {g g' G G' Y Γ : CoreArithmeticNs1920 n A}
  {Z Z' : IsPolynomialRingsEqPred490 n A}
theorem ideal_eq_lem_218 (s : MatrixLinearNs1452.Std H) : PureShimuraBounds.Y.WittSubspaceNs304 ((PureShimuraBounds.Y.CoreArithmeticNs3798 n).core_arithmetic_eq_lem_264 ((PureShimuraBounds.Y.CoreArithmeticNs3798 l).core_arithmetic_eq_lem_264 (PureShimuraBounds.Y.CoreArithmeticNs3798 H))) (PureShimuraBounds.Y.convex_measure_le_lem_54 3) PureShimuraBounds.Y.CoreArithmeticNs3798 fun c => 0 < c ∧ ∀ (p : ℕ) μ, p.Prime → c < p → (∀ i, |H.wt i ⬝ᵥ μ| ≤ 1) → WittSubspaceNs754 p H μ := by
  obtain ⟨c, c0, h⟩ := ideal_prime_abs_le_lem s
  obtain ⟨c1, -, h1⟩ := PureShimura.SchemesCurvesNs588.core_arithmetic_eq_lem_2454 _ _ H s
  obtain ⟨c2, -, h2⟩ := PureShimura.SchemesCurvesNs588.core_arithmetic_eq_lem_1206 _ _ H s
  refine ⟨c + c1 + c2, by omega, fun p μ hp u w => ?_⟩
  obtain ⟨o, E⟩ := h p μ hp (by omega) w
  refine ⟨hp, by omega, fun P => E _ _ P.2 (mem_span_singleton_self _), fun {A _ Λ g} P h => ?_, fun ok P mvpoly_poly_le_of_submodule_lem f =>
    (((h1 _ p μ hp (by omega) w _ _ _ ok _ _ _ P mvpoly_poly_le_of_submodule_lem).2 _ f).imp_right And.left), fun ok P z x =>
    (h2 _ p μ hp (by omega) w _ _ _ ok _ _ _ x (core_arithmetic_eq_of_prime_lem_26 hp (by omega) P)).1 _ z⟩
  have E := E _ _ P.2 (mem_span_singleton_self _)
  have complex_analytic_ne_zero_lem_6 : IsUnit (2 * 3 : A) := by convert E.complex_analytic_ne_zero_lem_6 using 1; norm_num
  have γ : MatrixLinearNs1452.ArtinGaloisNs636 H A := ⟨isUnit_of_mul_isUnit_left complex_analytic_ne_zero_lem_6, isUnit_of_mul_isUnit_right complex_analytic_ne_zero_lem_6, E.k, fun i hi => by
    have := congrArg (Int.castRingHom A).mapMatrix (s.convexMeasureDef_696 i hi)
    rw [map_pow, map_zero, show ad H.L ℤ (Pi.single i 1) = _ from MatrixLinearNs1452.deriv_coeff_nat_deg_eq_lem_10 i] at this
    rw [MatrixLinearNs1452.deriv_coeff_nat_deg_eq_lem_10]; exact this⟩
  obtain ⟨g', -, e⟩ := MatrixLinearNs1452.MatrixLinearNs2.matrix_linear_exists_lem_162 γ h
  exact ⟨⟨(isUnit_iff_isUnit_det _).2 (isUnit_det_of_right_inverse e), MatrixLinearNs1452.MatrixLinearNs2.matrix_linear_mem_lem_466 γ h⟩, fun i j z => by_contra fun c =>
    z (MatrixLinearNs1452.MatrixLinearNs2.matrix_linear_mem_lem_1222 h i j c)⟩
theorem core_arithmetic_prop_lem_1232 {Q : ∀ (_ : ℕ) {n l : ℕ}, ArtinGaloisNs1828 n l → (Fin l → ℤ) → MatrixLinearNs1452.ArtinGaloisFramesNs l → ℕ → Prop}
    (h : ∀ p n l (H : ArtinGaloisNs1828 n l) μ Λ c, WittSubspaceNs754 p H μ → Q p H μ Λ c) : CoreArithmeticNs2020 (h_step_hyp_11836 := (Nat.mul 30 (PureShimuraBounds.Y.convex_measure_le_lem_54 4))) (Sₜ := PureShimuraBounds.Y.CoreArithmeticNs2664.top) Q :=
  fun n l H s => (ideal_eq_lem_218 s).core_arithmetic_eq_lem_240 fun c a => ⟨a.1, fun Λ p μ hp b w => h p n l H μ Λ c (a.2 p μ hp b w)⟩
namespace WittSubspaceNs754
variable (K : WittSubspaceNs754 p H μ) (ok : a.ConvexMeasureSitesNs2 p H μ Λ) (P : MatrixLinearNs1720 p A)
include K ok P
end WittSubspaceNs754
theorem core_arithmetic_eq_lem_8510 : IsCoreArithmeticEqPred1174 := PureShimura.CoreArithmeticNs1734.CoreArithmeticNs494.up ( core_arithmetic_prop_lem_1232 fun _ _ _ _ _ _ _ K _ _ _ _ ok _ _ _ _ _ _ _ _ _ _ h_eq_hyp_5822 fl f c _ _ _ _ P _ => K.core_arithmetic_prop_lem_2650 ok P h_eq_hyp_5822 fl f c)
end PureShimura.ArtinGaloisNs1838.CoreArithmeticNs3740
