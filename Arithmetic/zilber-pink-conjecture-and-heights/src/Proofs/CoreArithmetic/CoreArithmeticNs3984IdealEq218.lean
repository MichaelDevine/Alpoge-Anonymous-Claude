import Proofs.WittSubspace.CoreArithmeticNs3984WittSubspaceEq
import Proofs.ArtinGalois.CoreArithmeticNs3352PolyIffInj
import Proofs.CoreArithmetic.CoreArithmeticNs1734PrimeExistsPred202
import Proofs.CoreArithmetic.CoreArithmeticNs1734CoreArithmeticNs494
import Proofs.CoreArithmetic.CoreArithmeticNs2402IdealPrimeAbs
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [PureShimuraBounds.CoreArithmeticNs3352.MvpolyPolyStruct20]
set_option autoImplicit false
noncomputable section
namespace PureShimura.CoreArithmeticNs1734.CoreArithmeticNs3984
open Matrix CoreArithmeticNs2402 Filter
open PolynomialRingsNs1684 (ArtinGaloisNs1828)
variable {n l m m' p : ℕ} {H : ArtinGaloisNs1828 n l} {μ : Fin l → ℤ} {Λ : MatrixLinearNs1452.ArtinGaloisFramesNs l} {A B R R' : Type} [CommRing A] [CommRing B] [CommRing R]
  [CommRing R'] {a : CoreArithmeticNs812 n m R} {a' : CoreArithmeticNs812 n m' R'} {I J : Ideal A} {x x' x'' : R →+* A} {Y Y' : CoreArithmeticNs1920 n A} {π : A}
theorem ideal_eq_lem_218 (ty : IsIdealExistsPred38) (nat : IsIdealEqPred) (artinGaloisDef_1108 : IsIdealExistsPred10) : CoreArithmeticNs2020 (h_step_hyp_11836 := (PureShimuraBounds.Y.convex_measure_le_lem_54 3)) (Sₜ := PureShimuraBounds.Y.CoreArithmeticNs2664.top) fun p _ _ H μ Λ _ => WittSubspaceNs754 p H μ Λ := fun n l H s => by
  obtain ⟨c0, p0, h0⟩ := ideal_prime_abs_le_lem s
  obtain ⟨c1, -, h1⟩ := ty n l H s
  obtain ⟨c2, -, h2⟩ := nat n l H s
  obtain ⟨matrix_linear_eq_lem_12938, -, h3⟩ := artinGaloisDef_1108 n l H s
  exact ⟨c0 + c1 + c2 + matrix_linear_eq_lem_12938, by omega, fun Λ p μ hp c w => ⟨⟨hp, (h0 p μ hp (by omega) w).1⟩, (h0 p μ hp (by omega) w).2,
    h1 Λ p μ hp (by omega) w, h2 Λ p μ hp (by omega) w, h3 Λ p μ hp (by omega) w⟩⟩
variable (K : WittSubspaceNs754 p H μ Λ) (o : a.ConvexMeasureSitesNs2 p H μ Λ) (d : MatrixLinearNs1610 p I π)
include K o d
omit K o d
variable {D : PolynomialRingsNs280} {C : D.LinearRecurrenceNs6} [Fact p.Prime] (e : ConvexMeasureNs1330 D C p) {M : ℕ} {c : CoreArithmeticNs3762.ComplexAnalyticNs64 e.w C e.s M}
omit e in
theorem core_arithmetic_eq_lem_2934 (ty : IsIdealExistsPred38) (nat : IsIdealEqPred) (artinGaloisDef_1108 : IsIdealExistsPred10) : IsCoreArithmeticExistsPred110 := fun D C g _ => (ideal_eq_lem_218 ty nat artinGaloisDef_1108 _ _ g.H g.hH.1).core_arithmetic_eq_lem_240 fun _ h => ⟨h.1, by
  rintro p _ e rfl c M a m
  exact ⟨witt_subspace_exists_lem_64 e m, fun φ f => ⟨witt_subspace_eq_lem_834 e m f, fun φ' f' A _ ψ x G => witt_subspace_prop_lem_278 e (h.2 ⊤ p _ Fact.out c (core_arithmetic_le_lem_4040 e.toPolynomialRingsNs1658)) m f f'⟩⟩⟩
end PureShimura.CoreArithmeticNs1734.CoreArithmeticNs3984
