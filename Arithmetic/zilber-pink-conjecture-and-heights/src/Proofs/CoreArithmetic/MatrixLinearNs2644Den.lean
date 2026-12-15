import Proofs.ArtinGalois.CoreArithmeticNs3752PolyCoeffNat
import Proofs.MatrixLinear.CoreArithmeticNs16MvpolyPolyTot
import Proofs.PolynomialRings.KCoreArithmeticExists
import Proofs.CoreArithmetic.KPolynomialRingsNs1906

set_option autoImplicit false
set_option synthInstance.maxSize 9999
set_option synthInstance.checkSynthOrder false
noncomputable section
namespace PureShimuraBounds.CoreArithmeticNs3752.MatrixLinearNs2644
open PureShimura Matrix PureShimura.CoreArithmeticNs3740
open PureShimura.W (IsMatrixMatrixExistsPred24)

theorem den {R m n : ℕ} (b : PureShimuraBounds.ContainsSpecialLinear R) {s : Matrix (Fin m) (Fin n) ℚ} (h : (CoreArithmeticNs3798 s).p R) : IsMatrixMatrixExistsPred24 (A 2 R) s :=
  (W.CoreArithmeticNs16.den K.CoreArithmeticNs186.norm_le_lem_130 (artin_galois_iff_of_matrix_lem.1 h)).imp fun _ u => ⟨u.1, u.2.1.trans ((K.polynomial_rings_le_of_abs_lem_2 b _).trans (K.P.matrix_linear_le_lem_576 1 _)), u.2.2⟩
theorem core_arithmetic_le_lem_3396 {R : ℕ} (b : PureShimuraBounds.ContainsSpecialLinear R) {D : PolynomialRingsNs280} (s : ConvexMeasurePermNs D.L R) {y v : IsPolynomialRingsEqPred490 D.n ℝ} (h : IsArtinGaloisEqPred1018 ℝ R y) (h' : IsArtinGaloisEqPred1018 ℝ R v) : euclid_norm_eq_lem_8 D y v ≤ A 2 R := by
  have : K.PolynomialRingsNs1906 (K.witt_subspace_le_lem_560 b) D.L 0 := ⟨s⟩
  have : K.LinearRecurrenceNs138 ℝ (K.witt_subspace_le_lem_560 b) y 0 := ⟨h⟩
  have : K.LinearRecurrenceNs138 ℝ (K.witt_subspace_le_lem_560 b) v 0 := ⟨h'⟩
  have a : PolynomialRingsNs410 (A 1 R) (euclid_norm_eq_lem_8 D y v) := PolynomialRingsNs274.polynomial_rings_le_lem_1476 (K.core_arithmetic_le_lem (K := ℝ) (K.witt_subspace_le_lem_560 b) 99 (b := euclid_norm_eq_lem_8 D y v) (by decide) ()) (K.polynomial_rings_le_lem_248 b 99)
  have := (K.CoreArithmeticNs186.norm_le_lem_130 _ _ (K.MatrixLinearNs2644.coeff_ne_zero_lem_18 Complex.ofRealHom a)).1
  rw [Complex.ofRealHom_eq_coe, Complex.norm_real] at this
  exact ((Real.le_norm_self _).trans this).trans (by exact_mod_cast lt_ack_right 6 (A 1 R))
variable [Sc]
theorem core_arithmetic_le_lem_1044 (D : PolynomialRingsNs280) (y : IsPolynomialRingsEqPred490 D.n ℝ) : WittSubspaceNs304 ((CoreArithmeticNs3798 D).core_arithmetic_eq_lem_264 (IsArtinGaloisEqPred2082 y)) 4 CoreArithmeticNs3798 fun K : ℕ => ∀ i, euclid_norm_eq_lem_8 D y (matrix_linear_prop_of_prime_lem_26 (submoduleDef_248 (Pi.single i 1))) ≤ K :=
  .abelianHeightsDef_120 (j := 2) (let ⟨K, h⟩ := (Set.finite_range fun i => euclid_norm_eq_lem_8 D y (matrix_linear_prop_of_prime_lem_26 (submoduleDef_248 (Pi.single i 1)))).bddAbove
    (exists_nat_ge K).imp fun _ k i => (h ⟨i, rfl⟩).trans k) fun R b s => ⟨_, le_refl (A 2 R), fun i => core_arithmetic_le_lem_3396 b (artin_galois_iff_lem_370.1 s.1).2.1 (poly_le_lem_50.1 s.2)
      fun j => (Rat.cast_intCast (α := ℝ) _).symm.subst (motive := PolynomialRingsNs410 R) (PolynomialRingsNs274.polynomial_rings_le_of_abs_lem_8 (c := Pi.single (M := fun _ => ℤ) i 1 j.1) (by
        have := K.P.IsCoreArithmeticEqPred2 b (k := 1)
        rw [Pi.single_apply]; split_ifs <;> simp [this]) (K.P.IsCoreArithmeticEqPred2 b))⟩

end PureShimuraBounds.CoreArithmeticNs3752.MatrixLinearNs2644
