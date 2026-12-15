import Proofs.PolynomialRings.PolynomialRingsNs1402CoreArithmeticNs1474
import Proofs.PolynomialRings.PolynomialRingsNs882MvpolyPolyAbs
import Proofs.PolynomialRings.KCoreArithmeticExists

set_option autoImplicit false
namespace PureShimuraBounds.PolynomialRingsNs1402.PolynomialRingsNs882
open PureShimuraBounds.K Filter Topology

theorem core_arithmetic_le_lem_2860 (j k R : ℕ) : A j (A k R) = A (j + k) R := (Function.iterate_add_apply _ _ _ _).symm
theorem matrix_linear_prop_of_mvpoly_poly_lem_16 : SumStruct4 := fun _ _ _ _ _ _ p0 p1 v matrix_linear_eq_lem_6810 e =>
  ⟨fun h => (mvpoly_poly_abs_eq_lem_20 p0 p1 v matrix_linear_eq_lem_6810 e 0 (by rw [h, map_one, pow_zero])).mono fun _ u => by simpa using u,
    fun h => (mvpoly_poly_abs_eq_lem_20 p0 p1 v matrix_linear_eq_lem_6810 e 1 (by rw [h, pow_one])).mono fun _ u => by simpa using u⟩
set_option synthInstance.maxSize 9999 in
set_option synthInstance.maxHeartbeats 200000 in
theorem core_arithmetic_prop_of_card_lem_12 {σ : Type} [Fintype σ] {R : ℕ} {S : (σ → ℂ) → Prop} {x} (b : ContainsSpecialLinear R) (l : Fintype.card σ ≤ R) (h : IsArtinGaloisEqPred1512 R S) (s : S x)
    (i : ∀ᶠ y in 𝓝[≠] x, ¬ S y) : IsArtinGaloisEqPred1018 ℂ (A 5 R) x := fun j => by
  have : CoreArithmeticNs1070 (witt_subspace_le_lem_560 b) (Fintype.card σ) 0 := ⟨l⟩
  have := (CoreArithmeticNs2824.convexMeasureDef_16 (s := witt_subspace_le_lem_560 b) h).sumDef.comp
  have d : MatrixLinearNs1698 (A 1 R) fun p : Unit × (σ → ℂ) => S p.2 ∧ ∃ ε : ℝ, 0 < ε ∧ ∀ y, S y → (∀ i, ‖y i - p.2 i‖ ≤ ε) → y = p.2 := polynomial_rings_prop_of_abs_lem_6 b
  have c : diff_deriv_eq_lem ℝ (σ → ℂ) ≤ A 1 R := polynomial_rings_le_of_abs_lem_2 b _
  have r : ArtinGaloisNs2632 ℝ (A 2 (A 1 R)) () x := ((CoreArithmeticNs186.core_arithmetic_eq_lem_9448 Unit _ _ ((coreArithmeticDef_2880 b).abs_lt_lem_418 1) (Nat.zero_le _) c _ d () () x ⟨s, artin_galois_prop_of_submodule_lem_12.1 i⟩).2 (by simpa only [artin_galois_prop_of_submodule_lem_12] using card_le_of_mvpoly_poly_lem_20 S)).1
  rw [core_arithmetic_le_lem_2860] at r
  have t : IsArtinGaloisEqPred1018 ℝ (A 1 (A 3 R)) x := CoreArithmeticNs186.artin_galois_ne_zero_of_mvpoly_poly_lem_36.2.1 Unit _ _ ((coreArithmeticDef_2880 b).abs_lt_lem_418 3) (Nat.zero_le _) (c.trans ((coreArithmeticDef_2880 b).up (i := 1) (j := 3))) _ _ (·.elim) r
  rw [core_arithmetic_le_lem_2860] at t
  exact core_arithmetic_le_lem_2860 1 4 R ▸ (CoreArithmeticNs186.artin_galois_ne_zero_of_mvpoly_poly_lem_36.2.2 _ (x j.1) ((coreArithmeticDef_2880 b).abs_lt_lem_418 4)).2 fun k => t (j.1, k)
theorem prime_spectrum_ideal_norm_ideal_le_lem_2 : CardStruct2 := fun _ _ _ _ _ b l h s i j => PolynomialRingsNs274.polynomial_rings_le_lem_1476 (core_arithmetic_prop_of_card_lem_12 b l h s i j) ((coreArithmeticDef_2880 b).up (i := 5) (j := 15))

end PureShimuraBounds.PolynomialRingsNs1402.PolynomialRingsNs882
