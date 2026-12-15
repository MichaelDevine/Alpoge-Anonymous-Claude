import Proofs.CoreArithmetic.PolynomialRingsNs736MatrixLe198
import Proofs.MatrixLinear.KMatrixLinearEqPart6
import Proofs.CoreArithmetic.RArtinGaloisLt
import Proofs.CoreArithmetic.CoreArithmeticNs3368MatrixLinearNs1586
import Proofs.MatrixLinear.USubmoduleEqZero

set_option autoImplicit false
set_option synthInstance.maxSize 9999
set_option synthInstance.maxHeartbeats 400000
noncomputable section
namespace PureShimuraBounds.PolynomialRingsNs736.CoreArithmeticNs2006
open PureShimura PureShimura.L Matrix K
variable {F : ℕ → ℕ}

theorem core_arithmetic_exists_lem_950 {R : ℕ} (b : ContainsSpecialLinear R) (i j : ℕ) : A i ((coreArithmeticDef_2880 b).convex_measure_le_lem_54 j) ≤ (coreArithmeticDef_2880 b).convex_measure_le_lem_54 (i + j) := (Function.iterate_add_apply _ _ _ _).ge
theorem core_arithmetic_exists_lem_504 (D : PolynomialRingsNs280) {R : ℕ} (b : ContainsSpecialLinear R) (l : ConvexMeasurePermNs D.L R) : ∃ z ∈ D.X, IsArtinGaloisEqPred1018 ℝ (A 65 R) z := by
  have := CoreArithmeticNs186.core_arithmetic_eq_lem_4836.coreArithmeticDef_2880 b
  have : PolynomialRingsNs1906 (coreArithmeticDef_2880 b) D.L 0 := ⟨l⟩
  obtain ⟨⟨y, k, a⟩, -⟩ := ncard_abs_exists_lem_8 (β := IsPolynomialRingsEqPred490 D.n ℝ) ((coreArithmeticDef_2880 b).abs_lt_lem_418 30) (absDef (coreArithmeticDef_2880 b) _ 30) (S := fun y => y ∈ matrix_linear_nonempty_lem_12 D.L) (matrix_linear_prop_lem_1002 (coreArithmeticDef_2880 b) 30) D.mem
  have : K.LinearRecurrenceNs138 ℝ (coreArithmeticDef_2880 b) y 35 := ⟨matrix_le_lem_198 a (core_arithmetic_exists_lem_950 b 5 30)⟩
  obtain ⟨Y, -, z, k', t, e⟩ := matrix_linear_le_lem_378 k D.mem
  have m : D.y₀ ∈ matrix_linear_prop_of_mvpoly_poly_lem_2 D.L z := (congrArg (· ∈ matrix_linear_prop_of_mvpoly_poly_lem_2 D.L z) e).mpr ((det_mem_lem_16 ⟨D.n, D.L, z, k'⟩ Y).2 z (mem_connectedComponentIn k'))
  exact ⟨z, (connectedComponentIn_eq m).le (mem_connectedComponentIn k'), matrix_le_lem_198 ((ncard_abs_exists_lem_8 (β := IsPolynomialRingsEqPred490 D.n ℝ) ((coreArithmeticDef_2880 b).abs_lt_lem_418 60) (absDef (coreArithmeticDef_2880 b) _ 60)
    (S := fun z => z ∈ matrix_linear_nonempty_lem_12 D.L ∧ N.mvpolyPolyDef_720 D z = N.mvpolyPolyDef_720 D y) (matrix_linear_prop_lem_1002 (coreArithmeticDef_2880 b) 60) ⟨k', t⟩).2 (PureShimura.R.matrix_linear_eventually_of_mvpoly_poly_lem k).countable).1 (core_arithmetic_exists_lem_950 b 5 60)⟩
theorem sumDef_200 (g : PolynomialRingsNs712 F) : IsPolynomialRingsExistsPred146 (IsCombinatoricsGraphLePred60 F) := fun n L R b l J m =>
  (core_arithmetic_exists_lem_504 ⟨n, L, J, m⟩ b l).imp fun _ h => ⟨h.1, matrix_le_lem_198 h.2 (core_arithmetic_le_lem_2526 g (n := 99) (by omega) R)⟩

theorem val_le_lem_230 {D : PolynomialRingsNs280} {R b : ℕ} (s : ArtinGaloisNs818 D R) (l : A 86 R ≤ b) : IsComplexAnalyticExistsPred D b := by
  have := CoreArithmeticNs186.core_arithmetic_eq_lem_4836.coreArithmeticDef_2880 s.1
  have : complexAnalyticDef_62 (coreArithmeticDef_2880 s.1) D 0 := ⟨s⟩
  obtain ⟨c, -, Z⟩ := CoreArithmeticNs3368.polynomial_rings_eq_lem_776 D.n
  have o : {v | c * CoreArithmeticNs3740.derivDef_10 D D.y₀ v < 1} ∈ nhds D.y₀ :=
    (isOpen_lt (by unfold CoreArithmeticNs3740.derivDef_10 CoreArithmeticNs3740.euclid_norm_eq_lem_8; fun_prop) continuous_const).mem_nhds (by simp [CoreArithmeticNs3740.derivDef_10, CoreArithmeticNs3740.euclid_norm_eq_lem_8])
  obtain ⟨q, a, h⟩ := CoreArithmeticNs186.val_lt_lem_294 (Fin D.n) _ (fun v => ∃ x ∈ D.X, ad D.L ℝ v *ᵥ x = 0 ∧ ∀ w, ad D.L ℝ v *ᵥ w = 0 → ad D.L ℝ x *ᵥ w = 0)
    ((coreArithmeticDef_2880 s.1).abs_lt_lem_418 60) (absDef (coreArithmeticDef_2880 s.1) _ 60) (matrix_linear_prop_lem_1002 (coreArithmeticDef_2880 s.1) 60) ⟨D.y₀, mem_interior_iff_mem_nhds.2 (Filter.mem_of_superset o fun v o =>
      (Z D le_rfl _ (mem_connectedComponentIn D.mem) v (le_of_lt o)).imp fun x k => ⟨k.1, (k.2.2.1 x k.1).2 rfl, k.2.2.2⟩)⟩
  have : K.LinearRecurrenceNs138 ℚ (coreArithmeticDef_2880 s.1) q 65 := ⟨fun y => PolynomialRingsNs274.polynomial_rings_le_lem_1476 (a y.1) (core_arithmetic_exists_lem_950 s.1 5 60)⟩
  obtain ⟨x, hx⟩ := h (matrix_linear_prop_of_prime_lem_26 q) ((dist_self _).trans_le (by positivity))
  obtain ⟨⟨z, ⟨m, e, u⟩, a'⟩, -⟩ := ncard_abs_exists_lem_8 (β := IsPolynomialRingsEqPred490 D.n ℝ) ((coreArithmeticDef_2880 s.1).abs_lt_lem_418 80) (absDef (coreArithmeticDef_2880 s.1) _ 80) (S := fun x => x ∈ D.X ∧
    ad D.L ℝ (matrix_linear_prop_of_prime_lem_26 q) *ᵥ x = 0 ∧ ∀ w, ad D.L ℝ (matrix_linear_prop_of_prime_lem_26 q) *ᵥ w = 0 → ad D.L ℝ x *ᵥ w = 0) (matrix_linear_prop_lem_1002 (coreArithmeticDef_2880 s.1) 80) hx
  replace a' := matrix_le_lem_198 a' (core_arithmetic_exists_lem_950 s.1 5 80)
  replace l := (absDef (coreArithmeticDef_2880 s.1) ((coreArithmeticDef_2880 s.1).convex_measure_le_lem_54 (5 + 80) + 1) 86).trans l
  refine ⟨z, ⟨m, (pi_norm_le_iff_of_nonneg b.cast_nonneg).2 fun i => (Complex.norm_real _).ge.trans
    ((CoreArithmeticNs186.norm_le_lem_130 _ _ (P.coeff_ne_zero_lem_18 Complex.ofRealHom (a' (i, ())))).1.trans (by exact_mod_cast l))⟩, matrix_le_lem_198 a' (Nat.le_of_succ_le l),
    Top.U.submodule_eq_zero_lem_50.2 fun φ ψ => ?_⟩
  have k : ∀ (φ : ℝ →ₗ[ℚ] ℚ) x, ad D.L ℝ (matrix_linear_prop_of_prime_lem_26 x) *ᵥ z = 0 → ad D.L ℚ x *ᵥ (φ ∘ z) = 0 := fun φ x h => by
    rw [← matrix_iff_lem_134, ← matrix_eq_lem_2154, h, Top.U.core_arithmetic_eq_lem_3960]
  refine k ψ _ ?_
  rw [matrix_eq_lem_1910, u _ ((matrix_linear_eq_lem_6016 _ _).trans ((congrArg matrix_linear_prop_of_prime_lem_26 (k φ q e)).trans (funext fun _ => Rat.cast_zero))), neg_zero]
theorem sum_iff_lem (g : PolynomialRingsNs712 F) : CombinatoricsGraphNs366 (IsCombinatoricsGraphLePred60 F) := fun _ R _ s l => val_le_lem_230 s ((core_arithmetic_le_lem_2526 g (n := 99) (by omega) R).trans l)

end PureShimuraBounds.PolynomialRingsNs736.CoreArithmeticNs2006
