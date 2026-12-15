import Proofs.CoreArithmetic.CoreArithmeticNs1984CoreArithmetic370
import Proofs.ArtinGalois.CoreArithmeticNs3352PolyIffInj
import Proofs.CoreArithmetic.BCoreArithmeticExists
import Proofs.CoreArithmetic.CoreArithmeticNs1984MatrixMatrixExists
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [PureShimuraBounds.CoreArithmeticNs3352.MvpolyPolyStruct20]
set_option autoImplicit false
noncomputable section
namespace PureShimura.ArtinGaloisNs1838.CoreArithmeticNs1984
open Matrix CoreArithmeticNs1734 CoreArithmeticNs1734.K CoreArithmeticNs1734.A CoreArithmeticNs1734.CoreArithmeticNs2402 PolynomialRingsNs280
open CoreArithmeticNs3762 (ArtinGaloisNs3002 mvpoly_poly_eq_lem_4 coeff_deg_sum_mem_lem)
theorem core_arithmetic_prop_lem_804 (coeff_nat_deg_sum_iff_lem : IsNcardAbsExistsPred22) (sum_eq_lem_1098 : IsAbsSumLePred38) (sumZmodDef_10 : IsIdealPrimeAbsExistsPred2) (el : IsIdealExistsPred70) (eps : SumStruct6) (witt_subspace_eq_lem_800 : IsCoreArithmeticExistsPred110) (polynomial_rings_eq_lem_3320 : IsCoreArithmeticIffPred54) (nb : IsPrimeExistsPred236) (span : IsCoprimeExistsPred26) (inc : IsIdealMemPred6)
    (core_arithmetic_eq_lem_5112 : IsCoreArithmeticExistsPred30) (combinatorics_graph_eq_lem_2818 : IsPolynomialRingsMemPred14) (core_arithmetic_prop_lem_3332 : IsPolynomialRingsExistsPred406) (matrix_linear_ne_zero_lem_760 : MatrixLinearNs1452.IsAbsLePred72) (artin_galois_exists_lem_268 : IsPolyDetAbsExistsPred) (combinatoricsGraphDef_234 : IsCoreArithmeticExistsPred448) : IsPolynomialRingsMemPred10 := PureShimura.CoreArithmeticNs1734.CoreArithmeticNs3250.up (
  core_arithmetic_eq_lem_10648 (core_arithmetic_eq_lem_15234 (core_arithmetic_prop_lem_3550 inc)) <| core_arithmetic_eq_lem_10648 (core_arithmetic_eq_lem_15234 core_arithmetic_eq_lem_5112) <| core_arithmetic_eq_lem_10648 combinatorics_graph_eq_lem_2818 <| core_arithmetic_eq_lem_10648 core_arithmetic_prop_lem_3332 <| core_arithmetic_eq_lem_10648 (ideal_eq_lem_218 ⟨coeff_nat_deg_sum_iff_lem, sum_eq_lem_1098, sumZmodDef_10, el, eps, witt_subspace_eq_lem_800, polynomial_rings_eq_lem_3320, nb, span⟩) <|
    core_arithmetic_eq_of_prime_lem_110 fun D _ p _ e _ h3 _ κ _ core_arithmetic_prop_lem_3332 _ combinatorics_graph_eq_lem_2818 _ core_arithmetic_eq_lem_5112 _ inc k E₀ r M matrixDef_390 a ha U φ I mvpoly_poly_le_of_submodule_lem n g m f v => by
  obtain ⟨c1, c2, -⟩ := combinatorics_graph_eq_lem_2818 k E₀ r
  have hs : ∀ g ∈ PolynomialRingsNs1530 e.H e.μ e.artinGaloisDef_1360, g ∈ CoreArithmeticNs1650 e k E₀ := fun g m => by
    rcases k.eq_zero_or_pos with rfl | linear_recurrence_eq_lem_476
    · exact c2 g m (.inl fun _ _ => by simp)
    exact (core_arithmetic_eq_lem_5112 k ⟨⟨CoreArithmeticNs1650 e k E₀, fun a b => c1 _ a _ b⟩, c2 1 ⟨one_mem _, map_one e.artinGaloisDef_1360.mapMatrix⟩ (.inr (one_mem _))⟩ (fun _ h => h.1) c2
      (core_arithmetic_prop_lem_3332 k E₀ linear_recurrence_eq_lem_476 r)).ge m
  let J : CoreArithmeticNs2996 e k := ⟨M, matrixDef_390, a, ha, U, φ, I, mvpoly_poly_le_of_submodule_lem, n⟩
  refine κ.abelian_heights_le_lem_94 r J f fun z s ⟨α, E, al, on⟩ => ?_
  obtain ⟨ε, u, a1, a2, G, b, d1, d2⟩ := κ.IsMvpolyPolyCoeffNeZeroPred r (core_arithmetic_eq_lem_10286 al) on
  have P := κ.convexMeasureDef_8.2.1
  have i : IsSchemesCurvesMemPred4 e.H ε := inc _ ε (by
    have := P.2
    exact IsAdicComplete.le_jacobson_bot _ (Ideal.mem_span_singleton_self _)) a1 ℂ (e.w.V.subtype.comp e.ι) (by
    have γ : MatrixLinearNs1452.ArtinGaloisNs636 e.H ℂ := e.hH.1.tac_step_4 le_rfl (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)).isUnit
    obtain ⟨F, t, ht, f, rfl⟩ := r.1
    obtain ⟨⟨j, h⟩, q, -⟩ := al
    obtain ⟨g₁, m₁, e₁⟩ := B.core_arithmetic_exists_lem_566 combinatoricsGraphDef_234 e (B.submodule_iff_of_lin_indep_lem.1 (B.core_arithmetic_mem_of_norm_lem_12 h3 matrix_linear_ne_zero_lem_760 artin_galois_exists_lem_268 (prime_mem_lem_40 h) (q := ⟨⟨3, Nat.prime_three⟩, h3.ne⟩) (j := 1)
      one_lt_two fun i j => by
        rw [pow_one, ← convex_measure_eq_lem_3208]
        exact core_arithmetic_eq_of_prime_lem_62 e.tac_step_26.1 q i j ⟨⟨3, Nat.prime_three⟩, fun c => e.matrix_linear_le_lem_238 (Eq.dvd (Eq.symm c))⟩)) on
    obtain ⟨g₀, m₀, e₀⟩ := f.sum_eq_lem_2258 _ a ha _ _ E on
    obtain ⟨h₀, n₀, -, f₀⟩ := γ.matrix_linear_exists_lem_162 m₀
    obtain ⟨h₁, n₁, f₁, -⟩ := γ.matrix_linear_exists_lem_162 m₁
    have : mvpolyPolyDef_574 e ε * g₁ = t * h₀ := matrix_linear_mem_lem_1272 on (by
      rw [Matrix.mul_assoc, ← e₁, ← Matrix.mul_assoc, u, e₀, Matrix.mul_assoc, ← Matrix.mul_assoc h₀, f₀, Matrix.one_mul])
    change mvpolyPolyDef_574 e ε ∈ _
    rw [← mul_one (mvpolyPolyDef_574 e ε), ← f₁, ← mul_assoc, this]
    exact mul_mem (mul_mem (MatrixLinearNs1452.matrix_linear_ne_zero_lem_222 ht) n₀) n₁)
  obtain ⟨V, I', π, t, -⟩ := κ.IsMatrixMatrixExistsPred12 J
  obtain ⟨y, ⟨core_arithmetic_le_lem_1694, y2⟩, -⟩ := t.un _ _ z G _ _ P κ.mvpoly_poly_le_of_submodule_lem b i a2 polynomial_rings_eq_lem_4678 d1
  obtain ⟨x, ⟨x1, core_arithmetic_le_lem_5742⟩, -⟩ := t.un _ _ z G _ _ P κ.mvpoly_poly_le_of_submodule_lem b (matrix_linear_le_lem_780 I.fr.1 z) (IsCoreArithmeticEqPred1214 I.fr.2.1 z) (matrix_eq_lem_1314 z I.ok.2.2) d2
  obtain ⟨g', m', c⟩ := t.tr _ y x P κ.convexMeasureDef_8.2.2.1.isPrime (core_arithmetic_le_lem_1694.trans x1.symm)
  rw [← t.hm.1.combinatoricsGraphDef_306, core_arithmetic_le_lem_1694, show z.comp J.U.j = _ from s] at c
  refine κ.sum_eq_lem_20 (J := J) r m (hs _ (matrix_mem_lem_22 (core_arithmetic_mem_lem_1032 κ.tac_step_4 m) m')) ⟨s, α, E, ε, core_arithmetic_eq_lem_10286 al, on, u, ?_⟩ f v
  rw [mul_nonsing_inv_cancel_left _ _ (det_eq_of_matrix_lem_126 (core_arithmetic_mem_lem_352 κ.tac_step_4 m))]
  exact polynomial_rings_eq_lem_6474 (polynomial_rings_eq_lem_6320 core_arithmetic_le_lem_5742) (polynomial_rings_eq_lem_6474 c (polynomial_rings_eq_lem_6806 g' y2)))
end PureShimura.ArtinGaloisNs1838.CoreArithmeticNs1984
