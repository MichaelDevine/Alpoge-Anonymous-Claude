import Proofs.SchemesCurves.ACoprimeEq38
import Proofs.ArtinGalois.CoreArithmeticNs3352PolyIffInj
import Proofs.CoreArithmetic.AMatrixPrimeExists
import Proofs.CoreArithmetic.CoreArithmeticNs1734PrimeExistsPred202
import Proofs.CoreArithmetic.CoreArithmeticNs1734CoreArithmeticNs494
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [PureShimuraBounds.CoreArithmeticNs3352.MvpolyPolyStruct20]
set_option autoImplicit false
noncomputable section
namespace PureShimura.CoreArithmeticNs1734.A
open Matrix PolynomialRingsNs280 K
open CoreArithmeticNs3762 (ArtinGaloisNs3002 mvpoly_poly_eq_lem_4 coeff_deg_sum_mem_lem IsMultiplicativeSpectrumPoint IsArtinGaloisExistsPred334 ComplexAnalyticNs64)
variable {D : PolynomialRingsNs280} {C : D.LinearRecurrenceNs6} {p d : ℕ} [Fact p.Prime] {e : ConvexMeasureNs1330 D C p} {P Q T : ArtinGaloisNs1088 e} {y y' : IsPolynomialRingsEqPred490 D.n ℝ} {α : CoreArithmeticNs1920 D.n ℚ}
  {a a' η : CoreArithmeticNs1920 D.n (PolynomialRingsNs402 p)} {c c' : ComplexAnalyticNs64 e.w C e.s 3} {h h' : CoreArithmeticNs1920 e.s.N ℂ}
variable (h3 : 3 < p)
include h3
omit h3
theorem core_arithmetic_eq_lem_22866 (grp : IsPrimeCoprimeAbsExistsPred2) (core_arithmetic_exists_lem_446 : IsMatrixPrimeExistsPred2) (coeff_nat_deg_sum_iff_lem : IsNcardAbsExistsPred22) (mvpoly_poly_tot_deg_exists_lem_44 : IsCoprimeEqPred) (witt_subspace_eq_lem_800 : IsCoreArithmeticExistsPred110) (fb : IsIdealExistsPred2) (matrix_exists_lem_156 : MatrixLinearNs1452.IsCoreArithmeticExistsPred186) : IsCoreArithmeticExistsPred260 := fun D C g IsCoreArithmeticExistsPred526 => by
  obtain ⟨c1, -, grp⟩ := grp D C g IsCoreArithmeticExistsPred526
  obtain ⟨c2, -, core_arithmetic_exists_lem_446⟩ := core_arithmetic_exists_lem_446 D C g IsCoreArithmeticExistsPred526
  obtain ⟨matrix_linear_eq_lem_12938, -, witt_subspace_eq_lem_800⟩ := witt_subspace_eq_lem_800 D C g IsCoreArithmeticExistsPred526
  obtain ⟨combinatoricsGraphDef_634, -, fb⟩ := fb _ _ g.H g.hH.1
  obtain ⟨combinatoricsGraphDef_290, -, matrix_exists_lem_156⟩ := matrix_exists_lem_156 _ _ g.H g.hH.1
  refine ⟨c1 + c2 + matrix_linear_eq_lem_12938 + combinatoricsGraphDef_634 + combinatoricsGraphDef_290 + 3, by omega, fun p _ e he hc => ?_⟩
  obtain ⟨CoreArithmeticNs3954, G2, ArtinGaloisNs2546, -⟩ := grp p e he (by omega)
  replace core_arithmetic_exists_lem_446 := core_arithmetic_exists_lem_446 p e he (by omega)
  replace witt_subspace_eq_lem_800 := witt_subspace_eq_lem_800 p e he (by omega)
  subst he
  have h3 : 3 < p := by omega
  have n := schemes_curves_eq_of_coprime_lem ArtinGaloisNs2546
  refine ⟨fun P o => ?_, fun P Q => ⟨schemes_curves_eq_lem_1018, fun r => ⟨schemes_curves_eq_lem_772 h3 r, fun T t => t.elim (matrix_linear_le_lem_1102 h3 r) fun t => ?_,
    fun η => schemes_curves_eq_lem_894 h3 n r⟩⟩, fun P c x h u => ⟨fun η g => ?_, fun Q c' x' h' r v => ?_, fun x' t => schemes_curves_exists_lem_166 h3 u (schemes_curves_iff_lem_26.1 t),
      fun Q => schemes_curves_eq_lem_718 h3 u, fun η g c' x' h' v => ?_⟩⟩
  · obtain ⟨y, a, u, k⟩ := n _ o.2 P.y
    obtain ⟨c, m, x, E, w⟩ := polynomial_rings_iff_lem_290 (u.polynomial_rings_eq_lem_4404 o.1)
    obtain ⟨F, v⟩ := schemes_curves_exists_lem_152 (P := (⟨y, a, (1 : CoreArithmeticNs1920 e.s.N ℂ) * E⟩ : ArtinGaloisNs1088 e)) u
    have t := matrix_linear_exists_lem_586 m v k w
    refine ⟨ideal_le_lem_80 u u k (MatrixLinearNs1918.core_arithmetic_eq_lem_114 (u.polynomial_rings_eq_lem_4404 o.1)), ⟨F, c, x, t⟩, ?_, fun η => schemes_curves_eq_lem_1984 h3 n o⟩
    obtain ⟨x', IsCombinatoricsGraphLePred60⟩ := schemes_curves_prop_of_mvpoly_poly_lem_52 coeff_nat_deg_sum_iff_lem mvpoly_poly_tot_deg_exists_lem_44 e.toLoc c.t ⟨c.matrix_linear_eq_zero_of_norm_lem_2, c.tendsto_eq_lem_400⟩ c.measurableDef_2 x
    obtain ⟨Q, ⟨_, _, s, s', j, r⟩, t'⟩ := schemes_curves_exists_lem_166 h3 t IsCombinatoricsGraphLePred60 ((1 : CoreArithmeticNs1920 e.s.N e.K).map e.K.subtype)
    obtain ⟨⟨φ, l⟩, ok⟩ := witt_subspace_eq_lem_800 3 c m
    obtain ⟨-, tensorPower, -, mvpoly_poly_le_of_submodule_lem, -⟩ := coeff_nat_deg_sum_iff_lem.2 p e.toLoc
    obtain ⟨⟨G, f, -⟩, wn⟩ := fb ⊤ p e.μ combinatorics_graph_prop_lem_2 (by omega) (core_arithmetic_le_lem_4040 _) _ _ _ (ok φ l).1 _ e.artinGaloisDef_1360 x' tensorPower mvpoly_poly_le_of_submodule_lem
    obtain ⟨g, ⟨⟨i, -⟩, -⟩, rfl⟩ := (wn G f).1
    refine ⟨Q, (p : e.K) • ((coeffDef_30 p e.H e.μ e.W * g).map e.W.subtype)⁻¹, ideal_le_lem_80 (coprime_eq_lem_38 s :) (coprime_eq_lem_38 s') j r, one_mem _, c, x', t', φ, _, l,
      f, ?_⟩
    rw [Matrix.map_one _ (map_zero _) (map_one _), mul_one, smul_mul_assoc, nonsing_inv_mul]
    rw [← isUnit_iff_isUnit_det, Matrix.map_mul, coeffDef_30, diagonal_map (map_zero _)]
    refine .mul (isUnit_diagonal.2 (Pi.isUnit_iff.2 fun i => ?_)) (i.map e.W.subtype.mapMatrix)
    rw [map_pow, map_natCast, ← e.hϖ]
    exact e.ϖ.isUnit.pow _
  · obtain ⟨_, _, s, s', j, r⟩ := r
    exact ⟨_, _, s, schemes_curves_eq_lem_24 (schemes_curves_eq_lem_1018 t) s', j, r⟩
  · obtain ⟨y, a, E, w, k, o⟩ := schemes_curves_exists_lem_172 u
    exact artin_galois_exists_lem_962 h3 n u.1 (schemes_curves_eq_lem_1472 w η) (core_arithmetic_mem_lem_1212 k.1 (G2 g)) o
  · obtain ⟨x'', h'', s, t⟩ := schemes_curves_exists_lem_206 h3 u r v
    exact ⟨x'', h'', s, schemes_curves_iff_lem_26.2 t⟩
  obtain ⟨y, a, E, w, k, o⟩ := schemes_curves_exists_lem_172 u
  obtain ⟨y', a', E', w', k', o'⟩ := schemes_curves_exists_lem_172 v
  obtain ⟨d, cd, α, hk, (rfl : y' = mvpoly_poly_eq_lem_4 α y), (rfl : a' = matrix_linear_prop_lem_860 p α * (a * η)), f⟩ := schemes_curves_eq_lem_24 (schemes_curves_eq_lem_1018 (schemes_curves_eq_lem_1472 w η)) w'
  obtain ⟨j, -, fl, t⟩ := matrix_linear_prop_of_coprime_lem_6 h3 u.1 v.1 cd hk o o'
  have matrix_linear_eq_lem_7212 : ∀ k ∈ matrix_linear_exists_lem_1216 D p 3, k ∈ e.IsAbsExistsPred234 := fun k u => ⟨1, 1, k, u, complex_analytic_ne_zero_lem_18, by rw [convex_measure_eq_lem_3208, one_mul],
    fun _ _ _ _ E _ => ⟨1, one_mem _, by rw [matrix_mem_lem_142, Matrix.mul_one, Matrix.one_mul]⟩⟩
  have I := (CoreArithmeticNs3954 e.IsAbsExistsPred234 (.inl (.inr rfl))).2
  have s := (I _ (matrix_linear_eq_lem_7212 a k)).2.2 η g
  obtain ⟨d₀, α₀, κ, k₀, hk₀, f₀, sum_eq_lem_2258⟩ := (I _ (matrix_linear_eq_lem_7212 _ k')).2.2 _ (I _ s).2.1
  rw [mul_assoc, core_arithmetic_mem_lem_406 h3 (G2 s), mul_one] at f₀
  obtain ⟨g₁, m₁, e₁⟩ := sum_eq_lem_2258 c u.1 x y E o
  obtain ⟨g₂, m₂, e₂⟩ := core_arithmetic_exists_lem_446 _ _ (complex_analytic_prop_lem_10 (core_arithmetic_eq_lem_25606 hk₀) hk) (by rwa [matrix_eq_lem_1392, f₀, ← mul_assoc, core_arithmetic_eq_lem_19636 hk₀, one_mul]) c u.1 x y E o
  obtain ⟨g₃, m₃, rfl⟩ := e.val_fld_2590.sum_eq_lem_2258 3 3 c u.1 c' v.1 _ _ _ _ _ _ o o'
  refine ⟨j.map e.w.V.subtype, (matrix_exists_lem_156 ⊤ ℂ e.w.V (schemes_curves_ne_zero_lem_136 e.toLoc (by omega)) _ ?_).1 fun i i' => (j i i').2, fun i i' l => ?_,
    matrix_linear_mem_lem_1272 o (f.symm.trans ((Matrix.mul_assoc _ _ _).trans (by rw [t, Matrix.mul_assoc])))⟩
  · rw [matrix_linear_mem_lem_1272 o (t.symm.trans (show _ = g₃ * (g₁ * g₂) * E by
      rw [Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_assoc, ← e₂, ← Matrix.mul_assoc g₁, ← e₁, Matrix.mul_assoc, ← matrix_eq_lem_2252,
        ← mul_assoc, core_arithmetic_eq_lem_13728 hk₀, one_mul]))]
    exact mul_mem m₃ (mul_mem m₁ m₂)
  · have := e.hH.2.2 i
    have := e.hH.2.2 i'
    exact (congrArg e.w.V.subtype (fl i i' (Fin.lt_def.2 (by omega)))).trans (map_zero _)
end PureShimura.CoreArithmeticNs1734.A
