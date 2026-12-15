module
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618ConvexMeasureEqPart58
public import Proofs.ConvexMeasure.ConvexMeasureNs878CoreArithmetic2466Part3
public import Proofs.CoreArithmetic.CoreArithmeticConeNsConeCoreArithmeticEqPart2
public import Proofs.ConvexMeasure.ConvexMeasureNs878ConeTendstoCardLePart3
public import Proofs.ConvexMeasure.CombinatoricsGraphNs104ProductsConvexMeasureEq

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace AnalyticZeroFree.Cone.ConvexMeasureNs448
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 PlacedTensorLiouville.MatrixLinearNs1650 CoreArithmeticNs3666 CoreArithmeticNs176

variable {p : ℕ} [Fact p.Prime] {W : primeZmodDef_40 p} [W.IsDense] {D : ConvexMeasureNs90 W} (S : WittSubspaceNs1120 D)
  {n : ℕ} {a b c e : ℕ → ℝ → ℝ≥0} {E : towerBound → ZMod (p ^ n)}

variable {σ : Type} [Fintype σ] [DecidableEq σ] {A : σ → ℕ → ℝ → ℝ≥0} {F : towerBound → σ → ZMod (p ^ n)}

omit [Fact p.Prime] in
theorem artin_galois_eq_lem_208 (ha : ConvexMeasureNs1910 n a) (θ : ℝ≥0) : ConvexMeasureNs1910 n fun i μ => a i μ - θ := by
  obtain ⟨hm, ⟨B, hB⟩, hmono, witt_subspace_eq_zero_lem_174⟩ := ha
  refine ⟨fun m => (hm m).sub measurable_const, ⟨B, fun m μ => tsub_le_self.trans (hB m μ)⟩,
    fun m μ => tsub_le_tsub_right (hmono m μ) θ, fun m hm' => ?_⟩
  funext μ
  simp [witt_subspace_eq_zero_lem_174 m hm']

omit [Fact p.Prime] in
theorem convex_measure_eq_lem_6918 (γ : ℝ → ℝ≥0) (θ : ℝ≥0) :
    AnalyticZeroFree.core_arithmetic_prop_lem_2 p (fun μ => γ μ - θ) = fun μ => AnalyticZeroFree.core_arithmetic_prop_lem_2 p γ μ - θ := by
  funext μ
  by_cases h : μ ∈ matrix_linear_eq_lem_80 p <;> simp [AnalyticZeroFree.core_arithmetic_prop_lem_2, Set.indicator, h]

theorem convex_measure_eq_lem_7328 (ha : ConvexMeasureNs1910 n a) (i : ℕ) : ConvexMeasureNs1140 p (AnalyticZeroFree.core_arithmetic_prop_lem_2 p (a i)) := by
  obtain ⟨hm, ⟨B, hB⟩, -, -⟩ := ha
  refine ⟨(hm i).indicator measurableSet_Ioo, ⟨B, ?_⟩⟩
  rintro _ ⟨μ, -, rfl⟩
  exact (Set.indicator_le_self _ _ μ).trans (hB i μ)

theorem convex_measure_eq_lem_178 {Γ : Type} {Z : towerBound → Γ} {x y : W.M.F} (hx : ConvexMeasureConeNs2 Z x) (hy : ConvexMeasureConeNs2 Z y) : ConvexMeasureConeNs2 Z (x ⊞₂ y) :=
  fun g hg => by rw [convex_measure_eq_lem_3814, hx g hg, hy g hg]

omit [W.IsDense] in
theorem convex_measure_eq_zero_lem_578 (x : W.M.F) : tensorLiouvilleDef_126 (0 : W.M.F) x = 0 := by
  simp [tensorLiouvilleDef_126, norm_integral_eq_of_measurable_lem, dist_comm]


theorem convex_measure_eq_lem_7102 {j : ℕ} : IsConvexMeasureEqPred184 (ConvexMeasureNs878.zmodDef_278 p j 0) (ConvexMeasureNs878.coreArithmeticDef_2466 p j 0 1) := fun _ _ h => congrArg Prod.fst h

theorem inj_eq_lem_156 {j : ℕ} : IsConvexMeasureEqPred184 (ConvexMeasureNs878.zmodDef_278 p j 1) (ConvexMeasureNs878.coreArithmeticDef_2466 p j 0 1) := fun _ _ h => congrArg Prod.snd h

theorem core_arithmetic_eq_of_tendsto_norm_lem {j : ℕ} {a c : ℕ → ℝ → ℝ≥0} (ha : ConvexMeasureNs1910 (j + 1) a) (hc : ConvexMeasureNs1910 (j + 1) c) :
    MatrixLinearNs370.MatrixLinearExpansionNs (ConvexMeasureNs878.convexMeasureDef_122 W j)
      (primeZmodDef_20 S (j + 1) a (ConvexMeasureNs878.zmodDef_278 p j 0) ⊞₂ primeZmodDef_20 S (j + 1) c (ConvexMeasureNs878.zmodDef_278 p j 1))
      (convexMeasureDef_818 D (j + 1) (fun i => AnalyticZeroFree.core_arithmetic_prop_lem_2 p (a i)) (ConvexMeasureNs878.zmodDef_278 p j 0) ⊞₂
        convexMeasureDef_818 D (j + 1) (fun i => AnalyticZeroFree.core_arithmetic_prop_lem_2 p (c i)) (ConvexMeasureNs878.zmodDef_278 p j 1)) := by
  have matrixLinearDef_936 := ConvexMeasureNs878.convex_measure_eq_lem_2302 (p := p) (j := j) 0
  have g1 := ConvexMeasureNs878.convex_measure_eq_lem_2302 (p := p) (j := j) 1
  have matrix_linear_mem_lem_996 : ConvexMeasureNs878.GeneralPosition (ConvexMeasureNs878.IsPrimeIffPred4 p j 0 1) (ConvexMeasureNs878.coreArithmeticDef_2466 p j 0 1) := ConvexMeasureNs878.prime_disjoint_ne_lem_2 (by norm_num)
  have hd : Disjoint ({ConvexMeasureNs878.coreArithmeticDef_1968 p j 0} : Finset CombinatoricsGraphNs16) {ConvexMeasureNs878.coreArithmeticDef_1968 p j 1} := by
    rw [Finset.disjoint_singleton]
    exact fun h => absurd (ConvexMeasureNs878.prime_iff_lem_12.1 h) (by norm_num)
  have h_step_hyp_46456 : Indep (ConvexMeasureNs878.zmodDef_278 p j 0) (ConvexMeasureNs878.zmodDef_278 p j 1) := matrixLinearDef_936.mvpoly_poly_val_le_lem g1 hd
  have core_arithmetic_le_lem_6098 : Indep (ConvexMeasureNs878.zmodDef_278 p j 1) (ConvexMeasureNs878.zmodDef_278 p j 0) := g1.mvpoly_poly_val_le_lem matrixLinearDef_936 hd.symm
  have u0 := matrixLinearDef_936.deriv_norm_eventually_lem
  have u1 := g1.deriv_norm_eventually_lem
  obtain ⟨Ξ, h_step_hyp_16826, R⟩ := ConvexMeasureNs878.convex_measure_exists_lem_546 W j 2
  have ny := convex_measure_eq_lem_2480 (D := D) (j := j + 1) (convex_measure_eq_lem_7328 ha)
  have h_eq_hyp_4662 := convex_measure_eq_lem_2480 (D := D) (j := j + 1) (convex_measure_eq_lem_7328 hc)
  have fx : ConvexMeasureConeNs2 (ConvexMeasureNs878.zmodDef_278 p j 0) (primeZmodDef_20 S (j + 1) a (ConvexMeasureNs878.zmodDef_278 p j 0)) := (convex_measure_eq_lem_180 S ha).eqv.polynomial_rings_exists_lem u0
  have fx' : ConvexMeasureConeNs2 (ConvexMeasureNs878.zmodDef_278 p j 1) (primeZmodDef_20 S (j + 1) c (ConvexMeasureNs878.zmodDef_278 p j 1)) := (convex_measure_eq_lem_180 S hc).eqv.polynomial_rings_exists_lem u1
  have polynomial_rings_eq_lem_7266 := ny.eqv.polynomial_rings_exists_lem u0
  have h_eq_hyp_1952 := h_eq_hyp_4662.eqv.polynomial_rings_exists_lem u1
  have MatrixLinearNs766 := ConvexMeasureNs878.convex_measure_eq_of_zmod_lem_422 (W := W) u0
  have PolynomialRingsNs1846 := ConvexMeasureNs878.convex_measure_eq_of_zmod_lem_422 (W := W) u1
  have matrix_linear_eq_lem_5578 : ConvexMeasureConeNs2 (ConvexMeasureNs878.zmodDef_278 p j 1) (0 : W.M.F) := fun g _ => convex_measure_eq_zero_lem_972 g
  have n0 : MatrixLinearNs370.MatrixLinearExpansionNs Ξ (primeZmodDef_20 S (j + 1) a (ConvexMeasureNs878.zmodDef_278 p j 0))
      (convexMeasureDef_818 D (j + 1) (fun i => AnalyticZeroFree.core_arithmetic_prop_lem_2 p (a i)) (ConvexMeasureNs878.zmodDef_278 p j 0)) := by
    have h := convex_measure_eq_lem_6038 S ha u0
    unfold MatrixLinearNs370.MatrixLinearExpansionNs at h ⊢
    rw [R.two 0 (by norm_num) 1 (by norm_num) (by norm_num) _ _ (matrix_linear_mem_lem_996.convex_measure_prop_lem_1182 (fx.mono convex_measure_eq_lem_7102))
      (matrix_linear_mem_lem_996.convex_measure_prop_lem_1182 (polynomial_rings_eq_lem_7266.mono convex_measure_eq_lem_7102)), convex_measure_eq_lem_5090, MatrixLinearNs370.convex_measure_eq_lem_7576 core_arithmetic_le_lem_6098 PolynomialRingsNs1846.1 PolynomialRingsNs1846.2 MatrixLinearNs766.2 fx polynomial_rings_eq_lem_7266]
    exact h
  have n1 : MatrixLinearNs370.MatrixLinearExpansionNs Ξ (primeZmodDef_20 S (j + 1) c (ConvexMeasureNs878.zmodDef_278 p j 1))
      (convexMeasureDef_818 D (j + 1) (fun i => AnalyticZeroFree.core_arithmetic_prop_lem_2 p (c i)) (ConvexMeasureNs878.zmodDef_278 p j 1)) := by
    have h := convex_measure_eq_lem_6038 S hc u1
    unfold MatrixLinearNs370.MatrixLinearExpansionNs at h ⊢
    rw [R.two 0 (by norm_num) 1 (by norm_num) (by norm_num) _ _ (matrix_linear_mem_lem_996.convex_measure_prop_lem_1182 (fx'.mono inj_eq_lem_156))
      (matrix_linear_mem_lem_996.convex_measure_prop_lem_1182 (h_eq_hyp_1952.mono inj_eq_lem_156)), MatrixLinearNs370.convex_measure_eq_lem_7576 h_step_hyp_46456 MatrixLinearNs766.1 MatrixLinearNs766.2 PolynomialRingsNs1846.2 fx' h_eq_hyp_1952]
    exact h
  have linear_recurrence_eq_lem_476 := R.zmodZmodDef_58 D _ (convex_measure_eq_lem_7328 ha) _ u0 fun i _ ω ω' h => by simpa using congrFun h 0
  have linear_recurrence_eq_lem_486 := R.zmodZmodDef_58 D _ (convex_measure_eq_lem_7328 hc) _ u1 fun i _ ω ω' h => by simpa using congrFun h 1
  have h_step_hyp_58222 : tensorLiouvilleDef_126 (convexMeasureDef_818 D (j + 1) (fun i => AnalyticZeroFree.core_arithmetic_prop_lem_2 p (a i)) (ConvexMeasureNs878.zmodDef_278 p j 0))
      (convexMeasureDef_818 D (j + 1) (fun i => AnalyticZeroFree.core_arithmetic_prop_lem_2 p (c i)) (ConvexMeasureNs878.zmodDef_278 p j 1)) = 0 := by
    have h := ConvexMeasureNs878.convex_measure_eq_lem_3396 h_step_hyp_46456 (ny.coreArithmeticDef_824 _ u0) polynomial_rings_eq_lem_7266 matrix_linear_eq_lem_5578 h_eq_hyp_1952
    rwa [convex_measure_eq_lem_2852, convex_measure_eq_zero_lem_578] at h
  have h_step_hyp_27260 : tensorLiouvilleDef_126 (primeZmodDef_20 S (j + 1) a (ConvexMeasureNs878.zmodDef_278 p j 0)) (primeZmodDef_20 S (j + 1) c (ConvexMeasureNs878.zmodDef_278 p j 1)) = 0 := by
    have h := ConvexMeasureNs878.convex_measure_eq_lem_3396 h_step_hyp_46456 ((convex_measure_eq_lem_180 S ha).coreArithmeticDef_824 _ u0) fx matrix_linear_eq_lem_5578 fx'
    rwa [convex_measure_eq_lem_2852, convex_measure_eq_zero_lem_578] at h
  have hn := (convex_measure_le_lem_3902 R.matrix_linear_eq_lem_3368 linear_recurrence_eq_lem_476 linear_recurrence_eq_lem_486 n0 n1).2 (by rw [h_step_hyp_27260, h_step_hyp_58222])
  unfold MatrixLinearNs370.MatrixLinearExpansionNs at hn ⊢
  rw [R.two 0 (by norm_num) 1 (by norm_num) (by norm_num) _ _
    (matrix_linear_mem_lem_996.convex_measure_prop_lem_1182 (convex_measure_eq_lem_178 (fx.mono convex_measure_eq_lem_7102) (fx'.mono inj_eq_lem_156)))
    (matrix_linear_mem_lem_996.convex_measure_prop_lem_1182 (convex_measure_eq_lem_178 (polynomial_rings_eq_lem_7266.mono convex_measure_eq_lem_7102) (h_eq_hyp_1952.mono inj_eq_lem_156)))] at hn
  exact hn

theorem convex_measure_eq_lem_1854 (n : ℕ) (a c : ℕ → ℝ → ℝ≥0) (E₀ E₁ : towerBound → ZMod (p ^ n)) :
    ideal_mem_of_mvpoly_poly_lem S n ![a, c] (fun ω => ![E₀ ω, E₁ ω]) = primeZmodDef_20 S n a E₀ ⊞₂ primeZmodDef_20 S n c E₁ := by
  unfold ideal_mem_of_mvpoly_poly_lem
  rw [ConvexMeasureNs878.convex_measure_eq_lem_4176]
  rfl

theorem convex_measure_eq_of_zmod_lem_492 {E₀ E₁ : towerBound → ZMod (p ^ n)} (h : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 E₀ E₁)) : MatrixLinearNs1134 fun ω => ![E₀ ω, E₁ ω] := by
  have h' := (MatrixLinearNs370.prime_integral_eq_lem (E₁ := E₀) (E₂ := E₁)).2 h
  convert h' using 2 with ω
  funext α
  fin_cases α <;> rfl

include S in
theorem convex_measure_eq_lem_4674 (ha : ConvexMeasureNs1910 n a) (θ : ℝ≥0) :
    matrixMatrixDef_4 p n a (fun i μ => a i μ - θ) - θ * mass_2 p n (fun i μ => a i μ - θ) =
      matrixMatrixDef_4 p n (fun i μ => a i μ - θ) (fun i μ => a i μ - θ) := by
  have hp : 3 ≤ p := le_trans (by norm_num) S.val_fld_5902
  obtain ⟨hfin, hm, -⟩ := D.log_eq_zero_lem_28
  unfold matrixMatrixDef_4 mass_2
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hi := convex_measure_eq_lem_7328 (p := p) ha i
  have hs : ConvexMeasureNs1140 p fun μ => AnalyticZeroFree.core_arithmetic_prop_lem_2 p (a i) μ - θ := hi.core_arithmetic_prop_lem_12 measurable_const
  simp only [convex_measure_eq_lem_6918, primeIntegralPrimeDef, primeIntegralPrimeDef_2]
  rw [← D.convex_measure_eq_lem_2316 hp, ← integral_const_mul, ← integral_sub]
  · congr 1
    funext μ
    rcases le_total (AnalyticZeroFree.core_arithmetic_prop_lem_2 p (a i) μ) θ with h | h
    · simp [tsub_eq_zero_of_le h]
    · rw [NNReal.coe_sub h]
      ring
  · simpa using (hi.mul hs).integrable_supp_eq_lem (m := D.m) hm
  · simpa using (hs.integrable_supp_eq_lem (m := D.m) hm).const_mul (θ : ℝ)

theorem convex_measure_eq_lem_6726 {j : ℕ} {a c : ℕ → ℝ → ℝ≥0} (ha : ConvexMeasureNs1910 (j + 1) a) (hc : ConvexMeasureNs1910 (j + 1) c) (θ : ℝ≥0) :
    MatrixLinearNs370.core_arithmetic_prop_lem_2 W θ (primeZmodDef_20 S (j + 1) a (ConvexMeasureNs878.zmodDef_278 p j 0) ⊞₂ primeZmodDef_20 S (j + 1) c (ConvexMeasureNs878.zmodDef_278 p j 1)) =
      primeZmodDef_20 S (j + 1) (fun i μ => a i μ - θ) (ConvexMeasureNs878.zmodDef_278 p j 0) ⊞₂
        primeZmodDef_20 S (j + 1) (fun i μ => c i μ - θ) (ConvexMeasureNs878.zmodDef_278 p j 1) := by
  have matrixLinearDef_936 := ConvexMeasureNs878.convex_measure_eq_lem_2302 (p := p) (j := j) 0
  have g1 := ConvexMeasureNs878.convex_measure_eq_lem_2302 (p := p) (j := j) 1
  have matrix_linear_mem_lem_996 : ConvexMeasureNs878.GeneralPosition (ConvexMeasureNs878.IsPrimeIffPred4 p j 0 1) (ConvexMeasureNs878.coreArithmeticDef_2466 p j 0 1) := ConvexMeasureNs878.prime_disjoint_ne_lem_2 (by norm_num)
  have h_ne_hyp_312 : Disjoint ({ConvexMeasureNs878.coreArithmeticDef_1968 p j 0} : Finset CombinatoricsGraphNs16) {ConvexMeasureNs878.coreArithmeticDef_1968 p j 1} := by
    rw [Finset.disjoint_singleton]
    exact fun h => absurd (ConvexMeasureNs878.prime_iff_lem_12.1 h) (by norm_num)
  have h_step_hyp_46456 : Indep (ConvexMeasureNs878.zmodDef_278 p j 0) (ConvexMeasureNs878.zmodDef_278 p j 1) := matrixLinearDef_936.mvpoly_poly_val_le_lem g1 h_ne_hyp_312
  have u0 := matrixLinearDef_936.deriv_norm_eventually_lem
  have u1 := g1.deriv_norm_eventually_lem
  have hp : 3 ≤ p := le_trans (by norm_num) S.val_fld_5902
  have ha' := artin_galois_eq_lem_208 ha θ
  have hc' := artin_galois_eq_lem_208 hc θ
  have hA : ∀ α, ConvexMeasureNs1910 (j + 1) (![a, c] α) := Fin.forall_fin_two.2 ⟨ha, hc⟩
  have hA' : ∀ α, ConvexMeasureNs1910 (j + 1) (![fun i μ => a i μ - θ, fun i μ => c i μ - θ] α) := Fin.forall_fin_two.2 ⟨ha', hc'⟩
  have hF := convex_measure_eq_of_zmod_lem_492 (n := j + 1) matrix_linear_mem_lem_996.deriv_norm_eventually_lem
  have hu : ConvexMeasureConeNs2 (ConvexMeasureNs878.coreArithmeticDef_2466 p j 0 1)
      (primeZmodDef_20 S (j + 1) a (ConvexMeasureNs878.zmodDef_278 p j 0) ⊞₂ primeZmodDef_20 S (j + 1) c (ConvexMeasureNs878.zmodDef_278 p j 1)) :=
    convex_measure_eq_lem_178 (((convex_measure_eq_lem_180 S ha).eqv.polynomial_rings_exists_lem u0).mono convex_measure_eq_lem_7102) (((convex_measure_eq_lem_180 S hc).eqv.polynomial_rings_exists_lem u1).mono inj_eq_lem_156)
  have core_arithmetic_eq_lem_15176 : ConvexMeasureConeNs2 (ConvexMeasureNs878.coreArithmeticDef_2466 p j 0 1) (primeZmodDef_20 S (j + 1) (fun i μ => a i μ - θ) (ConvexMeasureNs878.zmodDef_278 p j 0) ⊞₂
      primeZmodDef_20 S (j + 1) (fun i μ => c i μ - θ) (ConvexMeasureNs878.zmodDef_278 p j 1)) :=
    convex_measure_eq_lem_178 (((convex_measure_eq_lem_180 S ha').eqv.polynomial_rings_exists_lem u0).mono convex_measure_eq_lem_7102) (((convex_measure_eq_lem_180 S hc').eqv.polynomial_rings_exists_lem u1).mono inj_eq_lem_156)
  set u := primeZmodDef_20 S (j + 1) a (ConvexMeasureNs878.zmodDef_278 p j 0) ⊞₂ primeZmodDef_20 S (j + 1) c (ConvexMeasureNs878.zmodDef_278 p j 1) with h_step_hyp_27284
  set v := primeZmodDef_20 S (j + 1) (fun i μ => a i μ - θ) (ConvexMeasureNs878.zmodDef_278 p j 0) ⊞₂
      primeZmodDef_20 S (j + 1) (fun i μ => c i μ - θ) (ConvexMeasureNs878.zmodDef_278 p j 1) with h_step_hyp_56988
  have h_eq_hyp_4536 : ∀ i : ℕ, ∃ B : WittSubspaceNs122, B.Is (ConvexMeasureNs878.coreArithmeticDef_2466 p j 0 1) ∧ ConvexMeasureNs878.convexMeasureDef_874 j θ u i = u ⊞₂ θ • B.mvpoly_poly_eq_lem_14 W := by
    intro i
    have artinGaloisDef_1108 : ConvexMeasureNs878.GeneralPosition (ConvexMeasureNs878.IsPrimeIffPred4 p j (2 * i + 2) (2 * i + 3)) (ConvexMeasureNs878.coreArithmeticDef_2466 p j (2 * i + 2) (2 * i + 3)) :=
      ConvexMeasureNs878.prime_disjoint_ne_lem_2 (by omega)
    have hd : Disjoint (ConvexMeasureNs878.IsPrimeIffPred4 p j 0 1) (ConvexMeasureNs878.IsPrimeIffPred4 p j (2 * i + 2) (2 * i + 3)) :=
      ConvexMeasureNs878.disjoint_eq_lem_14 ⟨by omega, by omega, by omega, by omega⟩
    obtain ⟨B, hB, hneg⟩ := (ConvexMeasureNs878.convex_measure_eq_of_disjoint_lem (W := W) matrix_linear_mem_lem_996 artinGaloisDef_1108 hd).1
    exact ⟨B, hB, by rw [hneg]; rfl⟩
  have hK := closed_abs_eq_lem_2 (X := W.M.F) (ConvexMeasureNs878.coreArithmeticDef_2466 p j 0 1)
  have h_step_hyp_56206 : ∀ i, MatrixLinearNs370.core_arithmetic_prop_lem_2 W θ u = absDef_484 (ConvexMeasureNs878.coreArithmeticDef_2466 p j 0 1) (ConvexMeasureNs878.convexMeasureDef_874 j θ u i) := by
    intro i
    obtain ⟨B, hB, hs⟩ := h_eq_hyp_4536 i
    rw [hs]
    exact abs_le_lem_1736 hB hu θ
  have h_step_hyp_3274 : ∀ i, norm_integral_eq_of_measurable_lem (MatrixLinearNs370.core_arithmetic_prop_lem_2 W θ u) ^ 2 ≤ tensorLiouvilleDef_126 (ConvexMeasureNs878.convexMeasureDef_874 j θ u (0 + i)) (MatrixLinearNs370.core_arithmetic_prop_lem_2 W θ u) := by
    intro i
    have h : tensorLiouvilleDef_126 (ConvexMeasureNs878.convexMeasureDef_874 j θ u (0 + i)) (absDef_484 (ConvexMeasureNs878.coreArithmeticDef_2466 p j 0 1) (ConvexMeasureNs878.convexMeasureDef_874 j θ u (0 + i))) =
        norm_integral_eq_of_measurable_lem (absDef_484 (ConvexMeasureNs878.coreArithmeticDef_2466 p j 0 1) (ConvexMeasureNs878.convexMeasureDef_874 j θ u (0 + i))) ^ 2 :=
      (convex_measure_le_of_closed_lem hK.1 hK.2 (ConvexMeasureNs878.convexMeasureDef_874 j θ u (0 + i))).2.1
    rw [h_step_hyp_56206 (0 + i)]
    exact h.ge
  set ξ := convexMeasureDef_818 D (j + 1) ((fun i => AnalyticZeroFree.core_arithmetic_prop_lem_2 p (a i)) - fun _ _ => θ) (ConvexMeasureNs878.zmodDef_278 p j 0) ⊞₂
      convexMeasureDef_818 D (j + 1) ((fun i => AnalyticZeroFree.core_arithmetic_prop_lem_2 p (c i)) - fun _ _ => θ) (ConvexMeasureNs878.zmodDef_278 p j 1) with hξ
  obtain ⟨C, hC⟩ := ConvexMeasureNs878.IsAbsPropPred D hp (convex_measure_eq_lem_7328 (p := p) ha) (convex_measure_eq_lem_7328 (p := p) hc) θ hu
    (core_arithmetic_eq_of_tendsto_norm_lem S ha hc) hξ
  have mvpoly_poly_ideal_exists_lem_42 : ∀ N : ℕ, norm_integral_eq_of_measurable_lem (MatrixLinearNs370.core_arithmetic_prop_lem_2 W θ u) ^ 2 ≤ norm_integral_eq_of_measurable_lem ξ ^ 2 + C / (N + 1) := by
    intro N
    obtain ⟨r, -, hr, -⟩ := hC 0 N
    have h1 := ConvexMeasureNs878.tendsto_card_le_lem (u := fun i => ConvexMeasureNs878.convexMeasureDef_874 j θ u (0 + i)) h_step_hyp_3274 N
    have h2 := (le_abs_self _).trans
      (abs_le_lem_606 (IsPolynomialRingsExistsPred102 (fun i => ConvexMeasureNs878.convexMeasureDef_874 j θ u (0 + i)) N) (MatrixLinearNs370.core_arithmetic_prop_lem_2 W θ u))
    have core_arithmetic_le_lem_1142 : 0 ≤ norm_integral_eq_of_measurable_lem (MatrixLinearNs370.core_arithmetic_prop_lem_2 W θ u) := dist_nonneg
    have polynomial_rings_eq_lem_496 : 0 ≤ norm_integral_eq_of_measurable_lem (IsPolynomialRingsExistsPred102 (fun i => ConvexMeasureNs878.convexMeasureDef_874 j θ u (0 + i)) N) := dist_nonneg
    have hb : norm_integral_eq_of_measurable_lem (MatrixLinearNs370.core_arithmetic_prop_lem_2 W θ u) ≤ norm_integral_eq_of_measurable_lem (IsPolynomialRingsExistsPred102 (fun i => ConvexMeasureNs878.convexMeasureDef_874 j θ u (0 + i)) N) := by
      nlinarith
    nlinarith [sq_nonneg r, mul_self_le_mul_self core_arithmetic_le_lem_1142 hb]
  have hle : norm_integral_eq_of_measurable_lem (MatrixLinearNs370.core_arithmetic_prop_lem_2 W θ u) ^ 2 ≤ norm_integral_eq_of_measurable_lem ξ ^ 2 := by
    have ht : Tendsto (fun N : ℕ => norm_integral_eq_of_measurable_lem ξ ^ 2 + C * (1 / ((N : ℝ) + 1))) atTop (𝓝 (norm_integral_eq_of_measurable_lem ξ ^ 2 + C * 0)) :=
      tendsto_const_nhds.add (tendsto_one_div_add_atTop_nhds_zero_nat.const_mul C)
    rw [mul_zero, add_zero] at ht
    exact ge_of_tendsto' ht fun N => by rw [mul_one_div]; exact mvpoly_poly_ideal_exists_lem_42 N
  have h_le_hyp_11354 : ∀ i, ConvexMeasureNs1140 p (((fun i => AnalyticZeroFree.core_arithmetic_prop_lem_2 p (a i)) - fun _ _ => θ : ℕ → ℝ → ℝ≥0) i) :=
    fun i => (convex_measure_eq_lem_7328 ha i).core_arithmetic_prop_lem_12 measurable_const
  have h_step_hyp_3590 : ∀ i, ConvexMeasureNs1140 p (((fun i => AnalyticZeroFree.core_arithmetic_prop_lem_2 p (c i)) - fun _ _ => θ : ℕ → ℝ → ℝ≥0) i) :=
    fun i => (convex_measure_eq_lem_7328 hc i).core_arithmetic_prop_lem_12 measurable_const
  have h_eq_hyp_9068 : norm_integral_eq_of_measurable_lem v ^ 2 = matrixMatrixDef_4 p (j + 1) (fun i μ => a i μ - θ) (fun i μ => a i μ - θ) +
      matrixMatrixDef_4 p (j + 1) (fun i μ => c i μ - θ) (fun i μ => c i μ - θ) := by
    rw [← convex_measure_eq_zero_lem_266, h_step_hyp_56988, ← convex_measure_eq_lem_1854 S (j + 1) _ _ (ConvexMeasureNs878.zmodDef_278 p j 0) (ConvexMeasureNs878.zmodDef_278 p j 1), sum_eq_lem_664 S hA' hA' hF,
      Fin.sum_univ_two]
    rfl
  have h_step_hyp_2670 : norm_integral_eq_of_measurable_lem ξ ^ 2 = norm_integral_eq_of_measurable_lem v ^ 2 := by
    rw [h_eq_hyp_9068, ← convex_measure_eq_zero_lem_266, hξ, (ConvexMeasureNs878.convex_measure_eq_lem_4204 D h_le_hyp_11354 h_step_hyp_3590 h_le_hyp_11354 h_step_hyp_3590 matrix_linear_mem_lem_996.deriv_norm_eventually_lem).2,
      (sum_integral_mem_of_zmod_lem_6 (D := D) h_le_hyp_11354 h_le_hyp_11354 0 u0).2.2, (sum_integral_mem_of_zmod_lem_6 (D := D) h_step_hyp_3590 h_step_hyp_3590 0 u1).2.2, D.convex_measure_eq_lem_2316 hp]
    simp only [matrixMatrixDef_4, primeIntegralPrimeDef, convex_measure_eq_lem_6918, Pi.sub_apply]
  obtain ⟨B, hB, hs⟩ := h_eq_hyp_4536 0
  have htop : B.top W = IsMvpolyPolyIdealEqZeroPred12 W (ConvexMeasureNs878.coreArithmeticDef_2466 p j 0 1) := by
    unfold WittSubspaceNs122.top IsMvpolyPolyIdealEqZeroPred12
    rw [show B.polynomialRingsDef_42 = Setoid.ker (ConvexMeasureNs878.coreArithmeticDef_2466 p j 0 1) from Eq.symm hB]
  have hsum : B.top W ⊞₂ B.mvpoly_poly_eq_lem_14 W = 0 := by
    rw [convex_measure_eq_lem_5090]
    exact ConvexMeasureNs878.convex_measure_eq_zero_lem_12 B
  have hip : tensorLiouvilleDef_126 (ConvexMeasureNs878.convexMeasureDef_874 j θ u 0) v = tensorLiouvilleDef_126 u v - θ * tensorLiouvilleDef_126 (B.top W) v := by
    rw [hs]
    exact CoreArithmeticConeNs.core_arithmetic_eq_lem_7050 hsum (ConvexMeasureNs878.convex_measure_eq_zero_lem_62 (ConvexMeasureNs878.convex_measure_eq_lem_4428 hB hu))
      (ConvexMeasureNs878.convex_measure_eq_zero_lem_62 (ConvexMeasureNs878.convex_measure_eq_lem_4428 hB core_arithmetic_eq_lem_15176)) θ
  have huv : tensorLiouvilleDef_126 u v = matrixMatrixDef_4 p (j + 1) a (fun i μ => a i μ - θ) + matrixMatrixDef_4 p (j + 1) c (fun i μ => c i μ - θ) := by
    rw [h_step_hyp_27284, h_step_hyp_56988, ← convex_measure_eq_lem_1854 S (j + 1) a c (ConvexMeasureNs878.zmodDef_278 p j 0) (ConvexMeasureNs878.zmodDef_278 p j 1),
      ← convex_measure_eq_lem_1854 S (j + 1) _ _ (ConvexMeasureNs878.zmodDef_278 p j 0) (ConvexMeasureNs878.zmodDef_278 p j 1), sum_eq_lem_664 S hA hA' hF, Fin.sum_univ_two]
    rfl
  have h_step_hyp_38258 : tensorLiouvilleDef_126 (B.top W) v = mass_2 p (j + 1) (fun i μ => a i μ - θ) + mass_2 p (j + 1) (fun i μ => c i μ - θ) := by
    obtain ⟨ℒ, hfl, hmem, -, h_step_hyp_7524⟩ :=
      S.convex_measure_eq_zero_of_zmod_lem_32 (n := j + 1) (E := ![ConvexMeasureNs878.zmodDef_278 p j 0, ConvexMeasureNs878.zmodDef_278 p j 1]) (MatrixLinearNs370.prime_integral_eq_lem.2 matrix_linear_mem_lem_996.deriv_norm_eventually_lem)
    have hF0 : IsMvpolyPolyIdealEqZeroPred12 W (ConvexMeasureNs878.zmodDef_278 p j 0) ∈ ℒ := hmem 0 _ (Cone.gen (Or.inr (Or.inr rfl)))
    have val_fld_1424 : IsMvpolyPolyIdealEqZeroPred12 W (ConvexMeasureNs878.zmodDef_278 p j 1) ∈ ℒ := hmem 1 _ (Cone.gen (Or.inr (Or.inr rfl)))
    have hP0 := hmem 0 _ (abs_mem_lem_258 S ha' (E := ConvexMeasureNs878.zmodDef_278 p j 0))
    have hP1 := hmem 1 _ (abs_mem_lem_258 S hc' (E := ConvexMeasureNs878.zmodDef_278 p j 1))
    have h_ne_zero_hyp_360 : tensorLiouvilleDef_126 (IsMvpolyPolyIdealEqZeroPred12 W (ConvexMeasureNs878.zmodDef_278 p j 0)) (primeZmodDef_20 S (j + 1) (fun i μ => c i μ - θ) (ConvexMeasureNs878.zmodDef_278 p j 1)) = 0 :=
      h_step_hyp_7524 0 1 _ _ (by decide) (Cone.gen (Or.inr (Or.inr rfl))) (abs_mem_lem_258 S hc')
    have core_arithmetic_le_lem_2474 : tensorLiouvilleDef_126 (IsMvpolyPolyIdealEqZeroPred12 W (ConvexMeasureNs878.zmodDef_278 p j 1)) (primeZmodDef_20 S (j + 1) (fun i μ => a i μ - θ) (ConvexMeasureNs878.zmodDef_278 p j 0)) = 0 :=
      h_step_hyp_7524 1 0 _ _ (by decide) (Cone.gen (Or.inr (Or.inr rfl))) (abs_mem_lem_258 S ha')
    have e1 := hfl.add _ hF0 _ val_fld_1424 _ (hfl.box _ hP0 _ hP1)
    have e2 := hfl.add _ hP0 _ hP1 _ hF0
    have matrix_linear_eq_lem_9940 := hfl.add _ hP0 _ hP1 _ val_fld_1424
    rw [htop, show ConvexMeasureNs878.coreArithmeticDef_2466 p j 0 1 = mvpoly_poly_eq_lem_28 (ConvexMeasureNs878.zmodDef_278 p j 0) (ConvexMeasureNs878.zmodDef_278 p j 1) from rfl, (convex_measure_eq_zero_lem_1022 h_step_hyp_46456).1, h_step_hyp_56988,
      convex_measure_eq_lem_500 (IsMvpolyPolyIdealEqZeroPred12 W (ConvexMeasureNs878.zmodDef_278 p j 0) ⊞₂ IsMvpolyPolyIdealEqZeroPred12 W (ConvexMeasureNs878.zmodDef_278 p j 1)), e1, convex_measure_eq_lem_500 _ (IsMvpolyPolyIdealEqZeroPred12 W (ConvexMeasureNs878.zmodDef_278 p j 0)), e2,
      convex_measure_eq_lem_500 _ (IsMvpolyPolyIdealEqZeroPred12 W (ConvexMeasureNs878.zmodDef_278 p j 1)), matrix_linear_eq_lem_9940, convex_measure_eq_lem_4676 S ha' u0, convex_measure_eq_lem_4676 S hc' u1, h_ne_zero_hyp_360, core_arithmetic_le_lem_2474]
    ring
  have polynomial_rings_le_of_mvpoly_poly_lem_152 : tensorLiouvilleDef_126 (ConvexMeasureNs878.convexMeasureDef_874 j θ u 0) v = norm_integral_eq_of_measurable_lem v ^ 2 := by
    rw [hip, huv, h_step_hyp_38258, h_eq_hyp_9068]
    have ga := convex_measure_eq_lem_4674 S ha θ
    have gc := convex_measure_eq_lem_4674 S hc θ
    linarith
  have hd : dist v (absDef_484 (ConvexMeasureNs878.coreArithmeticDef_2466 p j 0 1) (ConvexMeasureNs878.convexMeasureDef_874 j θ u 0)) ^ 2 ≤
      norm_integral_eq_of_measurable_lem (absDef_484 (ConvexMeasureNs878.coreArithmeticDef_2466 p j 0 1) (ConvexMeasureNs878.convexMeasureDef_874 j θ u 0)) ^ 2 - (2 * tensorLiouvilleDef_126 (ConvexMeasureNs878.convexMeasureDef_874 j θ u 0) v - norm_integral_eq_of_measurable_lem v ^ 2) :=
    (convex_measure_le_of_closed_lem hK.1 hK.2 (ConvexMeasureNs878.convexMeasureDef_874 j θ u 0)).2.2.2.2 v core_arithmetic_eq_lem_15176
  rw [← h_step_hyp_56206 0, polynomial_rings_le_of_mvpoly_poly_lem_152] at hd
  have h2 : dist v (MatrixLinearNs370.core_arithmetic_prop_lem_2 W θ u) ^ 2 = 0 := le_antisymm (by nlinarith) (sq_nonneg _)
  exact (dist_eq_zero.1 ((pow_eq_zero_iff two_ne_zero).1 h2)).symm

end AnalyticZeroFree.Cone.ConvexMeasureNs448
