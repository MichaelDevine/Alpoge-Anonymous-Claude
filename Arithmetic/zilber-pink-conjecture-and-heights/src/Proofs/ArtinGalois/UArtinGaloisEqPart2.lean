import Proofs.CombinatoricsGraph.HAbsLe1170
import Proofs.ArtinGalois.UCoreArithmeticNs96
import Proofs.ArtinGalois.PolynomialRingsNs1260CombinatoricsGraphEq
import Proofs.PolynomialRings.CoreArithmeticNs1418ArtinGaloisNs394

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace PureShimura.H.U
open Matrix Complex MatrixLinearNs2372.CurveReduction MatrixLinearNs2372.ComplexAnalyticNs108.ArtinGaloisNs1548
open MvPolynomial (aeval eval monomial)
open MatrixLinearNs2372.F (linear_recurrence_le_lem)
open MatrixLinearNs2372.ComplexAnalyticNs108 (IsArtinGaloisPropPred116 ArtinGaloisNs1728 mvpoly_poly_coeff_ne_zero_lem)
open scoped IntermediateField
attribute [local irreducible] PureShimuraBounds.A
theorem artin_galois_eq_lem_8760 : PureShimuraBounds.H.IsArtinGaloisEqPred1830 := by
  intro core_arithmetic_le_lem_6338 matrix_linear_ne_zero_lem_412 cls s1 s2 S D ζ submoduleAbsDef_18 m₀ submoduleDef_248 matrix_linear_le_lem_378 matrix_linear_eq_lem_4104 matrix_linear_le_lem_2338
  have abs_lt_lem_418 := submoduleDef_248.mvpoly_poly_tot_deg_le_lem_236.matrix_linear_mem_of_mvpoly_poly_lem_134
  choose m c injDef_100 qc sp using fun t => (show PureShimuraBounds.PolynomialRingsNs768.MatrixLinearNs812 t by cases t; exacts [s2, s1]) D _ ζ submoduleDef_248.hasDerivDef_8 m₀ submoduleAbsDef_18 submoduleDef_248.submoduleDef_248 matrix_linear_eq_lem_4104 matrix_linear_le_lem_378
  choose e polynomial_rings_eq_lem_5644 he using fun t => PureShimuraBounds.ArtinGaloisNs2270.IsMatrixLinearLePred (i := 329) (cls D _ ζ _ m₀ (m t) (c t) (submoduleDef_248.up (PureShimuraBounds.ArtinGaloisNs2270.IsIdealAbsExistsPred le_rfl)) (PureShimuraBounds.ArtinGaloisNs2270.IsIdealAbsExistsPred matrix_linear_eq_lem_4104) (injDef_100 t) (qc t) (PureShimuraBounds.ArtinGaloisNs2270.convexMeasureDef_642 matrix_linear_le_lem_2338))
  choose d core_arithmetic_eq_lem_23704 hd using fun t => CoreArithmeticNs1418.ArtinGaloisNs394.ex <| ((CoreArithmeticNs1418.ArtinGaloisNs394.polynomial_rings_eq_lem_6.pow (c t)).add (CoreArithmeticNs1418.ArtinGaloisNs394.const 1)).add
    ((CoreArithmeticNs1418.ArtinGaloisNs394.polynomial_rings_eq_lem_6.pow (c t)).mul ((((CoreArithmeticNs1418.ArtinGaloisNs394.polynomial_rings_eq_lem_6.pow (c t)).mul (CoreArithmeticNs1418.ArtinGaloisNs394.polynomial_rings_eq_lem_6.pow (c t))).mul CoreArithmeticNs1418.ArtinGaloisNs394.polynomial_rings_eq_lem_6).pow (e t)))
  replace core_arithmetic_eq_lem_23704 : ∀ t, d t ≤ PureShimuraBounds.A 340 submoduleAbsDef_18 := fun t => by
    rw [core_arithmetic_eq_lem_23704]
    have := qc t
    have := polynomial_rings_eq_lem_5644 t
    exact by repeat' first | exact PureShimuraBounds.ArtinGaloisNs2270.IsIdealAbsExistsPred ‹_› | exact PureShimuraBounds.ArtinGaloisNs2270.up ‹_› | exact PureShimuraBounds.ArtinGaloisNs2270.IsAbelianHeightsLePred24 abs_lt_lem_418 (by decide) | with_reducible first | apply PureShimuraBounds.ArtinGaloisNs2270.ad abs_lt_lem_418 | apply PureShimuraBounds.ArtinGaloisNs2270.core_arithmetic_le_lem_90 abs_lt_lem_418 | apply PureShimuraBounds.ArtinGaloisNs2270.tensorPower abs_lt_lem_418 | apply max_le
  refine ⟨4 * (d false + d true) + 1, by
    have := core_arithmetic_eq_lem_23704 true
    have := core_arithmetic_eq_lem_23704 false
    exact by repeat' first | exact PureShimuraBounds.ArtinGaloisNs2270.IsIdealAbsExistsPred ‹_› | exact PureShimuraBounds.ArtinGaloisNs2270.up ‹_› | exact PureShimuraBounds.ArtinGaloisNs2270.IsAbelianHeightsLePred24 abs_lt_lem_418 (by decide) | with_reducible first | apply PureShimuraBounds.ArtinGaloisNs2270.ad abs_lt_lem_418 | apply PureShimuraBounds.ArtinGaloisNs2270.core_arithmetic_le_lem_90 abs_lt_lem_418 | apply PureShimuraBounds.ArtinGaloisNs2270.tensorPower abs_lt_lem_418 | apply PureShimuraBounds.ArtinGaloisNs2270.linear_recurrence_eq_zero_of_submodule_matrix_lem_4 abs_lt_lem_418,
    fun y k _ N η A g ⟨U, a1, a2, den⟩ hs hA => or_iff_not_imp_right.2 fun deriv_norm_integral_le_lem s hs' => ?_⟩
  obtain ⟨v, pr⟩ := ((core_arithmetic_le_lem_6338 D U y (PureShimura.L.abelian_heights_eq_lem_404 a1)).2.1 N).1 den
  have WittSubspaceWeightNs10 : (1 : ℝ) ≤ N := Nat.one_le_cast.2 den.1
  have convexMeasureDef_642 := Real.log_nonneg (show (1 : ℝ) ≤ 3 * N by linarith)
  have d0 := Nat.cast_nonneg (α := ℝ) (Module.finrank ℚ k)
  have val_fld_3528 := hs.1
  obtain ⟨P, p1, p2⟩ : ∃ P : ℕ, 4 * A ≤ P ∧ (P : ℝ) ≤ A ^ 4 := ⟨⌈4 * A⌉₊, Nat.le_ceil _, by
    have := Nat.ceil_lt_add_one (show 0 ≤ 4 * A by linarith)
    have := pow_le_pow_left₀ zero_le_two (show 2 ≤ A by linarith) 3
    nlinarith⟩
  have BinaryPolynomial : 2 ≤ P := by exact_mod_cast (show (2 : ℝ) ≤ P by linarith)
  have P0 : (0 : ℝ) < P := by linarith
  have hk : Module.finrank ℚ k ≤ P := by exact_mod_cast (show (Module.finrank ℚ k : ℝ) ≤ P by linarith)
  have hN : N ≤ 2 ^ P := by
    have := Real.log_le_log (by linarith) (show (N : ℝ) ≤ 3 * N by linarith)
    have := Real.log_two_gt_d9
    exact_mod_cast (Real.log_le_log_iff (x := N) (y := 2 ^ P) (by linarith) (by positivity)).1 (by rw [Real.log_pow]; nlinarith)
  have top : ∀ t, (P : ℝ) ^ d t ≤ A ^ (4 * (d false + d true)) := fun t => (pow_le_pow_left₀ P0.le p2 _).trans (by
    rw [← pow_mul]; exact pow_le_pow_right₀ (by linarith) (by cases t <;> omega))
  have t0 := pow_nonneg (show 0 ≤ A by linarith) (4 * (d false + d true))
  have key := SchemesCurvesNs32 (fun (t : Bool) p => p.Prime ∧ ∃ O : ValuationSubring ℂ, O.valuation (p : ℂ) < 1 ∧ (ArtinGaloisNs2700 (S.C D) y O ↔ ¬ t) ∧
      (t → ∃ σ, ArtinGaloisNs1728 O σ ∧ ∃ a ∈ k, σ a ≠ a ∧ GeneralPosition (S.C D) k y)) (fun _ => 2 * (η / P) + A ^ (4 * (d false + d true))) s (fun p hp => by
    obtain ⟨pp, h⟩ := hs' p hp
    by_cases b : ∃ O : ValuationSubring ℂ, O.valuation (p : ℂ) < 1 ∧ ArtinGaloisNs2700 (S.C D) y O
    · obtain ⟨O, o, b⟩ := b
      exact ⟨false, pp, O, o, by simpa using b, by simp⟩
    · obtain ⟨O, σ, o, i, a, abelian_heights_le_lem_112, n⟩ := matrix_linear_ne_zero_lem_412 k p pp (h.resolve_right b)
      exact ⟨true, pp, O, o, by simpa using fun c => b ⟨O, o, c⟩, fun _ => ⟨σ, i, a, abelian_heights_le_lem_112, n, g⟩⟩) fun t q hq => by
    have o := sp t y k η U N P v q g.1 hs ⟨a1, a2⟩ pr BinaryPolynomial hk hq
    have hd := hd t P BinaryPolynomial
    have CoreArithmeticNs1878 : 1 ≤ P ^ c t := Nat.one_le_pow _ _ (by omega)
    rw [← Nat.cast_pow] at o
    beta_reduce at hd
    generalize P ^ c t = Q at o hd CoreArithmeticNs1878
    have ComplexAnalyticNs62 := Nat.mul_le_mul CoreArithmeticNs1878 CoreArithmeticNs1878
    have u1 : P ≤ Q * Q * P := Nat.le_mul_of_pos_left P ComplexAnalyticNs62
    have core_arithmetic_eq_lem_20322 : Q ≤ Q * Q * P := by rw [mul_assoc]; exact Nat.le_mul_of_pos_right Q (Nat.mul_pos CoreArithmeticNs1878 (by omega))
    have hd' : (Q : ℝ) + 1 + Q * ((Q * Q * P : ℕ) : ℝ) ^ e t ≤ P ^ d t := by exact_mod_cast hd
    have IsValProdExistsPred : (1 : ℝ) ≤ Q := Nat.one_le_cast.2 CoreArithmeticNs1878
    have polynomial_rings_lt_lem_158 : (0 : ℝ) ≤ ((Q * Q * P : ℕ) : ℝ) ^ e t := by positivity
    have := CoreArithmeticNs96.log_card_sum_le_lem_2 (W := ConvexMeasureGenNs (S.C D) ζ m₀ (m t) (c t) Q η y v) o (B := Q * (η + 1) / (Q * Q * P : ℕ) + ((Q * Q * P : ℕ) : ℝ) ^ e t)
      (by positivity) (by
        rintro r ⟨I, x, k', _, y', w, rfl, mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406, polynomial_rings_eq_lem_3516, polynomial_rings_exists_lem_690, core_arithmetic_le_lem_4402⟩
        refine ((he t I x k' y' U N _ v r w mvpoly_poly_eq_lem_1986 (core_arithmetic_le_lem_4402 _ core_arithmetic_eq_lem_20322).1 polynomial_rings_eq_lem_4406 ⟨a1, a2⟩ pr (BinaryPolynomial.trans u1) (polynomial_rings_eq_lem_3516.trans core_arithmetic_eq_lem_20322)
          (hN.trans (Nat.pow_le_pow_right two_pos u1)) (core_arithmetic_le_lem_4402 _ core_arithmetic_eq_lem_20322).2).resolve_left fun h => deriv_norm_integral_le_lem (polynomial_rings_eq_lem_1980 h ?_)).trans (by gcongr)
        rw [pow_succ]; nlinarith [top t])
    have e1 : (Q : ℝ) * (Q * (η + 1) / (Q * Q * P : ℕ)) = η / P + 1 / P := by push_cast; field_simp
    have e2 : (1 : ℝ) / P ≤ 1 := (div_le_one P0).2 (by linarith)
    rw [mul_add, e1] at this
    linarith [top t]
  have matrix_linear_eq_lem_9940 : 4 * (η / P) ≤ η / A := by
    rw [← mul_div_assoc, div_le_div_iff₀ P0 (by linarith)]; nlinarith
  rw [Fintype.sum_bool] at key
  rw [pow_succ]; nlinarith
end PureShimura.H.U
namespace PureShimura.MatrixLinearNs1216.PolynomialRingsNs1260
open Matrix Complex PureShimura.PolynomialRingsNs280 PureShimura.H Filter Topology Metric
open MvPolynomial (eval)
open MatrixLinearNs2372.ComplexAnalyticNs108 (AbelianHeightsNs314 CoreArithmeticNs908 IsMvpolyPolyNormEqZeroPred polynomial_rings_eq_lem_776 matrix_linear_eventually_lem_124 ConvexMeasureNs2124 PolynomialRingsNs10 mvpolyPolyMvpolyDef_446 convex_measure_eq_lem_4730 ConvexMeasureNs104 ArtinGaloisClosureNs IsMatrixLinearExistsPred384 CoreArithmeticNs1746)
open MatrixLinearNs2372.MatrixLinearNs1428 (MatrixLinearNs4)
open PureShimura.ComplexAnalyticNs6 (CoreArithmeticNs1034 WittSubspaceNs134 TensorLiouvilleUltraNs AnalyticMvpolyPolyStruct IsAbsEqPred26 complexAnalyticDef_36 IsMultiplicativeSpectrumPoint complexAnalyticDef_90)
attribute [local irreducible] PureShimuraBounds.A
theorem artin_galois_eq_lem_3180 {submoduleAbsDef_18 : ℕ} (abs_lt_lem_418 : PureShimuraBounds.ContainsSpecialLinear submoduleAbsDef_18) (S : WittSubspaceNs1120) (D : PolynomialRingsNs280) (sz : ∃ c ≤ submoduleAbsDef_18, PureShimuraBounds.H.coreArithmeticDef_1520 S D c) (sum_mem_of_ideal_lem_10 : ∃ c ≤ submoduleAbsDef_18, PureShimuraBounds.H.IsCoreArithmeticEqPred2966 S D c) :
    ∃ c ≤ PureShimuraBounds.A 9 submoduleAbsDef_18, PureShimuraBounds.PolynomialRingsNs1464 (S.C D) c := by
  obtain ⟨c, q, sz⟩ := sz
  obtain ⟨c', q', sum_mem_of_ideal_lem_10⟩ := sum_mem_of_ideal_lem_10
  refine ⟨(c + 2) * (c' + 3), by repeat' first | exact PureShimuraBounds.ArtinGaloisNs2270.IsIdealAbsExistsPred ‹_› | exact PureShimuraBounds.ArtinGaloisNs2270.up ‹_› | exact PureShimuraBounds.ArtinGaloisNs2270.IsAbelianHeightsLePred24 abs_lt_lem_418 (by decide) | with_reducible first | apply PureShimuraBounds.ArtinGaloisNs2270.ad abs_lt_lem_418 | apply PureShimuraBounds.ArtinGaloisNs2270.core_arithmetic_le_lem_90 abs_lt_lem_418 | apply PureShimuraBounds.ArtinGaloisNs2270.tensorPower abs_lt_lem_418 | apply PureShimuraBounds.ArtinGaloisNs2270.linear_recurrence_eq_zero_of_submodule_matrix_lem_4 abs_lt_lem_418,
    fun y k N hk hN => or_iff_not_imp_right.2 fun no => ?_⟩
  obtain ⟨k₀, g⟩ := artin_galois_exists_lem_80 hk
  haveI := hk.2.1
  haveI := g.1.2.1
  haveI : NumberField k₀ := {}
  have d0 : (Module.finrank ℚ k₀ : ℝ) ≤ Module.finrank ℚ k := Nat.cast_le.2 (IntermediateField.finrank_le_of_le_right (g.2 k hk))
  have d1 : (1 : ℝ) ≤ Module.finrank ℚ k := Nat.one_le_cast.2 Module.finrank_pos
  have l1 : 1 ≤ Real.log (3 * N) := by
    obtain ⟨_, -, -, n, -⟩ := hN
    have : (1 : ℝ) ≤ N := Nat.one_le_cast.2 n
    exact (Real.le_log_iff_exp_le (by linarith)).2 (by linarith [Real.exp_one_lt_three])
  have abelianHeightsDef_260 := le_mul_of_one_le_right (zero_le_one.trans d1) l1
  have complexAnalyticDef_38 := le_mul_of_one_le_left (zero_le_one.trans l1) d1
  rw [pow_mul] at no ⊢
  obtain ⟨a1, a2⟩ : Module.finrank ℚ k₀ + Real.log (3 * N) + 2 ≤ (Module.finrank ℚ k * Real.log (3 * N) + 2) ^ (c + 2) ∧
      2 * ((Module.finrank ℚ k₀ : ℝ) + 2) ^ c ≤ (Module.finrank ℚ k * Real.log (3 * N) + 2) ^ (c + 2) := by
    have u := pow_le_pow_left₀ (by positivity) (add_le_add (d0.trans abelianHeightsDef_260) (le_refl 2)) c
    generalize Module.finrank ℚ k * Real.log (3 * N) = W at abelianHeightsDef_260 complexAnalyticDef_38 u ⊢
    have u1 : 1 ≤ (W + 2) ^ c := one_le_pow₀ (by linarith)
    have core_arithmetic_eq_lem_20322 : 2 * W + 2 ≤ (W + 2) ^ 2 := by nlinarith
    rw [pow_add]
    exact ⟨by nlinarith, by nlinarith⟩
  generalize (Module.finrank ℚ k * Real.log (3 * N) + 2) ^ (c + 2) = A at no a1 a2 ⊢
  have A2 : 2 ≤ A := by linarith [(Module.finrank ℚ k₀).cast_nonneg (α := ℝ)]
  have A1 : 1 ≤ A ^ c' := one_le_pow₀ (by linarith)
  obtain ⟨η, h⟩ := matrix_linear_exists_lem_484 g.1
  have st : ∀ n : ℕ, (S.C D).PolynomialRingsNs56 k₀ y (η * (1 / 2) ^ n + A * (A ^ c' + 1)) := fun n => by
    induction n with
    | zero => exact combinatorics_graph_eq_lem_3968 h le_rfl (by rw [pow_zero, mul_one]; exact le_add_of_nonneg_right (by positivity))
    | succ n ih =>
      refine combinatorics_graph_eq_lem_3968 (sz y k₀ _ g.1 ((sum_mem_of_ideal_lem_10 y k₀ N _ A g hN ih a1).resolve_right fun ⟨U, X, mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406, polynomial_rings_eq_lem_3516, polynomial_rings_exists_lem_690, core_arithmetic_le_lem_4402⟩ =>
        no ⟨U, X, mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406, polynomial_rings_eq_lem_3516, polynomial_rings_exists_lem_690, core_arithmetic_le_lem_4402.trans (pow_le_pow_right₀ (by linarith) (by omega))⟩)) le_rfl ?_
      have := ih.1
      refine (mul_le_mul_of_nonneg_right ((le_div_iff₀' two_pos).2 a2) (by positivity)).trans_eq ?_
      field_simp
      ring
  obtain ⟨n, hn⟩ := (((tendsto_pow_atTop_nhds_zero_of_lt_one one_half_pos.le one_half_lt_one).const_mul η).eventually_lt_const
    (by rw [mul_zero]; exact one_pos)).exists
  refine combinatorics_graph_eq_lem_3968 (st n) (g.2 k hk) ?_
  have : 4 * A ≤ A ^ 3 := by nlinarith [mul_nonneg (sub_nonneg.2 A2) (sq_nonneg (A + 1))]
  rw [pow_add]
  nlinarith
theorem matrix_linear_eq_lem_4618 {D : PolynomialRingsNs280} {C : D.LinearRecurrenceNs6} {c c' : ℕ} (h : PureShimuraBounds.PolynomialRingsNs1464 C c) (l : c ≤ c') : PureShimuraBounds.PolynomialRingsNs1464 C c' := fun y k N a b => by
  have : 0 ≤ Real.log (3 * N) := by exact_mod_cast Real.log_natCast_nonneg (3 * N)
  have e := pow_le_pow_right₀ (show 1 ≤ Module.finrank ℚ k * Real.log (3 * N) + 2 from
    one_le_two.trans (le_add_of_nonneg_left (by positivity))) l
  exact (h y k N a b).imp (combinatorics_graph_eq_lem_3968 · le_rfl e) fun ⟨U, X, p, q, r, s, t⟩ => ⟨U, X, p, q, r, s, t.trans e⟩
theorem core_arithmetic_eq_lem_1284 : PureShimuraBounds.H.IsValExistsPred46 := fun S D _ abs_lt_lem_418 sz sum_mem_of_ideal_lem_10 => let ⟨_, q, h⟩ := artin_galois_eq_lem_3180 abs_lt_lem_418 S D sz sum_mem_of_ideal_lem_10; matrix_linear_eq_lem_4618 h q
theorem artin_galois_eq_lem_5498 : PureShimuraBounds.H.IsArtinGaloisEqPred492 := fun matrix_linear_le_lem_378 artin_galois_eq_lem_9418 sum_mem_of_ideal_lem_10 ht S D R i => by
  have abs_lt_lem_418 := i.mvpoly_poly_tot_deg_le_lem_236.matrix_linear_mem_of_mvpoly_poly_lem_134
  have u : R ≤ PureShimuraBounds.A 20 R := PureShimuraBounds.ArtinGaloisNs2270.IsIdealAbsExistsPred le_rfl
  obtain ⟨ζ, a, z, e, m, b, matrix_linear_le_lem_2338⟩ := artin_galois_eq_lem_9418 D _ R abs_lt_lem_418 i.r i.cl i.matrix_linear_le_lem_2338
  exact matrix_linear_eq_lem_4618 (ht S D (PureShimuraBounds.A 380 R) (PureShimuraBounds.ArtinGaloisNs2270.matrix_linear_mem_of_mvpoly_poly_lem_134 abs_lt_lem_418) (PureShimuraBounds.ArtinGaloisNs2270.convexMeasureDef_642 i.sz) (PureShimuraBounds.ArtinGaloisNs2270.IsMatrixLinearLePred (sum_mem_of_ideal_lem_10 S D ζ _ m ⟨i.mvpoly_poly_tot_deg_le_lem_236.up u, z, ⟨PureShimuraBounds.ArtinGaloisNs2270.matrix_linear_mem_of_mvpoly_poly_lem_134 abs_lt_lem_418, i.r.trans u, a, PureShimuraBounds.H.combinatorics_graph_le_lem_2430 i.cl u⟩,
    PureShimuraBounds.ArtinGaloisNs2270.convexMeasureDef_642 i.artin_galois_le_lem_818, PureShimuraBounds.ArtinGaloisNs2270.convexMeasureDef_642 i.norm_le_lem_740, e⟩ (matrix_linear_le_lem_378 S D) (b.trans u) (PureShimuraBounds.ArtinGaloisNs2270.convexMeasureDef_642 matrix_linear_le_lem_2338)))) (PureShimuraBounds.ArtinGaloisNs2270.core_arithmetic_le_lem_2860.le.trans (PureShimuraBounds.ArtinGaloisNs2270.core_arithmetic_le_lem_5182 (by decide)))
end PureShimura.MatrixLinearNs1216.PolynomialRingsNs1260
