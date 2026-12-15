import Proofs.CombinatoricsGraph.HArtinGalois260
import Proofs.CombinatoricsGraph.USumNeZero
import Mathlib.Analysis.Complex.PhragmenLindelof

set_option autoImplicit false
noncomputable section
namespace PureShimura.CoreArithmeticNs3740.H
open Matrix Complex Filter Topology
open W (norm_integral_eq_of_measurable_lem artin_galois_iff_lem_86 coreArithmeticDef_224 IsMatrixMatrixExistsPred24 MatrixLinearReductionNs SchemesCurvesNs450)
open CombinatoricsGraphNs1064 (matrixMatrixDef_4 tensorKronecker IsAbsPropPred2 IsDiffAbsExistsPred CoreArithmeticNs1730 AbelianHeightsNs314 MatrixLinearNs2538)
open N (MatrixLinearNs34 IsTensorLiouvilleMemPred2)
open N.CoreArithmeticNs322 (PolynomialRingsRingNs MatrixLinearNs2564 coreArithmeticDef_1116 core_arithmetic_iff_lem_476)
open CombinatoricsGraphNs1064.Y (IsCombinatoricsGraphExistsPred combinatorics_graph_eq_lem_30 polynomial_rings_eq_lem_5700 card_exists_lem_116 core_arithmetic_eq_lem_9512 combinatorics_graph_eq_zero_lem_30 norm_eq_lem_106 core_arithmetic_eq_lem_1408 combinatorics_graph_mem_lem_288 combinatorics_graph_eq_lem_2154 combinatorics_graph_eq_lem_4870 artinGaloisDef_1432)
open CombinatoricsGraphNs1064.P (schemesCurvesDef_654 core_arithmetic_mem_lem_812 mvpoly_poly_coeff_le_lem_62)
open U
open scoped N.CoreArithmeticNs3758

theorem matrix_eq_lem_1370 {F : ℂ → ℂ} {A M : ℝ} {e : ℕ} (d : ∀ ζ : ℂ, 0 ≤ ζ.im → DifferentiableAt ℂ F ζ)
    (g : ∀ ζ : ℂ, 0 ≤ ζ.im → ‖F ζ‖ ≤ A * (1 + ‖ζ‖) ^ e) (b : ∀ s : ℝ, ‖F s‖ ≤ M) : ‖F I‖ ≤ M := by
  have q : ∀ w : ℂ, 0 ≤ w.re → 0 ≤ w.im → 0 ≤ ((2⁻¹ : ℝ) * (w * w)).im := fun w a b => by
    rw [im_ofReal_mul, mul_im]; nlinarith [mul_nonneg a b]
  have := PhragmenLindelof.quadrant_I (f := fun w => F ((2⁻¹ : ℝ) * (w * w))) (C := M) (z := 1 + I)
    (DifferentiableOn.diffContOnCl fun w m => by
      rw [closure_reProdIm, closure_Ioi] at m
      exact ((d _ (q w m.1 m.2)).comp w (f := fun w : ℂ => (2⁻¹ : ℝ) * (w * w)) (by fun_prop)).differentiableWithinAt)
    ⟨1, one_lt_two, e, Asymptotics.IsBigO.of_bound |A| (eventually_inf_principal.2 (.of_forall fun w m => by
      rw [Real.rpow_one, Real.exp_nat_mul, Real.norm_of_nonneg (by positivity)]
      refine (g _ (q w (le_of_lt m.1) (le_of_lt m.2))).trans (mul_le_mul (le_abs_self A) (pow_le_pow_left₀ (by positivity) ?_ e)
        (by positivity) (abs_nonneg A))
      rw [norm_mul, norm_mul, norm_real, Real.norm_of_nonneg (by norm_num)]
      linarith [Real.quadratic_le_exp_of_nonneg (norm_nonneg w), norm_nonneg w]))⟩
    (fun s _ => by simpa only [ofReal_mul] using b (2⁻¹ * (s * s)))
    (fun s _ => by
      rw [show ((2⁻¹ : ℝ) : ℂ) * (s * I * (s * I)) = (-(2⁻¹ * (s * s)) : ℝ) by push_cast; linear_combination 2⁻¹ * s * s * I_mul_I]
      exact b _) (by simp) (by simp)
  rwa [show ((2⁻¹ : ℝ) : ℂ) * ((1 + I) * (1 + I)) = I by push_cast; linear_combination 2⁻¹ * I_mul_I] at this

variable {D : PolynomialRingsNs280} {x h : IsPolynomialRingsEqPred490 D.n ℝ} {f : IsPolynomialRingsEqPred490 D.n ℝ → ℂ} {k M : ℕ} {P : matrixLinearDef_768 D.n} {T : ℝ}
theorem norm_exists_lem_56 (T : ℝ) (M0 : 0 < M) : ∃ R, ∀ x P, MatrixLinearNs1958 D x P T → ∃ γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 M, ‖arithmeticAction γ x‖ ≤ R := by
  by_cases t : 2 ≤ T
  swap
  · exact ⟨0, fun x P s => absurd s.2.1 t⟩
  have MatrixLinearNs328 : (0 : ℤ) < M := by exact_mod_cast M0
  obtain ⟨S, -, h⟩ := IsSubmoduleIffPred le_rfl t (A := {p : IsPolynomialRingsEqPred490 D.n ℝ × matrixLinearDef_768 D.n // MatrixLinearNs1958 D p.1 p.2 T}) (·.1.1) (·.1.2) (·.2)
    (fun a (i : Fin D.n × Fin D.n) => ((a.1.2.1 i.1 i.2 % M : ℤ) : ℝ)) (N := fun _ => M) (fun _ => M.cast_nonneg) fun a i => by
      exact_mod_cast (abs_of_nonneg (Int.emod_nonneg _ MatrixLinearNs328.ne')).trans_le (Int.emod_lt_of_pos _ MatrixLinearNs328).le
  refine ⟨∑ a ∈ S, ∑ i, T ^ (D.n + complexAnalyticDef_42 D.n) * ‖combinatoricsGraphDef_40 a.1.2 i‖, fun x P s => ?_⟩
  obtain ⟨a, m, g, e⟩ := h ⟨(x, P), s⟩
  refine ⟨_, Subgroup.subset_closure ⟨combinatorics_graph_le_lem_676 g, fun p q => ?_⟩, le_trans ?_ (Finset.single_le_sum
    (f := fun a : {p : IsPolynomialRingsEqPred490 D.n ℝ × matrixLinearDef_768 D.n // MatrixLinearNs1958 D p.1 p.2 T} => ∑ i, T ^ (D.n + complexAnalyticDef_42 D.n) * ‖combinatoricsGraphDef_40 a.1.2 i‖) (fun _ _ => by positivity) m)⟩
  · rw [Units.val_mul, ← P.mul_inv, ← sub_mul, mul_apply]
    exact Finset.dvd_sum fun k _ => Dvd.dvd.mul_right (Int.ModEq.dvd (Int.cast_injective (combinatorics_graph_eq_of_abs_lem_10 ⟨_, rfl⟩ ⟨_, rfl⟩ (e (p, k)))).symm) _
  rw [← (combinatoricsGraphDef_40 a.1.2).sum_repr (arithmeticAction _ x)]
  refine norm_sum_le_of_le _ fun i _ => (norm_smul _ _).trans_le (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
  exact (congrArg abs (combinatorics_graph_lt_lem_786 x i)).trans_le (matrixLinearDef_184 t (s.mvpolyPolySuppDef_10 le_rfl ((matrix_linear_le_lem_1386 (L.matrix_linear_mem_lem_2604 s.1)).trans (matrix_linear_le_lem_1394 le_rfl t)) i) le_rfl)
theorem matrix_linear_exists_lem_786 (h : D.ArtinGaloisNs1316 M k f) {γ} (i : γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 M) (m : x ∈ D.X) : norm_integral_eq_of_measurable_lem D k f (arithmeticAction γ x) = norm_integral_eq_of_measurable_lem D k f x :=
  core_arithmetic_eq_lem_5260 (combinatorics_graph_le_lem_676 i) m (by rw [h.2 γ i x m, norm_mul, norm_pow]; rfl)
theorem matrix_linear_exists_lem_1264 (T : ℝ) (M0 : 0 < M) (h : D.ArtinGaloisNs1316 M k f) : ∃ C, ∀ x P, MatrixLinearNs1958 D x P T → norm_integral_eq_of_measurable_lem D k f x ≤ C := by
  obtain ⟨R, r⟩ := norm_exists_lem_56 (D := D) T M0
  obtain ⟨A, e, b⟩ := h.1.2
  refine ⟨|A| * (1 + R) ^ e, fun x P s => ?_⟩
  obtain ⟨γ, i, l⟩ := r x P s
  have m := CombinatoricsGraphNs1064.P.polynomial_rings_mem_lem_578 (combinatorics_graph_le_lem_676 i) s.1
  exact (matrix_linear_exists_lem_786 h i s.1).ge.trans ((abs_le_lem_2132 m).trans ((b _ m).trans (mul_le_mul (le_abs_self A)
    (pow_le_pow_left₀ (by positivity) (by linarith) e) (by positivity) (abs_nonneg A))))
theorem convexMeasureDef_344 (s : MatrixLinearNs1958 D x P T) {Z : IsPolynomialRingsEqPred490 D.n ℝ} {ρ : ℝ} (z : 𝐐[D, x] Z Z ≤ ρ) (m : prod_eq_lem_152 Z *ᵥ x ∈ D.X) :
    MatrixLinearNs1958 D (prod_eq_lem_152 Z *ᵥ x) P ((1 + 8 * (D.n * (1 + ρ) ^ 2)) * T) := by
  have C := matrix_linear_le_lem_368 s.1
  have IsCoreArithmeticExistsPred468 := (C.complex_analytic_le_lem_20 Z).trans z
  have n0 : (0 : ℝ) ≤ D.n := D.n.cast_nonneg
  have t := s.2.1
  have linear_recurrence_eq_lem_476 := matrix_linear_le_lem_1386 (L.matrix_linear_mem_lem_2604 s.1)
  have linear_recurrence_eq_lem_486 := (C.mvpoly_poly_lin_indep_le_lem Z x).trans (mul_le_mul z linear_recurrence_eq_lem_476 (C.complex_analytic_le_lem_20 x) IsCoreArithmeticExistsPred468)
  have linear_recurrence_eq_lem_500 := (C.mvpoly_poly_lin_indep_le_lem Z _).trans (mul_le_mul z linear_recurrence_eq_lem_486 (C.complex_analytic_le_lem_20 _) IsCoreArithmeticExistsPred468)
  have linear_recurrence_eq_lem_320 := C.core_arithmetic_eq_lem_16788 (x + ⁅Z, x⁆) ((2⁻¹ : ℝ) • ⁅Z, ⁅Z, x⁆⁆)
  rw [← combinatorics_graph_eq_lem_1368, N.A.matrix_linear_le_lem_2160] at linear_recurrence_eq_lem_320
  refine ⟨m, by nlinarith [mul_nonneg n0 (sq_nonneg (1 + ρ))], fun i => (val_mem_lem C _ _).trans (mul_le_mul ?_ (s.2.2 i) (C.complex_analytic_le_lem_20 _)
    (by positivity))⟩
  linarith [C.core_arithmetic_eq_lem_16788 x ⁅Z, x⁆, mul_nonneg IsCoreArithmeticExistsPred468 n0, mul_nonneg IsCoreArithmeticExistsPred468 (mul_nonneg IsCoreArithmeticExistsPred468 n0)]
theorem norm_exists_lem_94 (T ρ : ℝ) (M0 : 0 < M) (h : D.ArtinGaloisNs1316 M k f) : ∃ C, ∀ x P (a : D.MatrixLinearNs1498) c (s : ℝ), MatrixLinearNs1958 D x P T →
    (∀ j, 𝐐[D, x] (card_iff_lem_18 (a.N j)) (card_iff_lem_18 (a.N j)) ≤ ρ) → ‖IsCoreArithmeticExistsPred90 a c k f x s‖ ^ 2 * matrixMatrixDef_4 D x ^ k ≤ C := by
  obtain ⟨C, b⟩ := matrix_linear_exists_lem_1264 ((1 + 8 * (D.n * (1 + D.n ^ 2 * ((2 * M) ^ 2 * |ρ|)) ^ 2)) * T) M0 h
  refine ⟨C ^ 2, fun x P a c s S q => ?_⟩
  have MatrixLinearNs328 : (0 : ℝ) < 2 * M := by positivity
  obtain ⟨γ, g1, g2, coreArithmeticDef_2204⟩ := artinGaloisDef_1432 artinGaloisDef_260 a M fun j => ⌊s * c j / (2 * M)⌋
  have t := combinatorics_graph_eq_lem_168 a (fun j => s * c j - ⌊s * c j / (2 * M)⌋ * (2 * M)) S.1 1
  have t' := (core_arithmetic_eq_lem_9512 artinGaloisDef_260 S.1 (matrix_linear_prop_lem_1686 _ _ _) t (core_arithmetic_mem_lem_812 g2).1).1 ((core_arithmetic_mem_lem_812 g2).2.2 _ t.1)
  rw [show IsAbsPropPred2 D γ * G a _ _ = G a c s by
    rw [coreArithmeticDef_2204, G, G, ← (artinGaloisDef_260 D).2.1]
    exact congrArg (fun z => D.e2 (a.sumDef_266 z)) (funext fun j => by simp only [mvpoly_poly_eq_lem_10, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; push_cast; ring)] at t'
  have e := norm_eq_lem_280 (f := f) (k := k) S.1 t'
  rw [ofReal_im, mul_zero, ofReal_zero, mul_zero, norm_mem_lem_24, matrix_linear_exists_lem_786 h g1 t.1] at e
  refine e.trans_le (pow_le_pow_left₀ sqrt_norm_le_lem_8 (b _ P (convexMeasureDef_344 S ?_ t.1)) 2)
  have m : (a.m : ℝ) ≤ D.n := by exact_mod_cast (by simpa using a.ind.fintype_card_le_finrank : a.m ≤ D.n)
  rw [one_smul]
  refine ((matrix_linear_le_lem_368 S.1).card_sum_le_lem_124 (A := (2 * M) ^ 2 * |ρ|) fun j _ => ?_).trans (by rw [Finset.card_fin]; gcongr)
  rw [N.A.matrix_linear_le_lem_2160]
  exact mul_le_mul (pow_le_pow_left₀ (Int.sub_floor_div_mul_nonneg _ MatrixLinearNs328) (Int.sub_floor_div_mul_lt _ MatrixLinearNs328).le 2)
    ((q j).trans (le_abs_self ρ)) ((matrix_linear_le_lem_368 S.1).complex_analytic_le_lem_20 _) (sq_nonneg _)
variable (hx : x ∈ D.X)
include hx
theorem norm_le_lem_244 {a : D.MatrixLinearNs1498} {c : IsPolynomialRingsEqPred490 a.m ℝ} (T : ∀ ζ : ℂ, 0 ≤ ζ.im → ∃ y, IsTensorLiouvilleMemPred2 D (G a c ζ) x y) (hf : f ∈ D.IsNormAbsExistsPred8) :
    ∃ (A : ℝ) (e : ℕ), ∀ ζ : ℂ, 0 ≤ ζ.im → ‖IsCoreArithmeticExistsPred90 a c k f x ζ‖ ≤ A * (1 + ‖ζ‖) ^ e := by
  obtain ⟨-, A, e, hA⟩ := hf
  obtain ⟨C, _, c1, -⟩ := (combinatoricsGraphDef_36 D).2.2.2.2
  have C0 : 0 ≤ C := (norm_nonneg _).trans (c1 _ mvpoly_poly_coeff_le_lem_62).2.2.2.2
  obtain ⟨B, b, constantZero, hB⟩ := CombinatoricsGraphNs1064.Y.norm_exists_lem_68 a combinatoricsGraphDef_36
  have matrixLinearDef_936 := combinatorics_graph_le_lem_2564 hx
  refine ⟨|A| * (1 + C * (B * (1 + ‖mvpoly_poly_eq_lem_10 c‖) ^ b) ^ 2 / matrixMatrixDef_4 D x) ^ e / matrixMatrixDef_4 D x ^ k, b * 2 * e, fun ζ z => ?_⟩
  obtain ⟨y, t⟩ := T ζ z
  have linear_recurrence_eq_lem_486 := mvpoly_poly_tot_deg_exists_lem_12 hx T le_rfl (mul_nonneg zero_le_two z)
  rw [ofReal_zero, mul_zero, norm_mem_lem_24] at linear_recurrence_eq_lem_486
  have linear_recurrence_eq_lem_500 : ‖IsCoreArithmeticExistsPred90 a c k f x ζ‖ * matrixMatrixDef_4 D x ^ k ≤ ‖f y‖ := (abs_le_of_sq_le_sq' (by
    rw [mul_pow, ← norm_eq_lem_280 hx t]
    exact mul_le_mul_of_nonneg_left ((pow_le_of_le_one (by positivity) (pow_le_one₀ matrixLinearDef_936.le (combinatorics_graph_ne_zero_lem_238 hx)) two_ne_zero).trans
      (pow_le_pow_left₀ matrixLinearDef_936.le linear_recurrence_eq_lem_486 k)) (sq_nonneg _)) sqrt_norm_le_lem_8).2.trans (abs_le_lem_2132 t.1)
  have linear_recurrence_eq_lem_320 := (hB (ζ • mvpoly_poly_eq_lem_10 c) x hx).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
    (show 1 + ‖ζ • mvpoly_poly_eq_lem_10 c‖ ≤ (1 + ‖mvpoly_poly_eq_lem_10 c‖) * (1 + ‖ζ‖) by rw [norm_smul]; linarith [norm_nonneg ζ, norm_nonneg (mvpoly_poly_eq_lem_10 c)]) b) constantZero)
  have linear_recurrence_eq_lem_844 : ‖y‖ ≤ C * (B * (1 + ‖mvpoly_poly_eq_lem_10 c‖) ^ b) ^ 2 / matrixMatrixDef_4 D x * (1 + ‖ζ‖) ^ (b * 2) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ matrixLinearDef_936, pow_mul, mul_assoc, ← mul_pow, mul_assoc, ← mul_pow]
    refine (mul_le_mul_of_nonneg_left linear_recurrence_eq_lem_486 (norm_nonneg y)).trans ?_
    rw [← matrix_linear_eq_lem_12938 hx t, ← mul_assoc]
    exact mul_le_mul (c1 y t.1).2.2.1 (pow_le_pow_left₀ (norm_nonneg _) linear_recurrence_eq_lem_320 2) (sq_nonneg _) C0
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity), mul_assoc, pow_mul _ _ e, ← mul_pow]
  exact linear_recurrence_eq_lem_500.trans ((hA y t.1).trans (mul_le_mul (le_abs_self A) (pow_le_pow_left₀ (by positivity) (by
    linarith [one_le_pow₀ (le_add_of_nonneg_right (norm_nonneg ζ) : (1 : ℝ) ≤ 1 + ‖ζ‖) (n := b * 2)]) e) (by positivity) (abs_nonneg A)))
open L Finset in
theorem mvpoly_poly_ne_zero_of_finrank_compact_lem (m : h ∈ D.pp x) : ∃ (s : ℕ) (τ : Fin s → ℝ) (κ : Fin s → IsPolynomialRingsEqPred490 D.n ℝ) (Y : IsPolynomialRingsEqPred490 D.n ℝ), Lie.ArtinGaloisNs1316 D.L x h τ κ ∧
    ad D.L ℝ (∑ j, κ j) *ᵥ Y = Y ∧ D.SchemesCurvesNs116 (I • mvpoly_poly_eq_lem_10 Y) x (NormedSpace.exp (ad D.L ℝ h) *ᵥ x) ∧
      ∀ σ : ℝ, 0 ≤ σ → ∃ y, D.SchemesCurvesNs116 (I • mvpoly_poly_eq_lem_10 (σ • Y)) x y := by
  obtain ⟨s, e, l, -, matrix_linear_le_lem_2088, o', t2⟩ := artin_galois_eq_lem_2426 D x hx h m
  have p := matrix_linear_mem_lem_2604 hx
  have o : MatrixLinearNs2470 D.L x e := ⟨o'.polynomialRingsDef_124, o'.IsCombinatoricsGraphLtPred14, o'.sl2⟩
  obtain rfl : h = CoreArithmeticNs1650 D.L x e l := t2.trans (sum_congr rfl fun i _ => by rw [sumDef, smul_smul, mul_comm]; rfl)
  refine ⟨s, l, fun a => sumDef D.L x (e a), ∑ i, (-2 * (Real.exp (l i) - 1)) • e i, ⟨rfl, fun a => ⟨(matrix_linear_le_lem_2088 a).1, fun z => (matrix_linear_le_lem_2088 a).2 ?_,
    core_arithmetic_iff_lem_818.2 (sum_exists_lem_280 p _), ?_⟩, fun a a' d => ⟨?_, ?_⟩, fun ε => ?_⟩, ?_, ?_, fun σ z => ?_⟩
  · rw [← o.coreArithmeticDef_42 a, z, sum_eq_zero_lem_176, zero_mulVec]
  · rw [pow_three, ← mulVec_mulVec, ← mulVec_mulVec, o.core_arithmetic_eq_lem_17634 p, mulVec_sub, o.coreArithmeticDef_42, o.core_arithmetic_eq_zero_lem_634 p, mulVec_sub, mulVec_neg, o.coreArithmeticDef_42,
      o.core_arithmetic_eq_zero_lem_634 p, neg_neg]
  · have := o.complexAnalyticDef_2 p (Pi.single a 1) (Pi.single a' 1)
    rwa [core_arithmetic_mem_lem_860, core_arithmetic_mem_lem_860] at this
  · rw [Lie.matrix_linear_le_of_matrix_lem_2, Lie.matrix_linear_le_of_matrix_lem_2, o.core_arithmetic_eq_lem_17634 p, mulVec_sub, o.IsCoreArithmeticLePred4 d, o.core_arithmetic_eq_zero_lem_932 p d, sub_self]
  · have := o.core_arithmetic_eq_zero_lem_332 p (ε := fun a => ((ε a : ℤ) : ℝ)) fun a => by rcases Int.units_eq_one_or (ε a) with q | q <;> simp [q]
    simpa only [CoreArithmeticNs1650, Int.cast_smul_eq_zsmul, Units.smul_def] using this
  · have := o.matrix_linear_mem_lem_16 fun _ => 1
    simp only [CoreArithmeticNs1650, one_smul] at this
    simp only [mulVec_sum, mulVec_smul, this]
  · obtain ⟨c⟩ := matrix_linear_eq_lem_3580 (matrix_linear_eq_lem_5762 p) ((matrix_linear_eq_lem_6326 (e := e) p l).sym p)
    have a := o.matrix_linear_exists_lem_20 p _ c Real.exp
    simp only [← (complex_analytic_eq_lem_660 c).1, Real.exp_neg, Real.exp_zero, one_smul] at a
    convert core_arithmetic_eq_lem_18636 D _ e (fun i => Real.exp (l i)) x hx o' fun i => Real.exp_pos _ using 1
    rw [a, sumDef_200, sub_add_eq_add_sub, add_sub_assoc, ← sum_sub_distrib]
    exact congrArg _ (sum_congr rfl fun i _ => by rw [show N.mvpolyPolyDef_720 D x = matrixDef_210 D.L x from rfl]; module)
  · rw [show σ • ∑ i, (-2 * (Real.exp (l i) - 1)) • e i = ∑ i, (-2 * (1 + σ * (Real.exp (l i) - 1) - 1)) • e i from
      smul_sum.trans (sum_congr rfl fun i _ => by module)]
    exact ⟨_, core_arithmetic_eq_lem_18636 D _ e (fun i => 1 + σ * (Real.exp (l i) - 1)) x hx o' fun i => by
      linarith [mul_nonneg z (sub_nonneg.2 (Real.one_le_exp (matrix_linear_le_lem_2088 i).1.le))]⟩
omit hx

theorem artin_galois_prop_lem_600 (galois_mem_lem : IsSubmoduleLogSumExistsPred) : IsFinrankLePred84 := fun D T M k f M0 hf => by
  obtain ⟨c₀, -, galois_mem_lem⟩ := galois_mem_lem D.n
  obtain ⟨C, b⟩ := norm_exists_lem_94 T (T ^ c₀) M0 hf
  refine ⟨√(C * ((2 ^ (D.n * 2)) ^ 2) ^ k), fun y x h S => Real.le_sqrt_of_sq_le ?_⟩
  obtain ⟨P, -, -, -, K, -⟩ := log_exists_lem_38 S
  have hx := K.1
  obtain ⟨s, τ, κ, Y, F, e, t, u⟩ := mvpoly_poly_ne_zero_of_finrank_compact_lem hx S.pt.2.2.1
  obtain ⟨a, a1, a2⟩ := (galois_mem_lem D le_rfl T 1 y x h s τ κ one_pos S F).2.2.1
  obtain ⟨c, rfl⟩ : ∃ c, IsArtinGaloisLtPred22 a c = Y := (Submodule.mem_span_range_iff_exists_fun ℝ).1 ((a1.top Y).1 e)
  replace t : IsTensorLiouvilleMemPred2 D (G a c I) x y := by rw [G, matrix_linear_eq_zero_lem_604, S.pt.2.2.2]; exact t
  replace u : ∀ ζ : ℂ, 0 ≤ ζ.im → ∃ y, IsTensorLiouvilleMemPred2 D (G a c ζ) x y := fun ζ z => combinatorics_graph_exists_lem_10 hx (by
    rw [G, matrix_linear_eq_zero_lem_604, show (I * ζ.im) • mvpoly_poly_eq_lem_10 (IsArtinGaloisLtPred22 a c) = I • mvpoly_poly_eq_lem_10 (ζ.im • IsArtinGaloisLtPred22 a c) from funext fun i => by simp [mvpoly_poly_eq_lem_10, mul_assoc]]
    exact u _ z)
  obtain ⟨A, e, g⟩ := norm_le_lem_244 (k := k) hx u hf.1
  have matrixLinearDef_936 := combinatorics_graph_le_lem_2564 hx
  have linear_recurrence_eq_lem_476 := fun s => b x P a c s K fun j => matrix_linear_eq_zero_lem_976 x _ ▸ a2 j
  have linear_recurrence_eq_lem_486 := pow_le_pow_left₀ (norm_nonneg _) (matrix_eq_lem_1370 (M := √(C / matrixMatrixDef_4 D x ^ k))
    (fun ζ z => (u ζ z).elim fun _ t => (combinatorics_graph_eq_lem_5738 hx t hf.1.1).differentiableAt) g fun s =>
      Real.le_sqrt_of_sq_le ((le_div_iff₀ (by positivity)).2 (linear_recurrence_eq_lem_476 s))) 2
  have C0 : 0 ≤ C := le_trans (by positivity) (linear_recurrence_eq_lem_476 0)
  rw [Real.sq_sqrt (by positivity), le_div_iff₀ (by positivity)] at linear_recurrence_eq_lem_486
  have linear_recurrence_eq_lem_500 := norm_le_lem_1012 hx (S := {ζ | 0 ≤ ζ.im}) u (u := I * (2 * I.im : ℝ)) (v := I) (t := 2⁻¹) (by norm_num) (by norm_num) fun r m => by
    have m : r.im < 0 := not_le.1 m
    have k := norm_add_le (I - r) I
    have k' := (le_abs_self _).trans (abs_im_le_norm (I - r))
    rw [sub_im, I_im] at k'
    rw [norm_I] at k
    rw [show I * (2 * I.im : ℝ) - r = I - r + I by rw [I_im]; push_cast; ring]
    linarith
  rw [inv_pow, inv_mul_le_iff₀ (by positivity)] at linear_recurrence_eq_lem_500
  have linear_recurrence_eq_lem_320 := artin_galois_eq_lem_2758 hx t
  have abelianHeightsDef_526 : 0 ≤ rho D y x := div_nonneg (mul_pos (combinatorics_graph_le_lem_2564 t.1) matrixLinearDef_936).le (sq_nonneg _)
  have linear_recurrence_eq_lem_844 : ‖CoreArithmeticNs2170 a c x (I * (2 * I.im : ℝ))‖ * rho D y x ≤ matrixMatrixDef_4 D x * (2 ^ (D.n * 2)) ^ 2 :=
    le_of_mul_le_mul_right (by
      rw [mul_assoc, linear_recurrence_eq_lem_320, mul_left_comm, mul_assoc, ← mul_pow, ← sq]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) linear_recurrence_eq_lem_500 2) matrixLinearDef_936.le) (pow_pos (norm_pos_iff.2 (combinatorics_graph_ne_zero_lem_42 hx t)) 2)
  rw [mul_pow, Real.sq_sqrt (by positivity), ← norm_eq_lem_280 hx t, mul_assoc, ← mul_pow]
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) linear_recurrence_eq_lem_844 k) (sq_nonneg _)).trans ?_
  rw [mul_pow, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right linear_recurrence_eq_lem_486 (by positivity)

end PureShimura.CoreArithmeticNs3740.H
