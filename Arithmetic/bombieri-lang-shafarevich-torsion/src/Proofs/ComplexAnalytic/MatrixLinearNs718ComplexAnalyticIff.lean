import Proofs.CoreArithmetic.CoreArithmeticUnitPart43
import Proofs.PolynomialRings.PolynomialRingsNs410MatrixLinearGen
import Proofs.CoreArithmetic.KCombinatoricsGraphNs470
import Proofs.ComplexAnalytic.PolynomialRingsNs410AbelianHeightsNs112
import Proofs.CoreArithmetic.KConvexMeasureNs1594
import Proofs.CombinatoricsGraph.MatrixLinearNs718Matrix726

set_option linter.unusedSectionVars false
open Module Matrix CoreArithmeticNs1168.K PolynomialRingsNs410 ArtinGaloisNs790
noncomputable section
namespace CoreArithmeticNs1650.K.MatrixLinearNs718

variable {g r : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ}

theorem complex_analytic_iff_lem_62 (u : PolynomialRingsNs8 g) : (matrix_linear_le_lem_2338 u).IsSymm := IsSymm.ext fun i j => by simp [matrix_linear_le_lem_2338, Sym2.eq_swap]

theorem diff_ne_zero_lem_10 {u : PolynomialRingsNs8 g} : MatrixLinearNs1282 (matrix_linear_le_lem_2338 u) ↔ ∀ x : Fin g → ℝ, x ≠ 0 → 0 < x ⬝ᵥ (matrix_linear_le_lem_2338 u).map Complex.im *ᵥ x :=
  ⟨fun h x hx => by simpa using h.2.dotProduct_mulVec_pos hx, fun h => ⟨complex_analytic_iff_lem_62 u,
    .of_dotProduct_mulVec_pos (IsHermitian.ext fun i j => by simp [matrix_linear_le_lem_2338, Sym2.eq_swap]) fun x hx => by
      simpa using h x hx⟩⟩

theorem complex_analytic_exists_of_diff_lem (i j : Fin g) : Differentiable ℂ fun u : PolynomialRingsNs8 g => matrix_linear_le_lem_2338 u i j := by
  simp only [matrix_linear_le_lem_2338, of_apply]; fun_prop

theorem abs_eq_lem_992 (h : Ω.IsSymm) (c : ℂ) : ∃ u : PolynomialRingsNs8 g, u.1 = c ∧ matrix_linear_le_lem_2338 u = Ω :=
  ⟨(c, Sym2.lift ⟨fun i j => Ω i j, fun i j => (h.apply i j).symm⟩), rfl, by ext i j; simp [matrix_linear_le_lem_2338]⟩

theorem abs_nonempty_lem_2 : IsOpen {u : PolynomialRingsNs8 g | MatrixLinearNs1282 (matrix_linear_le_lem_2338 u)} ∧ IsPreconnected {u : PolynomialRingsNs8 g | MatrixLinearNs1282 (matrix_linear_le_lem_2338 u)} ∧
    {u : PolynomialRingsNs8 g | MatrixLinearNs1282 (matrix_linear_le_lem_2338 u)}.Nonempty := by
  refine ⟨isOpen_iff_mem_nhds.2 fun u hu => ?_, Convex.isPreconnected fun u hu v core_arithmetic_eq_lem_15176 a b a0 matrix_linear_eq_lem_4104 matrixLinearDef_184 => ?_, ?_⟩
  · obtain ⟨c, c0, hc⟩ := abs_sum_le_of_matrix_lem hu.2
    have h1 : ∀ᶠ x in nhds u, ∀ i j, |((matrix_linear_le_lem_2338 x).map Complex.im - (matrix_linear_le_lem_2338 u).map Complex.im) i j| ≤ c / 2 := by
      simp only [Filter.eventually_all]
      intro i j
      have := Metric.tendsto_nhds.1
        ((Complex.continuous_im.comp (complex_analytic_exists_of_diff_lem i j).continuous).tendsto u) (c / 2) (by positivity)
      filter_upwards [this] with x hx
      exact le_of_lt (by simpa [Real.dist_eq] using hx)
    filter_upwards [h1] with v core_arithmetic_eq_lem_15176
    refine diff_ne_zero_lem_10.2 fun x hx => ?_
    have h2 : |x ⬝ᵥ ((matrix_linear_le_lem_2338 v).map Complex.im - (matrix_linear_le_lem_2338 u).map Complex.im) *ᵥ x| ≤ c / 2 * (∑ i, |x i|) * ∑ i, |x i| := by
      refine abs_sum_le_lem_168 _ _ fun i => ?_
      change |((matrix_linear_le_lem_2338 v).map Complex.im - (matrix_linear_le_lem_2338 u).map Complex.im) i ⬝ᵥ x| ≤ _
      rw [dotProduct_comm]
      exact abs_sum_le_lem_168 _ _ fun j => core_arithmetic_eq_lem_15176 i j
    obtain ⟨i, hi⟩ := Function.ne_iff.1 hx
    have s : 0 < ∑ i, |x i| := (abs_pos.2 hi).trans_le
      (Finset.single_le_sum (f := fun i => |x i|) (fun _ _ => abs_nonneg _) (Finset.mem_univ i))
    rw [sub_mulVec, dotProduct_sub] at h2
    have := hc x
    have := mul_pos c0 (mul_pos s s)
    nlinarith [neg_abs_le (x ⬝ᵥ (matrix_linear_le_lem_2338 v).map Complex.im *ᵥ x - x ⬝ᵥ (matrix_linear_le_lem_2338 u).map Complex.im *ᵥ x)]
  · refine diff_ne_zero_lem_10.2 fun x hx => ?_
    have e : (matrix_linear_le_lem_2338 (a • u + b • v)).map Complex.im = a • (matrix_linear_le_lem_2338 u).map Complex.im + b • (matrix_linear_le_lem_2338 v).map Complex.im := by
      ext i j; simp [matrix_linear_le_lem_2338]
    have h1 := diff_ne_zero_lem_10.1 hu x hx
    have h2 := diff_ne_zero_lem_10.1 core_arithmetic_eq_lem_15176 x hx
    rw [e, add_mulVec, smul_mulVec, smul_mulVec, dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul,
      smul_eq_mul]
    rcases a0.eq_or_lt with rfl | a1
    · obtain rfl : b = 1 := by linarith
      simpa using h2
    · positivity
  · obtain ⟨u, -, hu⟩ := abs_eq_lem_992 (Ω := diagonal fun _ : Fin g => Complex.I) (isSymm_diagonal _) 0
    refine ⟨u, complex_analytic_iff_lem_62 u, ?_⟩
    rw [hu, diagonal_map (by simp)]
    simpa using PosDef.one

theorem abs_eq_lem_1244 : combinatoricsGraphDef_36 r '' {u : PolynomialRingsNs8 g | MatrixLinearNs1282 (matrix_linear_le_lem_2338 u)} = IsAbsExistsPred236 g r := by
  ext y
  constructor
  · rintro ⟨u, hu, rfl⟩
    exact ⟨_, _, hu, Complex.exp_ne_zero _, rfl⟩
  · rintro ⟨W, c, h, c0, rfl⟩
    obtain ⟨u, h1, rfl⟩ := abs_eq_lem_992 h.1 (Complex.log c)
    exact ⟨u, h, by rw [combinatoricsGraphDef_36, h1, Complex.exp_log c0]⟩

theorem diff_analytic_abs_eq_lem : AnalyticOnNhd ℂ (combinatoricsGraphDef_36 r) {u : PolynomialRingsNs8 g | MatrixLinearNs1282 (matrix_linear_le_lem_2338 u)} := by
  rw [analyticOnNhd_pi_iff]
  intro b
  have hp : ∀ i, Differentiable ℂ fun u : PolynomialRingsNs8 g => convex_measure_exists_lem_240 (matrix_linear_le_lem_2338 u) (linear_recurrence_eq_of_computable_lem (polynomialRingsDef_1072 b)) i := by
    intro i
    simp only [convex_measure_exists_lem_240, dotProduct, mulVec, Pi.add_apply]
    exact (Differentiable.fun_sum fun j _ => (complex_analytic_exists_of_diff_lem i j).mul_const _).add_const _
  simp only [combinatoricsGraphDef_36, matrixDef_726, CoreArithmeticNs1748, Pi.smul_apply, smul_eq_mul]
  refine AnalyticOnNhd.mul (analytic_prop_of_diff_on_diff_lem_2 abs_nonempty_lem_2.1 (by fun_prop))
    (AnalyticOnNhd.mul (analytic_prop_of_diff_on_diff_lem_2 abs_nonempty_lem_2.1 ?_) (analytic_eq_of_diff_on_diff_lem_6 abs_nonempty_lem_2.1
      (fun i j => (complex_analytic_exists_of_diff_lem i j).differentiableOn) (differentiable_pi.2 hp).differentiableOn fun _ h => h))
  refine diff_eq_lem_84.comp_differentiableOn ?_
  simp only [dotProduct]
  exact (Differentiable.fun_sum fun i _ => (hp i).const_mul _).differentiableOn

theorem complex_analytic_ne_zero_lem_20 {m : ℕ} (b : MatrixLinearNs1568 (Fin g) m) : m • polynomialRingsDef_1072 b ∈ MatrixLinearNs2444 (Fin g) := by
  refine complex_analytic_iff_lem_32.2 ⟨(fun i => (b.1 i : ℕ), fun i => (b.2 i : ℕ)), ?_⟩
  ext i
  · have : (m : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (b.1 i).pos.ne'
    simp [polynomialRingsDef_1072, IsComplexAnalyticIffPred8]; field_simp
  · have : (m : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (b.1 i).pos.ne'
    simp [polynomialRingsDef_1072, IsComplexAnalyticIffPred8]; field_simp

theorem has_deriv_eq_lem_18 {θ : ℂ → PolynomialRingsStruct384 (Fin g) → ℂ} (t : ∀ᶠ s in nhds 0, CombinatoricsGraphNs470 (fun t : ℚ => ex t) (θ s)) {j : ℕ}
    (h : ∀ a, 2 ^ (j + 2) • a ∈ MatrixLinearNs2444 _ → HasDerivAt (θ · a) 0 0) {x e : PolynomialRingsStruct384 (Fin g)} (hx : 2 ^ (j + 3) • x ∈ MatrixLinearNs2444 _)
    (he : 2 • e ∈ MatrixLinearNs2444 _) : HasDerivAt (fun s => θ s x * θ s (x + e) ^ 3) 0 0 := by
  let a : Fin 4 → PolynomialRingsStruct384 (Fin g) := ![(2 : ℚ) • x + (3 / 2 : ℚ) • e, (1 / 2 : ℚ) • e, (1 / 2 : ℚ) • e, (1 / 2 : ℚ) • e]
  have m : ∀ i (b : MatrixLinearNs1568 (Fin g) 2), 2 ^ (j + 2) • (a i + polynomialRingsDef_1072 b) ∈ MatrixLinearNs2444 _ := fun i b => by
    have linear_recurrence_eq_lem_486 : 2 ^ (j + 2) • polynomialRingsDef_1072 b ∈ MatrixLinearNs2444 _ := by
      rw [pow_succ, mul_smul]; exact nsmul_mem (complex_analytic_ne_zero_lem_20 b) _
    have linear_recurrence_eq_lem_500 : 2 ^ (j + 2) • (1 / 2 : ℚ) • e ∈ MatrixLinearNs2444 _ := by
      convert nsmul_mem he (2 ^ j) using 1
      simp only [← Nat.cast_smul_eq_nsmul ℚ]; push_cast; module
    rw [smul_add]
    refine add_mem ?_ linear_recurrence_eq_lem_486
    fin_cases i
    · convert add_mem hx (nsmul_mem linear_recurrence_eq_lem_500 3) using 1
      simp only [← Nat.cast_smul_eq_nsmul ℚ, a]; simp; module
    all_goals exact linear_recurrence_eq_lem_500
  have d : HasDerivAt (fun s => ((2 : ℂ) ^ g)⁻¹ * ∑ b : MatrixLinearNs1568 (Fin g) 2, ex (IsMatrixSumEqPred2 (polynomialRingsDef_1072 b) (∑ j, a j) : ℚ) *
      ∏ i, θ s (a i + polynomialRingsDef_1072 b)) 0 0 := by
    have := (HasDerivAt.fun_sum (u := Finset.univ) fun (b : MatrixLinearNs1568 (Fin g) 2) _ =>
      (HasDerivAt.fun_finsetProd (u := Finset.univ) fun i _ => h _ (m i b)).const_mul
        (ex (IsMatrixSumEqPred2 (polynomialRingsDef_1072 b) (∑ j, a j) : ℚ))).const_mul ((2 : ℂ) ^ g)⁻¹
    simpa using this
  refine d.congr_of_eventuallyEq ?_
  filter_upwards [t] with s hs
  have e0 : a 0 - (2 : ℚ)⁻¹ • ∑ j, a j = x := by simp [a, Fin.sum_univ_four]; module
  have e1 : (1 / 2 : ℚ) • e - (2 : ℚ)⁻¹ • ∑ j, a j = -(x + e) := by simp [a, Fin.sum_univ_four]; module
  rw [← hs.norm_sum_exists_of_card_lem a, Fin.prod_univ_four, e0]
  change _ = _ * (_ * (_ * θ s ((1 / 2 : ℚ) • e - _) * θ s ((1 / 2 : ℚ) • e - _) * θ s ((1 / 2 : ℚ) • e - _)))
  rw [e1, hs.matrixDef_210.even, Fintype.card_fin]
  field_simp

theorem deriv_eq_zero_of_diff_lem {θ : ℂ → PolynomialRingsStruct384 (Fin g) → ℂ} (t : ∀ᶠ s in nhds 0, CombinatoricsGraphNs470 (fun t : ℚ => ex t) (θ s))
    (p : CombinatoricsGraphNs422 2 (θ 0)) (a : ∀ a, DifferentiableAt ℂ (θ · a) 0)
    (h : ∀ a, 4 • a ∈ MatrixLinearNs2444 _ → deriv (θ · a) 0 = 0) : ∀ a, CoreArithmeticNs834 a → deriv (θ · a) 0 = 0 := by
  have key : ∀ (j : ℕ) x, 2 ^ (j + 2) • x ∈ MatrixLinearNs2444 _ → HasDerivAt (θ · x) 0 0 := by
    intro j
    induction j with
    | zero => exact fun x hx => (a x).hasDerivAt.congr_deriv (h x hx)
    | succ j ih =>
      intro x hx
      obtain ⟨e, he, ne⟩ := p x
      have hy : 2 ^ (j + 3) • (x + e) ∈ MatrixLinearNs2444 _ := by
        rw [smul_add, pow_succ 2 (j + 2), mul_smul _ _ e]
        exact add_mem hx (nsmul_mem he _)
      have d1 := has_deriv_eq_lem_18 t ih hy (e := 0) (by simp)
      have d2 := has_deriv_eq_lem_18 t ih hx he
      simp only [add_zero] at d1
      have u1 := (((a (x + e)).hasDerivAt.mul ((a (x + e)).hasDerivAt.fun_pow 3))).unique d1
      have matrix_linear_mem_lem_1776 : deriv (θ · (x + e)) 0 = 0 := by
        have : 4 * θ 0 (x + e) ^ 3 * deriv (θ · (x + e)) 0 = 0 := by refine Eq.trans ?_ u1; push_cast; ring
        simpa [ne] using this
      have core_arithmetic_eq_lem_20322 := (((a x).hasDerivAt.mul ((a (x + e)).hasDerivAt.fun_pow 3))).unique d2
      have matrix_linear_ne_zero_lem_38 : deriv (θ · x) 0 = 0 := by simpa [matrix_linear_mem_lem_1776, ne] using core_arithmetic_eq_lem_20322
      exact (a x).hasDerivAt.congr_deriv matrix_linear_ne_zero_lem_38
  rintro x ⟨j, hj⟩
  refine (key j x ?_).deriv
  rw [pow_add, mul_comm, mul_smul]
  exact nsmul_mem hj _

end CoreArithmeticNs1650.K.MatrixLinearNs718

end
