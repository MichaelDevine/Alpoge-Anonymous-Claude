import Proofs.ComplexAnalytic.TorusFourierNs22MvpolyPolyNorm
import Proofs.CombinatoricsGraph.ArtinGaloisNs1422PolynomialRingsNs1338
import Proofs.SchemesCurves.TorusFourierNs22SumProdEq

section
open ExplicitBounds.ConvexMeasureNs1662
open Module Matrix
noncomputable section
namespace ExplicitBounds.TorusFourierNs22.ArtinGaloisNs1422.Cone

variable {g r : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ}

theorem convex_measure_iff_lem_286 (u : PolynomialRingsNs42 g) : (matrixDef_682 u).IsSymm :=
  IsSymm.ext fun i j => by simp [matrixDef_682, Sym2.eq_swap]

theorem convex_measure_ne_zero_lem_18 {u : PolynomialRingsNs42 g} :
    ComplexAnalyticNs12 (matrixDef_682 u) ↔ ∀ x : Fin g → ℝ, x ≠ 0 →
    0 < x ⬝ᵥ (matrixDef_682 u).map Complex.im *ᵥ x :=
  ⟨fun h x hx => by simpa using h.2.dotProduct_mulVec_pos hx, fun h => ⟨convex_measure_iff_lem_286 u,
    .of_dotProduct_mulVec_pos (IsHermitian.ext fun i j => by
      simp [matrixDef_682, Sym2.eq_swap]) fun x hx => by
      simpa using h x hx⟩⟩

theorem convex_measure_eq_of_diff_lem_18 (i j : Fin g) :
    Differentiable ℂ fun u : PolynomialRingsNs42 g => matrixDef_682 u i j := by
  simp only [matrixDef_682, of_apply]; fun_prop

theorem convex_measure_eq_lem_6272 (h : Ω.IsSymm) (c : ℂ) :
    ∃ u : PolynomialRingsNs42 g, u.1 = c ∧ matrixDef_682 u = Ω :=
  ⟨(c, Sym2.lift ⟨fun i j => Ω i j, fun i j => (h.apply i j).symm⟩), rfl, by
    ext i j; simp [matrixDef_682]⟩

theorem abs_nonempty_lem :
    IsOpen {u : PolynomialRingsNs42 g | ComplexAnalyticNs12 (matrixDef_682 u)} ∧
    IsPreconnected {u : PolynomialRingsNs42 g | ComplexAnalyticNs12 (matrixDef_682 u)} ∧
    {u : PolynomialRingsNs42 g | ComplexAnalyticNs12 (matrixDef_682 u)}.Nonempty := by
  refine ⟨isOpen_iff_mem_nhds.2 fun u hu => ?_, Convex.isPreconnected fun u hu v core_arithmetic_eq_lem_15176 a b a0 matrix_linear_eq_lem_4104 matrixLinearDef_184 =>
    ?_, ?_⟩
  · obtain ⟨c, c0, hc⟩ := abs_sum_le_of_matrix_lem_2 hu.2
    have h1 : ∀ᶠ x in nhds u, ∀ i j,
      |((matrixDef_682 x).map Complex.im - (matrixDef_682 u).map Complex.im) i j| ≤ c / 2 := by
      simp only [Filter.eventually_all]
      intro i j
      have := Metric.tendsto_nhds.1
        ((Complex.continuous_im.comp (convex_measure_eq_of_diff_lem_18 i j).continuous).tendsto u)
          (c / 2) (by positivity)
      filter_upwards [this] with x hx
      exact le_of_lt (by simpa [Real.dist_eq] using hx)
    filter_upwards [h1] with v core_arithmetic_eq_lem_15176
    refine convex_measure_ne_zero_lem_18.2 fun x hx => ?_
    have h2 : |x ⬝ᵥ ((matrixDef_682 v).map Complex.im - (matrixDef_682 u).map Complex.im) *ᵥ x| ≤ c /
      2 * (∑ i, |x i|) * ∑ i, |x i| := by
      refine abs_sum_le_lem_148 _ _ fun i => ?_
      change |((matrixDef_682 v).map Complex.im - (matrixDef_682 u).map Complex.im) i ⬝ᵥ x| ≤ _
      rw [dotProduct_comm]
      exact abs_sum_le_lem_148 _ _ fun j => core_arithmetic_eq_lem_15176 i j
    obtain ⟨i, hi⟩ := Function.ne_iff.1 hx
    have s : 0 < ∑ i, |x i| := (abs_pos.2 hi).trans_le
      (Finset.single_le_sum (f := fun i => |x i|) (fun _ _ => abs_nonneg _) (Finset.mem_univ i))
    rw [sub_mulVec, dotProduct_sub] at h2
    have := hc x
    have := mul_pos c0 (mul_pos s s)
    nlinarith [neg_abs_le (x ⬝ᵥ (matrixDef_682 v).map Complex.im *ᵥ x - x ⬝ᵥ
      (matrixDef_682 u).map Complex.im *ᵥ x)]
  · refine convex_measure_ne_zero_lem_18.2 fun x hx => ?_
    have e : (matrixDef_682 (a • u + b • v)).map Complex.im = a • (matrixDef_682 u).map Complex.im +
      b • (matrixDef_682 v).map Complex.im := by
      ext i j; simp [matrixDef_682]
    have h1 := convex_measure_ne_zero_lem_18.1 hu x hx
    have h2 := convex_measure_ne_zero_lem_18.1 core_arithmetic_eq_lem_15176 x hx
    rw [e, add_mulVec, smul_mulVec, smul_mulVec, dotProduct_add, dotProduct_smul, dotProduct_smul,
      smul_eq_mul,
      smul_eq_mul]
    rcases a0.eq_or_lt with rfl | a1
    · obtain rfl : b = 1 := by linarith
      simpa using h2
    · positivity
  · obtain ⟨u, -, hu⟩ :=
      convex_measure_eq_lem_6272 (Ω := diagonal fun _ : Fin g => Complex.I) (isSymm_diagonal _) 0
    refine ⟨u, convex_measure_iff_lem_286 u, ?_⟩
    rw [hu, diagonal_map (by simp)]
    simpa using PosDef.one

theorem abs_eq_lem_788 :
    mvpolyPolyDef_974 r '' {u : PolynomialRingsNs42 g | ComplexAnalyticNs12 (matrixDef_682 u)} = IsAbsExistsPred338 g r := by
  ext y
  constructor
  · rintro ⟨u, hu, rfl⟩
    exact ⟨_, _, hu, Complex.exp_ne_zero _, rfl⟩
  · rintro ⟨W, c, h, c0, rfl⟩
    obtain ⟨u, h1, rfl⟩ := convex_measure_eq_lem_6272 h.1 (Complex.log c)
    exact ⟨u, h, by rw [mvpolyPolyDef_974, h1, Complex.exp_log c0]⟩

theorem analytic_abs_prop_lem :
    AnalyticOnNhd ℂ (mvpolyPolyDef_974 r) {u : PolynomialRingsNs42 g | ComplexAnalyticNs12 (matrixDef_682 u)} := by
  rw [analyticOnNhd_pi_iff]
  intro b
  have hp : ∀ i, Differentiable ℂ fun u : PolynomialRingsNs42 g =>
    matrixDef_640 (matrixDef_682 u) (wittSubspaceDef_998 (wittSubspaceDef_624 b)) i := by
    intro i
    simp only [matrixDef_640, dotProduct, mulVec, Pi.add_apply]
    exact (Differentiable.fun_sum fun j _ =>
      (convex_measure_eq_of_diff_lem_18 i j).mul_const _).add_const _
  simp only [mvpolyPolyDef_974, matrixDef_330, matrixDef_518, Pi.smul_apply, smul_eq_mul]
  refine AnalyticOnNhd.mul
    (analytic_prop_of_diff_on_diff_lem abs_nonempty_lem.1 (by fun_prop))
    (AnalyticOnNhd.mul
      (analytic_prop_of_diff_on_diff_lem abs_nonempty_lem.1 ?_)
      (analytic_eq_of_diff_on_diff_lem abs_nonempty_lem.1
      (fun i j => (convex_measure_eq_of_diff_lem_18 i j).differentiableOn)
        (differentiable_pi.2 hp).differentiableOn fun _ h => h))
  refine diff_eq_lem_22.comp_differentiableOn ?_
  simp only [dotProduct]
  exact (Differentiable.fun_sum fun i _ => (hp i).const_mul _).differentiableOn

theorem convex_measure_mem_lem_336 {m : ℕ} (b : CoreArithmeticStruct10 (Fin g) m) :
    m • wittSubspaceDef_624 b ∈ submoduleMatrixPrimeDef (Fin g) := by
  refine complex_analytic_iff_lem_14.2 ⟨(fun i => (b.1 i : ℕ), fun i => (b.2 i : ℕ)), ?_⟩
  ext i
  · have : (m : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (b.1 i).pos.ne'
    simp [wittSubspaceDef_624, IsComplexAnalyticIffPred16]; field_simp
  · have : (m : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (b.1 i).pos.ne'
    simp [wittSubspaceDef_624, IsComplexAnalyticIffPred16]; field_simp

theorem has_deriv_eq_lem_28 {θ : ℂ → WittSubspaceStruct296 (Fin g) → ℂ} (t : ∀ᶠ s in nhds 0,
    PolynomialRingsNs1338 (fun t : ℚ => wittSubspaceDef_304 t) (θ s)) {j : ℕ}
    (h : ∀ a, 2 ^ (j + 2) • a ∈ submoduleMatrixPrimeDef _ →
      HasDerivAt (θ · a) 0 0) {x e : WittSubspaceStruct296 (Fin g)} (hx : 2 ^ (j + 3) • x ∈ submoduleMatrixPrimeDef _)
    (he : 2 • e ∈ submoduleMatrixPrimeDef _) : HasDerivAt (fun s => θ s x * θ s (x + e) ^ 3) 0 0 := by
  let a : Fin 4 → WittSubspaceStruct296 (Fin g) :=
    ![(2 : ℚ) • x + (3 / 2 : ℚ) • e, (1 / 2 : ℚ) • e, (1 / 2 : ℚ) • e, (1 / 2 : ℚ) • e]
  have m : ∀ i (b : CoreArithmeticStruct10 (Fin g) 2),
    2 ^ (j + 2) • (a i + wittSubspaceDef_624 b) ∈ submoduleMatrixPrimeDef _ := fun i b => by
    have linear_recurrence_eq_lem_486 : 2 ^ (j + 2) • wittSubspaceDef_624 b ∈ submoduleMatrixPrimeDef _ := by
      rw [pow_succ, mul_smul]; exact nsmul_mem (convex_measure_mem_lem_336 b) _
    have linear_recurrence_eq_lem_500 : 2 ^ (j + 2) • (1 / 2 : ℚ) • e ∈ submoduleMatrixPrimeDef _ := by
      convert nsmul_mem he (2 ^ j) using 1
      simp only [← Nat.cast_smul_eq_nsmul ℚ]; push_cast; module
    rw [smul_add]
    refine add_mem ?_ linear_recurrence_eq_lem_486
    fin_cases i
    · convert add_mem hx (nsmul_mem linear_recurrence_eq_lem_500 3) using 1
      simp only [← Nat.cast_smul_eq_nsmul ℚ, a]; simp; module
    all_goals exact linear_recurrence_eq_lem_500
  have d : HasDerivAt (fun s => ((2 : ℂ) ^ g)⁻¹ * ∑ b : CoreArithmeticStruct10 (Fin g) 2,
    wittSubspaceDef_304 (wittSubspaceDef_194 (wittSubspaceDef_624 b) (∑ j, a j) : ℚ) *
      ∏ i, θ s (a i + wittSubspaceDef_624 b)) 0 0 := by
    have := (HasDerivAt.fun_sum (u := Finset.univ) fun (b : CoreArithmeticStruct10 (Fin g) 2) _ =>
      (HasDerivAt.fun_finsetProd (u := Finset.univ) fun i _ => h _ (m i b)).const_mul
        (wittSubspaceDef_304 (wittSubspaceDef_194 (wittSubspaceDef_624 b) (∑ j, a j) : ℚ))).const_mul ((2 : ℂ) ^ g)⁻¹
    simpa using this
  refine d.congr_of_eventuallyEq ?_
  filter_upwards [t] with s hs
  have e0 : a 0 - (2 : ℚ)⁻¹ • ∑ j, a j = x := by simp [a, Fin.sum_univ_four]; module
  have e1 : (1 / 2 : ℚ) • e - (2 : ℚ)⁻¹ • ∑ j, a j = -(x + e) := by
    simp [a, Fin.sum_univ_four]; module
  rw [← hs.norm_sum_exists_of_card_lem a, Fin.prod_univ_four, e0]
  change _ = _ * (_ * (_ * θ s ((1 / 2 : ℚ) • e - _) * θ s ((1 / 2 : ℚ) • e - _) * θ s
    ((1 / 2 : ℚ) • e - _)))
  rw [e1, hs.matrixDef_210.even, Fintype.card_fin]
  field_simp

theorem deriv_eq_zero_of_diff_lem_8 {θ : ℂ → WittSubspaceStruct296 (Fin g) → ℂ} (t : ∀ᶠ s in nhds 0,
    PolynomialRingsNs1338 (fun t : ℚ => wittSubspaceDef_304 t) (θ s))
    (p : IsWittSubspaceExistsPred124 2 (θ 0)) (a : ∀ a, DifferentiableAt ℂ (θ · a) 0)
    (h : ∀ a, 4 • a ∈ submoduleMatrixPrimeDef _ → deriv (θ · a) 0 = 0) :
      ∀ a, CombinatoricsGraphNs654 a → deriv (θ · a) 0 = 0 := by
  have key : ∀ (j : ℕ) x, 2 ^ (j + 2) • x ∈ submoduleMatrixPrimeDef _ → HasDerivAt (θ · x) 0 0 := by
    intro j
    induction j with
    | zero => exact fun x hx => (a x).hasDerivAt.congr_deriv (h x hx)
    | succ j ih =>
      intro x hx
      obtain ⟨e, he, ne⟩ := p x
      have hy : 2 ^ (j + 3) • (x + e) ∈ submoduleMatrixPrimeDef _ := by
        rw [smul_add, pow_succ 2 (j + 2), mul_smul _ _ e]
        exact add_mem hx (nsmul_mem he _)
      have d1 := has_deriv_eq_lem_28 t ih hy (e := 0) (by simp)
      have d2 := has_deriv_eq_lem_28 t ih hx he
      simp only [add_zero] at d1
      have u1 := (((a (x + e)).hasDerivAt.mul ((a (x + e)).hasDerivAt.fun_pow 3))).unique d1
      have matrix_linear_mem_lem_1776 : deriv (θ · (x + e)) 0 = 0 := by
        have : 4 * θ 0 (x + e) ^ 3 * deriv (θ · (x + e)) 0 = 0 := by
          refine Eq.trans ?_ u1; push_cast; ring
        simpa [ne] using this
      have core_arithmetic_eq_lem_20322 := (((a x).hasDerivAt.mul ((a (x + e)).hasDerivAt.fun_pow 3))).unique d2
      have matrix_linear_ne_zero_lem_38 : deriv (θ · x) 0 = 0 := by simpa [matrix_linear_mem_lem_1776, ne] using core_arithmetic_eq_lem_20322
      exact (a x).hasDerivAt.congr_deriv matrix_linear_ne_zero_lem_38
  rintro x ⟨j, hj⟩
  refine (key j x ?_).deriv
  rw [pow_add, mul_comm, mul_smul]
  exact nsmul_mem hj _

end ExplicitBounds.TorusFourierNs22.ArtinGaloisNs1422.Cone

end

end

section
open Module Matrix
noncomputable section
namespace ExplicitBounds.TorusFourierNs22.ArtinGaloisNs1422.Cone

variable {g r : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ}

theorem convex_measure_mem_lem_328 {m k : ℕ} (d : m ∣ k) {a : WittSubspaceStruct296 (Fin g)}
    (h : m • a ∈ submoduleMatrixPrimeDef _) : k • a ∈ submoduleMatrixPrimeDef _ := by
  obtain ⟨c, rfl⟩ := d
  rw [mul_comm, mul_smul]
  exact nsmul_mem h _

theorem norm_eq_lem_416 (s : ComplexAnalyticNs12 Ω) (x : MatrixStruct42 (Fin g)) (l) :
    ‖matrixDef_518 Ω (x + wittSubspaceDef_170 l)‖ = ‖matrixDef_518 Ω x‖ := by
  rw [complex_analytic_eq_lem_266 s, norm_mul, ← Complex.ofReal_intCast, ← Complex.ofReal_sub,
    norm_exists_lem_14, one_mul]

theorem convex_measure_ne_zero_lem_148 (d : 2 ∣ r) (z : r ≠ 0) (s : ComplexAnalyticNs12 Ω) :
    IsCombinatoricsGraphExistsPred14 (matrixDef_330 r Ω · ≠ 0) := by
  intro b
  obtain ⟨c, hc⟩ :=
    Function.ne_iff.1 (s.complex_analytic_ne_zero_lem_2 even_two two_ne_zero ((2 : ℝ)⁻¹ • wittSubspaceDef_998
    (wittSubspaceDef_624 b)))
  have h1 : matrixDef_518 Ω (wittSubspaceDef_998 (wittSubspaceDef_624 b + wittSubspaceDef_624 c)) ≠ 0 := by
    simp only [combinatoricsGraphDef_348, complex_analytic_prop_lem_48, Pi.zero_apply, Nat.cast_ofNat] at hc
    rw [smul_inv_smul₀ two_ne_zero] at hc
    rw [core_arithmetic_eq_lem_4126, complex_analytic_eq_lem_890 c]
    exact right_ne_zero_of_mul hc
  obtain ⟨i, l, e⟩ :=
    complex_analytic_exists_lem_90 z (b := wittSubspaceDef_624 b + wittSubspaceDef_624 c) (by
    rw [smul_add]; exact add_mem (convex_measure_mem_lem_336 b) (convex_measure_mem_lem_328 d
      (convex_measure_mem_lem_336 c)))
  refine ⟨i, ?_, ?_⟩
  · rw [show wittSubspaceDef_624 i - wittSubspaceDef_624 b = wittSubspaceDef_624 c - IsComplexAnalyticIffPred16 l by
      rw [sub_eq_sub_iff_add_eq_add, ← e, add_comm], smul_sub]
    exact sub_mem (convex_measure_mem_lem_328 (by
      norm_num) (convex_measure_mem_lem_336 c))
        (nsmul_mem (complex_analytic_iff_lem_14.2 ⟨l, rfl⟩) _)
  · rw [e, core_arithmetic_eq_lem_4126, complex_analytic_eq_lem_260, ← norm_ne_zero_iff,
      norm_eq_lem_416 s, norm_ne_zero_iff] at h1
    exact h1

theorem norm_le_lem_160 (z : r ≠ 0) (s : ComplexAnalyticNs12 Ω) {a : WittSubspaceStruct296 (Fin g)}
    (h : r • a ∈ submoduleMatrixPrimeDef _) : ‖matrixDef_518 Ω (wittSubspaceDef_998 a)‖ ≤ ‖matrixDef_330 r Ω‖ := by
  obtain ⟨i, l, rfl⟩ := complex_analytic_exists_lem_90 z h
  rw [core_arithmetic_eq_lem_4126, complex_analytic_eq_lem_260, norm_eq_lem_416 s]
  exact norm_le_pi_norm (matrixDef_330 r Ω) i

theorem norm_exists_lem_132 (s : ComplexAnalyticNs12 Ω) :
    ∃ x, 1 ≤ ‖matrixDef_518 Ω x‖ ∧ ∀ y, ‖matrixDef_518 Ω y‖ ≤ ‖matrixDef_518 Ω x‖ := by
  obtain ⟨K, linear_recurrence_eq_lem_486, linear_recurrence_eq_lem_500⟩ := compact_exists_lem_4 (n := Fin g)
  obtain ⟨x, -, hx⟩ := linear_recurrence_eq_lem_486.exists_isMaxOn ((linear_recurrence_eq_lem_500 0).imp fun _ h => h.1)
    s.complex_analytic_prop_lem_72.cont_eq_lem_16.norm.continuousOn
  have all : ∀ y, ‖matrixDef_518 Ω y‖ ≤ ‖matrixDef_518 Ω x‖ := fun y => by
    obtain ⟨u, hu, l, rfl⟩ := linear_recurrence_eq_lem_500 y
    rw [norm_eq_lem_416 s]
    exact hx hu
  refine ⟨x, ?_, all⟩
  have h := complex_analytic_eq_lem_238 s 0
  have z : torusFourierDef_2 (0 : Fin g → ℤ) = 0 := funext fun i => by simp [torusFourierDef_2]
  simp only [integralDef_26, torus_fourier_eq_zero_lem_6, z, zero_dotProduct, mul_zero, add_zero,
    neg_zero, matrix_linear_ne_zero_lem_794,
    one_mul] at h
  have := MeasureTheory.norm_setIntegral_le_of_norm_le_const (μ := MeasureTheory.volume)
    (s := IsAbsMemPred46 (0 : Fin g → ℝ)) (f := fun y => matrixDef_518 Ω (0, y)) (C := ‖matrixDef_518 Ω x‖)
    (by rw [integral_eq_zero_lem_6]; simp) fun y _ => all _
  rw [h] at this
  simpa [MeasureTheory.measureReal_def, integral_eq_zero_lem_6] using this

theorem norm_le_lem_156 (d : 2 ∣ r) (z : r ≠ 0) (s : ComplexAnalyticNs12 Ω) :
    1 ≤ 2 ^ g * ‖matrixDef_330 r Ω‖ := by
  obtain ⟨x, x1, hx⟩ := norm_exists_lem_132 s
  obtain ⟨c, hc⟩ := (schemes_curves_eq_lem_1198 s two_ne_zero).norm_sum_exists_of_card_lem
  have MatrixLinearNs996 := norm_nonneg (matrixDef_330 r Ω)
  set N := ‖matrixDef_330 r Ω‖ with hN
  set S := ‖matrixDef_518 Ω x‖
  have key : ∀ a : WittSubspaceStruct296 (Fin g), 2 ^ g * ‖matrixDef_518 Ω (wittSubspaceDef_998 a)‖ ^ 4 ≤ 2 ^ g *
    (2 ^ g * (N ^ 3 * S)) := fun a => by
    have h := congrArg norm (hc ![0, (2 : ℚ) • a, 0, 0])
    have e : ((2 : ℕ) : ℚ)⁻¹ • ∑ j : Fin (2 * 2), ![0, (2 : ℚ) • a, 0, 0] j = a := by
      simp [Fin.sum_univ_four, smul_smul]
    have ev := (schemes_curves_eq_lem_1198 s two_ne_zero).even a
    rw [e, Fin.prod_univ_four] at h
    simp only [Matrix.cons_val, zero_sub, two_smul, add_sub_cancel_right, ev, norm_mul, norm_pow,
      Fintype.card_fin, Nat.cast_ofNat, Complex.norm_ofNat] at h
    refine (le_of_eq (by rw [← h]; ring)).trans ((norm_sum_le _ _).trans
      ((Finset.sum_le_card_nsmul _ _ (N ^ 3 * S) fun b _ => ?_).trans (le_of_eq ?_)))
    · have t := norm_le_lem_160 z s (convex_measure_mem_lem_328 d
        (convex_measure_mem_lem_336 b))
      rw [norm_mul, ← Complex.ofReal_ratCast, norm_exists_lem_14, one_mul, Fin.prod_univ_four]
      simp only [Matrix.cons_val, zero_add, norm_mul]
      have := hx (wittSubspaceDef_998 (a + a + wittSubspaceDef_624 b))
      calc _ ≤ N * S * N * N := by gcongr
        _ = _ := by ring
    · simp [mul_assoc]
  have cl : IsClosed {y : MatrixStruct42 (Fin g) | 2 ^ g * ‖matrixDef_518 Ω y‖ ^ 4 ≤ 2 ^ g *
    (2 ^ g * (N ^ 3 * S))} :=
    isClosed_le (continuous_const.mul (s.complex_analytic_prop_lem_72.cont_eq_lem_16.norm.pow 4))
      continuous_const
  have h1 : 2 ^ g * S ^ 4 ≤ 2 ^ g * (2 ^ g * (N ^ 3 * S)) :=
    (cl.closure_subset_iff.2 (by rintro _ ⟨a, -, rfl⟩; exact key a)) (abs_exists_lem_374 le_rfl x)
  have h2 := le_of_mul_le_mul_left h1 (by positivity)
  rw [← mul_assoc, pow_succ] at h2
  have h3 := (one_le_pow₀ x1).trans (le_of_mul_le_mul_right h2 (by positivity))
  have p : (1 : ℝ) ≤ 2 ^ g := one_le_pow₀ one_le_two
  by_contra! H
  have : N ≤ 1 := by nlinarith
  have : N ^ 3 ≤ N := pow_le_of_le_one MatrixLinearNs996 this (by norm_num)
  nlinarith

end ExplicitBounds.TorusFourierNs22.ArtinGaloisNs1422.Cone

end

end

section
open ExplicitBounds.ConvexMeasureNs1662
open Module Matrix
noncomputable section
namespace ExplicitBounds.TorusFourierNs22.ArtinGaloisNs1422.Cone

variable {g r : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ}

theorem convex_measure_eq_lem_1778 (s : ComplexAnalyticNs12 Ω) (c : ℂ) :
    PolynomialRingsNs1338 (fun t : ℚ => wittSubspaceDef_304 t) fun a => c * matrixDef_518 Ω (wittSubspaceDef_998 a) := by
  have t := schemes_curves_eq_lem_1198 s (r := 2) two_ne_zero
  have k : ∀ a : Fin 4 → WittSubspaceStruct296 (Fin g),
      2 ^ Fintype.card (Fin g) * ∏ i, c * matrixDef_518 Ω (wittSubspaceDef_998 (a i - (2 : ℚ)⁻¹ • ∑ j, a j)) =
      ∑ b : CoreArithmeticStruct10 (Fin g) 2, wittSubspaceDef_304 (wittSubspaceDef_194 (wittSubspaceDef_624 b) (∑ j, a j) : ℚ) * ∏ i,
        c * matrixDef_518 Ω (wittSubspaceDef_998 (a i + wittSubspaceDef_624 b)) := fun a => by
    have e : 2 • (2 : ℚ)⁻¹ • ∑ j, a j = ∑ j, a j := by
      rw [← Nat.cast_smul_eq_nsmul ℚ, Nat.cast_ofNat, smul_inv_smul₀ two_ne_zero]
    have := prod_prop_of_matrix_card_lem s (r := 2) (m := 4) two_ne_zero (fun _ => 1)
      (by simp) (fun _ => by simp) a ((2 : ℚ)⁻¹ • ∑ j, a j)
      (by simp only [schemes_curves_eq_lem_1640, e])
    simp only [schemes_curves_eq_lem_1640, e, Nat.cast_ofNat] at this
    simp only [Finset.prod_mul_distrib, Finset.prod_const, mul_left_comm _ (c ^ _),
      ← Finset.mul_sum, this]
  refine ⟨⟨t.add, t.one, fun a => congrArg _ (t.even a), fun a l h => ?_, 0, fun a => ?_⟩, k⟩
  · exact (congrArg _ (t.convex_measure_exists_lem_240 a l h)).trans (mul_left_comm _ _ _)
  · simpa only [Pi.zero_apply, zero_add, Nat.cast_ofNat] using k a

theorem convex_measure_eq_lem_4944 (s : ComplexAnalyticNs12 Ω) {c : ℂ} (h : c ≠ 0) :
    IsWittSubspaceExistsPred124 2 fun a => c * matrixDef_518 Ω (wittSubspaceDef_998 a) := fun a => by
  obtain ⟨b, hb⟩ :=
    Function.ne_iff.1 (s.complex_analytic_ne_zero_lem_2 even_two two_ne_zero ((2 : ℝ)⁻¹ • wittSubspaceDef_998 a))
  refine ⟨wittSubspaceDef_624 b, complex_analytic_iff_lem_14.2 ⟨(fun i => (b.1 i : ℕ),
    fun i => (b.2 i : ℕ)), ?_⟩, mul_ne_zero h ?_⟩
  · ext i <;> simp [wittSubspaceDef_624, IsComplexAnalyticIffPred16] <;> ring
  · rw [combinatoricsGraphDef_348, complex_analytic_prop_lem_48, Nat.cast_ofNat, smul_inv_smul₀ two_ne_zero] at hb
    rw [core_arithmetic_eq_lem_4126, complex_analytic_eq_lem_890]
    exact right_ne_zero_of_mul hb

theorem cont_has_deriv_eq_of_diff_matrix_lem {U : Set ℂ} (hU : IsOpen U) {W : ℂ →
    Matrix (Fin g) (Fin g) ℂ}
    (hW : ∀ i j, Differentiable ℂ fun u => W u i j) (h : ∀ u ∈ U, ComplexAnalyticNs12 (W u)) {τ : ℂ}
      (hτ : τ ∈ U) :
    ∃ D : MatrixStruct42 (Fin g) → ℂ, Continuous D ∧ ∀ a, HasDerivAt (fun u =>
      matrixDef_518 (W u) a) (D a) τ := by
  let Φ : ℂ × (Fin g → ℂ) × (Fin g → ℂ) → ℂ := fun z =>
    wittSubspaceDef_304 (z.2.1 ⬝ᵥ (W z.1 *ᵥ z.2.1 + z.2.2)) * matrixSumMatrixDef_28 (W z.1) (W z.1 *ᵥ z.2.1 + z.2.2)
  have o : IsOpen (U ×ˢ (Set.univ : Set ((Fin g → ℂ) × (Fin g → ℂ)))) := hU.prod isOpen_univ
  have w (i j) : DifferentiableOn ℂ (fun z : ℂ × (Fin g → ℂ) × (Fin g → ℂ) => W z.1 i j)
      (U ×ˢ Set.univ) := ((hW i j).comp differentiable_fst).differentiableOn
  have matrix_linear_mem_lem_1776 : DifferentiableOn ℂ (fun z : ℂ × (Fin g → ℂ) × (Fin g → ℂ) => W z.1 *ᵥ z.2.1 + z.2.2)
      (U ×ˢ Set.univ) := differentiableOn_pi.2 fun i => by
    simp only [Pi.add_apply, mulVec, dotProduct]
    exact (DifferentiableOn.fun_sum fun j _ => (w i j).fun_mul (by fun_prop)).fun_add (by fun_prop)
  have matrix_linear_eq_lem_6810 : AnalyticOnNhd ℂ Φ (U ×ˢ Set.univ) :=
    (analytic_prop_of_diff_on_diff_lem o (diff_eq_lem_22.comp_differentiableOn
      (DifferentiableOn.fun_sum fun j _ => DifferentiableOn.fun_mul (by fun_prop)
        (differentiableOn_pi.1 matrix_linear_mem_lem_1776 j)))).mul (analytic_eq_of_diff_on_diff_lem o w matrix_linear_mem_lem_1776 fun z hz => h _ hz.1)
  exact ⟨fun a => fderiv ℂ Φ (τ, matrixDef_856 a.1, matrixDef_856 a.2) (1, 0),
    (cont_deriv_eq_of_analytic_lem_6 matrix_linear_eq_lem_6810).comp_continuous
    (f := fun a : MatrixStruct42 (Fin g) => (τ, matrixDef_856 a.1, matrixDef_856 a.2)) (by
      fun_prop) fun _ => ⟨hτ, trivial⟩,
    fun a => has_deriv_deriv_eq_of_analytic_lem matrix_linear_eq_lem_6810 hτ (matrixDef_856 a.1, matrixDef_856 a.2)⟩

theorem deriv_inj_prop_lem_6 (d : 4 ∣ r) (z : r ≠ 0) {u : PolynomialRingsNs42 g}
    (s : ComplexAnalyticNs12 (matrixDef_682 u)) :
    Function.Injective (fderiv ℂ (mvpolyPolyDef_974 r) u) := by
  refine (injective_iff_map_eq_zero _).2 fun t ht => ?_
  let W : ℂ → Matrix (Fin g) (Fin g) ℂ := fun x => matrixDef_682 (u + x • t)
  have CoreArithmeticNs2152 : W 0 = matrixDef_682 u := by simp [W]
  have matrixLinearDef_622 (i j) (x : ℂ) : HasDerivAt (fun x => W x i j) (t.2 s(i, j)) x := by
    simpa [W, matrixDef_682] using ((hasDerivAt_id x).mul_const (t.2 s(i, j))).const_add (u.2 s(i, j))
  have hW (i j) : Differentiable ℂ fun x => W x i j := fun x => (matrixLinearDef_622 i j x).differentiableAt
  have o : IsOpen {x : ℂ | ComplexAnalyticNs12 (W x)} :=
    abs_nonempty_lem.1.preimage (f := fun x : ℂ => u + x • t) (by fun_prop)
  have m : (0 : ℂ) ∈ {x : ℂ | ComplexAnalyticNs12 (W x)} := show ComplexAnalyticNs12 (W 0) from CoreArithmeticNs2152 ▸ s
  obtain ⟨D, c, hD⟩ := cont_has_deriv_eq_of_diff_matrix_lem o hW (fun _ => id) m
  have prop_fld_2294 (a) : HasDerivAt (fun x : ℂ => Complex.exp (u.1 + x * t.1) * matrixDef_518 (W x) a)
      (Complex.exp u.1 * (t.1 * matrixDef_518 (matrixDef_682 u) a + D a)) 0 := by
    refine ((((hasDerivAt_id (0 : ℂ)).mul_const t.1).const_add u.1).cexp.fun_mul (hD a)).congr_deriv
      ?_
    simp only [id, zero_mul, add_zero, CoreArithmeticNs2152]
    ring
  have l : HasDerivAt (fun x : ℂ => mvpolyPolyDef_974 r (u + x • t)) 0 0 :=
    ht ▸ (analytic_abs_prop_lem u s).differentiableAt.hasFDerivAt.hasLineDerivAt t
  have k := deriv_eq_zero_of_diff_lem_8 (θ := fun x a =>
    Complex.exp (u.1 + x * t.1) * matrixDef_518 (W x) (wittSubspaceDef_998 a))
    (Filter.mem_of_superset (o.mem_nhds m) fun x hx => convex_measure_eq_lem_1778 hx _)
    (convex_measure_eq_lem_4944 m (Complex.exp_ne_zero _)) (fun a =>
      (prop_fld_2294 _).differentiableAt) fun a ha => by
      obtain ⟨q, rfl⟩ := d
      obtain ⟨b, y, rfl⟩ := complex_analytic_exists_lem_90 z (b := a) (by
        rw [mul_comm, mul_smul]; exact nsmul_mem ha _)
      have := (hasDerivAt_pi.1 l b).const_mul (wittSubspaceDef_304 ((y.1 ⬝ᵥ y.2 : ℤ) - wittSubspaceDef_82
        (wittSubspaceDef_170 y) (wittSubspaceDef_998 (wittSubspaceDef_624 b))))
      rw [Pi.zero_apply, mul_zero] at this
      refine (this.congr_of_eventuallyEq (Filter.mem_of_superset (o.mem_nhds m) fun x hx =>
        ?_)).deriv
      simp only [Set.mem_ofPred_eq]
      rw [core_arithmetic_eq_lem_4126, complex_analytic_eq_lem_260, complex_analytic_eq_lem_266 hx, mul_left_comm]
      rfl
  have e : (fun a => t.1 * matrixDef_518 (matrixDef_682 u) a + D a) = fun _ => 0 :=
    Continuous.ext_on (abs_exists_lem_374 le_rfl)
      ((s.complex_analytic_prop_lem_72.cont_eq_lem_16.const_mul _).add c) continuous_const (by
      rintro _ ⟨a, ha, rfl⟩
      exact (mul_eq_zero.1 ((prop_fld_2294 _).deriv.symm.trans (k a ha))).resolve_left (Complex.exp_ne_zero _))
  have t2 : t.2 = 0 := funext fun i => Sym2.inductionOn i fun i j => (matrixLinearDef_622 i j 0).deriv.symm.trans
    (deriv_eq_zero_of_diff_on_diff_lem_2 (c := -t.1) o (fun i j => (hW i j).differentiableOn) (fun _ =>
      id) m
      (fun a _ => by rw [(hD a).deriv, CoreArithmeticNs2152]; linear_combination congrFun e a) i j)
  obtain ⟨a, ha⟩ := Function.ne_iff.1 s.complex_analytic_ne_zero_lem_10
  have IsMatrixLinearExistsPred280 : W = fun _ => matrixDef_682 u := by
    funext x
    ext i j
    simp [W, matrixDef_682, t2]
  have CoreArithmeticNs646 : D a = 0 := by
    have := hD a
    rw [IsMatrixLinearExistsPred280] at this
    exact this.unique (hasDerivAt_const _ _)
  have := congrFun e a
  rw [CoreArithmeticNs646, add_zero] at this
  exact Prod.ext ((mul_eq_zero.1 this).resolve_right ha) t2

end ExplicitBounds.TorusFourierNs22.ArtinGaloisNs1422.Cone

end

end
