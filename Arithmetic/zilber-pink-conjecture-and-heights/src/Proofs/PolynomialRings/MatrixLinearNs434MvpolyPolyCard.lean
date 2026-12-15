import Proofs.MatrixLinear.MatrixLinearNs1676MeasurableSubmoduleStruct
import Proofs.CombinatoricsGraph.PSumEq18
import Proofs.CoreArithmetic.CoreArithmeticNs170MatrixEq1324

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds.PolynomialRingsNs1402.MatrixLinearNs434
open PureShimura PureShimura.PolynomialRingsNs280 PureShimura.L PureShimura.MatrixLinearNs806.CoreArithmeticNs170 Matrix Filter Topology MvPolynomial
open W (coreArithmeticDef_224 IsMatrixMatrixExistsPred24 artin_galois_iff_lem_86)
open CoreArithmeticNs3740 (CoreArithmeticStepNs2 ConvexMeasureCellNs8)
open CombinatoricsGraphNs1064.P (CoreArithmeticNs3660)
open MatrixLinearNs806 (matrixMatrixDef_106 matrix_linear_eq_of_matrix_lem_974)
variable {D : PolynomialRingsNs280} {β β' : CoreArithmeticNs1920 D.n ℚ} {d d' M : ℕ}

theorem mvpoly_poly_card_le_lem_2 (h : ∀ i j, (β i j).den ∣ d) : ∃ A : CoreArithmeticNs1920 D.n ℤ, matrixMatrixDef_106 A = (d : ℚ) • β := by
  choose c hc using h
  refine ⟨of fun i j => c i j * (β i j).num, Matrix.ext fun i j => ?_⟩
  rw [Matrix.smul_apply, hc i j, Nat.cast_mul, smul_eq_mul, mul_right_comm, Rat.den_mul_eq_num, mul_comm]
  simp
theorem val_lt_lem_128 (h : ∀ x, β * ad D.L ℚ x = ad D.L ℚ (β *ᵥ x) * β) (im : (submoduleMatrixMatrixDef_2 β).mulVec '' D.X = D.X) (i : β * β' = 1) (i' : β' * β = 1)
    (a : ∀ i j, (β i j).den ∣ d) (b : ∀ i j, (β' i j).den ∣ d') {γ} (g : γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 (M * (d * d'))) :
    ∃ δ ∈ D.core_arithmetic_eq_of_matrix_lem_476 M, artinGaloisDef_1108 ℝ δ * submoduleMatrixMatrixDef_2 β = submoduleMatrixMatrixDef_2 β * artinGaloisDef_1108 ℝ γ := by
  obtain ⟨A, a⟩ := mvpoly_poly_card_le_lem_2 a
  obtain ⟨B, b⟩ := mvpoly_poly_card_le_lem_2 b
  have o : ∀ (c : ℕ) (Z : CoreArithmeticNs1920 D.n ℤ), matrixMatrixDef_106 (1 + (c : ℤ) • Z) = 1 + (c : ℚ) • matrixMatrixDef_106 Z := fun c Z => by
    ext i j; simp [one_apply, -zsmul_eq_mul, -natCast_zsmul]
  have k : ∀ γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 (M * (d * d')), ∃ G : CoreArithmeticNs1920 D.n ℤ, MatrixLinearNs774 M G 1 ∧ matrixMatrixDef_106 G = β * submoduleDef_162 γ * β' := fun γ g => by
    choose Z z using (((card_abs_eq_lem_4 D _).1 γ).1 g).2
    refine ⟨1 + (M : ℤ) • (A * of Z * B), fun i j => by rw [add_sub_cancel_left]; exact Dvd.intro _ rfl, ?_⟩
    have : submoduleDef_162 γ = matrixMatrixDef_106 (1 + ((M * (d * d') : ℕ) : ℤ) • of Z) := congrArg matrixMatrixDef_106 (eq_add_of_sub_eq' (Matrix.ext z))
    rw [this, o, o, matrix_eq_lem_1324, matrix_eq_lem_1324, a, b]
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, i, Matrix.smul_mul, Matrix.mul_smul, smul_smul, Nat.cast_mul,
      mul_comm (d : ℚ)]
  obtain ⟨G, c, f⟩ := k γ g
  obtain ⟨G', -, f'⟩ := k _ (inv_mem g)
  have s : matrixMatrixDef_106 G * β = β * submoduleDef_162 γ := by rw [f, Matrix.mul_assoc, i', Matrix.mul_one]
  have gg : G * G' = 1 := matrix_eq_lem_362 (by
    rw [matrix_eq_lem_1324, f', ← Matrix.mul_assoc, ← Matrix.mul_assoc, s, Matrix.mul_assoc β, show submoduleDef_162 γ * submoduleDef_162 γ⁻¹ = 1 from (matrix_linear_eq_lem_8980 γ).1,
      Matrix.mul_one, i]
    exact (Matrix.map_one _ Int.cast_zero Int.cast_one).symm)
  have artinGaloisDef_260 := (((card_abs_eq_lem_4 D _).1 γ).1 g).1
  have s' : artinGaloisDef_1108 ℝ (⟨G, G', gg, mul_eq_one_comm.1 gg⟩ : matrixLinearDef_768 D.n) * submoduleMatrixMatrixDef_2 β = submoduleMatrixMatrixDef_2 β * artinGaloisDef_1108 ℝ γ := by
    have q : ∀ γ : matrixLinearDef_768 D.n, artinGaloisDef_1108 ℝ γ = submoduleMatrixMatrixDef_2 (submoduleDef_162 γ) := fun γ => Matrix.ext fun _ _ => (Rat.cast_intCast _).symm
    rw [q, q, ← matrix_eq_lem_2850, ← matrix_eq_lem_2850]; exact congrArg submoduleMatrixMatrixDef_2 s
  refine ⟨_, ((card_abs_eq_lem_4 D M).1 _).2 ⟨⟨fun x => matrix_eq_lem_362 ?_, ?_⟩, c⟩, s'⟩
  · rw [matrix_eq_lem_1324, matrix_eq_lem_1324, core_arithmetic_eq_lem_19866, core_arithmetic_eq_lem_19866, matrix_linear_eq_of_matrix_lem_974, f]
    exact combinatorics_graph_le_lem_412 (matrix_linear_eq_lem_14086 h i i') (combinatorics_graph_le_lem_412 ((card_abs_eq_lem_4 D M).2 γ artinGaloisDef_260).2.2.1 h) _
  · refine (congrArg _ im.symm).trans (.trans ?_ ((congrArg _ artinGaloisDef_260.2).trans im))
    rw [Set.image_image, Set.image_image]
    exact Set.image_congr fun x _ => (mulVec_mulVec _ _ _).trans ((congrArg (· *ᵥ x) s').trans (mulVec_mulVec _ _ _).symm)
theorem core_arithmetic_mem_lem_1222 {g : CoreArithmeticNs1920 D.n ℝ} (h : ∀ y ∈ D.X, g *ᵥ y ∈ D.X) {f : IsPolynomialRingsEqPred490 D.n ℝ → ℂ} (m : f ∈ D.IsNormAbsExistsPred8) (a : D.ComplexAnalyticNs154 fun y => f (g *ᵥ y)) :
    (fun y => f (g *ᵥ y)) ∈ D.IsNormAbsExistsPred8 := by
  obtain ⟨-, C, k, b⟩ := m
  obtain ⟨A, p, e⟩ := g.mulVecLin.toContinuousLinearMap.bound
  refine ⟨a, |C| * (1 + A) ^ k, k, fun y hy => (b _ (h y hy)).trans ?_⟩
  have : ‖g *ᵥ y‖ ≤ A * ‖y‖ := e y
  rw [mul_assoc, ← mul_pow]
  exact mul_le_mul (le_abs_self C) (pow_le_pow_left₀ (by positivity) (by nlinarith [norm_nonneg y]) k) (by positivity)
    (abs_nonneg C)
theorem polynomial_rings_eq_lem_5442 (tensorKronecker : CoreArithmeticNs3740.ArtinGaloisStruct496) (tr : CoreArithmeticNs3740.ArtinGaloisNs3102) (D : PolynomialRingsNs280) (α : CoreArithmeticNs1920 D.n ℚ) (N : ℕ) (h : D.MatrixLinearNs62 D α) (a : IsMatrixMatrixExistsPred24 N α) (b : IsMatrixMatrixExistsPred24 N α⁻¹) :
    ∃ (q : ℕ) (j : _ → ℂ), 0 < q ∧ q ≤ N ^ 2 ∧ (∀ y ∈ D.X, j y ≠ 0) ∧ ∀ M k f, D.ArtinGaloisNs1316 M k f →
      (D.ArtinGaloisNs1316 (M * q) k fun y => j y ^ k * f (coreArithmeticDef_224 α y)) ∧ ∃ g, D.ArtinGaloisNs1316 (M * q) k g ∧ ∀ y ∈ D.X, f y = j y ^ k * g (coreArithmeticDef_224 α y) := by
  obtain ⟨d, d0, d1, a⟩ := a
  obtain ⟨d', h_finrank_le_hyp_128, h_deriv_hyp_4, b⟩ := b
  obtain ⟨α', i, i'⟩ := complex_analytic_prop_lem_94 h.1 h.2.1
  rw [inv_eq_right_inv i] at b
  have v : ∀ y, submoduleMatrixMatrixDef_2 α' *ᵥ submoduleMatrixMatrixDef_2 α *ᵥ y = y := fun y => by rw [mulVec_mulVec, ← matrix_eq_lem_2850, i', matrix_eq_lem_870, one_mulVec]
  obtain ⟨norm_exists_lem_166, -, -, ho, j, mvpolyPolyDef_950, core_arithmetic_eq_lem_9840, prop_fld_68, prop_fld_1064⟩ := tr D D (submoduleMatrixMatrixDef_2 α) ⟨(rank_of_isUnit _ (mulVec_injective_iff_isUnit.1 (bij_subset_lem h).1.1)).trans
    (Fintype.card_fin _), rfl, submodule_abs_mem_lem_16 h.2.2, h.2.2.2 _ CombinatoricsGraphNs1064.P.mvpoly_poly_coeff_le_lem_62⟩
  have h_step_hyp_52132 : (submoduleMatrixMatrixDef_2 α').mulVec '' D.X = D.X := by
    conv_lhs => rw [← norm_exists_lem_166.image_eq, Set.image_image]
    simp only [v, Set.image_id']
  have ideal_zmod_eventually_lem : ∀ y ∈ D.X, j y ≠ 0 := fun y m z => ((tensorKronecker D y m).2.2.1 y m).2.1 (by rw [(tensorKronecker D y m).2.1, ← (prop_fld_68 y m).1, z]; simp)
  have co : ∀ {L} γ, ∀ δ ∈ D.core_arithmetic_eq_of_matrix_lem_476 L, artinGaloisDef_1108 ℝ δ * submoduleMatrixMatrixDef_2 α = submoduleMatrixMatrixDef_2 α * artinGaloisDef_1108 ℝ γ → ∀ y ∈ D.X, arithmeticAction δ (submoduleMatrixMatrixDef_2 α *ᵥ y) = submoduleMatrixMatrixDef_2 α *ᵥ arithmeticAction γ y ∧
      D.detDef_26 (artinGaloisDef_1108 ℂ δ) (submoduleMatrixMatrixDef_2 α *ᵥ y) * j y = j (arithmeticAction γ y) * D.detDef_26 (artinGaloisDef_1108 ℂ γ) y := fun γ δ m e y hy => by
    have u := (((card_abs_eq_lem_4 D _).1 δ).1 m).1
    have := (prop_fld_1064 _ _ e).2.2 ⟨CombinatoricsGraphNs1064.P.det_norm_abs_exists_lem u, fun y hy => u.2.le ⟨y, hy, rfl⟩⟩ y hy
    simp only [CoreArithmeticNs3740.IsCardProdExistsPred12, artinGaloisDef_1108, Matrix.map_map, Function.comp_def, Complex.ofReal_intCast] at this
    exact ⟨(mulVec_mulVec _ _ _).trans ((congrArg (· *ᵥ y) e).trans (mulVec_mulVec _ _ _).symm), this⟩
  refine ⟨d * d', fun y => (j y)⁻¹, Nat.mul_pos d0 h_finrank_le_hyp_128, (Nat.mul_le_mul d1 h_deriv_hyp_4).trans_eq (sq N).symm, fun y m => inv_ne_zero (ideal_zmod_eventually_lem y m),
    fun M k f m => ⟨⟨(CoreArithmeticNs3660 D).mul_mem ((CoreArithmeticNs3660 D).pow_mem core_arithmetic_eq_lem_9840 k) (core_arithmetic_mem_lem_1222 norm_exists_lem_166.mapsTo m.1 ((ho f).1 m.1.1)), fun γ g y hy => ?_⟩,
      fun x => (j ^ k * f) (submoduleMatrixMatrixDef_2 α' *ᵥ x), ⟨?_, fun δ g x hx => ?_⟩, fun y hy => ?_⟩⟩
  · obtain ⟨δ, g', e⟩ := val_lt_lem_128 h.2.2.1 norm_exists_lem_166.image_eq i i' a b g
    obtain ⟨e1, e2⟩ := co γ δ g' e y hy
    have z := ideal_zmod_eventually_lem _ (((((card_abs_eq_lem_4 D _).1 γ).1 g).1).2.le ⟨y, hy, rfl⟩)
    show _ * f (submoduleMatrixMatrixDef_2 α *ᵥ _) = _ * (_ * f (submoduleMatrixMatrixDef_2 α *ᵥ _))
    rw [← e1, m.2 δ g' _ (norm_exists_lem_166.mapsTo hy), eq_mul_inv_iff_mul_eq₀ (ideal_zmod_eventually_lem y hy) |>.2 e2, ← mul_assoc, ← mul_assoc, ← mul_pow, ← mul_pow,
      mul_assoc (j _), inv_mul_cancel_left₀ z]
  · have u := (CoreArithmeticNs3660 D).mul_mem ((CoreArithmeticNs3660 D).pow_mem mvpolyPolyDef_950 k) m.1
    exact core_arithmetic_mem_lem_1222 (fun y hy => h_step_hyp_52132.le ⟨y, hy, rfl⟩) u ((ho _).2 (by simpa only [v] using u.1))
  · obtain ⟨y, hy, rfl⟩ := norm_exists_lem_166.surjOn hx
    obtain ⟨γ, g', e⟩ := val_lt_lem_128 (matrix_linear_eq_lem_14086 h.2.2.1 i i') h_step_hyp_52132 i' i b a (mul_comm d d' ▸ g)
    obtain ⟨e1, e2⟩ := co γ δ g (by
      rw [← mul_one (submoduleMatrixMatrixDef_2 α * _), ← matrix_eq_lem_870, ← i', matrix_eq_lem_2850, mul_assoc, ← mul_assoc (artinGaloisDef_1108 ℝ γ), e, ← mul_assoc, ← mul_assoc, ← matrix_eq_lem_2850, i, matrix_eq_lem_870,
        one_mul]) y hy
    simp only [e1, v, Pi.mul_apply, Pi.pow_apply]
    rw [m.2 γ g' y hy, ← mul_assoc, ← mul_assoc, ← mul_pow, ← mul_pow, e2]
  · show _ = _ * (j ^ k * f) (submoduleMatrixMatrixDef_2 α' *ᵥ submoduleMatrixMatrixDef_2 α *ᵥ y)
    rw [v, Pi.mul_apply, Pi.pow_apply, inv_pow, inv_mul_cancel_left₀ (pow_ne_zero k (ideal_zmod_eventually_lem y hy))]

theorem polynomial_rings_eventually_lem_80 (hc : Lie.IsFinrankClosedConvexExistsPred) (D : PolynomialRingsNs280) (y) (hy : y ∈ D.X) : ∀ᶠ p in 𝓝 (y, y), p.1 ∈ D.X → ∀ γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 3, p.2 = arithmeticAction γ p.1 → γ = 1 := by
  obtain ⟨C, C0, h⟩ := CombinatoricsGraphNs1064.P.norm_abs_exists_lem_24 (D := D) hc
  obtain ⟨B, hB⟩ := exists_nat_ge (C * ((1 + (‖y‖ + 1)) * (1 + (‖y‖ + 1))))
  have f : {γ : matrixLinearDef_768 D.n | ∀ i j, γ.1 i j ∈ Set.Icc (-B : ℤ) B}.Finite := (Set.Finite.pi' fun _ => Set.Finite.pi' fun _ =>
    Set.finite_Icc (-B : ℤ) B).preimage (f := fun γ : matrixLinearDef_768 D.n => γ.1) Units.val_injective.injOn
  filter_upwards [(eventually_all_finite f).2 fun γ _ => eventually_all.2 fun n : y - arithmeticAction γ y ≠ 0 =>
    (show ContinuousAt (fun p : IsPolynomialRingsEqPred490 D.n ℝ × IsPolynomialRingsEqPred490 D.n ℝ => p.2 - artinGaloisDef_1108 ℝ γ *ᵥ p.1) (y, y) by fun_prop).eventually_ne n,
    (continuousAt_fst.norm.eventually_lt continuousAt_const (lt_add_one ‖y‖)),
    (continuousAt_snd.norm.eventually_lt continuousAt_const (lt_add_one ‖y‖))] with p a b c m γ g e
  refine congrArg Subtype.val (CombinatoricsGraphNs1064.P.ncard_supp_eq_zero_of_lin_indep_lem card_abs_eq_lem_4 dvd_rfl hy ⟨γ, g⟩ (by_contra fun n => a γ (fun i j => abs_le.1 ?_)
    (sub_ne_zero.2 (Ne.symm n)) (sub_eq_zero.2 e)))
  have := h γ (((card_abs_eq_lem_4 D 3).1 γ).1 g).1 _ m i j
  rw [← e] at this
  exact_mod_cast this.trans (le_trans (by gcongr) hB)

theorem polynomial_rings_eq_of_mvpoly_poly_lem_130 {ι : Type} [Fintype ι] {P : MvPolynomial ι ℂ} {k : ℕ} (h : P.IsHomogeneous k) (v : ι → ℂ) :
    ‖eval v P‖ ≤ (∑ m ∈ P.support, ‖P.coeff m‖) * ‖v‖ ^ k := by
  rw [eval_eq, Finset.sum_mul]
  refine norm_sum_le_of_le _ fun m a => (norm_mul _ _).trans_le (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
  rw [h.degree_eq_sum_deg_support a, norm_prod, ← Finset.prod_pow_eq_pow_sum]
  exact Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun i _ => (norm_pow _ _).trans_le
    (pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm v i) _)
theorem artin_galois_le_of_poly_coeff_lem_2 {n : ℕ} {a : ℕ → ℂ} {c : ℕ → ℝ} {z : ℂ} {t : ℝ} (t0 : 0 ≤ t) (c0 : ∀ m, 0 ≤ c m) (h : ∀ m, ‖a m‖ ≤ c m * t ^ (n - m))
    (e : ∑ m ∈ Finset.range n, a m * z ^ m + z ^ n = 0) : ‖z‖ ≤ (∑ m ∈ Finset.range n, c m + 1) * t := not_lt.1 fun l => by
  have s := mul_nonneg (Finset.sum_nonneg fun m (_ : m ∈ Finset.range n) => c0 m) t0
  rw [add_mul, one_mul] at l
  have z0 : 0 < ‖z‖ := by linarith
  have : ‖z‖ ^ n * ‖z‖ ≤ ‖z‖ ^ n * ((∑ m ∈ Finset.range n, c m) * t) := by
    conv_lhs => rw [← norm_pow, eq_neg_of_add_eq_zero_right e, norm_neg, ← norm_mul, Finset.sum_mul]
    rw [Finset.sum_mul, Finset.mul_sum]
    refine norm_sum_le_of_le _ fun m k => ?_
    obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_lt (Finset.mem_range.1 k)
    have := h m
    have u : t ^ r ≤ ‖z‖ ^ r := pow_le_pow_left₀ t0 (by linarith) r
    have := c0 m
    rw [show m + r + 1 - m = r + 1 by omega] at *
    calc _ = ‖a m‖ * (‖z‖ ^ m * ‖z‖) := by rw [norm_mul, norm_mul, norm_pow, mul_assoc]
      _ ≤ c m * (‖z‖ ^ r * t) * (‖z‖ ^ m * ‖z‖) := by gcongr; exact le_trans ‹_› (by rw [pow_succ]; gcongr)
      _ = _ := by ring
  linarith [le_of_mul_le_mul_left this (pow_pos z0 n)]
theorem norm_le_lem_672 (bs : IsConvexMeasureEqPred2) (artin_galois_mem_lem_526 : MatrixLinearNs1676.IsMatrixNormExistsPred) (D : PolynomialRingsNs280) (k : ℕ) (κ : Type) [Fintype κ] (u : IsPolynomialRingsEqPred490 D.n ℝ → κ → ℂ) (linear_recurrence_eq_lem_476 : 0 < k)
    (h : ∀ j f, D.ArtinGaloisNs1316 3 (k * j) f → ∃ C : ℝ, ∀ y ∈ D.X, ‖f y‖ ≤ C * ‖u y‖ ^ j) : (∀ y ∈ D.X, u y ≠ 0) ∧
    ∀ Γ Y j f, ConvexMeasureCellNs8 D Γ Y → CoreArithmeticStepNs2 D Γ 1 (k * j) f → ∃ C : ℝ, ∀ y ∈ D.X, ‖f y‖ ≤ C * ‖u y‖ ^ j := by
  obtain ⟨r, θ, 𝒯, b⟩ := bs D 3 three_pos dvd_rfl
  obtain ⟨w, polynomial_rings_lt_lem_158, matrixLinearDef_580⟩ := b.full
  choose C hC using fun i => h w (fun y => θ y i ^ k) (mul_comm w k ▸ (matrixLinearDef_580 k _).2 ⟨X i ^ k, isHomogeneous_X_pow i k, by simp⟩)
  have t : ∀ y ∈ D.X, ‖θ y‖ ^ k ≤ ‖C‖ * ‖u y‖ ^ w := fun y hy => (Real.le_rpow_inv_iff_of_pos (norm_nonneg _) (by positivity)
    (Nat.cast_pos.2 linear_recurrence_eq_lem_476)).1 ((pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => (Real.le_rpow_inv_iff_of_pos (norm_nonneg _)
      (by positivity) (Nat.cast_pos.2 linear_recurrence_eq_lem_476)).2 (by
        rw [Real.rpow_natCast, ← norm_pow]
        exact (hC i y hy).trans (mul_le_mul_of_nonneg_right ((le_abs_self _).trans (norm_le_pi_norm C i)) (by positivity))))
      |>.trans' (Real.rpow_natCast _ _).ge
  refine ⟨fun y hy z => b.model.ne y hy (by simpa [z, polynomial_rings_lt_lem_158.ne', linear_recurrence_eq_lem_476.ne'] using (t y hy).antisymm (by simp [z, polynomial_rings_lt_lem_158.ne'])),
    fun Γ Y j f l s => ?_⟩
  obtain ⟨A, -, hA⟩ := artin_galois_mem_lem_526 D 3 w r θ three_pos dvd_rfl polynomial_rings_lt_lem_158 (fun i => mul_one w ▸ (matrixLinearDef_580 1 _).2 ⟨X i, isHomogeneous_X ℂ i, by simp⟩)
    fun k f m => let ⟨_, p, e⟩ := (matrixLinearDef_580 k f).1 m; ⟨_, fun y hy => e y hy ▸ polynomial_rings_eq_of_mvpoly_poly_lem_130 p _⟩
  have fx : ∀ y ∈ D.X, y ∈ W.SchemesCurvesNs450 D (artin_galois_iff_lem_86 1) := fun y m => ⟨m, by rw [show artin_galois_iff_lem_86 1 = 1 from matrix_eq_lem_870, one_mulVec]⟩
  have m := (CoreArithmeticNs3660 D).pow_mem (show f ∈ D.IsNormAbsExistsPred8 from ⟨s.1.1, s.1.2.imp fun _ h => h.imp fun _ h y m => h y (fx y m)⟩) w
  obtain ⟨P, p1, p2, core_arithmetic_ne_zero_lem_70⟩ := hA Γ Y (k * j) (f ^ w) l ⟨⟨m.1, m.2.imp fun _ h => h.imp fun _ h y m => h y m.1⟩, fun γ g c y m => by
    rw [Pi.pow_apply, Pi.pow_apply, s.2 γ g c y m, mul_pow, ← pow_mul, mul_comm w]⟩
  obtain ⟨B, constantZero, hB⟩ := A.mulVecLin.toContinuousLinearMap.bound
  obtain ⟨E, PolynomialRingsNs1206, hE⟩ : ∃ E, 0 ≤ E ∧ ∀ y ∈ D.X, ‖f y ^ w‖ ≤ E * ‖A *ᵥ θ y‖ ^ (k * j) := ⟨_, by positivity, fun y hy =>
    artin_galois_le_of_poly_coeff_lem_2 (a := fun m => eval (A *ᵥ θ y) (P.coeff m)) (n := P.natDegree) (by positivity)
      (fun m => Finset.sum_nonneg fun μ (_ : μ ∈ (P.coeff m).support) => norm_nonneg ((P.coeff m).coeff μ))
      (fun m => by rw [← pow_mul, mul_comm (k * j)]; exact polynomial_rings_eq_of_mvpoly_poly_lem_130 (p2 m).1 _) (by
        simpa [Polynomial.eval₂_eq_sum_range, Finset.sum_range_succ, p1.leadingCoeff] using core_arithmetic_ne_zero_lem_70 y hy)⟩
  refine ⟨E * (B ^ k * ‖C‖) ^ j + 1, fun y hy => le_of_pow_le_pow_left₀ polynomial_rings_lt_lem_158.ne' (by positivity) ?_⟩
  have a : ‖A *ᵥ θ y‖ ≤ B * ‖θ y‖ := hB _
  have := t y hy
  calc _ ≤ E * (B * ‖θ y‖) ^ (k * j) := (norm_pow _ _).ge.trans ((hE y hy).trans (by gcongr))
    _ ≤ E * (B ^ k * (‖C‖ * ‖u y‖ ^ w)) ^ j := by rw [pow_mul, mul_pow]; gcongr
    _ = E * (B ^ k * ‖C‖) ^ j * (‖u y‖ ^ j) ^ w := by ring
    _ ≤ _ := by
      rw [mul_pow _ _ w]; gcongr
      exact (le_add_of_nonneg_right zero_le_one).trans (le_self_pow₀ (le_add_of_nonneg_left (by positivity)) polynomial_rings_lt_lem_158.ne')

end PureShimuraBounds.PolynomialRingsNs1402.MatrixLinearNs434
