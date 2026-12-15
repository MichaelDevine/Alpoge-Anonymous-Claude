import Proofs.MatrixLinear.EMatrixEq192
import Proofs.MatrixLinear.EPolynomialRingsLe

set_option autoImplicit false
noncomputable section
namespace PureShimura.CoreArithmeticNs3740.E
open Matrix Complex PureShimura.L Metric Finset
open W (IsPolynomialRingsNeZeroPred IsMvpolyPolyExistsPred54 artin_galois_iff_lem_86 MatrixLinearReductionNs IsMvpolyPolyIdealMemPred8 SchemesCurvesNs450 norm_integral_eq_of_measurable_lem)
open CombinatoricsGraphNs1064 (CoreArithmeticNs1730 matrixMatrixDef_4 tensorKronecker)
theorem matrix_linear_prop_lem_512 (tr : ArtinGaloisNs3102) (norm_le_lem_256 : ArtinGaloisStruct496) (gp : IsPolynomialRingsIffPred) (coreArithmeticDef_2634 : MatrixLinearNs1060) (matrix_linear_eq_lem_3254 : PureShimuraBounds.MatrixLinearNs310.IsDerivNormExistsPred6) (D₁ D : PolynomialRingsNs280) {t P : CoreArithmeticNs1920 D₁.n ℝ} {R c c₃ X Z k : ℕ} {μ : ℝ} {g f}
    (hI : MatrixLinearNs92 D₁ t D₁.y₀) (hP : PureShimuraBounds.MatrixLinearNs310.CoreArithmeticNs90 D₁ P) (ir : PureShimuraBounds.MatrixLinearNs310.CoreArithmeticNs2696 R D₁ D₁.y₀ t P) (core_arithmetic_le_lem_4224 : PureShimuraBounds.MatrixLinearNs310.ArtinGaloisNs452 R D₁.n) (submodule_iff_lem_122 : μ ≤ R)
    (hμ : PureShimuraBounds.MatrixLinearNs310.MatrixLinearNs1858 μ D.n) (core_arithmetic_le_lem_1308 : c₃ ≤ R) (submoduleDef_248 : PureShimuraBounds.MatrixLinearNs310.MatrixLinearNs942 c₃ D X) (wittSubspaceDef_1026 : PureShimuraBounds.MatrixLinearNs310.X 4 R ≤ c) (h_step_hyp_36044 : IsPolynomialRingsNeZeroPred D) (sum_le_lem_556 : IsMvpolyPolyIdealMemPred8 D₁ D g)
    (w : ∀ ω : CoreArithmeticNs1920 D.n ℝ, ω * g = g * P → ω ∈ Submodule.span ℝ (artin_galois_iff_lem_86 '' IsMvpolyPolyExistsPred54 D)) (linear_recurrence_eq_lem_476 : 0 < k) (hf : D₁.ComplexAnalyticNs154 f)
    (b : ∀ y ∈ SchemesCurvesNs450 D₁ t, norm_integral_eq_of_measurable_lem D₁ k f y ≤ 1) {x} (h_step_hyp_25772 : x ∈ SchemesCurvesNs450 D₁ t) (mvpolyPolyDef_720 : MatrixLinearReductionNs D Z (g *ᵥ x)) :
    ∃ y ∈ SchemesCurvesNs450 D₁ t, MatrixLinearReductionNs D ((X + 2) ^ c) (g *ᵥ y) ∧ norm_integral_eq_of_measurable_lem D₁ k f x ≤ (X + Z + 2) ^ (c * k) * norm_integral_eq_of_measurable_lem D₁ k f y := by
  obtain ⟨MatrixLinearNs1918, nR, c₁, l1, c₂, sqrtNormIntegralDef, -, core_arithmetic_le_of_norm_lem_4⟩ := id core_arithmetic_le_lem_4224
  obtain ⟨d, mvpoly_poly_det_exists_lem_2, -, β, χ, ch⟩ := (core_arithmetic_le_of_norm_lem_4 D₁ le_rfl).2 t _ hI
  obtain ⟨r, s, η, abelianHeightsDef_526, r1, s1, s2, h_norm_le_hyp_56, h_norm_le_hyp_86, matrix_linear_le_lem_368⟩ := matrix_linear_eq_lem_3254 D₁ t P R c₂ d β χ core_arithmetic_le_lem_4224 hI hP ir sqrtNormIntegralDef
    (mvpoly_poly_det_exists_lem_2.trans (((Nat.div_le_self _ _).trans (rank_le_width _)).trans nR)) ch
  obtain ⟨P0, -, pc⟩ := hP
  have nu := fun D l x u y v => (core_arithmetic_le_of_norm_lem_4 D l).1 x u y v
  have T1 : (1 : ℝ) ≤ 2 ^ c₁ := one_le_pow₀ one_le_two
  obtain ⟨s0, val_fld_3528, a, C, ⟨u1, core_arithmetic_eq_lem_20322, wittMvpolyPolyDef_84, u4⟩, hC, hc⟩ := polynomial_rings_le_lem_1454 MatrixLinearNs1918 (sum_le_lem_556.2.1.ge.trans nR) l1 core_arithmetic_le_lem_1308 s1 s2 h_norm_le_hyp_56 wittSubspaceDef_1026
  obtain ⟨K, K1, ha, lt⟩ := linear_recurrence_eq_lem_860 coreArithmeticDef_2634 hμ s0 val_fld_3528 h_norm_le_hyp_86 T1 u1 (submodule_iff_lem_122.trans core_arithmetic_eq_lem_20322) wittMvpolyPolyDef_84 u4
  have hm := matrix_linear_ne_zero_lem_300 coreArithmeticDef_2634 hμ (a := R) (submodule_iff_lem_122.trans_lt (by exact_mod_cast Nat.lt_two_pow_self)) s0
  rw [← pow_mul] at ha
  generalize D.n + (R + (R + 1) * D.n) * ⌈s⌉₊ = m at hm hc
  clear u1 core_arithmetic_eq_lem_20322 wittMvpolyPolyDef_84 u4 core_arithmetic_le_of_norm_lem_4 core_arithmetic_le_lem_4224 ir matrix_linear_eq_lem_3254 s1 h_norm_le_hyp_56 wittSubspaceDef_1026 hμ submodule_iff_lem_122
  generalize a * 13 = a at ha hc
  obtain ⟨-, S, hS, matrix_linear_le_lem_2338⟩ := submoduleDef_248
  have PolynomialRingsNs1210 : (2 : ℝ) ≤ X + 2 := le_add_of_nonneg_left X.cast_nonneg
  have H1 : (1 : ℝ) ≤ (X + 2) ^ c₃ := one_le_pow₀ (by linarith)
  have CoreArithmeticNs3954 := one_le_mul_of_one_le_of_one_le (K1) H1
  have mvpolyPolyDef_502 := (tr D₁ D g sum_le_lem_556).1.1
  have pd := fun y (u : y ∈ SchemesCurvesNs450 D₁ t) => matrix_linear_mem_lem_1058 D (mvpolyPolyDef_502 u.1)
  let α := fun y => polynomial_rings_exists_lem_10 s (K * (X + 2) ^ c₃) (D.exp_norm_exists_lem_6 (g *ᵥ y))
  have h_le_hyp_4946 : ∀ y ∈ SchemesCurvesNs450 D₁ t, 1 ≤ α y := fun y u => matrix_linear_le_lem_2222 coreArithmeticDef_2634 (pd y u) CoreArithmeticNs3954
  have mvpolyPolyIdealDef_138 : ∀ x ∈ D.X, ∀ y ∈ D.X, derivDef_10 D y x ≤ 1 → ((2 ^ c₁ : ℝ) • D.exp_norm_exists_lem_6 y - D.exp_norm_exists_lem_6 x).PosSemidef := fun x u y v l =>
    .of_dotProduct_mulVec_nonneg (((matrix_linear_mem_lem_1058 D v).smul (by positivity : (0 : ℝ) < 2 ^ c₁)).1.sub (matrix_linear_mem_lem_1058 D u).1)
      fun z => by
        rw [sub_mulVec, smul_mulVec, dotProduct_sub, dotProduct_smul, sub_nonneg]
        exact ((nu D sum_le_lem_556.2.1.ge x u y v).2.2.2.1 z).trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity)
          (by linarith [Real.sqrt_le_one.2 l]) _) (matrix_linear_le_lem_1526 D v z))
  have ms : ∀ (p : Fin d × Fin 4) (ζ : ℂ), ‖ζ‖ = r → Pi.single p.1 (I ^ p.2.1 * ζ) ∈ ball (0 : Fin d → ℂ) 1 := fun p ζ e => by
    rwa [mem_ball_zero_iff, Pi.norm_single, norm_mul, norm_pow, norm_I, e, one_pow, one_mul]
  have h_mem_hyp_3798 : ∀ D' g, IsMvpolyPolyIdealMemPred8 D₁ D' g → ∀ a ∈ ball 0 1, derivDef_10 D' (g *ᵥ D₁.y₀) (g *ᵥ χ a) ≤ 1 ∧ derivDef_10 D' (g *ᵥ χ a) (g *ᵥ D₁.y₀) ≤ 1 :=
    fun D' g sum_le_lem_556 a u => by
      have l : ‖a‖ ^ 2 ≤ 1 := pow_le_one₀ (norm_nonneg _) (mem_ball_zero_iff.1 u).le
      rw [derivDef_10, derivDef_10, ← mulVec_sub, ← mulVec_sub, (tr _ _ g sum_le_lem_556).2.1, (tr _ _ g sum_le_lem_556).2.1, ← ch.combinatorics_graph_eq_lem_462.1]
      exact ⟨((ch.pt 0 (mem_ball_self one_pos)).2.2 a u).2.trans (by rwa [zero_sub, norm_neg]),
        ((ch.pt a u).2.2 0 (mem_ball_self one_pos)).2.trans (by rwa [sub_zero])⟩
  have core : ∀ k f, D₁.ComplexAnalyticNs154 f → (∀ y ∈ SchemesCurvesNs450 D₁ t, norm_integral_eq_of_measurable_lem D₁ k f y ≤ 1) → 0 < norm_integral_eq_of_measurable_lem D₁ k f x → ∃ y ∈ SchemesCurvesNs450 D₁ t, MatrixLinearReductionNs D ((X + 2) ^ c) (g *ᵥ y) ∧
      norm_integral_eq_of_measurable_lem D₁ k f x / α x ^ (C * (k + 1)) ≤ norm_integral_eq_of_measurable_lem D₁ k f y / α y ^ (C * (k + 1)) := fun k f hf b p => by
    have n0 : ∀ y, 0 ≤ norm_integral_eq_of_measurable_lem D₁ k f y := fun y => mul_nonneg (norm_nonneg _) (Real.sqrt_nonneg _)
    refine tac_step_30 (Φ := fun y => norm_integral_eq_of_measurable_lem D₁ k f y / α y ^ (C * (k + 1))) (fun y u => (div_le_self (n0 y) (one_le_pow₀ (h_le_hyp_4946 y u))).trans
      (b y u)) (fun y u mvpoly_poly_eq_lem_1152 => ?_) h_step_hyp_25772 (div_pos p (pow_pos (one_pos.trans_le (h_le_hyp_4946 x h_step_hyp_25772)) _))
    rcases (n0 y).eq_or_lt with z | z
    · exact ⟨y, u, by simp [← z]⟩
    obtain ⟨h, matrixLinearDef_284, h_matrix_eq_hyp_8, rfl, absDef_232, sum_exists_lem_330⟩ := polynomial_rings_eq_lem_5700 gp hI pc u
    have h_eq_hyp_404 : IsMvpolyPolyIdealMemPred8 D₁ D (g * h) := ⟨(rank_mul_eq_left_of_isUnit_det h g ((isUnit_iff_isUnit_det _).1 h_matrix_eq_hyp_8)).trans sum_le_lem_556.1, sum_le_lem_556.2.1, fun x => by
      rw [Matrix.mul_assoc, matrixLinearDef_284.2.2.1, ← Matrix.mul_assoc, sum_le_lem_556.2.2.1, mulVec_mulVec, Matrix.mul_assoc], mulVec_mulVec _ g h ▸ mvpolyPolyDef_502 u.1⟩
    obtain ⟨g', i, i'⟩ := matrix_eq_lem_192 sum_le_lem_556.2.1 h_eq_hyp_404.1
    have w' := w (g * h * P * g') (by
      obtain ⟨h', e⟩ := h_matrix_eq_hyp_8.exists_right_inv
      rw [← Matrix.mul_one (_ * g), ← e, ← Matrix.mul_assoc, Matrix.mul_assoc _ g, Matrix.mul_assoc _ g', i', Matrix.mul_one,
        Matrix.mul_assoc g, ← absDef_232, Matrix.mul_assoc, mul_assoc, e, mul_one])
    have fx := fun a v => sum_exists_lem_330 _ (ch.pt a v).1
    have schemes_curves_eq_lem_1142 : ∀ x j (B : Matrix (Fin D.n) (Fin j) ℝ), tac_step_4 (D₁.exp_norm_exists_lem_6 x) (g' * B) = tac_step_4 (D.exp_norm_exists_lem_6 (g *ᵥ h *ᵥ x)) B := fun x j B => by
      rw [tac_step_4, ← matrix_ne_zero_lem_48 h_eq_hyp_404 i i', matrix_eq_lem_1750 i, mulVec_mulVec, tac_step_4]
    have key := fun (ι : Type) [Fintype ι] Q' q l => (lt _ _ ι Q' H1 (pd _ u) q l).resolve_left fun o => mvpoly_poly_eq_lem_1152 ⟨mvpolyPolyDef_502 u.1, fun v v0 =>
      (o v v0).trans (mul_le_mul_of_nonneg_right (by
        push_cast
        exact (pow_le_pow_left₀ (by linarith) (mul_le_mul_of_nonneg_right (ha.trans (pow_le_pow_left₀ two_pos.le PolynomialRingsNs1210 a))
          (by linarith)) _).trans (by rw [← pow_add, ← pow_mul]; exact pow_le_pow_right₀ (by linarith) (by omega)))
        (matrix_linear_le_lem_1526 D (mvpolyPolyDef_502 u.1) _))⟩
    have c' := fun ζ e j B r l =>
      have o := val_eq_lem_8 (j := j) (B := B) h_eq_hyp_404 i i' h_step_hyp_36044 P0 pc w' hS (mvpolyPolyDef_502 u.1) (fun ω o => matrix_linear_le_lem_2338 ω o _ (mvpolyPolyDef_502 u.1))
        (fun v w => ((nu D sum_le_lem_556.2.1.ge _ (mvpolyPolyDef_502 u.1) _ (mvpolyPolyDef_502 u.1)).2.2.2.2.2.2.2 v w).2) r l
      matrix_linear_le_lem_368 ζ e _ _ o.1 o.2.1 o.2.2.1 o.2.2.2
    have a0 := fun y u => one_pos.trans_le (h_le_hyp_4946 y u)
    have d0 : 0 < d := by_contra fun o => by
      have q := mvpolyPolyIdealDef_138 _ (mvpolyPolyDef_502 u.1) _ (mvpolyPolyDef_502 u.1) (by simp [derivDef_10, euclid_norm_eq_lem_8])
      have := key Unit _ (fun _ => ⟨pd _ u, q, q⟩) fun j B r' l => absurd (c' r (by simp [abelianHeightsDef_526.le]) j B r' l).1 o
      simp only [univ_unique, sum_singleton, Fintype.card_unique, Nat.cast_one] at this
      nlinarith [mul_pos val_fld_3528 (a0 _ u)]
    have : Nonempty (Fin d) := ⟨⟨0, d0⟩⟩
    have artin_galois_prop_lem_1672 : ∀ F, D₁.ComplexAnalyticNs154 F → DifferentiableOn ℂ (fun a => F (h *ᵥ χ a)) (ball 0 1) := fun F o => by
      obtain ⟨φ, matrix_linear_le_lem_2040, polynomial_rings_le_lem_1078⟩ := ((norm_le_lem_256 D₁ _ hI.2.2.2).1 _).1 (((tr _ _ h matrixLinearDef_284).2.2.2.1 F).1 o)
      exact (matrix_linear_le_lem_2040.comp β.differentiableOn fun a v => ⟨_, (ch.pt a v).1.1, (ch.pt a v).2.1⟩).congr fun a v =>
        (polynomial_rings_le_lem_1078 _ (ch.pt a v).1.1).trans (congrArg φ (ch.pt a v).2.1)
    have ideal_zmod_eventually_lem := fun x v => ((norm_le_lem_256 D₁ _ u.1).2.2.1 x v).2.1
    have ne := fun x v => norm_eq_lem_434 D₁ k f x _ (ideal_zmod_eventually_lem x v) (norm_pos_iff.2 (ideal_zmod_eventually_lem _ u.1))
    simp only [div_eq_mul_inv] at ne
    obtain ⟨ζ, e, l⟩ := IsMatrixLinearLePred76 (((artin_galois_prop_lem_1672 f hf).fun_mul ((artin_galois_prop_lem_1672 _ (diff_matrix_det_eq_lem_2 D₁ (tensorKronecker D₁ (h *ᵥ D₁.y₀)))).fun_pow k)).mul_const
      ((√(matrixMatrixDef_4 D₁ (h *ᵥ D₁.y₀) ^ k) : ℝ) : ℂ)⁻¹) abelianHeightsDef_526 r1
    obtain ⟨p, l'⟩ := abs_sum_eq_lem_10 (w := (2⁻¹ ^ c₁) ^ k) (E := C * (k + 1)) (fun p => a0 _ (fx _ (ms p ζ e)))
      (fun p => n0 (h *ᵥ χ (Pi.single p.1 (I ^ p.2.1 * ζ)))) (a0 _ u) z (key _ _ (fun p =>
        have o := h_mem_hyp_3798 D _ h_eq_hyp_404 _ (ms p ζ e)
        ⟨pd _ (fx _ (ms p ζ e)), mvpolyPolyIdealDef_138 _ (mvpolyPolyDef_502 (fx _ (ms p ζ e)).1) _ (mvpolyPolyDef_502 u.1) (by simpa only [mulVec_mulVec] using o.1),
          mvpolyPolyIdealDef_138 _ (mvpolyPolyDef_502 u.1) _ (mvpolyPolyDef_502 (fx _ (ms p ζ e)).1) (by simpa only [mulVec_mulVec] using o.2)⟩) fun j B r' l => by
            have := (c' ζ e j B r' l).2
            simp only [schemes_curves_eq_lem_1142] at this
            refine this.trans (mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg (matrix_linear_eq_of_matrix_lem_312 (pd _ u) r').det_pos.le _))
            rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, Nat.cast_mul, mul_comm (d : ℝ)]
            exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)) (by
        rw [ne _ u.1, show rho D₁ _ _ = 1 from (div_eq_one_iff_eq (pow_ne_zero 2 (norm_ne_zero_iff.2 (ideal_zmod_eventually_lem _ u.1)))).2 (sq _).symm, one_pow,
          Real.sqrt_one, mul_one, mul_pow]
        rw [ch.combinatorics_graph_eq_lem_462.1] at l
        refine (mul_le_mul_of_nonneg_left l (by positivity)).trans ?_
        rw [← card_univ, ← prod_const, ← prod_mul_distrib]
        refine prod_le_prod₀ (fun _ _ => by positivity) fun p _ => ?_
        have v := (fx _ (ms p ζ e)).1
        obtain ⟨matrix_linear_le_lem_2040, -, polynomial_rings_le_lem_1078, -⟩ := nu D₁ le_rfl _ v _ u.1
        have core_arithmetic_le_lem_1400 := (inv_pow (2 : ℝ) c₁).trans_le ((inv_le_iff_one_le_mul₀ (by positivity)).2 (polynomial_rings_le_lem_1078.trans (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (add_nonneg zero_le_one (matrix_linear_le_lem_1526 D₁ u.1 _)) ((add_le_add le_rfl
            (h_mem_hyp_3798 _ h matrixLinearDef_284 _ (ms p ζ e)).1).trans_eq one_add_one_eq_two) _) matrix_linear_le_lem_2040.le)))
        rw [ne _ v, mul_comm]
        refine mul_le_mul_of_nonneg_left (Real.le_sqrt_of_sq_le (le_trans ?_ (pow_le_pow_left₀ (by positivity) core_arithmetic_le_lem_1400 k))) (norm_nonneg _)
        exact pow_le_of_le_one (by positivity) (pow_le_one₀ (by positivity) (pow_le_one₀ (by norm_num) (by norm_num))) two_ne_zero) (by
        rw [pow_mul, pow_succ, ← mul_assoc, ← mul_pow]
        refine lt_of_lt_of_le (by linarith) (le_mul_of_one_le_left (by positivity) (one_le_pow₀ ?_))
        rw [inv_pow, one_le_inv_mul₀ (by positivity)]
        linarith)
    exact ⟨_, fx _ (ms p ζ e), l'⟩
  have n0 : ∀ y, 0 ≤ norm_integral_eq_of_measurable_lem D₁ k f y := fun y => mul_nonneg (norm_nonneg _) (Real.sqrt_nonneg _)
  rcases (n0 x).eq_or_lt with z | z
  · obtain ⟨y, u, v, -⟩ := core 0 1 (((norm_le_lem_256 D₁ _ hI.2.2.2).1 _).2 ⟨1, differentiableOn_const 1, fun _ _ => rfl⟩) (by simp [norm_integral_eq_of_measurable_lem])
      (by simp [norm_integral_eq_of_measurable_lem])
    exact ⟨y, u, v, z ▸ mul_nonneg (by positivity) (n0 y)⟩
  obtain ⟨y, u, v, l⟩ := core k f hf b z
  have CoreArithmeticNs3124 := Z.cast_nonneg (α := ℝ)
  refine ⟨y, u, v, ((div_le_iff₀' (pow_pos (one_pos.trans_le (h_le_hyp_4946 x h_step_hyp_25772)) _)).1 (l.trans (div_le_self (n0 y)
    (one_le_pow₀ (h_le_hyp_4946 y u))))).trans (mul_le_mul_of_nonneg_right ((pow_le_pow_left₀ (zero_le_one.trans (h_le_hyp_4946 x h_step_hyp_25772))
      (hm _ Z (X + Z + 2) _ (pd x h_step_hyp_25772) CoreArithmeticNs3954 (by linarith) CoreArithmeticNs3124 (by linarith) mvpolyPolyDef_720.2) _).trans ?_) (n0 y))⟩
  rw [← pow_mul, ← mul_assoc]
  exact pow_le_pow_right₀ (by linarith) ((Nat.mul_le_mul_left _ (by omega : k + 1 ≤ 2 * k)).trans
    ((mul_assoc _ _ _).ge.trans (Nat.mul_le_mul_right _ (by omega))))
theorem _root_.PureShimuraBounds.MatrixLinearNs310.MatrixLinearNs2794.polynomial_rings_dvd_of_mvpoly_poly_lem : PureShimuraBounds.MatrixLinearNs310.IsConvexMeasureEqPred164 := fun tr norm_le_lem_256 gp coreArithmeticDef_2634 matrix_linear_eq_lem_3254 D y l P R c c' Y Z k m f core_arithmetic_le_lem_4224 submodule_iff_lem_122 hm core_arithmetic_le_lem_1308 submoduleDef_248 h_step_hyp_36044 _ hI hP ir wittSubspaceDef_1026 linear_recurrence_eq_lem_476 hf b x IsMatrixLinearLePred76 mvpolyPolyDef_720 => by
  have hy := hI.2.2.2
  have e := CombinatoricsGraphNs1064.P.norm_mem_lem hy
  have sum_le_lem_556 : IsMvpolyPolyIdealMemPred8 (CombinatoricsGraphNs1064.P.IsCoreArithmeticEqPred2272 hy) D 1 := ⟨rank_one.trans (Fintype.card_fin _), rfl, fun x => by rw [one_mulVec, Matrix.one_mul, Matrix.mul_one],
    (one_mulVec y).symm ▸ hy⟩
  have fx : ∀ x, x ∈ SchemesCurvesNs450 (CombinatoricsGraphNs1064.P.IsCoreArithmeticEqPred2272 hy) l ↔ x ∈ SchemesCurvesNs450 D l := fun x => and_congr_left' (Set.ext_iff.1 e x)
  obtain ⟨-, -, -, PolynomialRingsNs1402, j, -, core_arithmetic_eq_lem_9840, prop_fld_68, -⟩ := tr _ D 1 sum_le_lem_556
  simp only [one_mulVec] at PolynomialRingsNs1402 prop_fld_68
  have norm_sum_eq_lem_28 : ∀ x ∈ (CombinatoricsGraphNs1064.P.IsCoreArithmeticEqPred2272 hy).X, norm_integral_eq_of_measurable_lem (CombinatoricsGraphNs1064.P.IsCoreArithmeticEqPred2272 hy) k (fun x => f x * (j x)⁻¹ ^ k) x = norm_integral_eq_of_measurable_lem D k f x := fun x m => by
    have z : ‖j x‖ ≠ 0 := fun z => ((norm_le_lem_256 _ x m).2.2.1 x m).2.1 ((norm_le_lem_256 _ x m).2.1.trans (by rw [← (prop_fld_68 x m).1, z]; simp))
    rw [norm_integral_eq_of_measurable_lem, norm_integral_eq_of_measurable_lem, ← (prop_fld_68 x m).1, mul_pow, pow_right_comm, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity), norm_mul,
      norm_pow, norm_inv, mul_assoc, ← mul_assoc (_ ^ k), ← mul_pow, inv_mul_cancel₀ z, one_pow, one_mul]
  obtain ⟨x', u, v, l⟩ := matrix_linear_prop_lem_512 tr norm_le_lem_256 gp coreArithmeticDef_2634 matrix_linear_eq_lem_3254 (CombinatoricsGraphNs1064.P.IsCoreArithmeticEqPred2272 hy) D (Z := Z) ⟨⟨hI.1.1, fun x m => e.ge (hI.1.2 x (e.le m))⟩, hI.2.1, hI.2.2.1,
    e.ge hy⟩ hP ir core_arithmetic_le_lem_4224 submodule_iff_lem_122 hm core_arithmetic_le_lem_1308 submoduleDef_248 wittSubspaceDef_1026 h_step_hyp_36044 sum_le_lem_556 (fun ω o => A.submodule_mem_lem_362 fun x => by
      rw [(Matrix.mul_one ω).symm.trans (o.trans (Matrix.one_mul P)), hP.2.2 x]) linear_recurrence_eq_lem_476 (MatrixLinearNs1676.Std.matrix_linear_eq_lem_13196 ((PolynomialRingsNs1402 f).1 hf) core_arithmetic_eq_lem_9840.1 k)
    (fun x m => (norm_sum_eq_lem_28 x m.1).trans_le (b x ((fx x).1 m))) ((fx x).2 IsMatrixLinearLePred76) ((one_mulVec x).symm ▸ mvpolyPolyDef_720)
  exact ⟨x', (fx _).1 u, one_mulVec x' ▸ v, by rwa [norm_sum_eq_lem_28 _ u.1, norm_sum_eq_lem_28 _ (e.ge IsMatrixLinearLePred76.1)] at l⟩

end PureShimura.CoreArithmeticNs3740.E
