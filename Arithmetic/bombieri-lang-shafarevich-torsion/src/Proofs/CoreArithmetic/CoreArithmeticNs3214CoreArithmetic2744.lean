import Proofs.TensorLiouville.CoreArithmeticNs3214GradingCoreArithmetic22
import Proofs.CoreArithmetic.PolynomialRingsNs1828SumMem404

set_option autoImplicit false
noncomputable section
open Filter Topology Asymptotics Metric Finset
namespace ProjectiveVarieties.CoreArithmeticNs3214
namespace PolynomialRingsNs1828

theorem core_arithmetic_prop_lem_2744 {A : Type} [Ring A] [Algebra ℂ A] {n : ℕ} {T U U' : A} (h : IsTensorLiouvilleEqZeroPred2 n T) (a : U * U' = 1) (b : U' * U = 1) :
    IsTensorLiouvilleEqZeroPred2 n (U * T * U') := by
  have c : SemiconjBy U T (U * T * U') := by rw [SemiconjBy, mul_assoc (U * T), b, mul_one]
  have d : ∀ q : Polynomial ℂ, Polynomial.aeval (U * T * U') q * U = U * Polynomial.aeval T q := fun q => by
    rw [Polynomial.aeval_eq_sum_range, Polynomial.aeval_eq_sum_range, sum_mul, mul_sum]
    exact sum_congr rfl fun i _ => by rw [smul_mul_assoc, mul_smul_comm, (c.pow_right i).eq]
  unfold IsTensorLiouvilleEqZeroPred2 at h ⊢
  rw [← mul_one (Polynomial.aeval _ _), ← a, ← mul_assoc, d, h, mul_zero, zero_mul]

theorem core_arithmetic_eq_lem_14284 (L : TensorLiouvilleStruct28) {A : Type} [Ring A] [Algebra ℂ A] {n : ℕ} {T X : A} (h : IsTensorLiouvilleEqZeroPred2 n T) (w : ConvexMeasureNs1494 T X (-2)) (k : ℕ) :
    (1 - convexMeasureDef_370 n (k + 1) T) * X * convexMeasureDef_370 n (k + 1) T = X * card_abs_prod_le_lem n k T ∧ card_abs_prod_le_lem n k T * X * convexMeasureDef_370 n k T = card_abs_prod_le_lem n k T * X := by
  obtain ⟨o, -, -, -, -, -, m, -⟩ := (L A n T).2.2.1 h
  obtain ⟨m0, m1, -⟩ := m X w
  have r : Or (card_abs_prod_le_lem n k T) (convexMeasureDef_370 n k T) := matrix_linear_eq_zero_lem_1342 o k
  have e : convexMeasureDef_370 n (k + 1) T = convexMeasureDef_370 n k T + card_abs_prod_le_lem n k T := sum_range_succ _ _
  have a : convexMeasureDef_370 n (k + 1) T * X = X * convexMeasureDef_370 n k T := by
    rw [convexMeasureDef_370, convexMeasureDef_370, sum_range_succ', add_mul, m0, add_zero, sum_mul, mul_sum]
    exact sum_congr rfl fun j _ => m1 j
  rw [e] at a ⊢
  constructor
  · linear_combination (norm := noncomm_ring) -a * (convexMeasureDef_370 n k T + card_abs_prod_le_lem n k T) - X * r.coreArithmeticDef_2528 - X * r.mvpolyPolyMvpolyDef_246
  · linear_combination (norm := noncomm_ring) -card_abs_prod_le_lem n k T * a + r.polynomial_rings_eq_lem_4284 * X + r.pp * X

variable {B A : Type} [NormedAddCommGroup B] [NormedSpace ℂ B] [CStarAlgebra A] {n : ℕ} {O : Set B} {N U U' : B → A}
  {θ : B → B →ₗ[ℂ] A} {s : B}

theorem core_arithmetic_eq_lem_15040 {T X : A} (h : star T = T) (w : ConvexMeasureNs1494 T X (-2)) : ConvexMeasureNs1494 T (star X) 2 := by
  have := congrArg star w
  rw [star_sub, star_mul, star_mul, h, star_smul, star_neg, star_ofNat, neg_smul] at this
  unfold ConvexMeasureNs1494
  rw [← neg_inj, ← this, neg_sub]

theorem core_arithmetic_mem_lem_1220 (L : TensorLiouvilleStruct28) {T : A} (h : star T = T) : (∀ k, star (card_abs_prod_le_lem n k T) = card_abs_prod_le_lem n k T) ∧ star (sumDef_8 n T) = sumDef_8 n T :=
  (L A n T).2.1 (fun x x' => star x = x') T (star_one _) h
    (fun x x' y y' a b => ⟨by rw [star_add, a, b], by rw [star_mul, a, b]⟩)
    fun c x x' a => by rw [star_smul, a, Complex.star_def, Complex.conj_ofReal]

theorem core_arithmetic_prop_lem_1400 (h : MatrixLinearNs2484 IsExpAbsExistsPred16 n O N θ U U') (hs : s ∈ O) :
    MatrixLinearNs2484 IsExpAbsExistsPred16 n O N θ (fun t => U' s * U t) fun t => U' t * U s := by
  refine ⟨h.isOpen, h.matrixLinearDef_1292, h.wt, fun t ht => ⟨?_, ?_⟩, fun r hr t ht => ?_, fun r hr => ?_⟩
  · linear_combination (norm := noncomm_ring) U' s * (h.inv t ht).1 * U s + (h.inv s hs).2
  · linear_combination (norm := noncomm_ring) U' t * (h.inv s hs).1 * U t + (h.inv t ht).2
  · simp only [star_mul]
    linear_combination (norm := noncomm_ring) star (U s) * h.flat r hr t ht * U s
  · refine (((ContinuousLinearMap.mulLeftRight ℂ A (U' s) (U s)).isBigO_comp _ _).trans_isLittleO (h.deriv r hr)).congr_left
      fun t => ?_
    simp only [ContinuousLinearMap.mulLeftRight_apply, two_smul]
    noncomm_ring

theorem core_arithmetic_exists_lem_1016 (h : MatrixLinearNs2484 IsExpAbsExistsPred16 n O N θ U U') : ∃ (θ₁ : B → B →ₗ[ℂ] A) (θ₂ : B → B →ₗ⋆[ℂ] A),
    (∀ t v, θ₁ t v = U t * θ t v * U' t) ∧ (∀ t v, θ₂ t v = -(U t * star (θ t v) * U' t)) ∧
      ConvexMeasureNs1152 n O (fun t => U t * N t * U' t) θ₁ θ₂ := by
  have val_lt_lem_128 : ∀ t ∈ O, ∀ (X : A) (c : ℂ), ConvexMeasureNs1494 (N t) X c → ConvexMeasureNs1494 (U t * N t * U' t) (U t * X * U' t) c := fun t ht X c w => by
    unfold ConvexMeasureNs1494 at w ⊢
    rw [← smul_mul_assoc, ← mul_smul_comm, ← w]
    linear_combination (norm := noncomm_ring) U t * N t * (h.inv t ht).2 * X * U' t - U t * X * (h.inv t ht).2 * N t * U' t
  refine ⟨fun t => (LinearMap.mulLeftRight ℂ (U t, U' t)).comp (θ t), fun t => ⟨⟨fun v => -(U t * star (θ t v) * U' t),
    fun v w => by rw [map_add, star_add]; noncomm_ring⟩, fun c v => by simp⟩, fun _ _ => rfl, fun _ _ => rfl, h.isOpen,
    fun t ht => core_arithmetic_prop_lem_2744 (h.matrixLinearDef_1292 t ht).1 (h.inv t ht).1 (h.inv t ht).2, fun t ht v => ⟨val_lt_lem_128 t ht _ _ (h.wt t ht v), ?_⟩,
    fun r hr => (h.deriv r hr).congr_left fun t => ?_⟩
  · have := val_lt_lem_128 t ht _ _ (core_arithmetic_eq_lem_15040 (h.matrixLinearDef_1292 t ht).2 (h.wt t ht v))
    change ConvexMeasureNs1494 _ (-(U t * star (θ t v) * U' t)) 2
    unfold ConvexMeasureNs1494 at this ⊢
    rw [smul_neg, ← this]
    noncomm_ring
  · change _ = _ - (2 : ℂ) • (U r * θ r (t - r) * U' r + -(U r * star (θ r (t - r)) * U' r))
    congr 2
    noncomm_ring

theorem matrix_linear_prop_of_matrix_lem [FiniteDimensional ℂ B] (matrix_linear_mem_lem_2394 : DiffOnDiffStruct4) (L : TensorLiouvilleStruct28) (fd : IsTensorLiouvilleMemPred12) (polyDef_88 : IsDiffDerivEventuallyPred)
    (h : MatrixLinearNs2484 IsExpAbsExistsPred16 n O N θ U U') (hs : s ∈ O) (u1 : U s = 1) (core_arithmetic_eq_lem_20322 : U' s = 1) : ∃ X Z : B → A, X s = 1 ∧ Z s = 1 ∧
    (∀ v, IsMatrixLinearEventuallyPred26 (fun t => Z t * θ t v * X t) s) ∧
    (∀ᶠ t in 𝓝 s, Z t * X t = 1 ∧ X t * Z t = 1 ∧ Z t * card_abs_prod_le_lem n 0 (N t) = card_abs_prod_le_lem n 0 (N s) * U t * card_abs_prod_le_lem n 0 (N t)) ∧
    CoreArithmeticNs1678 s 3 fun t => star (X t) * X t - (1 + (θ s (t - s) * star (θ s (t - s)) - star (θ s (t - s)) * θ s (t - s))) := by
  obtain ⟨θ₁, θ₂, e1, e2, mv⟩ := core_arithmetic_exists_lem_1016 h
  have MvpolyPolyCardStruct14 := fun t ht => (L A n _).2.2.1 (mv.matrixLinearDef_1292 t ht)
  have idealNormIdealDiscrDef_2 := fun t ht => (L A n _).2.2.1 (h.matrixLinearDef_1292 t ht).1
  have h_eq_hyp_3286 := fun k => fd B A n O _ θ₁ θ₂ mv k
  choose G MatrixLinearNs1222 CoreArithmeticNs3954 G2 using fun k => polyDef_88 B A O (fun t => convexMeasureDef_370 n k (U t * N t * U' t)) θ₁ θ₂ h.isOpen
    (fun t ht => (matrix_linear_eq_zero_lem_1342 (MvpolyPolyCardStruct14 t ht).1 k).coreArithmeticDef_2528) (h_eq_hyp_3286 k) s hs
  have h_step_hyp_46492 := diff_cont_deriv_eventually_lem_2 (s := s) (θ s)
  have h_step_hyp_18344 : ∀ k, CoreArithmeticNs1678 s 1 fun t => convexMeasureDef_370 n k (U t * N t * U' t) - convexMeasureDef_370 n k (N s) := fun k => by
    have := norm_eventually_lem_12 (h_eq_hyp_3286 k s hs).isBigO
    simp only [e1, e2, u1, core_arithmetic_eq_lem_20322, one_mul, mul_one] at this
    exact (this.add (((h_step_hyp_46492.core_arithmetic_eq_lem_154 _).sumDef _).add ((h_step_hyp_46492.star.mvpoly_poly_eq_lem_14.core_arithmetic_eq_lem_154 _).sumDef _))).eq fun _ => (sub_add_cancel _ _).symm
  simp only [e1, u1, core_arithmetic_eq_lem_20322, one_mul, mul_one] at MatrixLinearNs1222 CoreArithmeticNs3954 G2
  have derivSumDef_2 : ∀ k, ∀ᶠ t in 𝓝 s, DifferentiableAt ℂ (G k) t ∧ DifferentiableAt ℂ (fderiv ℂ (G k)) t := fun k => by
    obtain ⟨W, abelianHeightsDef_260, complexAnalyticDef_38, complexAnalyticDef_128⟩ := _root_.eventually_nhds_iff.1 (G2 k)
    have c := matrix_linear_mem_lem_2394 B A (G k) W complexAnalyticDef_38 fun t ht => (abelianHeightsDef_260 t ht).1.differentiableWithinAt
    exact mem_of_superset (complexAnalyticDef_38.mem_nhds complexAnalyticDef_128) fun t ht => ⟨(abelianHeightsDef_260 t ht).1,
      ((c.contDiffAt (complexAnalyticDef_38.mem_nhds ht)).fderiv_right (m := 1) (show ((1 + 1 : ℕ∞) : WithTop ℕ∞) ≤ _ from WithTop.coe_le_coe.2 le_top)).differentiableAt one_ne_zero⟩
  have h_step_hyp_17594 : ∀ k, CoreArithmeticNs1678 s 2 fun t => G k t - convexMeasureDef_370 n k (N s) - (1 - convexMeasureDef_370 n k (N s)) * θ s (t - s) * convexMeasureDef_370 n k (N s) := fun k =>
    (deriv_eq_of_diff_lem_2 ((derivSumDef_2 k).mono fun _ a => a.1) (derivSumDef_2 k).self_of_nhds.2).eq fun t => by rw [MatrixLinearNs1222, CoreArithmeticNs3954]
  have sc : ∀ k (T : A), convexMeasureDef_370 n (k + 1) T = convexMeasureDef_370 n k T + card_abs_prod_le_lem n k T := fun k T => sum_range_succ _ _
  have sqrtDef_18 : ∀ k, Or (card_abs_prod_le_lem n k (N s)) (convexMeasureDef_370 n k (N s)) := matrix_linear_eq_zero_lem_1342 (idealNormIdealDiscrDef_2 s hs).1
  have hat : ∀ t ∈ O, ∀ k, card_abs_prod_le_lem n k (U t * N t * U' t) = U t * card_abs_prod_le_lem n k (N t) * U' t := fun t ht k => by
    rw [← ((L A n (N t)).1 (U t * N t * U' t) (U t) (by rw [mul_assoc, (h.inv t ht).2, mul_one])).1 k,
      mul_assoc _ (U t) (U' t), (h.inv t ht).1, mul_one]
  have ev := h.isOpen.eventually_mem hs
  have h_eq_hyp_5700 : ∀ t ∈ O, ∀ k, Or (card_abs_prod_le_lem n k (U t * N t * U' t)) (convexMeasureDef_370 n k (U t * N t * U' t)) := fun t ht => matrix_linear_eq_zero_lem_1342 (MvpolyPolyCardStruct14 t ht).1
  have gp : ∀ k, ∀ᶠ t in 𝓝 s, CoreArithmeticNs4008 (G k t) (convexMeasureDef_370 n k (U t * N t * U' t)) (convexMeasureDef_370 n k (N s)) := fun k =>
    (G2 k).mono fun t a => ⟨a.2.1, a.2.2.1, a.2.2.2.1, a.2.2.2.2.1⟩
  have matrixLinearDef_486 := fun k => ((gp k).and ((gp (k + 1)).and ev)).mono fun t c =>
    core_arithmetic_eq_lem_17920 (G₁ := G (k + 1) t) (sqrtDef_18 k) (h_eq_hyp_5700 t c.2.2 k) c.1 (by rw [← sc, ← sc]; exact c.2.1)
  have al := (eventually_all_finset (range (n + 1))).2 fun k _ => matrixLinearDef_486 k
  obtain ⟨sp, sσ⟩ := core_arithmetic_mem_lem_1220 (n := n) L (h.matrixLinearDef_1292 s hs).2
  have fl : ∀ t ∈ O, ∀ k, sumDef_8 n (N s) * card_abs_prod_le_lem n k (U t * N t * U' t) = (-1 : ℂ) ^ k • (star (U' t) * card_abs_prod_le_lem n k (N t) * U' t) :=
    fun t ht k => by
      have := h.flat s hs t ht
      rw [core_arithmetic_eq_lem_20322, star_one, one_mul, mul_one] at this
      rw [← this, hat t ht, ← smul_mul_assoc, ← mul_smul_comm, ← (idealNormIdealDiscrDef_2 t ht).2.2.2.2.2.1 k]
      linear_combination (norm := noncomm_ring) star (U' t) * sumDef_8 n (N t) * (h.inv t ht).2 * card_abs_prod_le_lem n k (N t) * U' t
  have cm : ∀ X, N s * X = X * N s → _ := (L A n (N s)).1 (N s)
  have cp : ∀ k, sumDef_8 n (N s) * card_abs_prod_le_lem n k (N s) = card_abs_prod_le_lem n k (N s) * sumDef_8 n (N s) := fun k => (cm _ ((cm _ rfl).1 k).symm).2
  refine ⟨fun t => ∑ k ∈ range (n + 1), card_abs_prod_le_lem n k (N t) * (U' t * G (k + 1) t) * card_abs_prod_le_lem n k (N s),
    fun t => ∑ k ∈ range (n + 1), card_abs_prod_le_lem n k (N s) * ((1 - G k t) * U t) * card_abs_prod_le_lem n k (N t), ?_, ?_, fun v => ?_, ?_, ?_⟩
  · refine (sum_congr rfl fun k _ => ?_).trans (idealNormIdealDiscrDef_2 s hs).2.2.1
    rw [core_arithmetic_eq_lem_20322, one_mul, MatrixLinearNs1222, sc, mul_add, (sqrtDef_18 k).polynomial_rings_eq_lem_4284, zero_add, (sqrtDef_18 k).pp, (sqrtDef_18 k).pp]
  · refine (sum_congr rfl fun k _ => ?_).trans (idealNormIdealDiscrDef_2 s hs).2.2.1
    rw [u1, mul_one, MatrixLinearNs1222, mul_sub, (sqrtDef_18 k).polynomial_rings_eq_lem_4284, sub_zero, mul_one, (sqrtDef_18 k).pp]
  · have e : (fun t => (∑ k ∈ range (n + 1), card_abs_prod_le_lem n k (N s) * ((1 - G k t) * U t) * card_abs_prod_le_lem n k (N t)) * θ t v *
        ∑ k ∈ range (n + 1), card_abs_prod_le_lem n k (N t) * (U' t * G (k + 1) t) * card_abs_prod_le_lem n k (N s)) =ᶠ[𝓝 s] fun t => ∑ k ∈ range (n + 1),
          card_abs_prod_le_lem n (k + 1) (N s) * ((1 - G (k + 1) t) * fderiv ℂ (G (k + 1)) t v) * card_abs_prod_le_lem n k (N s) := by
      filter_upwards [(eventually_all_finset (range (n + 1))).2 fun k _ => G2 (k + 1), ev] with t a ht
      rw [mul_sum]
      refine sum_congr rfl fun k hk => ?_
      obtain ⟨-, a1, a2, -, -, polynomial_rings_le_lem_1056⟩ := a k hk
      have w := ((idealNormIdealDiscrDef_2 t ht).2.2.2.2.2.2.1 _ (h.wt t ht v)).2.1 k
      have z := sum_mem_lem_404 (idealNormIdealDiscrDef_2 t ht).1 (idealNormIdealDiscrDef_2 t ht).2.1 (fun k => card_abs_prod_le_lem n k (N s) * ((1 - G k t) * U t)) (k + 1)
      have y := (core_arithmetic_eq_lem_14284 L (mv.matrixLinearDef_1292 t ht) (mv.wt t ht v).1 k).1
      rw [e1, hat t ht] at y
      have x := polynomial_rings_le_lem_1056 v
      have i := (h.inv t ht).2
      generalize convexMeasureDef_370 n (k + 1) (U t * N t * U' t) = P at *
      generalize (∑ k ∈ range (n + 1), card_abs_prod_le_lem n k (N s) * ((1 - G k t) * U t) * card_abs_prod_le_lem n k (N t)) = Z at *
      have x1 : U t * θ t v * card_abs_prod_le_lem n k (N t) * U' t * G (k + 1) t = (1 - P) * fderiv ℂ (G (k + 1)) t v := by
        linear_combination (norm := noncomm_ring) -x - y * G (k + 1) t + (1 - P) * (U t * θ t v * U' t) * a2
          - U t * θ t v * i * card_abs_prod_le_lem n k (N t) * U' t * G (k + 1) t
      have core_arithmetic_le_lem_5742 : Z * θ t v * card_abs_prod_le_lem n k (N t) = card_abs_prod_le_lem n (k + 1) (N s) * ((1 - G (k + 1) t) * U t) * θ t v * card_abs_prod_le_lem n k (N t) := by
        rw [mul_assoc, ← w, ← mul_assoc, z, mul_assoc, w, ← mul_assoc]
      linear_combination (norm := noncomm_ring) core_arithmetic_le_lem_5742 * (U' t * G (k + 1) t) * card_abs_prod_le_lem n k (N s) +
        card_abs_prod_le_lem n (k + 1) (N s) * (1 - G (k + 1) t) * x1 * card_abs_prod_le_lem n k (N s) +
        card_abs_prod_le_lem n (k + 1) (N s) * a1 * fderiv ℂ (G (k + 1)) t v * card_abs_prod_le_lem n k (N s)
    filter_upwards [e.eventuallyEq_nhds, (eventually_all_finset (range (n + 1))).2 fun k _ => derivSumDef_2 (k + 1)] with t a b
    refine DifferentiableAt.congr_of_eventuallyEq (DifferentiableAt.fun_sum fun k hk => ?_) a
    exact ((((b k hk).1.const_sub 1).fun_mul ((b k hk).2.clm_apply (differentiableAt_const v))).const_mul _).mul_const _
  · filter_upwards [al, ev, gp 0] with t a ht b
    have i := (h.inv t ht).2
    refine ⟨?_, ?_, ?_⟩
    · refine (sum_mem_lem_986 (idealNormIdealDiscrDef_2 t ht).1 (idealNormIdealDiscrDef_2 t ht).2.1 _ _ _).trans ((sum_congr rfl fun k hk => ?_).trans (idealNormIdealDiscrDef_2 s hs).2.2.1)
      have := (a k hk).2.2.2.1
      rw [hat t ht] at this
      linear_combination (norm := noncomm_ring) this
    · refine (sum_mem_lem_986 (idealNormIdealDiscrDef_2 s hs).1 (idealNormIdealDiscrDef_2 s hs).2.1 _ _ _).trans ((sum_congr rfl fun k hk => ?_).trans (idealNormIdealDiscrDef_2 t ht).2.2.1)
      have := congrArg (fun x => U' t * x * U t) (a k hk).2.2.2.2
      simp only [hat t ht, ← mul_assoc, i, one_mul] at this
      simp only [mul_assoc, i, mul_one] at this ⊢
      exact this
    · have : G 0 t = 0 := by rw [← b.ArtinGaloisNs928, convexMeasureDef_370, sum_range_zero, mul_zero]
      rw [sum_mem_lem_404 (idealNormIdealDiscrDef_2 t ht).1 (idealNormIdealDiscrDef_2 t ht).2.1, this, sub_zero, one_mul]
  · have w := fun t => h.wt s hs (t - s)
    have w' := fun t => core_arithmetic_eq_lem_15040 (h.matrixLinearDef_1292 s hs).2 (w t)
    have sF : ∀ k, star (convexMeasureDef_370 n k (N s)) = convexMeasureDef_370 n k (N s) := fun k => by simp only [convexMeasureDef_370, star_sum, sp]
    have idealDef_134 := fun k => term (s := s) (g := fun t => G (k + 1) t * card_abs_prod_le_lem n k (N s)) (τ := fun t => θ s (t - s)) (G := G k)
      (P := fun t => convexMeasureDef_370 n k (U t * N t * U' t)) (sqrtDef_18 k) (sp k) (sF k) (idealNormIdealDiscrDef_2 s hs).2.2.2.2.1 (cp k)
      (by simp only [convexMeasureDef_370, mul_sum, sum_mul, cp])
      (fun t => ((idealNormIdealDiscrDef_2 s hs).2.2.2.2.2.2.1 _ (w t)).2.2) (fun t => ((idealNormIdealDiscrDef_2 s hs).2.2.2.2.2.2.2.1 _ (w' t)).2.2)
      (fun t => by simpa only [star_mul, sp, sF, mul_assoc] using congrArg star (core_arithmetic_eq_lem_14284 L (h.matrixLinearDef_1292 s hs).1 (w t) k).2) (by
        filter_upwards [matrixLinearDef_486 k, gp k, ev] with t a b ht
        refine ⟨by rw [← mul_assoc, a.1, (sqrtDef_18 k).pp], by rw [← mul_assoc, a.2.1, (sqrtDef_18 k).mvpolyPolyMvpolyDef_246], b.GP, b.PolynomialRingsNs1390, (h_eq_hyp_5700 t ht k).coreArithmeticDef_2528, ?_⟩
        have : star (sumDef_8 n (N s) * convexMeasureDef_370 n k (U t * N t * U' t)) = sumDef_8 n (N s) * convexMeasureDef_370 n k (U t * N t * U' t) := by
          rw [convexMeasureDef_370, mul_sum, star_sum]
          refine sum_congr rfl fun j _ => ?_
          rw [fl t ht, star_smul, star_mul, star_mul, star_star, (core_arithmetic_mem_lem_1220 (n := n) L (h.matrixLinearDef_1292 t ht).2).1, star_pow, star_neg,
            star_one, mul_assoc]
        rwa [star_mul, sσ] at this) h_step_hyp_46492
      (((h_step_hyp_17594 (k + 1)).sumDef (card_abs_prod_le_lem n k (N s))).eq fun t => by
        rw [(core_arithmetic_eq_lem_14284 L (h.matrixLinearDef_1292 s hs).1 (w t) k).1, sc]
        linear_combination (norm := noncomm_ring) (sqrtDef_18 k).mvpolyPolyMvpolyDef_246 + (sqrtDef_18 k).pp + θ s (t - s) * (sqrtDef_18 k).pp) (h_step_hyp_17594 k) (h_step_hyp_18344 k)
    refine (CoreArithmeticNs1678.core_arithmetic_prop_lem_8 (S := range (n + 1)) fun k _ => idealDef_134 k).ev ?_
    · filter_upwards [al, ev] with t a ht
      have c : ∀ k, card_abs_prod_le_lem n k (N s) * (θ s (t - s) * star (θ s (t - s)) - star (θ s (t - s)) * θ s (t - s)) = _ := (cm _ (by
        have a := w t
        have b := w' t
        unfold ConvexMeasureNs1494 at a b
        rw [neg_smul, two_smul] at a
        rw [two_smul] at b
        linear_combination (norm := noncomm_ring) a * star (θ s (t - s)) + θ s (t - s) * b - b * θ s (t - s)
          - star (θ s (t - s)) * a)).1
      rw [sum_sub_distrib]
      congr 1
      · have : star (∑ k ∈ range (n + 1), card_abs_prod_le_lem n k (N t) * (U' t * G (k + 1) t) * card_abs_prod_le_lem n k (N s)) =
            ∑ k ∈ range (n + 1), card_abs_prod_le_lem n k (N s) * (star (G (k + 1) t) * star (U' t)) * card_abs_prod_le_lem n k (N t) := by
          simp only [star_sum, star_mul, sp, (core_arithmetic_mem_lem_1220 (n := n) L (h.matrixLinearDef_1292 t ht).2).1, mul_assoc]
        rw [this, sum_mem_lem_986 (idealNormIdealDiscrDef_2 t ht).1 (idealNormIdealDiscrDef_2 t ht).2.1]
        refine sum_congr rfl fun k hk => ?_
        have x : sumDef_8 n (N s) * star (G (k + 1) t * card_abs_prod_le_lem n k (N s)) * sumDef_8 n (N s) * (1 - convexMeasureDef_370 n k (U t * N t * U' t)) *
            (G (k + 1) t * card_abs_prod_le_lem n k (N s)) = sumDef_8 n (N s) * card_abs_prod_le_lem n k (N s) * star (G (k + 1) t) *
              (sumDef_8 n (N s) * card_abs_prod_le_lem n k (U t * N t * U' t)) * G (k + 1) t * card_abs_prod_le_lem n k (N s) := by
          rw [star_mul, sp]
          linear_combination (norm := noncomm_ring)
            -(sumDef_8 n (N s) * card_abs_prod_le_lem n k (N s) * star (G (k + 1) t) * sumDef_8 n (N s)) * (a k hk).2.2.1 * card_abs_prod_le_lem n k (N s)
        rw [x, fl t ht, (idealNormIdealDiscrDef_2 s hs).2.2.2.2.2.1]
        simp only [smul_mul_assoc, mul_smul_comm, smul_smul, ← mul_pow, neg_mul_neg, mul_one, one_pow, one_smul, mul_assoc]
      · have : ∀ Y : A, Y = ∑ k ∈ range (n + 1), Y * card_abs_prod_le_lem n k (N s) := fun Y => by
          rw [← mul_sum, show ∑ k ∈ range (n + 1), card_abs_prod_le_lem n k (N s) = 1 from (idealNormIdealDiscrDef_2 s hs).2.2.1, mul_one]
        refine (this _).trans (sum_congr rfl fun k _ => ?_)
        linear_combination (norm := noncomm_ring) -c k * card_abs_prod_le_lem n k (N s) -
          (θ s (t - s) * star (θ s (t - s)) - star (θ s (t - s)) * θ s (t - s)) * (sqrtDef_18 k).pp

end PolynomialRingsNs1828

theorem core_arithmetic_eq_lem_20926 : DiffOnDiffStruct4 → TensorLiouvilleStruct28 → IsTensorLiouvilleMemPred12 → IsDiffDerivEventuallyPred → IsNormEventuallyPred8 := by
  intro matrix_linear_mem_lem_2394 L fd polyDef_88 B _ _ _ A _ n O N θ U U' h s hs
  obtain ⟨X, Z, x1, matrix_linear_mem_lem_1776, artin_galois_prop_lem_1672, e, o⟩ := PolynomialRingsNs1828.matrix_linear_prop_of_matrix_lem matrix_linear_mem_lem_2394 L fd polyDef_88 (PolynomialRingsNs1828.core_arithmetic_prop_lem_1400 h hs) hs (h.inv s hs).2 (h.inv s hs).2
  have h_step_hyp_46492 := PolynomialRingsNs1828.diff_cont_deriv_eventually_lem_2 (s := s) (θ s)
  obtain ⟨c, c0, hc⟩ := o.bound
  obtain ⟨d, d0, hd⟩ := (PolynomialRingsNs1828.core_arithmetic_eq_lem_90 (K := fun t => Z t * star (Z t)) ((h_step_hyp_46492.mul h_step_hyp_46492.star).core_arithmetic_prop_lem_12 (h_step_hyp_46492.star.mul h_step_hyp_46492)) o (e.mono fun t a => by
    rw [mul_assoc, ← mul_assoc (star (Z t)), ← star_mul, a.2.1, star_one, one_mul, a.1])).bound
  refine ⟨c + d, X, fun t => star (Z t), add_nonneg c0 d0, x1, (congrArg star matrix_linear_mem_lem_1776).trans (star_one _), by simpa only [star_star] using artin_galois_prop_lem_1672, ?_⟩
  filter_upwards [e, hc, hd] with t a b b'
  have p : 0 ≤ ‖t - s‖ ^ 3 := by positivity
  simp only [star_star]
  rw [add_sub_assoc, sub_add, add_mul]
  exact ⟨a.1, by rw [a.2.2, mul_assoc (card_abs_prod_le_lem n 0 (N s)) (U' s)], b.trans (le_add_of_nonneg_right (mul_nonneg d0 p)),
    b'.trans (le_add_of_nonneg_left (mul_nonneg c0 p))⟩

end ProjectiveVarieties.CoreArithmeticNs3214
